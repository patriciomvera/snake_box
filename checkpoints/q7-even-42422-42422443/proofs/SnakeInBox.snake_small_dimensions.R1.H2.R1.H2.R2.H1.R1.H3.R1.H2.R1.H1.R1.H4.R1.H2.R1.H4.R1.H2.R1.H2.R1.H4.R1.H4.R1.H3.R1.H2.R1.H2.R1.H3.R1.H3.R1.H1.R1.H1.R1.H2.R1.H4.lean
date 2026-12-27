import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s24524 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105564055797824) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 122604673695752) (lf 1368103) (lf 1368103)) (node (lf 1108007568553853078) (lf 846753699786522636) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8658067553)) (node (node (lf 11342520453) (lf 12214255640) (lf 11342520453) (lf 11342520453)) (node (lf 1089973376620322978) (lf 105014366863396) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1925351) (lf 81370840498196) (lf 1925351) (lf 1925351)) (lf 3326247)) (node (node (lf 10537312403) (lf 9150566931048665137180) (lf 10537312403) (lf 10537312403)) (node (lf 103916399648923) (lf 105015306387506) (lf 103916399648923) (lf 103916399648923)) (node (lf 1639378441399517284) (lf 90166933520420) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3359067)) (node (node (lf 121506572230797) (lf 16643981390) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630279) (lf 630578719186059272) (lf 1630279) (lf 1630279)) (node (lf 13872496543862660726840) (lf 6980042800) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 286744))) (node (node (node (lf 1597579) (lf 11274485776) (lf 1597579) (lf 1597579)) (node (lf 101716168319113) (lf 860277698176778252) (lf 101716168319113) (lf 101716168319113)) (node (lf 67626072629275) (lf 846753702739410956) (lf 67626072629275) (lf 67626072629275)) (lf 3227907)) (node (node (lf 13624500363) (lf 864791188308672536) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 105014500917286) (lf 1499191) (lf 1499191)) (node (lf 6778560549) (lf 801730896981262372) (lf 6778560549) (lf 6778560549)) (lf 3359031)) (node (node (lf 13745439023113) (lf 864793394311331898) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575901) (lf 1004423675531460664) (lf 4362575901) (lf 4362575901)) (node (lf 62129722695729) (lf 846767993974652966) (lf 62129722695729) (lf 62129722695729)) (lf 3260771)) (node (node (lf 778267) (lf 7084387489496965791790) (lf 778267) (lf 778267)) (node (lf 15772377291) (lf 6936723444023752441864) (lf 15772377291) (lf 15772377291)) (node (lf 16980599003) (lf 8707854092572713254962) (lf 16980599003) (lf 16980599003)) (lf 10469531676))) (node (node (node (lf 10000343173) (lf 11677319184) (lf 10000343173) (lf 10000343173)) (node (lf 1053944579064422562) (lf 122604942458892) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1810651) (lf 8117306064141126238228) (lf 1810651) (lf 1810651)) (lf 3326221)) (node (node (lf 5301739535) (lf 783718704608559132) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651925142) (lf 122606687420454) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15503777959) (lf 801730900605157412) (lf 15503777959) (lf 15503777959)) (lf 3547567)) (node (node (lf 3959660571) (lf 100067235512366) (lf 3959660571) (lf 3959660571)) (node (lf 516151) (lf 122609103093828) (lf 516151) (lf 516151)) (node (lf 16980582643) (lf 93465468239914) (lf 16980582643) (lf 16980582643)) (lf 3441009)) (node (node (lf 1826959) (lf 1116992771199991862) (lf 1826959) (lf 1826959)) (node (lf 12322920488879339913230) (lf 846751501300236296) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980598973) (lf 103361072889916) (lf 16980598973) (lf 16980598973)) (lf 13087801408))) (node (node (node (lf 11208302727) (lf 117654187327504) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664227982) (lf 122605479329812) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1827031) (lf 801722102096216084) (lf 1827031) (lf 1827031)) (lf 3522845)) (node (node (lf 3422724115) (lf 10469900316) (lf 3422724115) (lf 3422724115)) (node (lf 136901614297257) (lf 122607894986800) (lf 136901614297257) (lf 136901614297257)) (node (lf 16846266603) (lf 90165859614756) (lf 16846266603) (lf 16846266603)) (lf 3359055)) (node (node (lf 51129237069845) (lf 136351656640566) (lf 51129237069845) (lf 51129237069845)) (node (lf 9445602264933595545760) (lf 122609103339594) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16712130791) (lf 101162049536048) (lf 16712130791) (lf 16712130791)) (lf 3441021)) (node (node (lf 303139) (lf 1117010363386036310) (lf 303139) (lf 303139)) (node (lf 8929206034056095482002) (lf 666609716570521612) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2105567) (lf 1062964968028782660) (lf 2105567) (lf 2105567)) (lf 16644595832)))) (node (node (node (node (lf 155655) (lf 138551552344142) (lf 155655) (lf 155655)) (node (lf 96218610196615) (lf 1004406080123928584) (lf 96218610196615) (lf 96218610196615)) (node (lf 66526426882073) (lf 76971719917580) (lf 66526426882073) (lf 66526426882073)) (lf 8658034753)) (node (node (lf 2885787659) (lf 14362001432) (lf 2885787659) (lf 2885787659)) (node (lf 4094107699) (lf 1004413778584485924) (lf 4094107699) (lf 4094107699)) (node (lf 1990891) (lf 747687701318516772) (lf 1990891) (lf 1990891)) (lf 3309867)) (node (node (lf 1677910035) (lf 12215189558) (lf 1677910035) (lf 1677910035)) (node (lf 7010609527555859234970) (lf 1004423675128807474) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138554371817700) (lf 1062939679261524004) (lf 138554371817700) (lf 138554371817700)) (lf 3342685)) (node (node (lf 121506840682637) (lf 138552827412566) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736546106338197510) (lf 666607514862911496) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 17249018041) (lf 846774591044419634) (lf 17249018041) (lf 17249018041)) (lf 107214061027352))) (node (node (node (lf 1089541) (lf 119852807421968) (lf 1089541) (lf 1089541)) (node (lf 101166412513416) (lf 1004393985764278284) (lf 101166412513416) (lf 101166412513416)) (node (lf 8191345281055680184474) (lf 891789699013197836) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3318163)) (node (node (lf 15944059559941) (lf 963875879145439256) (lf 15944059559941) (lf 15944059559941)) (node (lf 65424633159703) (lf 860288695038050342) (lf 65424633159703) (lf 65424633159703)) (node (lf 1892455) (lf 891802890870849572) (lf 1892455) (lf 1892455)) (lf 3522871)) (node (node (lf 48930482233365) (lf 11275075662) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115557187741) (lf 105015977476156) (lf 106115557187741) (lf 106115557187741)) (node (lf 13577380161132323209264) (lf 1062940778772856870) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3211625)) (node (node (lf 1319067) (lf 8043645202929371578414) (lf 1319067) (lf 1319067)) (node (lf 1810635) (lf 8707628889501600137224) (lf 1810635) (lf 1810635)) (node (lf 16846250203) (lf 846777891995222072) (lf 16846250203) (lf 16846250203)) (lf 1116999920441557020))) (node (node (node (lf 11074183301) (lf 14362001424) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 1004392886789505044) (lf 1433647) (lf 1433647)) (node (lf 14832853149) (lf 6936723450620822208532) (lf 14832853149) (lf 14832853149)) (lf 3522833)) (node (node (lf 95667109314694) (lf 963862689703706652) (lf 95667109314694) (lf 95667109314694)) (node (lf 4362543159) (lf 860290894329774122) (lf 4362543159) (lf 4362543159)) (node (lf 13282196226605860044900) (lf 828752497295687716) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3260741)) (node (node (lf 6107389979) (lf 117659421818926) (lf 6107389979) (lf 6107389979)) (node (lf 1564855) (lf 122610311200836) (lf 1564855) (lf 1564855)) (node (lf 2072825) (lf 846774590507466800) (lf 2072825) (lf 2072825)) (lf 3539313)) (node (node (lf 2214830097) (lf 9150566947541339553850) (lf 2214830097) (lf 2214830097)) (node (lf 63227757748243) (lf 846751503716155400) (lf 63227757748243) (lf 63227757748243)) (node (lf 16980484285) (lf 909830485801779260) (lf 16980484285) (lf 16980484285)) (lf 14631329882))) (node (node (node (lf 11208417415) (lf 783712100156669976) (lf 11208417415) (lf 11208417415)) (node (lf 62125695688721) (lf 860278799299035172) (lf 62125695688721) (lf 62125695688721)) (node (lf 843877) (lf 7453313349478921994260) (lf 843877) (lf 843877)) (lf 3473695)) (node (node (lf 10403094675) (lf 783712104586002460) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261814) (lf 4563918896) (lf 136352328261814) (lf 136352328261814)) (node (lf 16040943787) (lf 891802892078989348) (lf 16040943787) (lf 16040943787)) (lf 3490127)) (node (node (lf 33537050976269) (lf 12483166266) (lf 33537050976269) (lf 33537050976269)) (node (lf 565315) (lf 1062972121699680338) (lf 565315) (lf 565315)) (node (lf 16577880247) (lf 990895278289027120) (lf 16577880247) (lf 16577880247)) (lf 3359103)) (node (node (lf 1351843) (lf 122607895044152) (lf 1351843) (lf 1351843)) (node (lf 14765670548) (lf 6936714439023520940044) (lf 14765670548) (lf 14765670548)) (node (lf 2056415) (lf 120953259130948) (lf 2056415) (lf 2056415)) (lf 864786790463569966)))) (node (node (node (node (lf 1138821) (lf 1117012567442522202) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 1004411577682149384) (lf 127005875364007) (lf 127005875364007)) (node (lf 1549304248486510616) (lf 801717704049704972) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 17249050873)) (node (node (lf 5033517067) (lf 16643981336) (lf 5033517067) (lf 5033517067)) (node (lf 4094058517) (lf 122606553071652) (lf 4094058517) (lf 4094058517)) (node (lf 1990819) (lf 747687705076613156) (lf 1990819) (lf 1990819)) (lf 3522863)) (node (node (lf 3691175955) (lf 14362673238) (lf 3691175955) (lf 3691175955)) (node (lf 9224227823600260169882) (lf 1004406083345154104) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7449731119) (lf 846767993437683750) (lf 7449731119) (lf 7449731119)) (lf 3440993)) (node (node (lf 6936696433977169445004) (lf 138553095848026) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1035945575395639430) (lf 738665108900970504) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8389615707) (lf 97863514751026) (lf 8389615707) (lf 8389615707)) (lf 13086867480))) (node (node (node (lf 4630585349) (lf 10469212176) (lf 4630585349) (lf 4630585349)) (node (lf 10994736881380318601250) (lf 1004400582834143244) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1810525) (lf 990868890815528972) (lf 1810525) (lf 1810525)) (lf 3211529)) (node (node (lf 1206980094170578948) (lf 117655261069336) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 101717107957927) (lf 122606687125542) (lf 101717107957927) (lf 101717107957927)) (node (lf 7047274535) (lf 990882084149395492) (lf 7047274535) (lf 7047274535)) (lf 3522875)) (node (node (lf 48932092846089) (lf 1117010366607327318) (lf 48932092846089) (lf 48932092846089)) (node (lf 105565801365660) (lf 1004418178241675324) (lf 105565801365660) (lf 105565801365660)) (node (lf 2023667) (lf 909820588183650346) (lf 2023667) (lf 2023667)) (lf 3342697)) (node (node (lf 1826977) (lf 963865984212058158) (lf 1826977) (lf 1826977)) (node (lf 15906463885) (lf 74772696662024) (lf 15906463885) (lf 15906463885)) (node (lf 70926889492573) (lf 101162049634360) (lf 70926889492573) (lf 70926889492573)) (lf 1597608))) (node (node (node (lf 1543577607) (lf 16643981328) (lf 1543577607) (lf 1543577607)) (node (lf 61026049810471) (lf 122605479002132) (lf 61026049810471) (lf 61026049810471)) (node (lf 16980353181) (lf 828743699055116308) (lf 16980353181) (lf 16980353181)) (lf 3408153)) (node (node (lf 18143082815497) (lf 1134999475544096796) (lf 18143082815497) (lf 18143082815497)) (node (lf 66524816023607) (lf 1004418177033715754) (lf 66524816023607) (lf 66524816023607)) (node (lf 1621361844068098150) (lf 846766894463025188) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3211591)) (node (node (lf 12550643867) (lf 138550143057966) (lf 12550643867) (lf 12550643867)) (node (lf 96718788228421268288241712) (lf 129757338239044) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 2023543) (lf 97863514603568) (lf 2023543) (lf 2023543)) (lf 3449251)) (node (node (lf 4362346521) (lf 105560633245760) (lf 4362346521) (lf 4362346521)) (node (lf 12470512453668770955282) (lf 74773770731528) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1056887) (lf 1062952873401057340) (lf 1056887) (lf 1056887)) (lf 1597536))) (node (node (node (lf 1122313) (lf 1376280) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 105014366699556) (lf 1466419) (lf 1466419)) (node (lf 843843) (lf 7305757411287486660628) (lf 843843) (lf 843843)) (lf 3195173)) (node (node (lf 12013756563) (lf 9297996768450533867548) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487979) (lf 122609103093808) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224444023324234301610) (lf 909817290588504100) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3277139)) (node (node (lf 85835946946058649289785356) (lf 117660629778496) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630403) (lf 122610311299164) (lf 1630403) (lf 1630403)) (node (lf 9150697582724241866934) (lf 115454224400432) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3506559)) (node (node (lf 1351717) (lf 1004379691844468744) (lf 1351717) (lf 1351717)) (node (lf 65426915254343) (lf 8707601870102859120652) (lf 65426915254343) (lf 65426915254343)) (lf 2023615) (lf 864791194952532022)))) (node (node (node (node (lf 1138823) (lf 138551552344160) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 1004423672310235144) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 67626206978123) (lf 828739304229896204) (lf 67626206978123) (lf 67626206978123)) (lf 3162371)) (node (node (lf 13624254603) (lf 963865983540641816) (lf 13624254603) (lf 13624254603)) (node (lf 4093943829) (lf 1062954526426628132) (lf 4093943829) (lf 4093943829)) (node (lf 7047258181) (lf 765702102512386084) (lf 7047258181) (lf 7047258181)) (lf 3326257)) (node (node (lf 12282159239) (lf 16644374648) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311931) (lf 1004413779926663224) (lf 68723839311931) (lf 68723839311931)) (node (lf 62129856946281) (lf 91266444820518) (lf 62129856946281) (lf 62129856946281)) (lf 3539297)) (node (node (lf 8117414155484147122316) (lf 16643981424) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 58829979639883) (lf 8117306057544056471560) (lf 58829979639883) (lf 58829979639883)) (node (lf 8255266875) (lf 990889780731117618) (lf 8255266875) (lf 8255266875)) (lf 136352529055768))) (node (node (node (lf 2483200005) (lf 1376272) (lf 2483200005) (lf 2483200005)) (node (lf 102816082649227) (lf 105012756250636) (lf 102816082649227) (lf 102816082649227)) (node (lf 68725987057693) (lf 6936714443421567451156) (lf 68725987057693) (lf 68725987057693)) (lf 3178765)) (node (node (lf 85771370446980) (lf 136347495694360) (lf 85771370446980) (lf 85771370446980)) (node (lf 100617327796375) (lf 1004418176765280294) (lf 100617327796375) (lf 100617327796375)) (node (lf 16040911047) (lf 6936777502612443775012) (lf 16040911047) (lf 16040911047)) (lf 3440961)) (node (node (lf 84628054252200188107210760) (lf 11275206752) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138551351550108) (lf 122608163815484) (lf 138551351550108) (lf 138551351550108)) (node (lf 16577880275) (lf 801734198066298922) (lf 16577880275) (lf 16577880275)) (lf 3309933)) (node (node (lf 1826971) (lf 1116988373153480750) (lf 1826971) (lf 1826971)) (node (lf 15906611341) (lf 6936804508817045258248) (lf 15906611341) (lf 15906611341)) (node (lf 14020102025499227422780) (lf 1062950674377670712) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 13087719478))) (node (node (node (lf 4764917767) (lf 864793387331960848) (lf 4764917767) (lf 4764917767)) (node (lf 131403384938639) (lf 122605479165972) (lf 131403384938639) (lf 131403384938639)) (node (lf 778331) (lf 81369766428692) (lf 778331) (lf 778331)) (lf 3244315)) (node (node (lf 10035244966473436872712) (lf 10469621788) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 8120639513) (lf 122607492284464) (lf 8120639513) (lf 8120639513)) (node (lf 7315742795) (lf 846766895805202468) (lf 7315742795) (lf 7315742795)) (lf 3195211)) (node (node (lf 14698111115) (lf 117659958689846) (lf 14698111115) (lf 14698111115)) (node (lf 106115557171361) (lf 122608834904134) (lf 106115557171361) (lf 106115557171361)) (node (lf 7986896983) (lf 891813885987192880) (lf 7986896983) (lf 7986896983)) (lf 3219847)) (node (node (lf 6510092321) (lf 981902374027870294) (lf 6510092321) (lf 6510092321)) (node (lf 16309248211) (lf 666609713886167052) (lf 16309248211) (lf 16309248211)) (node (lf 115457138689183988937637950) (lf 111057654333508) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 1597552))) (node (node (node (lf 1188963496369373188) (lf 11275075608) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 63225878437907) (lf 860288694903832612) (lf 63225878437907) (lf 63225878437907)) (node (lf 1925349) (lf 81369766592532) (lf 1925349) (lf 1925349)) (lf 3162407)) (node (node (lf 1946329107) (lf 8043744272225569259548) (lf 1946329107) (lf 1946329107)) (node (lf 94902964506261946789871642) (lf 12818645040) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 13429788193594314408036) (lf 945846087607533604) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3178841)) (node (node (lf 85837127663781805736230924) (lf 136352327729216) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 178125514752004) (lf 6051162634893771505672) (lf 178125514752004) (lf 178125514752004)) (node (lf 66527500640313) (lf 129749620391984) (lf 66527500640313) (lf 66527500640313)) (lf 13086425104)) (node (node (lf 125355601207458) (lf 1004392885984198664) (lf 125355601207458) (lf 125355601207458)) (node (lf 135804116164807) (lf 765688909446594572) (lf 135804116164807) (lf 135804116164807)) (lf 9445859000902036996286) (lf 1116999922186387510))))) (node (node (node (node (node (lf 90117) (lf 117660831105102) (lf 90117) (lf 90117)) (node (lf 10847144907794593103878) (lf 1004400582565707784) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9076798001593970114710) (lf 76970377740300) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8658067521)) (node (node (lf 92368171745412) (lf 12482723864) (lf 92368171745412) (lf 92368171745412)) (node (lf 1089971177395601554) (lf 122606552907812) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1990887) (lf 1062930883168370708) (lf 1990887) (lf 1990887)) (lf 3162411)) (node (node (lf 10537312389) (lf 9298140883638609985564) (lf 10537312389) (lf 10537312389)) (node (lf 138001394393267) (lf 122607492431922) (lf 138001394393267) (lf 138001394393267)) (node (lf 1639378441600868452) (lf 1062939679261392932) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3391835)) (node (node (lf 88521223348365) (lf 14362083414) (lf 88521223348365) (lf 88521223348365)) (node (lf 56630687948871) (lf 630578720528236552) (lf 56630687948871) (lf 56630687948871)) (node (lf 113643749955258445145505848) (lf 129749620555824) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 1335320))) (node (node (node (lf 1335443) (lf 196624) (lf 1335443) (lf 1335443)) (node (lf 828755251310133384) (lf 738667311078342668) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 104576584825608357357961242) (lf 8707709956493916209164) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3260675)) (node (node (lf 7453250302387237781643) (lf 100063074762776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772796967) (lf 122606686961702) (lf 31339772796967) (lf 31339772796967)) (node (lf 1941733) (lf 828752495148138532) (lf 1941733) (lf 1941733)) (lf 3408183)) (node (node (lf 48929945346069) (lf 105564391194688) (lf 48929945346069) (lf 48929945346069)) (node (lf 8389140541) (lf 105015709335608) (lf 8389140541) (lf 8389140541)) (node (lf 70926084153393) (lf 846767996390572070) (lf 70926084153393) (lf 70926084153393)) (lf 3309923)) (node (node (lf 188431) (lf 837765195719196718) (lf 188431) (lf 188431)) (node (lf 14698504331) (lf 8707610875103090622472) (lf 14698504331) (lf 14698504331)) (node (lf 16980598971) (lf 846777889579302968) (lf 16980598971) (lf 16980598971)) (lf 13087506460))) (node (node (node (lf 11074084997) (lf 12214255632) (lf 11074084997) (lf 11074084997)) (node (lf 1053937981793255562) (lf 1004423672578670604) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16980353243) (lf 738671709728833556) (lf 16980353243) (lf 16980353243)) (lf 3375377)) (node (node (lf 5301985295) (lf 837761900137103388) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651826838) (lf 1062954526560845862) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108016365720617126) (lf 8707664933691781955620) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3178821)) (node (node (lf 6107144219) (lf 102266258800686) (lf 6107144219) (lf 6107144219)) (node (lf 516143) (lf 122609640030276) (lf 516143) (lf 516143)) (node (lf 2040051) (lf 1062942977796112426) (lf 2040051) (lf 2040051)) (lf 3457393)) (node (node (lf 8191210140627507527822) (lf 864793390553235514) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1728595) (lf 7453331357280361742344) (lf 1728595) (lf 1728595)) (node (lf 17249050861) (lf 1062952873400762428) (lf 17249050861) (lf 17249050861)) (lf 1335374))) (node (node (node (lf 13355786375) (lf 117655261069328) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 1004423673115541524) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 106390194929471084095537184) (lf 6936804515414115024916) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3359007)) (node (node (lf 5570207763) (lf 136349911810076) (lf 5570207763) (lf 5570207763)) (node (lf 136902151184553) (lf 105015977410608) (lf 136902151184553) (lf 136902151184553)) (node (lf 15906726091) (lf 990882084149559332) (lf 15906726091) (lf 15906726091)) (lf 3408207)) (node (node (lf 51129237069837) (lf 138550679928886) (lf 51129237069837) (lf 51129237069837)) (node (lf 1153027620231151776) (lf 122609640079442) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16712130775) (lf 1062950674377408560) (lf 16712130775) (lf 16712130775)) (lf 3473789)) (node (node (lf 319523) (lf 136347495825504) (lf 319523) (lf 319523)) (node (lf 1810643) (lf 738667307924226060) (lf 1810643) (lf 1810643)) (node (lf 2105535) (lf 120952453791812) (lf 2105535) (lf 2105535)) (lf 16912769148)))) (node (node (node (node (lf 155659) (lf 117660831187030) (lf 155659) (lf 155659)) (node (lf 127005338443943) (lf 105012487815176) (lf 127005338443943) (lf 127005338443943)) (node (lf 66526963769369) (lf 990868890009862156) (lf 66526963769369) (lf 66526963769369)) (lf 8657969249)) (node (node (lf 5033271307) (lf 14630469656) (lf 5033271307) (lf 5033271307)) (node (lf 3825623077) (lf 945860936114782244) (lf 3825623077) (lf 3825623077)) (node (lf 1925315) (lf 6936723459416915230756) (lf 1925315) (lf 1925315)) (lf 3326251)) (node (node (lf 1677910023) (lf 12483625018) (lf 1677910023) (lf 1677910023)) (node (lf 9224227824150620029098) (lf 105015306682418) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1957999) (lf 765703199339659302) (lf 1957999) (lf 1957999)) (lf 3318163)) (node (node (lf 103914386137229) (lf 14630518874) (lf 103914386137229) (lf 103914386137229)) (node (lf 12027736550504384708614) (lf 6789068426640514777096) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 140754200477880) (lf 8117414167024857743410) (lf 140754200477880) (lf 140754200477880)) (lf 107214597963800))) (node (node (node (lf 872488965) (lf 6442647568) (lf 872488965) (lf 872488965)) (node (lf 101166412497032) (lf 76970042195980) (lf 101166412497032) (lf 101166412497032)) (node (lf 9224371956933029675162) (lf 8707754992490189996044) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326211)) (node (node (lf 9887580933094851559428) (lf 105559559241752) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 93696104730989123407855654) (lf 1004403883113906214) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7449944167) (lf 909817289648767012) (lf 7449944167) (lf 7449944167)) (lf 3359035)) (node (node (lf 31337759285257) (lf 138549740404814) (lf 31337759285257) (lf 31337759285257)) (node (lf 139101174472891) (lf 122608163520572) (lf 139101174472891) (lf 139101174472891)) (node (lf 7986896979) (lf 828755793683021866) (lf 7986896979) (lf 7986896979)) (lf 3228009)) (node (node (lf 1319063) (lf 864786793483468846) (lf 1319063) (lf 1319063)) (node (lf 1941707) (lf 828737101985349640) (lf 1941707) (lf 1941707)) (node (lf 16846119099) (lf 8707709980683172020280) (lf 16846119099) (lf 16846119099)) (lf 1376291))) (node (node (node (lf 738671712145571973) (lf 14630469648) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 26941189349415) (lf 860278798225293332) (lf 26941189349415) (lf 26941189349415)) (node (lf 139103053766813) (lf 765693303735009300) (lf 139103053766813) (lf 139103053766813)) (lf 3195157)) (node (node (lf 9346855575561) (lf 981877088213221404) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825655833) (lf 105014769516586) (lf 3825655833) (lf 3825655833)) (node (lf 13282196226605860044900) (lf 8117396144929766834212) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3293509)) (node (node (lf 85232590957988797898440714) (lf 11677728814) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564847) (lf 12818645060) (lf 1564847) (lf 1564847)) (node (lf 2040037) (lf 97861098684464) (lf 2040037) (lf 2040037)) (lf 3252619)) (node (node (lf 4362346525) (lf 963875879816708160) (lf 4362346525) (lf 4362346525)) (node (lf 12470512453668972421186) (lf 8707709954294892953608) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980353213) (lf 990895278289256508) (lf 16980353213) (lf 16980353213)) (lf 786467))) (node (node (node (lf 13355901063) (lf 981870486713761816) (lf 13355901063) (lf 13355901063)) (node (lf 62126769446929) (lf 1004393987374891044) (lf 62126769446929) (lf 62126769446929)) (node (lf 876645) (lf 828743702276407316) (lf 876645) (lf 876645)) (lf 3490079)) (node (node (lf 12013707411) (lf 9150368772665060474908) (lf 12013707411) (lf 12013707411)) (node (lf 136351858475176) (lf 12818350128) (lf 136351858475176) (lf 136351858475176)) (node (lf 16846250187) (lf 8117459195324550135844) (lf 16846250187) (lf 16846250187)) (lf 3539279)) (node (node (lf 51129237020685) (lf 136351925076026) (lf 51129237020685) (lf 51129237020685)) (node (lf 581699) (lf 122610311200856) (lf 581699) (lf 581699)) (node (lf 16577781975) (lf 103361072824368) (lf 16577781975) (lf 16577781975)) (lf 3383707)) (node (node (lf 1368227) (lf 12818571332) (lf 1368227) (lf 1368227)) (node (lf 1761367) (lf 738667309266403340) (lf 1761367) (lf 1761367)) (node (lf 2056383) (lf 1062970465587003460) (lf 2056383) (lf 2056383)) (lf 107214061289518)))) (node (node (node (node (lf 1204357) (lf 13087146080) (lf 1204357) (lf 1204357)) (node (lf 6715398561535624495238) (lf 1004413776705437704) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1549304248956297240) (lf 801717705391882252) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 17249050817)) (node (node (lf 9597722763) (lf 16912449560) (lf 9597722763) (lf 9597722763)) (node (lf 3422855189) (lf 1004423674189283364) (lf 3422855189) (lf 3422855189)) (node (lf 8929278100447367282850) (lf 8707610890496253411364) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178801)) (node (node (lf 5838921751) (lf 14631108698) (lf 5838921751) (lf 5838921751)) (node (lf 1548349) (lf 105015709040696) (lf 1548349) (lf 1548349)) (node (lf 16040943791) (lf 91264028901414) (lf 16040943791) (lf 16040943791)) (lf 3473761)) (node (node (lf 8117288054694580748428) (lf 917600) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630345) (lf 6936714436824497684488) (lf 1630345) (lf 1630345)) (node (lf 8389615675) (lf 1062947375842623538) (lf 8389615675) (lf 8389615675)) (lf 119859854393368))) (node (node (node (lf 1409392645) (lf 981870486713761808) (lf 1409392645) (lf 1409392645)) (node (lf 10994736874783047434250) (lf 1004403881369075724) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 68725987057755) (lf 1062926485121990668) (lf 68725987057755) (lf 68725987057755)) (lf 3227913)) (node (node (lf 1206980094371930116) (lf 119853210615832) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 101717107957911) (lf 1004411579695415334) (lf 101717107957911) (lf 101717107957911)) (node (lf 7986798663) (lf 90166933192740) (lf 7986798663) (lf 7986798663)) (lf 3350935)) (node (node (lf 84626873552489231146975240) (lf 1135024765116842070) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138551351550138) (lf 122608163684412) (lf 138551351550138) (lf 138551351550138)) (node (lf 2056435) (lf 1062942977795948586) (lf 2056435) (lf 2056435)) (lf 3178861)) (node (node (lf 1269911) (lf 963865985285799982) (lf 1269911) (lf 1269911)) (node (lf 1941725) (lf 74773770403848) (lf 1941725) (lf 1941725)) (node (lf 68726792364093) (lf 1062950674377506872) (lf 68726792364093) (lf 68726792364093)) (lf 11678277678))) (node (node (node (lf 2617319431) (lf 16912449552) (lf 2617319431) (lf 2617319431)) (node (lf 91277957943850287122169870) (lf 1004400583371014164) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16980353181) (lf 846758097833033748) (lf 16980353181) (lf 16980353181)) (lf 3424537)) (node (node (lf 26939175837705) (lf 95667980976156) (lf 26939175837705) (lf 26939175837705)) (node (lf 66524279136281) (lf 1004423674591936554) (lf 66524279136281) (lf 66524279136281)) (node (lf 1621361844068098148) (lf 7305757420083579682852) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3260743)) (node (node (lf 14698127515) (lf 102266795671606) (lf 14698127515) (lf 14698127515)) (node (lf 96718788228421268288241696) (lf 1004418178912763974) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8121147507) (lf 1062947375842476080) (lf 8121147507) (lf 8121147507)) (lf 3506553)) (node (node (lf 6509830169) (lf 1116998268757999680) (lf 6509830169) (lf 6509830169)) (node (lf 14698602707) (lf 1062924286098604040) (lf 14698602707) (lf 14698602707)) (node (lf 1007735) (lf 108858631045188) (lf 1007735) (lf 1007735)) (lf 917539))) (node (node (node (lf 13745036271623) (lf 95668786282520) (lf 13745036271623) (lf 13745036271623)) (node (lf 3959873587) (lf 122606552743972) (lf 3959873587) (lf 3959873587)) (node (lf 942187) (lf 846758099712180244) (lf 942187) (lf 942187)) (lf 3227941)) (node (node (lf 14161436819) (lf 8043645193033766928412) (lf 14161436819) (lf 14161436819)) (node (lf 32439015923739) (lf 122609640030256) (lf 32439015923739) (lf 32439015923739)) (node (lf 1941613) (lf 8117477209723059650596) (lf 1941613) (lf 1941613)) (lf 3359063)) (node (node (lf 85837127537679366701088780) (lf 119859653066816) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1663171) (lf 1062972122370768988) (lf 1663171) (lf 1663171)) (node (lf 2039929) (lf 5906137136) (lf 2039929) (lf 2039929)) (lf 3539327)) (node (node (lf 1315106069256880132) (lf 1004384089891045384) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 48934106488855) (lf 747674507178983436) (lf 48934106488855) (lf 48934106488855)) (lf 1958111) (lf 963870386754863158)))) (node (node (node (node (lf 1204359) (lf 136352529055856) (lf 1204359) (lf 1204359)) (node (lf 101716168335525) (lf 105012488110088) (lf 101716168335525) (lf 101716168335525)) (node (lf 51133398212635) (lf 8707691942095406694412) (lf 51133398212635) (lf 51133398212635)) (lf 3187075)) (node (node (lf 11476787339) (lf 95663954444312) (lf 11476787339) (lf 11476787339)) (node (lf 1387141674337452068) (lf 1062972118612672548) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 7047258149) (lf 8117333094534983532580) (lf 7047258149) (lf 7047258149)) (lf 3375413)) (node (node (lf 14429642887) (lf 16912810108) (lf 14429642887) (lf 14429642887)) (node (lf 4094124061) (lf 1004418177973239864) (lf 4094124061) (lf 4094124061)) (node (lf 62129856946225) (lf 1062940778772693030) (lf 62129856946225) (lf 62129856946225)) (lf 3162467)) (node (node (lf 8117414157133615890572) (lf 16912449648) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 50033081278475) (lf 738665112659066888) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255135803) (lf 97863514914866) (lf 8255135803) (lf 8255135803)) (lf 138551552344088))) (node (node (node (lf 4630683653) (lf 105564391079952) (lf 4630683653) (lf 4630683653)) (node (lf 129205167055019) (lf 122604942295052) (lf 129205167055019) (lf 129205167055019)) (node (lf 1567305453124927516) (lf 738671707312914452) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 3195149)) (node (node (lf 1171471) (lf 138546787385368) (lf 1171471) (lf 1171471)) (node (lf 135801968418983) (lf 122606687289382) (lf 135801968418983) (lf 135801968418983)) (node (lf 16040911015) (lf 801730898189238308) (lf 16040911015) (lf 16040911015)) (lf 3473729)) (node (node (lf 84628054252200188107194376) (lf 136350717116512) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564735) (lf 108864469516356) (lf 1564735) (lf 1564735)) (node (lf 16577880243) (lf 8707691958588081111082) (lf 16577880243) (lf 16577880243)) (lf 3342701)) (node (node (lf 1237135) (lf 9150449851752004452406) (lf 1237135) (lf 1237135)) (node (lf 129757137682572) (lf 828737104132898824) (lf 129757137682572) (lf 129757137682572)) (node (lf 114852675792889672121417788) (lf 891816085010546748) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 12483584058))) (node (node (node (lf 4765048839) (lf 102262098051088) (lf 4765048839) (lf 4765048839)) (node (lf 855780147877691534) (lf 1004411578487455764) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 778327) (lf 990873288056373268) (lf 778327) (lf 778327)) (lf 3375389)) (node (node (lf 1204243) (lf 117658213859356) (lf 1204243) (lf 1204243)) (node (lf 66524816023577) (lf 101159298072624) (lf 66524816023577) (lf 66524816023577)) (node (lf 7315742763) (lf 8117414159328276348964) (lf 7315742763) (lf 7315742763)) (lf 3260747)) (node (node (lf 14698373275) (lf 119858981978166) (lf 14698373275) (lf 14698373275)) (node (lf 141300197728441) (lf 1062972120894373958) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986896951) (lf 909828284765110320) (lf 7986896951) (lf 7986896951)) (lf 3375485)) (node (node (lf 12953329821) (lf 9150566962934502342742) (lf 12953329821) (lf 12953329821)) (node (lf 14698569875) (lf 6789068428839538032652) (lf 14698569875) (lf 14698569875)) (node (lf 2105595) (lf 1062960569982206020) (lf 2105595) (lf 2105595)) (lf 16643981347))) (node (node (node (lf 1188963496839159814) (lf 11275206680) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 102816619585683) (lf 1004403882979688484) (lf 102816619585683) (lf 102816619585683)) (node (lf 1990885) (lf 81370840334356) (lf 1990885) (lf 1990885)) (lf 3211559)) (node (node (lf 1946361877) (lf 963856088607408156) (lf 1946361877) (lf 1946361877)) (node (lf 94905178124558541550665754) (lf 129749620351024) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13429788193594314408036) (lf 945846088681275428) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3211609)) (node (node (lf 86322065875085) (lf 138551351017536) (lf 86322065875085) (lf 86322065875085)) (node (lf 1459221259480481796) (lf 6272523563778688778248) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13872528070710259417176) (lf 108857557303344) (lf 13872528070710259417176) (lf 13872528070710259417176)) (lf 1335312)) (node (node (lf 1026913085091496068) (lf 860278797419986952) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1108007568553951430) (lf 8707628891700623392780) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2105473) (lf 107214866743354))))) (node (node (node (node (node (lf 286725) (lf 13087014990) (lf 286725) (lf 286725)) (node (lf 10847144912192639614982) (lf 1004403881100640264) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 66526963769431) (lf 891789696731316236) (lf 66526963769431) (lf 66526963769431)) (lf 8658034801)) (node (node (lf 1138699) (lf 12885426200) (lf 1138699) (lf 1138699)) (node (lf 1089973376418857106) (lf 891817740586237988) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1892547) (lf 990873288862040084) (lf 1892547) (lf 1892547)) (lf 3195179)) (node (node (lf 85771907383428) (lf 1116978477548699676) (lf 85771907383428) (lf 85771907383428)) (node (lf 103916399583387) (lf 1004411580500721714) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980484331) (lf 990882084955062308) (lf 16980484331) (lf 16980484331)) (lf 3490139)) (node (node (lf 103914654638229) (lf 14362214486) (lf 103914654638229) (lf 103914654638229)) (node (lf 47834057990151) (lf 8707493781512778776584) (lf 47834057990151) (lf 47834057990151)) (node (lf 13872528070709319761976) (lf 129749620686896) (lf 13872528070709319761976) (lf 13872528070709319761976)) (lf 548888))) (node (node (node (lf 1597587) (lf 105557411430416) (lf 1597587) (lf 1597587)) (node (lf 101166412513444) (lf 1004392886252634124) (lf 101166412513444) (lf 101166412513444)) (node (lf 104576584825608357357895706) (lf 76972793823244) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3285391)) (node (node (lf 1155085) (lf 1116992771199516696) (lf 1155085) (lf 1155085)) (node (lf 30239992635415) (lf 860285396503117862) (lf 30239992635415) (lf 30239992635415)) (node (lf 15906676901) (lf 846766893926055972) (lf 15906676901) (lf 15906676901)) (lf 3424567)) (node (node (lf 48929945346057) (lf 105564391342144) (lf 48929945346057) (lf 48929945346057)) (node (lf 68723839311901) (lf 122607895380024) (lf 68723839311901) (lf 68723839311901)) (node (lf 13577380161132323242088) (lf 8707709970787567370278) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3342691)) (node (node (lf 778263) (lf 864786791201767470) (lf 778263) (lf 778263)) (node (lf 15772246155) (lf 765686708007419912) (lf 15772246155) (lf 15772246155)) (node (lf 16846315739) (lf 846777890921480248) (lf 16846315739) (lf 16846315739)) (lf 107212853329948))) (node (node (node (lf 10000375941) (lf 12482723856) (lf 10000375941) (lf 10000375941)) (node (lf 1053944578863022218) (lf 122604942589964) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14832853149) (lf 8707601874500905631764) (lf 14832853149) (lf 14832853149)) (lf 3457297)) (node (node (lf 11745222795) (lf 864783497901375516) (lf 11745222795) (lf 11745222795)) (node (lf 9076653868811560468630) (lf 1062972118746890278) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66528037642343) (lf 6936804524210208047140) (lf 66528037642343) (lf 66528037642343)) (lf 3195205)) (node (node (lf 3959644179) (lf 105564793733166) (lf 3959644179) (lf 3959644179)) (node (lf 1581247) (lf 12818513988) (lf 1581247) (lf 1581247)) (node (lf 2072819) (lf 1062942977796407338) (lf 2072819) (lf 2072819)) (lf 3482023)) (node (node (lf 1318945) (lf 9298023806540972556346) (lf 1318945) (lf 1318945)) (node (lf 63228026216531) (lf 846751502642413576) (lf 63228026216531) (lf 63228026216531)) (node (lf 17249050813) (lf 891816087292264508) (lf 17249050813) (lf 17249050813)) (lf 1597518))) (node (node (node (lf 11208351879) (lf 92369445945368) (lf 11208351879) (lf 11208351879)) (node (lf 35737416622097) (lf 122605479460884) (lf 35737416622097) (lf 35737416622097)) (node (lf 12987084341976450695200) (lf 828743699860488212) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3408159)) (node (node (lf 3422773267) (lf 138548935098396) (lf 3422773267) (lf 3422773267)) (node (lf 105565532897448) (lf 103360468844592) (lf 105565532897448) (lf 105565532897448)) (node (lf 15906726059) (lf 90166933356580) (lf 15906726059) (lf 15906726059)) (lf 3440975)) (node (node (lf 18143888187405) (lf 105565599039546) (lf 18143888187405) (lf 18143888187405)) (node (lf 1153027620231119008) (lf 1004423677276291154) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16712130743) (lf 103358656905264) (lf 16712130743) (lf 16712130743)) (lf 3506557)) (node (node (lf 352291) (lf 122604673818632) (lf 352291) (lf 352291)) (node (lf 1728661) (lf 6567779557548658819084) (lf 1728661) (lf 1728661)) (node (lf 2056439) (lf 6980042820) (lf 2056439) (lf 2056439)) (lf 16913031292)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117010366271782998) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100616656707719) (lf 122604673859592) (lf 100616656707719) (lf 100616656707719)) (node (lf 1549304248956297302) (lf 76972793659404) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 8657969217)) (node (node (lf 2885902347) (lf 786456) (lf 2885902347) (lf 2885902347)) (node (lf 3825623061) (lf 1004418176631062564) (lf 3825623061) (lf 3825623061)) (node (lf 1925283) (lf 747687704002871332) (lf 1925283) (lf 1925283)) (lf 3359023)) (node (node (lf 3691192343) (lf 12886278208) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150620029082) (lf 122607492726834) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7584211023) (lf 801731996492890150) (lf 7584211023) (lf 7584211023)) (lf 3375457)) (node (node (lf 121506572181645) (lf 14630649946) (lf 121506572181645) (lf 121506572181645)) (node (lf 15503909063) (lf 6936642379230459625480) (lf 15503909063) (lf 15503909063)) (node (lf 2056315) (lf 846774593460338738) (lf 2056315) (lf 2056315)) (lf 107214866432024))) (node (node (node (lf 1409359877) (lf 138546786795536) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 105012756086796) (lf 1400875) (lf 1400875)) (node (lf 9224371956933029609626) (lf 990868890010189836) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3350935)) (node (node (lf 1206973497100812292) (lf 1116998268757737496) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 93696104730989123407855638) (lf 860290894061338662) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7986815079) (lf 945846087204601892) (lf 7986815079) (lf 7986815079)) (lf 3440955)) (node (node (lf 48929945329673) (lf 981902377785966678) (lf 48929945329673) (lf 48929945329673)) (node (lf 139100906021021) (lf 1004411581171810364) (lf 139100906021021) (lf 139100906021021)) (node (lf 7986896947) (lf 846770192460939306) (lf 7986896947) (lf 7986896947)) (lf 3260777)) (node (node (lf 1319055) (lf 9150449847353957941294) (lf 1319055) (lf 1319055)) (node (lf 1663117) (lf 846751500763267080) (lf 1663117) (lf 1663117)) (node (lf 2072701) (lf 101160975892536) (lf 2072701) (lf 2072701)) (lf 1376419))) (node (node (node (lf 1105927) (lf 786448) (lf 1105927) (lf 1105927)) (node (lf 26941189349391) (lf 1004393986301149204) (lf 26941189349391) (lf 26941189349391)) (node (lf 2072797) (lf 6936741465019331723284) (lf 2072797) (lf 2072797)) (lf 3326229)) (node (node (lf 26939175854093) (lf 92369446502428) (lf 26939175854093) (lf 26939175854093)) (node (lf 8120639543) (lf 122606955561002) (lf 8120639543) (lf 8120639543)) (node (lf 1621357445551800420) (lf 828752498369429540) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3342661)) (node (node (lf 10537361555) (lf 11677859886) (lf 10537361555) (lf 10537361555)) (node (lf 1581121) (lf 14966128708) (lf 1581121) (lf 1581121)) (node (lf 2072805) (lf 97862440861744) (lf 2072805) (lf 2072805)) (lf 3375481)) (node (node (lf 6509830173) (lf 963875880890449984) (lf 6509830173) (lf 6509830173)) (node (lf 12470404365078690807826) (lf 74773770567688) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 139104127525053) (lf 1062952873400926268) (lf 139104127525053) (lf 139104127525053)) (lf 1335392))) (node (node (node (lf 13356032135) (lf 85768349646872) (lf 13356032135) (lf 13356032135)) (node (lf 1369129474381430800) (lf 1004396186398179364) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 827459) (lf 8707691946493453205524) (lf 827459) (lf 827459)) (lf 3522847)) (node (node (lf 14161191059) (lf 7084387479601361141788) (lf 14161191059) (lf 14161191059)) (node (lf 136352328261800) (lf 14965833776) (lf 136352328261800) (lf 136352328261800)) (node (lf 16846250155) (lf 891802893152731172) (lf 16846250155) (lf 16846250155)) (lf 3162451)) (node (node (lf 51131384569877) (lf 138550948364346) (lf 51131384569877) (lf 51131384569877)) (node (lf 614467) (lf 14966128728) (lf 614467) (lf 614467)) (node (lf 16577781943) (lf 108856349327408) (lf 16577781943) (lf 16577781943)) (lf 3441023)) (node (node (lf 1400995) (lf 122610311200831) (lf 1400995) (lf 1400995)) (node (lf 48934106587207) (lf 738667310608580620) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023663) (lf 129749620686916) (lf 2023663) (lf 2023663)) (lf 107214061436974)))) (node (node (node (node (lf 1335429) (lf 136350381572192) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 1004418174752014344) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794139) (lf 828739301813977100) (lf 1794139) (lf 1794139)) (lf 17249018049)) (node (node (lf 10403029131) (lf 864786790262095896) (lf 10403029131) (lf 10403029131)) (node (lf 4094107685) (lf 105014367158308) (lf 4094107685) (lf 4094107685)) (node (lf 1876069) (lf 6567806592340562624548) (lf 1876069) (lf 1876069)) (lf 3211569)) (node (node (lf 12282159251) (lf 1376352) (lf 12282159251) (lf 12282159251)) (node (lf 4362575931) (lf 122607895085112) (lf 4362575931) (lf 4362575931)) (node (lf 16040911023) (lf 891803990382477350) (lf 16040911023) (lf 16040911023)) (lf 3490145)) (node (node (lf 8117414157133615939732) (lf 16643981408) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1622152) (lf 738665110243147784) (lf 1622152) (lf 1622152)) (node (lf 8255332443) (lf 909824987169898546) (lf 8255332443) (lf 8255332443)) (lf 13087014936))) (node (node (node (lf 2483134469) (lf 85768349646864) (lf 2483134469) (lf 2483134469)) (node (lf 10994736881380117200906) (lf 860290892316508172) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 53332555816989) (lf 738671705970737172) (lf 53332555816989) (lf 53332555816989)) (lf 3293449)) (node (node (lf 10537246859) (lf 1135026961187029016) (lf 10537246859) (lf 10537246859)) (node (lf 135802102669491) (lf 909832139229970470) (lf 135802102669491) (lf 135802102669491)) (node (lf 7986798631) (lf 1062939679261065252) (lf 7986798631) (lf 7986798631)) (lf 3375425)) (node (node (lf 84628054144109948558278664) (lf 119858042503258) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1135012671898730652) (lf 990895278289051708) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990867) (lf 6936777505910978658346) (lf 1990867) (lf 1990867)) (lf 3195245)) (node (node (lf 1269903) (lf 9150548926545760272430) (lf 1269903) (lf 1269903)) (node (lf 1810573) (lf 1062924286098276360) (lf 1810573) (lf 1810573)) (node (lf 14020102025499227553884) (lf 891813887195267128) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 13087653934))) (node (node (node (lf 4764803079) (lf 837765192095219728) (lf 4764803079) (lf 4764803079)) (node (lf 91277957943850287122137102) (lf 1004406080929234964) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1826911) (lf 81368424251412) (lf 1826911) (lf 1826911)) (lf 3473689)) (node (node (lf 10035172900632860393480) (lf 100066027552796) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 4362543129) (lf 122606955855914) (lf 4362543129) (lf 4362543129)) (node (lf 1925227) (lf 7453331372673524531236) (lf 1925227) (lf 1925227)) (lf 3293511)) (node (node (lf 12550627475) (lf 105565330604086) (lf 12550627475) (lf 12550627475)) (node (lf 96718788228421268288176160) (lf 122608834773062) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 8121147479) (lf 846777889042399280) (lf 8121147479) (lf 8121147479)) (lf 3539321)) (node (node (lf 4362346513) (lf 1135012667536048192) (lf 4362346513) (lf 4362346513)) (node (lf 16309215443) (lf 1062924286098735112) (lf 16309215443) (lf 16309215443)) (node (lf 1007727) (lf 1062958370958917700) (lf 1007727) (lf 1007727)) (lf 1335408))) (node (node (node (lf 13745036271621) (lf 117659019165720) (lf 13745036271621) (lf 13745036271621)) (node (lf 7717969971) (lf 860285396368900132) (lf 7717969971) (lf 7717969971)) (node (lf 106994141370981130044981282) (lf 846758100785922068) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309861)) (node (node (lf 7748434236364146507923) (lf 864776897878818844) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 67623924949035) (lf 14965997616) (lf 67623924949035) (lf 67623924949035)) (node (lf 68727060930667) (lf 909817291662245924) (lf 68727060930667) (lf 68727060930667)) (lf 3424599)) (node (node (lf 85837127663781805736280084) (lf 12885688384) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1728707) (lf 129755190755432) (lf 1728707) (lf 1728707)) (node (lf 66528440295513) (lf 120952453627952) (lf 66528440295513) (lf 66528440295513)) (lf 11275624515)) (node (node (lf 125905424130181) (lf 860277697908342792) (lf 125905424130181) (lf 125905424130181)) (node (lf 103367511432038939215151126) (lf 747674510937079820) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1958079) (lf 107214598307894)))) (node (node (node (node (lf 1597575) (lf 1135043458626453624) (lf 1597575) (lf 1597575)) (node (lf 92919941079177) (lf 122604674154504) (lf 92919941079177) (lf 92919941079177)) (node (lf 67626206978075) (lf 846753700323491852) (lf 67626206978075) (lf 67626206978075)) (lf 3195139)) (node (node (lf 13624270987) (lf 95665028186136) (lf 13624270987) (lf 13624270987)) (node (lf 1387141674337452052) (lf 860280998456541222) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 7315693637) (lf 765702103586127908) (lf 7315693637) (lf 7315693637)) (lf 3391797)) (node (node (lf 14429905047) (lf 95668786692142) (lf 14429905047) (lf 14429905047)) (node (lf 8389107771) (lf 105015709204536) (lf 8389107771) (lf 8389107771)) (node (lf 62129856913457) (lf 6936777503711955402790) (lf 62129856913457) (lf 62129856913457)) (lf 3195235)) (node (node (lf 221207) (lf 138555109113976) (lf 221207) (lf 221207)) (node (lf 12175328513094792527882) (lf 8707601867903835865096) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980599027) (lf 1062947375842787378) (lf 16980599027) (lf 16980599027)) (lf 10469269532))) (node (node (node (lf 4630814725) (lf 11275075600) (lf 4630814725) (lf 4630814725)) (node (lf 129204361715851) (lf 1004411577950584844) (lf 129204361715851) (lf 129204361715851)) (node (lf 1567320846287716380) (lf 7453223277486374420500) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3244301)) (node (node (lf 1140973575) (lf 136347495825432) (lf 1140973575) (lf 1140973575)) (node (lf 7010591510958326464662) (lf 1004423674323501094) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577781959) (lf 801730899531415588) (lf 16577781959) (lf 16577781959)) (lf 3506497)) (node (node (lf 1269787) (lf 138549740404832) (lf 1269787) (lf 1269787)) (node (lf 532543) (lf 122608834625604) (lf 532543) (lf 532543)) (node (lf 16846315699) (lf 7453331375972059414570) (lf 16846315699) (lf 16846315699)) (lf 3285391)) (node (node (lf 1564823) (lf 9150548930943806783542) (lf 1564823) (lf 1564823)) (node (lf 61028197556295) (lf 828737105206640648) (lf 61028197556295) (lf 61028197556295)) (node (lf 14020102025498287898684) (lf 945859281344299068) (lf 14020102025498287898684) (lf 14020102025498287898684)) (lf 13087752250))) (node (node (node (lf 9597689991) (lf 963875879145439248) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664260774) (lf 1004413777510744084) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 778319) (lf 81370840170516) (lf 778319) (lf 778319)) (lf 3391773)) (node (node (lf 1543675923) (lf 119857237147676) (lf 1543675923) (lf 1543675923)) (node (lf 106115288719529) (lf 105015708942384) (lf 106115288719529) (lf 106115288719529)) (node (lf 7181262891) (lf 846766896878944292) (lf 7181262891) (lf 7181262891)) (lf 3293515)) (node (node (lf 1286173) (lf 12214599734) (lf 1286173) (lf 1286173)) (node (lf 869299194305118368) (lf 122609103208522) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7986667575) (lf 101160975794224) (lf 7986667575) (lf 7986667575)) (lf 3391869)) (node (node (lf 12886220956) (lf 9298140915524447191126) (lf 12886220956) (lf 12886220956)) (node (lf 133605361377491) (lf 6936642381429482881036) (lf 133605361377491) (lf 133605361377491)) (node (lf 2105591) (lf 115454627168324) (lf 2105591) (lf 2105591)) (lf 16644333688))) (node (node (node (lf 1188963496839159812) (lf 136350717116440) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 133603213631667) (lf 860290893927120932) (lf 133603213631667) (lf 133603213631667)) (node (lf 1876163) (lf 1062930883168206868) (lf 1876163) (lf 1876163)) (lf 3227943)) (node (node (lf 1677893637) (lf 9298122869240100470812) (lf 1677893637) (lf 1677893637)) (node (lf 94905178124558541550600218) (lf 1004403883919212594) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1639371844329750628) (lf 8707809048879858073636) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3277145)) (node (node (lf 103914386186389) (lf 786510) (lf 103914386186389) (lf 103914386186389)) (node (lf 1459221259480481796) (lf 630578717843881992) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13872528070710259417144) (lf 1062958370958917680) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 1597456)) (node (node (lf 1026913085091496068) (lf 1004393985495842824) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 999917328870719638) (lf 801717702841729036) (lf 999917328870719638) (lf 999917328870719638)) (lf 8658067577) (lf 1116999922454822970))))) (node (node (node (node (node (lf 90119) (lf 136352529055822) (lf 90119) (lf 90119)) (node (lf 100617059377319) (lf 860290892048072712) (lf 100617059377319) (lf 100617059377319)) (node (lf 53332287348761) (lf 945832893065068556) (lf 53332287348761) (lf 53332287348761)) (lf 8658034785)) (node (node (lf 1812045835) (lf 639000) (lf 1812045835) (lf 1812045835)) (node (lf 8929061901273685835922) (lf 1004411579561197604) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1892515) (lf 8707854076080038838292) (lf 1892515) (lf 1892515)) (lf 3244331)) (node (node (lf 1237015) (lf 11678318638) (lf 1237015) (lf 1237015)) (node (lf 138001260109995) (lf 122607492595762) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980484325) (lf 8707854084876131860516) (lf 16980484325) (lf 16980484325)) (lf 3277149)) (node (node (lf 103914654638221) (lf 136353804124246) (lf 103914654638221) (lf 103914654638221)) (node (lf 12027736550504854511682) (lf 6051198663690790535176) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712130745) (lf 828760193877082162) (lf 16712130745) (lf 16712130745)) (lf 1597464))) (node (node (node (lf 7158066364012550996100) (lf 117653515730960) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92919873962120) (lf 860278797688422412) (lf 92919873962120) (lf 92919873962120)) (node (lf 9224371956933029675210) (lf 1062926485121695756) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293443)) (node (node (lf 15944059559947) (lf 1116994970222805016) (lf 15944059559947) (lf 15944059559947)) (node (lf 65424633258023) (lf 1004400584578973734) (lf 65424633258023) (lf 65424633258023)) (node (lf 1876133) (lf 90164517273636) (lf 1876133) (lf 1876133)) (lf 3506487)) (node (node (lf 18143619751945) (lf 1135012670488936512) (lf 18143619751945) (lf 18143619751945)) (node (lf 8389107741) (lf 1062972119954849848) (lf 8389107741) (lf 8389107741)) (node (lf 13577380161132323242032) (lf 91266444984358) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3178857)) (node (node (lf 86441664369572614215221262) (lf 7896071250339426730030) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1053962173196812426) (lf 765686710423339016) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846315707) (lf 8117414170323392626744) (lf 16846315707) (lf 16846315707)) (lf 107212853477404))) (node (node (node (lf 11074117765) (lf 12885426192) (lf 11074117765) (lf 11074117765)) (node (lf 8633913991695749628042) (lf 860277698713649172) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16980353243) (lf 747678905225494548) (lf 16980353243) (lf 16980353243)) (lf 3490065)) (node (node (lf 11745222791) (lf 92369446354972) (lf 11745222791) (lf 11745222791)) (node (lf 1515577) (lf 1004400584847409194) (lf 1515577) (lf 1515577)) (node (lf 66528037642341) (lf 7305739405685070168100) (lf 66528037642341) (lf 66528037642341)) (lf 3227973)) (node (node (lf 3959644171) (lf 11677581358) (lf 3959644171) (lf 3959644171)) (node (lf 1564859) (lf 14965997636) (lf 1564859) (lf 1564859)) (node (lf 16980582629) (lf 828760191729549360) (lf 16980582629) (lf 16980582629)) (lf 3506545)) (node (node (lf 2214830105) (lf 1116994970222968890) (lf 2214830105) (lf 2214830105)) (node (lf 50033618214931) (lf 8117414143935113560072) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980484317) (lf 8707755018878469062716) (lf 16980484317) (lf 16980484317)) (lf 14362894422))) (node (node (node (lf 13355835527) (lf 10469212184) (lf 13355835527) (lf 13355835527)) (node (lf 62126769446959) (lf 1062972117538930708) (lf 62126769446959) (lf 62126769446959)) (node (lf 12987084341976450662432) (lf 7305739396888977145876) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3440927)) (node (node (lf 5570453523) (lf 7084333436405832597532) (lf 5570453523) (lf 5570453523)) (node (lf 1116998273120780456) (lf 122608163455024) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16040943819) (lf 1062939679261229092) (lf 16040943819) (lf 16040943819)) (lf 3457359)) (node (node (lf 51129505521685) (lf 12483035194) (lf 51129505521685) (lf 51129505521685)) (node (lf 1597507) (lf 122609640210514) (lf 1597507) (lf 1597507)) (node (lf 16577880279) (lf 103359999082544) (lf 16577880279) (lf 16577880279)) (lf 3539325)) (node (node (lf 417827) (lf 122606687084582) (lf 417827) (lf 417827)) (node (lf 1810581) (lf 6789140486433576091660) (lf 1810581) (lf 1810581)) (node (lf 2056431) (lf 129749620555844) (lf 2056431) (lf 2056431)) (lf 864786790262095907)))) (node (node (node (node (lf 1106053) (lf 119859854442586) (lf 1106053) (lf 1106053)) (node (lf 100617059360903) (lf 891817738707189768) (lf 100617059360903) (lf 100617059360903)) (node (lf 1549291054346977304) (lf 1062926485121531916) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 8657838145)) (node (node (lf 5033385995) (lf 917528) (lf 5033385995) (lf 5033385995)) (node (lf 4094058533) (lf 105014367027236) (lf 4094058533) (lf 4094058533)) (node (lf 1990851) (lf 8117315080136474017828) (lf 1990851) (lf 1990851)) (lf 3506479)) (node (node (lf 5838675991) (lf 1376334) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150619963546) (lf 1062972119552196658) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7584210991) (lf 828753594659766310) (lf 7584210991) (lf 7584210991)) (lf 3408225)) (node (node (lf 121508719730829) (lf 136354072559706) (lf 121508719730829) (lf 121508719730829)) (node (lf 14430036103) (lf 666607516205088776) (lf 14430036103) (lf 14430036103)) (node (lf 8389615731) (lf 97862441009202) (lf 8389615731) (lf 8389615731)) (lf 105564055535640))) (node (node (node (lf 2483101701) (lf 92369445945360) (lf 2483101701) (lf 2483101701)) (node (lf 58827831894059) (lf 122604942131212) (lf 58827831894059) (lf 58827831894059)) (node (lf 9224371956382669815962) (lf 1062926485121859596) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178761)) (node (node (lf 1206980094371930122) (lf 981902372551442456) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 93696104730989123407757334) (lf 1004406082137194534) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7047274567) (lf 90165859450916) (lf 7047274567) (lf 7047274567)) (lf 3506491)) (node (node (lf 48932092846101) (lf 117659019247702) (lf 48932092846101) (lf 48932092846101)) (node (lf 139101174472861) (lf 1004413780195098684) (lf 139101174472861) (lf 139101174472861)) (node (lf 7718199347) (lf 93463052156970) (lf 7718199347) (lf 7718199347)) (lf 3309929)) (node (node (lf 1564833) (lf 1116988373153202222) (lf 1564833) (lf 1564833)) (node (lf 15906611403) (lf 74771354484744) (lf 15906611403) (lf 15906611403)) (node (lf 68727732019293) (lf 990893079265837112) (lf 68727732019293) (lf 68727732019293)) (lf 1376323))) (node (node (node (lf 1006706695) (lf 917520) (lf 1006706695) (lf 1006706695)) (node (lf 25841409253391) (lf 1004396185324437524) (lf 25841409253391) (lf 25841409253391)) (node (lf 1810589) (lf 801722100888240148) (lf 1810589) (lf 1810589)) (lf 3375385)) (node (node (lf 26939175854089) (lf 92369446633500) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737953558553) (lf 1004413778987139114) (lf 35737953558553) (lf 35737953558553)) (node (lf 1621361843598311524) (lf 8707691955289546227748) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3162439)) (node (node (lf 10537361547) (lf 136351119769646) (lf 10537361547) (lf 10537361547)) (node (lf 35738222010417) (lf 129755190755396) (lf 35738222010417) (lf 35738222010417)) (node (lf 138555110080740) (lf 990889780730806320) (lf 138555110080740) (lf 138555110080740)) (lf 3424633)) (node (node (lf 2214797329) (lf 9150548936441364922432) (lf 2214797329) (lf 2214797329)) (node (lf 12470512451469747699730) (lf 1062924286098440200) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9445872513899808129212) (lf 990895279094595644) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 786499))) (node (node (node (lf 7305658333200028598407) (lf 1134992876326060056) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1369155863667154990) (lf 90164181729316) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 876647) (lf 846758098370002964) (lf 876647) (lf 876647)) (lf 3178789)) (node (node (lf 12013723795) (lf 837755300114546716) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 122608834625584) (lf 1531963) (lf 1531963)) (node (lf 15772246187) (lf 8707755005684329529380) (lf 15772246187) (lf 15772246187)) (lf 3195219)) (node (node (lf 51131384569869) (lf 12885540928) (lf 51131384569869) (lf 51131384569869)) (node (lf 680003) (lf 129757338239064) (lf 680003) (lf 680003)) (node (lf 16577650871) (lf 111055641018416) (lf 16577650871) (lf 16577650871)) (lf 3473791)) (node (node (lf 1466531) (lf 14966128703) (lf 1466531) (lf 1466531)) (node (lf 48934106587159) (lf 738667311682322444) (lf 48934106587159) (lf 48934106587159)) (lf 2023647) (lf 1116999921649516590)))) (node (node (node (node (lf 1597573) (lf 136352529055840) (lf 1597573) (lf 1597573)) (node (lf 8486322021408760414342) (lf 122604674023432) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51133398278219) (lf 828739303156154380) (lf 51133398278219) (lf 51133398278219)) (lf 141304157634752)) (node (node (lf 11476770955) (lf 95662746484760) (lf 11476770955) (lf 11476770955)) (node (lf 3825508373) (lf 122606553202724) (lf 3825508373) (lf 3825508373)) (node (lf 7315726437) (lf 6936741473815424745508) (lf 7315726437) (lf 7315726437)) (lf 3244337)) (node (node (lf 14429642899) (lf 1376368) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026781) (lf 1004411580903374904) (lf 35738222026781) (lf 35738222026781)) (node (lf 131407344877742) (lf 91265371078694) (lf 131407344877742) (lf 131407344877742)) (lf 3514795)) (node (node (lf 8117414157133615939724) (lf 16912449632) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663051) (lf 738665111585325064) (lf 1663051) (lf 1663051)) (node (lf 8255332411) (lf 945853784188928050) (lf 8255332411) (lf 8255332411)) (lf 13087146008))) (node (node (node (lf 4630618117) (lf 1134992876326060048) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 1004406080392364044) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 68725718605853) (lf 6789140490831622602772) (lf 68725718605853) (lf 68725718605853)) (lf 3326217)) (node (node (lf 10537246853) (lf 7516979224) (lf 10537246853) (lf 10537246853)) (node (lf 101717107859607) (lf 1004413778718703654) (lf 101717107859607) (lf 101717107859607)) (node (lf 6912794663) (lf 6789203550022498926628) (lf 6912794663) (lf 6912794663)) (lf 3408193)) (node (node (lf 84628054252200188107210772) (lf 1135026964140097626) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138551150198940) (lf 105015977771068) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990835) (lf 801734196724121642) (lf 1990835) (lf 1990835)) (lf 3244397)) (node (node (lf 1564827) (lf 1116988373153349678) (lf 1564827) (lf 1564827)) (node (lf 1941645) (lf 801715505026449416) (lf 1941645) (lf 1941645)) (node (lf 14020102025499227553852) (lf 101162049798200) (lf 14020102025499227553852) (lf 14020102025499227553852)) (lf 12215148598))) (node (node (node (lf 4764852231) (lf 963865983540641808) (lf 4764852231) (lf 4764852231)) (node (lf 131403384971431) (lf 105013293121556) (lf 131403384971431) (lf 131403384971431)) (node (lf 794719) (lf 909808493555744788) (lf 794719) (lf 794719)) (lf 3490073)) (node (node (lf 10035244966473436872716) (lf 105563585773596) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 8120705081) (lf 1062972119015325738) (lf 8120705081) (lf 8120705081)) (node (lf 8255283307) (lf 7748479277853414228004) (lf 8255283307) (lf 8255283307)) (lf 3162443)) (node (node (lf 12550627467) (lf 12214452278) (lf 12550627467) (lf 12550627467)) (node (lf 96718788228421268019740704) (lf 1004423676470984774) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8121147447) (lf 101159633616944) (lf 8121147447) (lf 8121147447)) (lf 3187075)) (node (node (lf 6509830161) (lf 119853210615886) (lf 6509830161) (lf 6509830161)) (node (lf 14430134419) (lf 6051198665889813790732) (lf 14430134419) (lf 14430134419)) (node (lf 974959) (lf 111056580591684) (lf 974959) (lf 974959)) (lf 917571))) (node (node (node (lf 1188959098322862084) (lf 119858042454040) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 63225878470707) (lf 1004400584444756004) (lf 63225878470707) (lf 63225878470707)) (node (lf 1892581) (lf 8707709960891962720276) (lf 1892581) (lf 1892581)) (lf 3326245)) (node (node (lf 1220629) (lf 9298023790048298139676) (lf 1220629) (lf 1220629)) (node (lf 67623924949019) (lf 122610311200816) (lf 67623924949019) (lf 67623924949019)) (node (lf 68727060930661) (lf 8707773020082839044132) (lf 68727060930661) (lf 68727060930661)) (lf 3539287)) (node (node (lf 85837127663781805736280076) (lf 12885819456) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 178127595151426) (lf 129757338239080) (lf 178127595151426) (lf 178127595151426)) (node (lf 70926621024345) (lf 6979878960) (lf 70926621024345) (lf 70926621024345)) (lf 1597475)) (node (node (lf 92370051022980) (lf 738665112055087112) (lf 92370051022980) (lf 92370051022980)) (node (lf 103367511432038939215052822) (lf 8707610877302113878028) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1827007) (lf 1116992774085738550)))) (node (node (node (node (lf 1204363) (lf 85763786211344) (lf 1204363) (lf 1204363)) (node (lf 101716168335497) (lf 1004384090159480844) (lf 101716168335497) (lf 101716168335497)) (node (lf 50033349713947) (lf 846753701665669132) (lf 50033349713947) (lf 50033349713947)) (lf 3219847)) (node (node (lf 11476885643) (lf 1116988373152940056) (lf 11476885643) (lf 11476885643)) (node (lf 1387141674337337364) (lf 1004396186532397094) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 7315693605) (lf 8707628904894762926116) (lf 7315693605) (lf 7315693605)) (lf 3424565)) (node (node (lf 963870385950048390) (lf 1116992774421282870) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723570860061) (lf 122607895248952) (lf 68723570860061) (lf 68723570860061)) (node (lf 70926084186217) (lf 828753596807315494) (lf 70926084186217) (lf 70926084186217)) (lf 3228003)) (node (node (lf 221199) (lf 7084369475098456277038) (lf 221199) (lf 221199)) (node (lf 12175328519691862294538) (lf 747672308155727880) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980599019) (lf 990889781536456754) (lf 16980599019) (lf 16980599019)) (lf 10940022812))) (node (node (node (lf 9463472261) (lf 138549740404752) (lf 9463472261) (lf 9463472261)) (node (lf 837765199679471754) (lf 1004418175020449804) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1567320846489067548) (lf 738671708655091732) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 3293453)) (node (node (lf 3154255887) (lf 11275567132) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651925158) (lf 105014501376038) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577781927) (lf 8117369123332002562084) (lf 16577781927) (lf 16577781927)) (lf 3522881)) (node (node (lf 1946378259) (lf 138549740404848) (lf 1946378259) (lf 1946378259)) (node (lf 516155) (lf 111063492804676) (lf 516155) (lf 516155)) (node (lf 16309182643) (lf 909820588183814186) (lf 16309182643) (lf 16309182643)) (lf 3375473)) (node (node (lf 1826967) (lf 1116992771199860790) (lf 1826967) (lf 1826967)) (node (lf 12322920488879339945998) (lf 8707691939896383438856) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980599021) (lf 103359999148092) (lf 16980599021) (lf 16980599021)) (lf 12886237248))) (node (node (node (lf 10134560903) (lf 105559559241744) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664260750) (lf 1004418175557320724) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1827035) (lf 1062930883168043028) (lf 1827035) (lf 1827035)) (lf 3440925)) (node (node (lf 1812111379) (lf 10469769244) (lf 1812111379) (lf 1812111379)) (node (lf 136902151184567) (lf 101161445556272) (lf 136902151184567) (lf 136902151184567)) (node (lf 16040960235) (lf 8707709969688055742500) (lf 16040960235) (lf 16040960235)) (lf 3342667)) (node (node (lf 15944730714125) (lf 12214730806) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027620231151800) (lf 1004423676739420234) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16712130803) (lf 990893079265738800) (lf 16712130803) (lf 16712130803)) (lf 3416479)) (node (node (lf 1335331) (lf 117655261151318) (lf 1335331) (lf 1335331)) (node (lf 120410953375891) (lf 666609715228344332) (lf 120410953375891) (lf 120410953375891)) (node (lf 2105583) (lf 115455700910148) (lf 2105583) (lf 2105583)) (lf 16643981379))) (node (node (node (lf 11342520455) (lf 11677319192) (lf 11342520455) (lf 11342520455)) (node (lf 837769598262853778) (lf 1004406082002976804) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1876131) (lf 990873288056700948) (lf 1876131) (lf 1876131)) (lf 3309863)) (node (node (lf 10182728842672787832836) (lf 981870487116922908) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103916399648939) (lf 1004406082942500914) (lf 103916399648939) (lf 103916399648939)) (node (lf 1639378441600868458) (lf 990882084149723172) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3342681)) (node (node (lf 103914386186381) (lf 917582) (lf 103914386186381) (lf 103914386186381)) (node (lf 1459221259480481796) (lf 6936606350433440595976) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13872528070710259286072) (lf 1062964968028782640) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 107212852920344)) (node (node (lf 125355399856260) (lf 105012487651336) (lf 125355399856260) (lf 125355399856260)) (node (lf 1108007568553951382) (lf 828739301008605196) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8658067569) (lf 963875884313002048))))))
set_option maxRecDepth 524288 in
private def p24524 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1194387875f0eba116e2c985b885f30cfc17c42fb867e0bea17ec33f05f9108e22c842287eb116c1fa43f788b60fda1e0c45d07810e7e1b6839e87a30dbc1e8446388ae118a76ac3471da9140e22f85029d9708747654ebf868a3afa761c1eb1d853b061a38ec09d2f07a474b4eeb83ae3a2272fc60f1cbd3a6e26e8e9a9cf714fc73d4e5d867e397272cc36b1cb1399622f8e6484bb0d2c12e42638696098a0fbc1e903ed07e60f481f8847f07b411f424383da090a120c1ed0481109e22f8426874f0dcc1d348a583de229215fc349057d0b0e1a482c2858b0d241624311868e0c42185c34706150c261a38308842f07ac10b421983d60862122c1ed048909fe0f7827e850707bc14143e186ea0f82109c1eb0425100e23084028803118420043ff88c20ffa15ec34905790b061a482c093770d1c4dd428783de0a1a140c1ef05010a160f78284848f07b4123439186e20e421fdc46107f50ff623083fc86bf0d141af4361868a0d821aec34506b910be22f842e8857117c215442988be10a2216c45f08593b761b88edc9d7307b475c4ee9894e07f2747c1db1d1d38b62308e2c833707bc0cd4e33869238ca773c1371dcb1c44329c7510ca5097e10982170976097a771c03b06fd1a963a886a49dc301940e14edf83b60d8a728c0611ca13b7603684c107213b6e06380c5004d302e62d8d6902d2302a76cc1cd0e3205d4330c6c10cc13b5e41c826b122d3b562d1830a88cf115c2334ed3829a009a768c7110e9f1d443a74ecf80c201040414ecd88c215ac1c68400861b0d1c1864ecb80863b2603080828d171acc345401d802e00740414ec7897e3b0a762c01b01053b0e0308216897f12fc25d85f89d83168c1864ebf8c260d8270ec4af00aa133c03c87258e5e18d638586348d1b3874346452d817e095225ac4b50a5a0a9c23a82050c5a1c92187c347061d3af61a385a3061d3aee0a881969d7313bc05082449d6f17f42dc42618696098275ac34503b60d720ffc1e9094e07fa759c499099d3ac612e8eaf8a2a144c2494ead87da1042755c1e5011208d2754c39107290df624c837c9d4f07a410d82c104313a9670b86389d4731445d5812d1ab93a8602481049d3f17942ed858a9d3b17fc2dc437b806e0dea74dc1e5012208d274ac1e91d29186e24e84db06d2079404480370c351b2e38586ca9d33129c2a74e97808e07da74ac04703fd3a4e25185c90a9d37f6366864d8d66193238fc4c11bf91a1e30985ce8c8b075c30584570a1e0d0c05f82ef0e1a1c4c3b587450cc61a343b486450e863a4412a80d701b2149c294822d0962014c044802b09b6125c11a86890d0e1c2c3a586270e3e19f40068475040a04442ad81a70bb204f42c6830e9d23143c1a18269017e094a747c32f1d1b184c1b14e8b8c060d4a744c4570c161192743c36906f712741bd4e859c2e19ba741c59d0c2217e2740c37108c20e4273fc091046539f662a812d1ae507f60f4804903f939ee07983e0855b0d041564e798c621b1272fc33d1cbd39de018837a9ceb1ad4739c76b0d1939c6387865d8ebe1972737ce1d0dc116762cf859d092539b6273851683f707a40fd421583d608526fec1eb1bf90d961a2861505be0d92735c34506c939a60cf80d69ccf050c2124e658b4a0f642154e6388ae076472f84651cc31af438ac7170e29397e0ec83569cbb166c0a482fa9cb7117c1a385ab0bf1066e29f80f3050506660cc81a90335391e23a8e470a01396625b805b0715395e33886318eb218c272ac0451ca7062c0824e5180da0e52727c7370ce539360ae81049c970ddc314c6cb0c52392633a8df286ef0da41bb4e478e661d5c38d4e458a4213f2721c4d909f90dfe1b4837e9c83136c27e4e3f8a42133271ec0b902f6060c0e14e3b86f6140471cc6c70e6f1d2c39b4e37830e02e271ac17f03851a0e24a84a7199236b41b4803d1c6a129c6648dad007a12546f9461b846a1a0c30d86c306fd38d633a86290d960dfa719c56f023a0b02718c0d3015938be5dd80d31ab907ce01b81e5094207ca716c56f023a0ffa332c1a70e061d7c3324e2b81621b5e36b87570c7138a60b580b29c4f195c38b87529c4b06b40d582610bda0b0a281c5a1085513fe04b80b888d7140c23584fe9b5713642804d259b56086c6924e238962001470cc4cf0cf3386433c4e218696097a340c17b030602d43404dfb83de37ea340c11b038518b631686808dab1c2c36a4e1f8bb214a43b48e1d8ed61cfa70dc7570dad1b3e30d86ce800b001400084b1040538663ab87269c2f1d5c3414e158da21b62709c4db1c2534fe002800309b608ca378c4db09b234fa312c6250de11ca6267861f8c3e1ca2368c61f0da1384e39985009c2300ac5f54e0f8bfe14a233dc7590cf5096e1a5825a8dbb18a436e4e0d8c0a15fa705c7570cf138263a586869c0f07a40ff4e058962133a701c7131c031d14322411b822e046c0134115823204540134363868a0d8a6ffc0bf04ca03626fec06d042d26ee19481db06c50d5619e8354914b03ac14148a1914a26ec16c82cd114126ee45289bb059622b2452c2d705920b544524dfb81d614dc1414df9835606cc0cb4df7835a06d40cb4df585620ba26f9c1e103e509f60f5848304fa08626f8c5e30bb60544186485584ce09ac42a437986d20de26f7c1d906a5) (q (ReplayFast.packedGroup 6 0x1f7448c898705ba1a044b08981027a043477b445b9dd61c3c39e85ff08b53e96775870f0e7a17fc1ae845b8652116c4b54fa38fba1f842ed844f02a610b47a58f4d13020e5c4a780c11ed9068e0d180d89f4315741564f9f87a610a41ff83a302351a0622781971e96065405a811b02021a042008067004d03e607c89949f3b0e8c0acc15908593e6e03880d89e930b7473585dd0bbe3e5a0bbc66102ed3bd624c837e9ddb09a44a749c7808a13fa453c045017119b621c8eec8a370cfc355862b05f6041c13882c081f3238c07c8850833f187c33640f9933203e44bc84390a3607347aa870f0cba067c3888653114e246477a82c705ba22444e389609deb3d24735451b8baa146c77a4f498bb607347aa870d0dc23e6c2c8898f02b611042168f491301272630085b8938f03ec086817901a604ca453c60108723bb40e68f550e1e1cf432e819f0e1a1b8445380a51f3617542c889c9138e13cc2de4f9b8c0210e40e68f551f331c3c39e85b8914f05e407d88a6938f11044e3419f833e03340bb4f5d87820efc2578f5d073d271e78789c69f2f081c13081bb058503e607c88e29f2b0a0413f80f11cc939a61e98e2c8fbf051417d47db8162051c04482fc81f318040e684391eaa1c3438787130dc2197439e8e010e8603e43ed88510fbe266473480a701523e544c080c10a1a0efc1e080d90a4e14a426c84af00aa13dc73b4f958b1e3a727c9c37f1f2302b47c7c6410d9904fe366837e81f303e409f4f8d899e3e2e30f86c49f1302fc28780d90a5a3dee0388f7a9f0f010473f80269f0b39fc0414f0b83b23c2a7c1c4a703f11d9e121823f09de1d9a7c0c043094a381a7bfc6f50e211c0e381870e9efb030406b4f459e8a0dfa379c6f30e1a119a0a7c14d029e009a7bdc20104513de60a9819685730ae414146679c02199a7bbc73f0a4d3af60a88ebc9eeb053408081948277119c772813a9ee717742f285ce9ee3190439d4f6f8ace17e27b6c511077d14ee29d85f89ed714441294f69809207fa7b3c0491c0d3d962678f638c3e19c27b0c6bd1ebf1c542334f5d8dba19a27adc3d3085617941ff4e63817e143c7314f59864a180c1aa4f57817e099406b4f5588721804232464584d219127a9c5e7061d3d4627282408d6f1cf435b4f1f8dd21c8231dc61f0c7502ee05d819f1e3d3c0e78185269e9f119c77281389e9b176c2ef842d08563ae41ed8edb1c413d2e05b810303253bd63058ef51dd53d261cb83be9e8f096c130851304893ca62d08f289e8b19dc3664f439c06119a7a0ce730c853c061a98f0102713cfe06183c09e7b16ac217413f827e05d279dc26b1e153c1e2868f069e730d5478b80d69e6f143c1338f1d1e6b1d24293476782b610b2330c6610ecd3cce03082149e633bd42324e699cd205da797c3811e5b01c41ca4f2b82a610b2794c3d3084d3c9e28683be9e4b050c21b859108493c3e78783be9e471d1c2944f2182b616ac2164f1f85fa08b47104f1d83963c6e30683549e3303041aa80d91e2f191c35e4f158c1e0d52789c04303f53c460528f0f872e0eea786c7150d1d3c2e30783551e1339842324f0781820efa782c7430a511d2635f87489e073bf42334f018cae1af277fc4651dfb1c543a34efb8a22095277cc6250d913bde060862a9deb16ec779c73d0e1d3bc67758e0301b13bbe1bf8ec78d9619a2758c0bf01b13a9e315870c9d17076c7354e7f80ba017c0e14e778c4e19a2733c1a70e41398e06b85270c921d2271ec019010538ee06080d89c6f010c0fb4e298c02389621c84629bff1ac438c4def81e614fc1424645868e1912340c4610d011dce0228e3c8ee33a9c10a476f86d238ea12fc1eb04bd12d60f184b48edb0d2c758476b83d63b1a3b4c0331c511d7e19e8e6286fb00c41be452d868614b23aec33d1d151d661b48e768eaf137473f475188b2399a3a5c1af1c491d1601f8e368e2f126c6f94357867a0d5a129c34304a508c60f28230846b079411a423783ca08da119c1e504651c2e0ea8dfe88cb115c232438786d60e1a1c5c36b07150abe1a082ae840b078c102420383c6080a12ac34304a90e761b6839c85570d041554705867a37ba1a9c33d06a50d4619e83508d8300ec1bc43cf86de0f3a1c4c36b07110f2e1b783ca879b0dbc1e6442588b210921dfc45d077d198e36086628d7f1b0435f46b18d821ac2354c6c10d511a4636086908c931b0432441a78e2e069a374c7170dd11ace38b87048c8f1c5c32346578e2e195a006c6b300191a6635986988cef1acc33b46418d66190231bc6b30c6d189e38586268c7f1c2c31f47438e8a1d0a373c7450dcd1a7e3a8869e8deb1d4437a473d8ebe1d72381c75f0e051a763af869c8e371dac38d462b8ed618aa380c76b0e011bce3b586f28dc31dac37046ab8ed61aaa350c76b0d411c1e39e87068dfb1cf437e414b8e96052a34bc74b0d2d18f63a5863c8df71d6437d46958eb21a52335c7570cd518663ab86188ddb1d5c37645d98ede1762391c7730bb11c863b885d88e3b1db42ec471b8ed2176223ac72108e919b638e84748cd71c6c23a46698e4611d20d3c66b034d199e33481a68cc719b40d346598cce069a315c663034d052e32c814a801b18ac00646278c4e0032311c62300191886310800c8c3b187400646198c320032776c1cd08ae) (ReplayFast.packedGroup 6 0x1b2c1bb4a85950a2a641db89f5150a288401b8a80848f136c26c8246a07b12bc266503781623dc46d549f5950a27d2817ca0b00aa2cea4fac9f515012a3e344863f203127d62e689f5205a40ac54a837f0d8a187c8169023151e29e24fac9f5150b40bc2e649f58b9a2b0c8158a95150a29c44fa84af00aa1d6436686c50c6e187c03b84cd206e14841db8a98a07700f401889f4a073022404582479596091c59f503794e2034c510503580620dfc73c8076a06700c436686c50c6e187c03c82d31d6540c6809872e9617407c585502f95860e54816c21d1fe940ae815849b09322a02815cb4b09422a5232cc6a50cb1132e30f84caa053043c7e18e279c4e04da346c269023e1a342964a8f95862a148028579151d409e02a8078a04b12242a74a8b868e0d1480f8a8b15022c04147900116512a2e7f7901f14ea409c53c8347068a2a2c523829120492a2e5478ac3150a408c4fa805500622a54257837f0d860f943678a8b07da0e2a813c347068a0a24812d00114f9408e10f8ff4a04301540958078a03f0d1c1a4834b050209fc241801b0431407604480ac941f2b0c1a4834b095212bc10c8061141d091e1a3834b09de0284123419f833e133a80bcf63099907f610d81fca0233d7c35346d38c4a1b4a430c40908162182807c349068a0b927fdc45d0186069a561c34906962afe260806d04312aa60988078953b022c54e4aa5812213741cf4aa1811602c254ec6750c7e02c2534c3470696403a525c34706963d42513c18b0661173680b8a9d14d217344fdc4a71d29173655085cd1586292c54e8a691ff6289c5528aa9044227ec55f80d30a42213a556c4971c892a961a38349051a2a922e6c347068a17341998a4b155a0d1c1a490108b9b292c54e8a69068e0d242e68aad20230a44552cff71549173680d8347035e06dc1a285cd2021406e2528e94a03302240585017953a3da4534501585e23ffe26d8eaa956b125c29084d2953b3fe45528293051e292c5569015157e126c55a818b144e00d46f98a9d0c7a19ca55ac347068a3ffa54ec347069605740c58a2701620214044808b153a2ad42778246a02b3fe4552828b15520d241a282e8a0271b2c1bf501183260cc2807c097047d09de13b866aa01719c430f86730e6e126c290900aa01b15cc174500b89fa11bc2655009895e401e02a838aa00b12bc75950038a5e039c1e750018b920cca7fec5e30be2162a7fdcff9154a0d241a28ffd14d20a2c7fd4fff8a920cd27fecff9154a0d241a28ee914960a347fdc2e515513fe61a383491fef14dc1404ff586920d2c0308212823f143c08f4fd188123f427f9c3230eb93fc619f85930e353ce630681d504d63ce27f7c03d1c953fb60f681eb04b914ee29e853a9fd715142a68eae9f3714847cd83949fd3030c7b644758c4a11d27ccc4330b2218040e68f55064e3e62798c1d701823cc42334fe780a600c403c8e7906f13f9608786071fc7074c7f0c1370ca61c442334fdf82b616ac21546818c021a027eecf1706ad3f6e2b682c49fb3180421984649efb075c7be4fd78aba044c1574fd585c63f2a7e9c31f12d13f46087855507e93f3e35286ac9f9b3bcc2de4fcb8c2a39aa7e4cdff08c53efe1698fbe97c30b4c0868557055d26460b6816f17c1237646e8991086a239246ec433087223727e3c50d0e35100e08e84029e9f074c7a7486f886621ba107c591041d3f160e981389f8715542bf4fc1821a043c4ac4fbf821a3ee27dec10f1f713eee1e983fa9f73181c0e9840b1e9d3ede0e883230c060b541a94fb5868e05440e14fb382a20c3a15cc153074210b213ec27d05713ec62278f4b029a009a7d0c1131f413e367c6837e9d7b0cb475e4f1583b23c527d7c1511d813eb60ea8e910c1a39cc35a83569eef1c6c7bb4fab88f2129400883a707753ea606081c91eaa3e9e70180d69f4b199c06b4ea7807e02e232fc3d307fd196e22b8407021e3a9c23340cf82820cfc0e480cf02e2033406986590ca604ca067c65f0cb6194c31580cf02653e8e251854e9f3f014c1024f9584b606ec1624f8981f6071c0ba4f4d8b2216ea08fc2690a4d03e607c811f12f13cc61df8ebb8dce1c4a0a6c14d0202064a72ec2731cb92cd608e84008d033e64231445b855a1aa4391411f823e2142107c6011e6108261308209041e0baa08fc99908b61a0408f8994914b3b6c130411f8866047a3edcf9f07a61794215442986ea0dcc214411f889e0d1408f832902a226ec75d8df1032a3d2c2ed80b503de040418787e1131e1d9c7328b351149047e2ff844f02ba263c4b581530b26047c3ed8918966b3b6c59a4ef782a6113c08083db03260eb42144b3588be070c08a82b71f3a179c13047db92d60cfc0eb845705ba22444b08f9504e604346a58981018214343ed8bfd01ae0eb432184290e360f4c2ae89868fb70cfc01b83790d9a19043ed80b10d5e051c0d3411f889e054c7a587dd0fc20d141348919129e0b747ca811f02020f6c214842b01ea3ae42f381bb1c41047e22f8edb0386047c2f385131f3a009c122806904b5047e71082611d72082421483d3023d1a0622d89951cd60d7419481d70866113c3f087dd131e054c7d18f4b1e9a1bac4a786490d2209a47c4891888b726542278fa51dd61c3444881d708ae0d1422d8363166a372c2ee84070fc2))) (q (ReplayFast.packedGroup 6 0x1b344f7c64115411d46253843e8ccb14dc81d4129817a118422f841716ce0dd473d83e50a6a2c3453283e100262ce205ecb4d0762291401b8b6120e22b5404480bd16ce0f941f18a6516e205ac1bc86cd0247190405840bd876229145b0907115aa02240f28b4d006e0da482b89ef08aa2d645b883e714ca2db4094812301c60ebc5bb8e870d861b3430c8641011200dc30d80b1015a05242cd8751017a19925acc3b1148a41c456a8089169a00dc1bc86cd0c822d645328e4d16ee127426d80b1086e1dba726c3b1148a41c456a8089169a00dc22f84e3074e02c4008801f1c992d661d88a45169a00dc482c16b203110fe0218e06879740647c78e8687632db41d883b516e10ec622f90830d861bb41e583b1087e0f940228b6707da2d648348104887f0ec482b83cb080e1024218846108be29941f483751cf62c3482b80fb120a152c83a43b1a0ae0f2c20390830d921c1c218846108be057421d843f076229941f4812d06ea39ec50e8b0d007e2ce614981ff152d0ec61f2818b16ce2ce420b85b316c20ec45bb43cba1061b0c3768e1b21020f940228b6720fe04140c5908507622d8420b83cd0796002c239839ea0ff0f945b380db01d641fa842cb77086217a42f084611672173c2d98988a1072d341bc8377007a127454b901b16ed420622f843107d2118429a83e10036415c532812d143a00fc0978b250d9e020c1c9821f16b23964560438980b612dc1c4507f961a14bc1e746238c4a188a773c10f03a6101c3008ee708c541f60318e80a0f712741bb50798d860dda715ce2b073d240622f88ff080a240283ac29320e941de2d6854ea0eb3a5454b5073893a1dba724c63f1c9141c622f906f814213bc1d3506d8066038c1b78dfd06f5415e82b8b6ca0cb006405c5057969a419482b83e707c629945b383ed16b21b04361906520da0ea45b0506d88c23b7456081e301c62d3401d836920da2914045861900a60e4c50e506d876a41965b8906508be222c219888ca0cb4194449506b88c2117c82e5069803e006c0758e81161a120459d83a7082e2d82833c2ff0661419682b888d0a92419444848b581d622ce29b828490d721ac83388b3087222d2833c435086e22ea832c40516d9418e73588a09ed7030c7b548fda0c6118422f88fca02700dc80949dd9dfa119247ec9dd086a23f2831c46108be10cc21c88f89bfb37f407f46fb8df61b12782cf0506ad41863058eeb1dfb3bf429450598c1a0d42782cf050d75415e23088889c0b0764307859108660c8c7f986b70b712a6652284991482416454c8579146638141bf86cd0cee415482b4e05807a00c451289f104423ba254cca4509322a647025059943e291482c8573007612641bf86c50c3e381282cca1f007612641bf86c50c3e381450f803b09320dfc362861f0d9a18dc3618e0b148215e45198a1f20c228dc749853714620a4c82c8a24a0c3287c230845f05320a445128a310a6e3a642e383e901e60f8282fc0eb1d4141761ba8e7aa0b712947895059894a07e4110821b145e27c451484b100a62a2e2668a8b00ed415e6f98a24947b28f476e8a28a0ab12947b34e05893211848028a3d1dba3814514505389323fba828c5ab02b60c3a827c4d9093a28e2479c1eb03d20892437c431086610ac479486d9da215fa435c86b10de21b2826cf8b0999412e24c8b0aa093016c1015047879e00241c550458906085a821c08b0159021e0438618a08312c40298202a0770bfc14250398562085a817c4b11f3d40b625784cea057393c6f950238cf6187280fc2b10505100e2b78402970300d40178b80a0031a5c33e4f459df20dfa727c67b0ce10a265a2828894af0a245a282891ff22c041498a569c7315241744b75868e0d148004b3b81ce2cea5a2c4a11fdd2cee29783d0952b04b403c4a8b84d2080a540c4a114fb00f41bf4a798c1229d62bf83570eab1afc3aa42899ff20a2453c8a81048e0d241a282e90ae640ac54a84b1148f2a647594a278c120d5a510c4db0a010a2653a8a8b1442291c1a383450512289c53e4b2386fe2c4e73c80788c5b18b43664ac3a02619fa545c28d14e92a16705820294730dfc71c84fc94370dfc77c83ce941f014c81a4a0b80a601e24fac6cd0de319dc38b45cd8de213f2123c5cd203e091a4f5c08b082e0e7a123c24713ea286c24d89eb1c962c024f5c24713ea00f458046f79c9e13f219dc0b1086e36aa123c247151627d450d849b03c21734561833b141601c46f9866f0cea19c436786350d96187c54289eb167628e4817836b095e409c81c838b00ee133c0e7810f0c32032c07280e70cc61bdc7e84a0b951627d450d849b1be62a2c4fa8a1b093619d4365837f0ce2187c2e68a1b141e27d424d8a0b20462c4c5a28b0b8af2133a123ca8b13ea286c24d8b0b15d637cc3398737076e091a585ca8b13ea286c24d8df313ea286c24d8f44951727d4017803d0516282c2e690231625091e4fa8a1b09362d3c1238e449437173450d9023164627d41458b0a9437286c4fa81f12055286e50d8b7513ea07c454585cc950b27d4017837e943727d450d802f093e2a1433a86cb06fe2d2a542c9f5093e00bc6f949f5950a27d401481fe950b2a144fa903b15012a162e6902d150217348168a71150a2a54290849706920d2c0308219095240fe2668a998e5e) (q (ReplayFast.packedGroup 6 0x240a1becaef12060da431489fd06fa1b3431b864d13ea296c30d8865005a23e409680ff0772120c56a43b98c5227f44fa8a5b0c36240c1b4837d0d9a19342308aef1dba129c362861f005a11c407d8b05157a2c945368169147a0ee454b8e3f15452c964fa8a5b08e2172c47f8e98960b219407f816b1d2a28f2577c6290729296e2308a5a956700bc24d8e3f0de31bc43984a9788c22a5a4facab316720dbc31489fd005e240c4fa837c954711845778edd15452ace230845f06ea39ec58283e505261dba481c4611205219607180e110ca2ce429f8b04955f00bc38b4a6d88c22aba314c3930c522a1c24d8fef167918a61c9862894bb0bfc12f486588c2117c06d80e307c22ce2325c471099918a6559862908ee08747894629a0fa2acc4328629160a192c54c907d08e2126c59e803d11f228762bc8f8c8c5341f45598061037e17bc138862915320b0410b821d05162a1a314d07d156618a4432cecb150d18a61498ab3043e3b3c3b74471895212c4257847113fa41f4314861b14ba11a47f78a1c8c9741f45a94629896212bc23889fd09522acc3148ecb14b918a61498297160a2d3454c4471895e12c42548471160a192c5598e81001e18a414981ff14b9192e2308edd1e5911c603884af096212a423084710a6e24040df85ef15660b0c740801b050511c65928629096212bc8358b3901c604b4254853708e20a6452e89fb062600b407b81b1037228f40c8816910ca03fc10d864b156618c456a4471896212bc31484a908e217cc0e08ab3165a0ac4141828100360bfc710821888e32c94096802d08e212a456a86370d9a29b2314c61b14ba00bc2388a6d08d218a2582c46116092d4e5598b4d843e018481c4b3b8a920ce2557cb2d1dba2aba582cb051dba2a9a59cc46115723b745a94ad59d02013403c49fd88c2284476e89fc9533118458b8edd155528f62308a3c94db0df450e4a679c1618ba52ec46114b9298e0f2824b0ead293e04b8242949b00341db85b094932924145829515fd2926588828f15f9276e230845f0af20fb44ed4a1f85620a0204cc45f01320e9a3b7c61b149202f48298a588c373da400689fb143d16c654c8a3a801b00341d5800d0752186c533800d20e2293c05e8a4d092e0e5c5318a59006e16c47c6461b94ce2b540069071017a3da453683a915262a0c01b84db0112125c3b7837f0c361b0c36682ef0dda190445a80b114ee10dc59d83e515192c9625884af11f1275e7c58eb28b63136c0448037092e115422f876f164a0dfc2d885af0aa61b0c36686c71c2e190439b8fff0466406480e84fd067e10dc21c80bf0a32275c78f8f6c964b136c0f2849706d20dfc36186c70cd61cdc26284fc94cf2b545338f6915352b5e56b88e095ab00d405e849b164a1b341bf8ad4964b00d437880bc95ab2b545764b0da02e37ca56bc45f132610d44c64ad5801a0eac0069071017a2b3c33987370cea1b2c01a849b06fe2d4456684db1c892b460758104959f00d438b4ac79eca37ca528c49901a63e4a006ca5107ce0032265c4cb0d892a5e5ad8edd15892996272824494bb12c42578a5b94d63b7454346678cce0362528ca59001a296c52e80bd006e413c2908a5094b70ecc5334a4d88c212c42578a4d1dba296a239c47308de411a52fc0c103ae29167a180d8943b118425884af12072ac476e8b3c8c470db434580e70c45240676e839491f3118455d8edd16a921be55e8edd16ad1b6e2308edd157a0e4c0298a18887700dc058813f8c8204fa0f9c409099d003605280bd036206e40068a6314ba064c04581f314ce296424c803706fe1b0c3668641016205bc21d8a548d17105c59d443b8b921bb470d83370876297c20b89eb1676137452982ff149d10ee2e484a30bd211840dc845f06ea39ec188833b89ca14220f9c08b017a125c26c8a59006e0dfc36186cd0d8e386c32087370675003643780bd07ca10ec47c808903ca07cc5b58b6516be2d241b784dd093200dc1bf86c30d9a385c3768903116a2c24073852f079e003433583ed009a12a47408b5683e702f41f2843b11f21a2c5a08499006e0dfc366867720aa07cc544468b89ba24045a1841713d61b7c36d868b0c4a2cec58188b512070bbc755490189ba126401b837f0d861b3470d867713d63da438b8a8c91f317a40dc8acd159e2b445698499006e105c1bf86c30d9a1b143638e1b0dda190430f873713d62cec47c846f158e2b5c29b80eb050a0c3c74988ff8ae63aca21dc0a508760eea47cc08b09b20cee1cf808b067521be05283ba88770f9405e843b1ed22a0c5498a8d1512126401b837f082e022c36186cd0dda190459d8a770a6e03ac14282ff14fe1c1e0b780b08877139425180bd02520f9405285e90bc211840d881b908be065c21d8b4716862d045a48b2b082e05bc47c88ff120215244818363064621ba21dc03509360dfc01a89f487630ac46fd41298b92142205ecb4d017a2d1454b40bda0ae129c09480bd14ca2db4097812d164a2b5450e40bd817a2d341d88a45006e415c1f283e716ce2dc45b683790d861b3436486ed0c821c1c058843b0016101c1e64129817a2d341d88a45006e05740948a6507ca3a845b380eb161a0de477c8b3a825303ec82b40bda0ae04a45b883e714ca03ec05e4ad584423c4a05ecb4d0762291401b80bd06f2) (ReplayFast.packedGroup 6 0x173c74b89fd1a0e2aac48d88bf15c310e448a4ad593fa337a558c5df13360c64191832712ee26ec4704319933625a455883191dbe25da562ca1b1517014c36186cd0d8a382c31b861f15152b0613484cc9577095c10a801904852ae62f3830b061a095c04f8242956f095c1204ab191c23f4c4cd4aab9dae3b7c4864a51806e2942311c1e70c452a9e24c8f8c95471024814413b83a604ea32dc1d30cb508260638208953f09a47314a9b892e38fa107c433041d1a36287868c84fb01a413e4a978c1a3cda336c31d0cd91dae7fa876a9173075c45c40db880a036a544c0351be529fe24c8ee294e712c48254a6d86863fea535c26b1f5929762278f4a94b707547ab4a4183ae3cea47ec11911f9112601e8b808573112415c4a3f83963d6251ec1cd1ea90dee1b4837a8eaf07943ab47058c1e1c12514c0f70c350e1e1c38ac0944b0ccc50ec33902a20c4250dc4990eb127f6290891693eb02244f4c4db0465279e2b78b34925b111449649db8aae0ab24ecc097012638824e3c4651d760f02496c3d3120b054c2154903836606ac0c9406780ce070a47ec20d058523ee2588202902b14ec14242e7880a0b9a406c80d080e205214ec273053922e613480bf1f4e3baa3afc60f0ebd22be060850d0781218604b82448de7076c1b046ef8a1a4182325c1cd02e911d6135884c881f0b4416788b885cf181c7e142138e321afc72f40db8c0e074c3798fd081330df41b584710426126406d800d0c361dbc52683e505ce103c5208a9116de2d8c58381e1007a14bc77784d509b202645ae440f85ce036c3b783e50c360034109849906fa103c5188a3f144a14bc07383ed007a286a207c2e701b61dbc1f2837d149a186c1098499070e0e042388395075a103c01e837f0d861b14376861f08ea0f942388eb30af20f9c58d8b1915fa1a2c5904475843e3b3a207c36b14ee2a3454d8a8903ce0fb429780e709b211d2206c3ed20050ef60c589c685cf036c3b7861b001a084c1c38dfb05620b9c1de849908e22894519803d14390ef61be821301b6186c526876f070e37ec15883e505ce126423883ad077a29ec58d8b27163200f41f684d906fe1b0c3678e1b0716001c1cf841707ce2c821dec37d0426036c30d876f07ca0e1c6fd82b1075a0b9c2f785e10b160ef45468a8913b6105c1f38a92877b15e424c8471007a3e32173c4991fde2a4206dc0db11f60e1c1738b0705263b2c54842e7870e23ec109837d093200ec1bf86c50c3e3b2c5488297163e0b9c2b9900481b7036c325843104260df424c803b06fe1b2437e840d0822103c366864d08e21b0c367838b001203fc2bc857300ae01641f188fb070e118422a845f0dde2c6c4f483bd115d1bbe765846108be087c173892d079a3e642e589328c97036c1f1821306fa126401d837f0d8a187c23883ed15e6133429083b316d1036e07b80db07d213e6230845f07c314d41f040db881a23ec109849900760dfc36387370d8a187c366864d01ee0e1c06d802501fe3b2c32584f920d60fa227cc4f916120a4c54944f9879a057424c845f10d616b42e488610dde2a6c1d685211512136427c486188e20a4c71f8b0e8c9703dc230845f14e60a4c1f48e7b15b11036109849900760dfc362861f0c96103447d8213093200ec1bf86cd0cee0e1c57a852116de3b2c54883b7159e2902206c21306fa126401d837f0d8a187c206840920091036097838711f6084c1be849900760dfc36486fd08c223f420689df0bc211840d8892f043e2b84735886104d6272a47ec49900760dfc362861f0816401247dc37d07020e5247cc537203d084e1be8381072a23e41c38ecb04262a0a47ccb4706fa118422f800d0ede293451d83e516a22d0c1f683e716920eb45a0841715da14844ec48658a6e153a377ca2502d62a4a312c4a7043607e22fbc4a31d26172424485088a57129c023821b03f5132633584d501310f361e68a7705322bfa1e6c293052229fa1c3c38715750ef607f8ead0aee050c0e6862b0e1a11921c3c37d070211c4230845f15620e5424c838706ea39ec55383bd06fe1b3432683e50ede0f8c29a8abd07c20f34070852b145205ac26480fe8a57117c1c3846106ea39ec553837d156212641de837f07ca1dbc29a83e101c211c41c0839507c60f3400f80130d9a193426480ff02ba02e2264c49908123e321e6c013157a0dfc366864d0d861b3c1c58009009a0f34514847302ba03fc097829301062aac1108a6a88e7007c00980b8879b11840d881b9014a05ac0c980ff11f623f42058549130d0ef601d803d0c3629aa1c3cab109320df42388ab907da0e1c37786250da21b241c5800106fd0e1e1be8ab907da2ac424c85f7156e279c238845508e628a4006803301160dfc07b80e30d861b3436283e9079e0f3436786410c3e14ac2ca841f07160e1c02c8057077a0ecc56280b102ca069c39085770a3e1322239c37d07da2ac424c85f7156e11c41bb86c30d9e386c1c58473000e0e7c20b83b5157917de1d485f688eb11d41e745f7875a28a40068abd20e22a7c558849900760dfc1d686cd1452190448242e78bc206c4030821f056240e4173848305020d8c15885f703822972109c293052e0a645588b2b162a2c0c10f85370be6070403082b104260a0417f8e208c531b5433a43b9805a40821bec37d0932)))) (q (q (ReplayFast.packedGroup 6 0x33f453f83e518891a161c98a510a423404438854b0d0a0baa528ca5110e12aee3168a7e94a3340c1c985e70be6177c528876b193d294616f868593ce2464204891084db11e423b8517058e2aec171835905ba03e4113834d0492095c5288521173632746218bef01a627d413686950d09310e5cd8aef188634040968887110233d44114abb95762e6267ac5570c0a0e541c0857d115e1ba43a94cf38c6a1a2266ac17f01712e6623c84770a2d2aee1a68249157633542908b9b10e2148423c8b99107232740698bef15de2184621832901f622fa66ac4951a122e7464984b12082014c4388cd50cfe01d4365837f19cd2aee1248abb19e614845cd8c9d173314844388d01025a310c5778bef01a600ac5cc4cf3973a21c441c80d317e2340c0968ceb988a2bbe0228aee99c719fc36a8e5899ab080c800826c96bb20e41348906964302bc2538b2096b307645ae4b2196b22ae41248b21043e1f4c64f852119220e4c6768d01096e016c101867f0daa3964204854b164d327e6848c9309620e4c6778ce71a06016c47d867f1c161b543938e5908123aca590cab904922d641138257164214845cd8c9d09b61254672803106fe41cc36185ad1c2e0ccc177823096432ae45ac8a51844e095c6848b9d193e339c5908cf7075a29445f84cc1904609a443f4c9b928209a44214b6b92322dac647cccf0a423332611c40b12292e664fa8ea520392e060168b94860b0c1404f8f4696ef0c141224b6383a22d8a5b8c2d711092db626d907296d70b6c4864b698bea17cc1418281060203bc0e14b67812e096a3ebc0fb1fc11f4e442826b1045135e304833d0a421f4c3eb850b04ca07544a68353040e1af435a897f12be1ba422e85570e36135c0608521078212bc54d87270e5619ac39b858f09f52d8e2058b5c96c30b644474b5d8c1e3d8438240778e4a01da59cc4b1154d29460448a50964f25e4582c26b10a10c66776885081f30d341898851112225844c080f9021a1174197832b11c60c644b540f981f22672577c18b020a007c05c4ab9957209a41338846957325141358840863303ec06740af86322ce425380ae827f047410382c2815f33742ef80af06be33341a7813f0a9a25ea09fcccd069e177c1af8479092a11dc2d98d05076a33945f7890d044a04fc1248516827f251412b8c9d13ea404c34440af8bbe129c66e80af027e25dc76f88e1064e2d3209fc4a719ba179c2ef83231336173c190845311c102be25380af027e2ae4171854d133a224c4cb840b1a012ae609f80af094e33746728495160a2fbc01b8aef1572087c1c98c9119da016c25b8b5d164e211c229832110612d764bd826704d60ea41018cf50cfe18fc8214ab9894e33945f7803719ba11ec23c8b9b044e034c55c8a1f156e330464e901d1d4a4052582c3b5015e2bbe2f385df0b9e25b44bd413f815e129c67285e70bbe246c2e783b517de00dc1d48aef19e902be2538cdd19ca177c2d98d05160a02bc1718edf076a0f8c1f38d0117de33ec621816920da238c20588de815f2c142538cdd0b6634146728495027e087c1c98c9119da0ed45f784b700b62c9c4238267064a080c0578b5b8c7a19f2593c037096e016c1348b26827f129c66e85b31a0a339424a8b9b00620ed41d48bef19ea034c09f9042960b129c66e85b31a0a177c2f68b5906c606ac1da8bef160a2e6c1c98d01080202ce48a8871080e2442057c0b3000602ba5acc83904d624325a9ced108cd2ce618c84a71a112cb638987430a490c6618c8b2d0a42177c1af8977094e2ce46628323169b15344cd4b3985aa223a59ac26512992cb62ef831906be17b42538cdf199e0d3c2c58d030af225e24b6c26b10a525964b28323062a25b24b2c965063a25ea592c97905aa224255cc47b08f211dc2f38ab905620a0c00d81550432095c1874ad581de0a0a555c03100a64104533807694c711bc556431995562b5418c852114c52b0e01b8ac1a09a0dfa531c54d15610c6618c8495094e2fc453183a919ee339c04580371642324c11384b1072633bc02d837f0d861b343628e0b0c82187c47d8ac10159298e18c8ad5094e2fc46838a631926089c5f88479092a11dc67380370a2e0e4c1248cef00b62b0c47d4a6382de087c5ce80d3005602cc32086cd1436339a18ccad508f2179c2ef83b5075a173c53185210632266c17785b3094e338c67984d9155a1ccc39c8e171c161b2c74d8a1b19362e6404b821f0486323c12488fb0726016c6754a63875a12542538ce719ee2c84649822720f211e470b8e0b14c6327c04b8243049223ec1c9805b19dd2c8623c8477043e2e7450d86c31c2e145c12482570eae327a56acb2115aa14842538be9164a322c1138cd1006e12c423c849508ee145c1c9824919a6016c593cac304052c9610f8b9301a6213a590c495075a2b5429084a719a2335426c8aad0e721cd4365861f14362e4c10f8c8b161f12c42664ad5858e12546e18cdf044234945e584b11436014c36186c5206a382c30f8ac1208223ec5e5805b0726371a55dc47908ee2aea555cad5094e2aaa577c4d920e52aae57789170a422aac2a6891a9557177c58783e717e231145558169117d2c3e5f88d0702de22fc76f832312192bfe76b890c95ab2bbc56a89170a42308c57f8b0581a620e257fce3717952bbe2f385df076a) (q (ReplayFast.packedGroup 6 0x95c09c41f3805e00d45c24139892a3fbc2248df30cde19d470b86cb0272148473d89f5184904e66a18c27179e034c6804005831e02bc0f981390cfa2e641a684950bbe092413786930d321a547f78e0b0e621cec3388df3000200e40028e7109fa11bc26682031a82095c69340059bda31f40028aef1a52087c1af467d869a07c424a84770456089c16382dd05c608045d482190492195e447884f12be266413781cf17c2043434a86a70ce2195c6f9802f007204ca09cc18f015e07cc23e8ba500fe38fc5d2847908ee145c2ef8479092a179c2f682491fde35142908393076a0eb46e98de51bd210b46ec8139043e095c735858b1a8206ac0ed8b4d080216b433c886a8273092401f81391a4e3a9c25b805b1dbe080c661867d1a7635026a2c4950bbe3fbc23c85ed07260eb46ed8ded1baa379c6a2821f1cd636cc2c581ab0af210043424d45849200fc09c8d291d4e016c76f88fb198619f46a18d3b9c121d5a5d2c1f108ee08ac11382dd17522e9410c4ba98bea17cc2ef800f0032019403480b91dbe076c71a4ba5892a092412b8ba51fde14847318d40974b12547248fef1a852e8e5d4825717452d3626d8d3f0a0117362f385df065a173a0f9c18f014a02bc2e6807103e625dc427888f03aa25fc06080d51c021aec7db8b4c83e707cc4a6c52107262ae412487d3092a3fbc6e98de5129a349c25b805b040619fc36a8e59080e11d24a6c21f188a36c20f9cab904921f4c24a894d174a3fbc1c98ded1a5237546f384b100b623ec33f8e0b0daa1c9c0f98e58974b2ae410f8257188a34ea4a6cab904921f4c24a85ed045a253412d81bb1fde37b46948393075a10046f38e450cf237cc2b98e22929b2ae4124821f188a12546d9803d075a39146f945cd831e02bc0f882271c9a25dc4278265129a095c6a28e810b992ac61898ab08b9b12541d68ba51be619d433986cb0e6e2a042e64ba5805e00f45d24e81892a39c626d84fd1a7f1ccc39d8e170cee34fc6f94d459a8a213c4bb82651c9139360f88227092a2ae412b8e4d0a4239c45d3802f1be619d43658e7b95023502738ce4d0a422ae41248e63892a0eb47318df3005e00f45e64e638cde19d470b86cb0eae2a046ec4e4d957207c411382571c9a35166a28ba9155e19d43658a811a85393655c82491c9312541d68e451be600f40178bce9c8b19bc33a8e170d961d5c5408dda9c7f00fc04a8ed31d4d371e01e902a9a4b12dc824447588ea25d2621c95504d6210a33ccc430d0903c607886788ebb072c192875c9a0300d4724901c99fb050c0bb8f4c8d0303ec099418f831e1a0448788bf0a1624542a688390182246c51e8f990e1a244c37084411e1d30660ce81748d032bfc48b890f1d1e246c2ef89bb1216164c41c8edf0626142c4388915039e17fc2a5891908163cc4340839708620eea0c7c91718322bfc0c78871117e0c4c05280fb0a9a20e40e4891b02f224520c7c32f065205fc0c7891b1216164c2a589190bfe243c41c831319f905e621c8a3d1ce205e267ec871122a073c2f3850b08163cc43408397086610b44894c1995fe177c1b181a91dbe22fc2f385df122a0ed41d685cf085a246c7cc891296bb2d7448b466d8c0219b24f0c40713c127062908c189147270416c82cd114527064e082cb117933ee0e88f0099ef016c47d4cd5812a3352661c861065213fa64ec3291d4d2d9e1108e368c43056c188421580da0852182ce7900f9052e68085211a0504e60628b6681fb06d4182825a81bf17f4060845d039e15fc3a9874d0cae1ba40d38ff10e3604dc09c83bf01be023c2c880fb01fa01cc0a5862096d7056c0a983368cf30c04142464f83a6102c2ab826d8c0e21b423341478e9e15fa057c4a704da02bc44789930a9626645b0840b199102be13684a7015e0b1c0a3807116d619e416e82e3111e257c4cc8a23021a193c7e289928c9f155c32786570d421d4c156827312d20cac4cd8b698bfa15fa33cc21f00e20b1c189849512ee152c4cc8609109e223c0ea83530d72194c17482a11446340464681390962042c26686790409288e205899293ef155c0868e6693d3018402f82c4828f09b425380af193a0d641a6891705ba0b8c113888f12be26641008be1028e1a9a12cc60703a6102c233414792be04341a0847b08ee17d42f9884f039e051c4a68219017e003c00c806900ca070c09e8cd5034e288c06989f6828f257c1a085e70492096412b826f12fe2da4349845d0182385c0d3813d062225a41398147198627a464a4cef801e419264ec4a716d6089c2a5847908ee0ba4103851696d7245c136c4a7015e09b45b54c8f86320b646604b7185b22dc25b5c5df0bda323c5b58e6b035632741c9858b080233bc2908d010d0a0b6467ac88d080a2222677cd091a0633b62bc868499d721c464fc2d912313276647822b10e232742908b9b0262340264ec22b173a20e4069812b19d62fc25b5cc8f0bbe17b42c58b6b188a08925b5cb6b10e1311655c87d3040e0b2c16a89549643243416a887084db129c057826d1641310e20584091305294631b90268d0b22444ca8407130d09b623c84770a2e09b41c98359058e092434282dd05c6087c07c8a510a4233946768c9100b612dc101867f0d9641ea528c3931a12339c6818cef1926131402d82030cfe1b54365838b07da) (ReplayFast.packedGroup 6 0x3e8209ec0db07ea04f220fc37506e20fea20ec54309250fd62898515000a150c5fa826b0f7e1f04757413d827a036c5938c4305a6074c3058b271886155c205886d09ad04f65e8820701b617b409e867d0cf22c9c5b883f4827b036c163813d0cf20fd60e9860b164e0fd413585d110910fd60e984d70e221d3c3058fc312e104f65e882070a26145400285ed01f304741628e2d01bf07bc1ba853f0925036e5e882f701f22f441ee80db111a25f44ae8983132a19e45428fc1109a223428581cf0c0a155c1a087cb0f9e037c4cb8e8f11be03ec55140db81f22f441ee850b08ae182c06d8987112226043428961021e074c1a0855d08ce1c4438686f50e360fd41e1885108ae179c28580c11e6218ac1cb8421027a10bc4c740db8c1603e45e883dd01b6115c2f3850b110e220441188890682044c2ab81d7018210142338f310e221c341cb86f50e3618ac1fa8421027a0f0c217888a81b7182c07c8bd107ba177c33c841d06be39ac0d481db04de0c4c0e984670e1e19742f3850b12ae256442188d501b63cc41e18397085e256c20b841f01f605d220ecbd107ba0b1c327860b03a6119c388874f1f8625621eec2dd1e92081c3a540f997a203e417bc2e3027f177c2f6858a81f30bdc2f68bd1027e177c00287e107aa0ffc0d58e6b06c60b1c07c42f78ae600145e887e10bda04fc5ea841d111a25f44ae8a85109a155c086834108ba18142f385df0a1603040e788af0dca1b8c37586e70d4a1d3c39e86630bb2276c09e82f704e2259c4dd830d0656237c1898997028615f44c5852107ba10ac21885bc883b2f540028bd10fc217b409f84570c0a142c2f683d507fe041c0d98bf7110e220441183410aae075c06088af138e1bac37384310cc61764732841d11152fde205860503a6119c38686e117ee30a4137c26f1ef63efa614cbf7058e193a5fbc843115e255a5eacbd1070200143f08ba98bda2ea23f0c5ed027e0fac289851504921f445fb860b0fc22fec5ea81d30ce62cd438686e1115e2fd25fdc7830f0e124a3f0c7dd0fc2124a5fbc7c30f8a124a3e8c7cd0fa2124a5eacbd51d5e1edc137878297ab1e1c13787b8827f0b7409f45d1966a1c443a7840b1f85161608d84008b0316142e8858097a32f542a18bd112292f560028bd497eb1df43bd849297ab1eb43d88eae97a321c40e98919166a1c3437085130a2a00142f687ad122e243c41c87b1115e124c1c08ba9122233ac0e98b350e221d3c1734ba987aa0fea5d3c3d51c592e964288265129d2e8e06481c297331c44387874f0e7a15fc2e98eb6970b043c67d4b6385b62d8a225c44b1e552dee713857e82f303ec0bc4b4d858e08aa59ac40b165b181c2334ab3823a0b1209ac0fb064e28f421c87110e1e194c32e8135033a192a0bcc32702f12ac621c8a3d064e3f32542c99505a62572451c8a31332264c327895e82e301c4113413b83a6119c387865d01f63f8409d819d01a605c24a6ced908c924c610382248eaf074c0e7883c8e77101c49846998b6e174c2bf469781f604da34ac84d04d2252a339cce31a49195e0868f4e8c6304344ed44fd8c62187227dc60f1e121c12137c1d304dd135e3058466800b128c0024495844e081c174822a855f1a94157426f97c2102c80842319572213c0f9cb3512ed063e442887f04ce223a03bc077207904e63058b2d08cd001623f8004815f2f442908bd2800b063c05780050272213c0f9888f039e01c40f8847908ee177c2f6851712fe0924118826f044a162c103899912be3efc4c9426f818201c424a850b058e087c34a826f01aa2a2433986710e6e187c26b426f8c86380437086bb077e0f0426c903d0e621cac34c873704de3fcc27d42318492223c24a85df0bda0e4c1188df3170a19d410f82070d96162c4af899905a62a12118c03d006a309a0f9c495015e063c0028139109e07c4113820104560b1c23c84770a2e25fc12b820712be07cc12482311512034c33786730ce2385c39b861f13ea2e9c26bc4cd08de13f2118c0af031e001409c849503e208ac113820108f211dc28b8249040e08c44bb884f058e25fc12b895f03e63a045bd8bf9155e2acc339867108de1cdc30f84fb09a616b455884d684630b1c1a682e30cad07ce06082490a1607cc6f9866f0ce619c470b86970c3e09bc11880d317aa2e8c266808908de08ca118c34108ba2fec6198757099a134c1df846f095a182437286e704621a942ec82f5055519f608e82c2827311e424a84770a2e092409c867d0a421a5412b873b151219bc33a8e170d9627d473d473b9fde309234ac4950d2a2a243378e0b07263fbc6938d251ba51a5624a8bf5072630a434a8e4f1a4919f609c847908ee145c2ef867d092a17b439d8e6b0356253401a8df30cea1b2c1c984010b160dfc6f68db319da379a4a6c5df0bda30cc60d83930802162c6768c2e8e77092424a821f129a00d46f9866f1c160e4c7f78dd50e7637b24a6c49518662fdc1c98c2b184e371c67b413988f211dc28b824903e204e239dccf71a5119f633e894d07262ae439d8495006a37cc33a86cb04922d345c2cdf30cea1b2c3378e0b170a2e647f78dec973333dc1bf8d28970b0dfc6ea4b4d892a087c6228a8586fe36ca39dc94d092a3fbc61346959be62a2401e8c248d272a14337467d83e22ae41248139844e))) (q (q (ReplayFast.packedGroup 6 0x14642558039161906962c985fd04e60b344f0875b0b6e16e42ab874d0afa125c34d829d053600e435282ab0c62276c25881a502221aa428c88b7087203fc4da84cc93c31a8435589e09dc319847308e269db3158c1fd441d8a96107276bc34b0a2a17e2223c4471f393b4e74984e3085905de0bb85b89d6f0b7c379453582b616ac18644e386e6128c27141bd8a6614d429881bd07fd2f561d08bd49d53056c79e4e938b4a16a42494e818cee340273dc0470171138e271849281db03b401341459c2e023411a81450c3139c62bc84d29ccb184c1af4e6389b20e7a727c4b100a61b0c8198e0b1f3d0fde26b8f7f07ed13ee0ec84fa9c9b0d242b285f89c93392412e453b8a760a02063c25d1c42031c10b4e49818a0912299c5330a6217e2722c10102063b6a58fc0c31df52c7658f8b1d0385157e2b0855f092538fe28685269c6b07547ee80d89c4f09ac64746618c161982712c2db1cbd01f62b1840080f701f4000807a9c4712f42fc4dff9fda009c76d806104c137b60f582629bb70dcc1dd43e187c20fa26ecc1d506a9371e23b84810a11367e27085089b3b3dac7f486e90d1d366e04c80bc86a3183479a835080ef0154290849700ed05be0b5816f18a535164628927063e24824eac60b0c0227526a1c93d086e233213ec02d06fd03be077827c9983128466043d58ace0f5245ec605117904f62b2813c8c630b4c3184d3b8a223cfa55bc4e9156d340624f8a8887b316941ec444b8b42112a10ac4c104290ae62d482b899f70cb47d74cf5880a3f923edc4290fb52fde6218ea88d0b310c5fb46798d0a19e467a493b8c0e118a43cc93b125e102443c4cf7894a07ea43ac60b1dfe149a39dc73b10fa101443a473b88161cea676c90d10e20b6c48c4cc3921224544388fbf12311d2678d874919052aae1258aaa9983127424c8d089853126c24f84a11bd9277630589dc84af095c61443058eb200c41824c9b80722e3a59ac2d31669192e0a184350c95323e3068356990b35cc5a28cae990718342934c818c163c0a622c12d18c529d63a48f1a881f18242b98557081e29d255cced515723b02621c37107291c8e2c88143086e108a28bc4b90a2d1ac6219885c85cf181c2028b5305cd1aa619f8557059a09cc39186a90d6227864ed819d05f5274e7798eb693a31d545b449cd80b608124e5c5fd081638924dbc2d908162a1247bc31b063a23da4dac64d0e6105d61938174936708ac15b82269363076423348b18e7a16d2456c3b50b9d17d62fa85f313963b8410c4863968a36b242ec601138d215e431885d10ad218e431826904ca2732431c9a704d626ca42ec85d04ce218a454cdef116a0fa244dcc851a0a0a4c6cf4899913222a44d8889b080a22c2454c899136e27844564899936a26c444d84051152099c44c49b1881610244d849b5936e22b420389b4939f0ac411348f58a6e0a0a477c8ef13860c6c47a48bd8c0e18244e84475893a283a0a5c14b08ea0a4c45e49cb80d2274a45ecd9b0a423672456c8bd115a099c44f489b916e22ac133889a8b0b107c2c248f1862a0c8419188f0936b26d413389ce9363272c4d84bf79d5212e41ca49df893a40d2477c321062a23ba4e9c5f50bce17cc2ef8bf6936f278c4e98267136d272e4ef8267139530ce29b8e98812b025404981c29857003c00880c8985313a41214c1984e63e825fbc4bf04312fd61f485350a9d2f56220842697a303ec0e385fd16692ea608382c482eb164421b814302e90c663038318974b11047ef42f9839a050426b8dff05f113fe02384fe87b311141ec41478aae051a17bc1ed03d607bc7ca41f38596255209dc2731105036e09d82f701b62d74427813f05c607ca5cccf6704550d4e0e5832106a52dee0f581e9044519860eb846682eb05d43308eb6966b04342ab8b7a964f12442a74ab982ae090a542c60101f610e42e84987974a25e209dc2f7109e04ec06d82f703e525fe18a894282770bdc09d8998819f0c6c067413b82760bdc4c948a380e204ca09dc8a3027509be303826e82770bdc44785df06be0c4c73581db05ee0b642058607109e04ec4704957925a222a451c8a312ad25660d4836292af0bdc44748a392ae0b7417b88a292af036c5ae442b8bfa10aa436c1b30a0510ae0e6842a8fc303ec5bd47d9808a04123ebc4df0a111ed622781988e9707ac0f782be8dc73b442c0442b864e10aa2e8c1c708c61c4438786530cba306409b442b88720c665cc846285ef036c55c8b5d05ee036c18c84830912145a18cc0db063218142ef8b5d1572330434a840b0cfa326c16e842b1cd60d7c0ed83130ba2323c0e9813b01f621240878fe08cfb0b4c327442b81b6177c5ae8ab90d2a00142fa85e70be617b416e867d03d612fc21584df15722d7416e8cc10632102c64786e28deb09a44a146e39b7214846db45d191a609a4418442b97ea124c13487b481b7036c0028bd1111e264c3ea87d91d5e150c42781cf1332181c2058b350e2217444c286e312be0b4c21546e3966a1c443a783dd16e20b9a2e8c97f109e030428581cf13322cd438686e107820e043ea87d917523aba2dec32711ad11d6641852119010f661ec890488571d3c7e14421821a074c16587d6827b081c170867c81b7036c09e847487ab0f541ff42d18aae0b442bf413d827a036c3e943f58522) (ReplayFast.packedGroup 6 0x8631c8e1b13d50076178831301ce123c012847d091612141b9801d00420cb4197844b08a60a143e887c90f820d9c1458b588043123c23e83750a9e113c1f481850fca10a477d8313188601c41b98375073a3f2c3e0802105aa2d143c98dd71bba105c6f1439d86260b1c01087c106520b7c78940218c062d644058b850f29007617880e7188600841b9801d089a172475383ba803b009400b83751df2123c23e854f1886123c0128b4507ce31e414982971b1e36b414182e100390bc607382f1168a36fa178c2f101ce0a3c14c8b45002e363c5688c7886cf0dcc1ba8d991b2e105c6ca42f181ce0dcc1b382f1168a375a1b3c375168a3772178c0e7089e10a417884170f910bc65a28de281cf0084245837306ea33c467c82f11932039c66c8243048a033c754832306421f243f287a3082e114c67f40e799c2009400b86dd05e232641b88ce906ea33e41b98cf119c2008424583670eee091475482ff0f8a1f2465e839b0732039a178c37119d20dd467c837319e23384247802506ce079404884dd073e1a2474d82ef050a32f41788cd9187e039e07383790d86386c3768619073a0e148014c3f99c2009400b86dd806e00ec5f68e53187d0e7e1b98cf109ba02441ba8cf919c21b2c36e839f082e33fc1bb849d0766340a37bc02f093e1bdc6f949cd8c2a0d7a404c3e70775201e28688068f4b1e9451f8808900712dc4e6477d83ae21d2067c0cf0efa113c3d147bd865237c23dcc1db1fa91df63e08f1f0ef91ec62058407100e3bec401478788ba1e423bec77d0392123c23e848b090a1f143f2845d01821ec41ee87b90fa228f438c87bd13c21e1a3dec37306ea050c0a087c91d521ef279ac10f080e3d3a78fc44d019f1df43e080cf1d1e3c7a796cf2d102e182c40d4f2d8c0a181c4094f1f8f62076c7ea8f0e9e271f243de87b915ee1f1a787c48f08fa153a67ac2d919e93c260ed8fca9d7f076c1978ebe819f1f040678021002e02e2781c025002e0dd477c40cf819e1ec26edc50d1901033e1ee80ce8cb309cc32c40cf891e009423e848b1bb614241418959002e009408287b90f8a1e1c3d187bd08ba0b2c08680fb019e3c0a4acc613065625647604f0388fa005c703878701f63c0661a8b4518a93bfe0d48fd49dfb186431780789df7158c20f4ef9820a0fa2777c44d077510a60a984289d6f3df47a08f6a9be337c476f4e4185be0d7a6f6c2df0aca0b040d5836499fb128c614496792ce06844ae4cf7839a10d44a64ba391660b123edc4410fb5247641e82691239137e26f84e10bf126de04a8ba290e70c9c4db482190e609a44104b3f967e0d8a660cdb1168a333207cc38d0ade03e206fc0df1c5930a6757849309ca388206fc0df13d92b3e8058ace980311e48124ba78ae60baa5d2c11716192dce6148cc119ce125c6724b658a82151c249491f8c2a250a43ec91f059621f2511ca23111d2d7e08b83d716192c164bc8b05133127164428979081625d243cc32713891cee39d887896af0a8c1024b4f89320dda5a5c24b09b623ec00382328faf0e4424083a6800b00143eb4a6589ca29925a4c371071a2e9c2494b3f835a0982596c49909622b02531ca6309992996532824101360982594c6cd0d812c362b183fe9613073421a84649603075c5964ab38ade2aca4ebc9d714352a3e5478ffe95ef0c741398e5d1f9e3e82575c4b116152aa60298aa8879301541b786cf0c320f248044ad39eca2b3a03bc02b00ed2b2e10382608cb3043432c8630957b10dc67e49f5849627d2549c16d11db23c447b88ec8e0f022c3834a4b88c23dba521c3d317492866252822a93db04742b78e33058a081c17640ed808203b24f0c341021a198a381c0c11e7110962328703084926d62d1868684bf018412f41a1863a06824bfc6151d6d250e16f85650b1522de134850f10f7182c77e866081573e3c055486f83da37b23adc56505811ab681182028d2700cc0b480b084ef127c37b8d00847f1d6c575886f04ce0d1c1a58693048212241a4823f003e0a1c58086ad169e3ae459f836d09aa091c0f18b4b09622ab424b895f12d209dc399486f95d61ab45a7886f0a422d2a437c34512ed1a4e57586930eb70d241a58941068e250c7fc827316011ab6575834706960d143568a4b0d2625fc4a246db803e004408246ad96ea2ca2349c24704962b2a2dcc1d103aa20aa0b7c16f17b205b46004455806e0de2047cf8f06f1010e0478a190086290c35689fb1525010e5a480bd09321ab4549861b00760dfc36186cd0c821b1c39b845516be010c052808b0b722af410e8cf7077516e65a486ad1526186c01d85b906d2078c30c86db00b62d5a22ace1716921ab4549861b007602f424c9071075a0eac5698a4316e627d480e8e4104d22bda047cb49017a12643568a930c3600ec1bf86c30b720da4349808f16be41c41d68ad3148607940448618811f1a4c5a480bd09321ab4549861b00760dfc362861f0d86382c2dc847106d227b422a8d9b03c63f9c1018619206a13340908127017e022c04782691f4901de06980768d5b2d145a446a99f221d62349c46100a6015443745b981c60384584906b16c912ae24d8aaf1ec640b2155c6931be5069643d80fb119d068616682730aae164c2fe89e10d361d343ad829d053615f42db8497034a1ab417d81a10d52)) (q (ReplayFast.packedGroup 6 0x17fc16b85b70d6e41623b6c14f032513be05084ef0485110e1e9865f088621b22b3c1d71de1134e1fd89e70ace0a0a1e8c0e307a11346671880288d3134c23484d08aef00b454a45238a4615dc26947658972388a3b1c2d713a23fca00bc01718511b7600b8cfc8d47005c5b24699802e2292076c01701d9107600b841c8d17005c7694689802e3a4a32cc0171bfd193e00b8e44829f005c0a7455f802e157a325c0171fd5180e00b8fb08beb005c75745bb802e3e1a2dcc0170ed9167600b8e828a23005c2ce4115802e045208dc0170235009e00b80268927005c24944b5863a3972248c3690a5e0a72217c50f085d06f623081bc891b0764770447f8c1e26c21e5c6151c810c5e0ec85b88613183c4ea42fd802e09240b88eda85f717f434c42f5839a25320a3c2cd028d04d60e6813485e70b345e842bf864e2a120bcc1c702f10abe3008ab0854b127c69f4273838e272a12dc31511ed094625d85f4849f0a4c6a74023855e1ae200ac01506123a3c011849105f605c41a181ef03d607b43bd87d50f7e02fc287826903aa183478d8d2d1a222b9435a82f305ea18ac152871b020e16ec3db424d9ce614b2011c01506123a3c3df831505f5005600a81ef03da0c2476a817103d6008c3dd879f0f9a05040e6825b0922344417a8251049e09cc3db824d0f7e0afc3d6425b83de07b41848ed504b5093622b8171068607bc0f5860f1e2a1af435a81a7091a1c6a011c171002a09340f781ed06123b543dd879f0f9a05040e684570ef607bc0f683091daa1eec0b8834303d207ac13287ad0f7e0afc1e587b700461e0a00ac1ef03da0c2476a817106860054309836306be1dec0e287830f761e7c3e680bf0282115c3d682bf05c61edc011c6590fb900560f781ed06123b540f487bf062e34d464b8023002a0a4c08284b485f707bc0f683091daa1eea117c2fb045e0bf2184c7ad08fe1f8c3018309058e07a40f582e10f6e1e0c08683231f6e074424885110d720a4c32988a3044d180e47987ac8a2305c40f481eb03da329464b824b191512d60b881eb03da314c626824b189111fe23f87be892305c40f781eb03da34d46a4824b1a3912362a88ba8890f3e9c232447f890e124423f89cd0a9d121e3d682e3061311fc59342bf83de07ac16e82bf057a17740d5836085ef076c7bc422f845e12d20b8c7cd02e21eb212dc7bb06361e7a0b8c25b03b21f540f481eb0ef609ac17b8f150d7a191c3e181711c750bde3d9831306120c543dd425b8faa182c24388f30f1e1ecc7f685ed05ee1fc416381ed03d6096c0dd81e905d2089c03883930cae01f428844878faa124423f848d090e2fec0f681eb0f66096c0d68fed0bbe39ac1638fd50bda0bdc0dd860b03d2089c03883930802180c3278fb9021e1fca301c7f7101a195a153c4010fe50a9617a82a5054e399a2ddc55105891446400878f080e1ffa247c4391e150c5e3cf83170f750c260f781ed06120c2c0da85e710dd122e2868c828633102c18c44858652414223ec4b10936133a231c4a1093232ca20fc03b083d112e2b084c2885300ec071841f9bfa0dfa0b7c16f1815100e095812f176100763068f04802f005c00e43cb85c60892109c60f04250f1e0608a44873b1c2c7a0852c87071804231437580622c8a1b9c2db03a2389a1b8c383078e39da197c0fb0c95084e10989b0853b126453f84af1d8d033e772893a819b00dc1e540c38286164422c8abd0b761d943b181a70e860334293402591621c3a00bc025002e0dd406183e901ee04141ce8efb1e1e0e7477d837106ea100c2478025050633ec06782c71d7e2282067c42906e20dd41ce83fd0186107c1b9844b0bca109c08385511df6100c19787990ff220443fe81d3029209cc15686a70d4629b434e87ef053a0c54067432f88520dc41ba839d07fa030c20f8373089611742f28427020e1544201840b0c0e1e2c3c9878d0682166c13989db0d461a9434e871d053a144418a832e88530dc41ba839d07fa030c0838efb0806009400b8795102e1fd416983e901ee37ec2148819020a33ec3fd827313b61a8c34e829d062a3a3c3e04429873a3bec247847d20ed0e76242880b01863c0c30180c308521e54407848b0a921f0440c861503b60e7419487fb12861fd41658af68917030c1ba83e90a9203dc3ca8819021e07447db82d50d72194c0998071188512163e38407091e11f4245848517f5180e3ca8409102d112e40287b10f210e7e6518b451aad0d9e209832d8df60de2061c44b06ce030c2188371080e0e54038832d03ae3bac1cf87130e32380435f80d9018202fc3f5844d089e1e94067444b8186204c2038796885f18341338528873f09ac134832f819e1e22196c4070ef10bc6305850d0659030e3e38efb01860bc4197840b089e1e9a178c44f0f51030e1b8841f06e60dd41fe81b30bca10bc17883410aa23bec226839f1e5a030c40b8811103a206c40384570b220cb639087151611030e0e3834108160b4c40788051026206422c81430a1a16444fb871b01861ad419687ec873f1e543cc87930f221e1c3cd86070b222c243cb8fc70e190e7630a836286cf123c23e848b090a1f42197c44f0efd0cb6067875d0fc90bc61b883751df6100c3c587f908161fd2073c03d0942039a0c2d0312009039e7a2868a803b007423e80171c0d) (ReplayFast.packedGroup 6 0x1b1430f83b91452366c14683f314e6105e21883e920d62c1a1f9ca2900ee10c4230845f0ab22bf2146c61b017a12641bf86cd0c9a01dc07080ff051a05ac4fd8a32877302f424c837f073701dc53d86c50c3e02f46cd8a731521092e125861b07360fcc541439b817a0ee4125876f08e201dc0df85ef005e126c6cd820100a60b0c03c86370e622c2c1cd43f387e60ee605e8077162a286c0188fe70d9a294454c437d80ee17842f7858a8497092c20b906b017a01dc1be8b1515fa1264070841f02d60a4c51989fb14f50df6125841720d601c405e837d0c6e1b3414684dc86fb00b403c83b906f9105e03b8b1b07e62d0a125c0771b36092c7f38b14849702f40388d9b00a600b403c862f1c16410431a84170c7241c41f98acd04962bb231cc07716320fcc5a0463580ee366c100845f045221da248c491007600c44f9449194b200b4506442387da10f43699002883701dc0e081bf036206e458e8a91073737ec1c3c28b160d0c360e081bf036206e420d407780ee08046cd41058082041203bc0bd070e108c2b9830d00ee11f439786cb15020e6c3b7800d149a28ec0c5849115ad0e6e23e872f0d962a0421880f707d20a4c1cd4077884615cc05e847100ee18d2186c4230ae602f4238838700ee0c3431aca830b671264523430d817a126c23e872f0e561b2c39b8a8116560c345a8829914990c362d98dab14420c322cac299165513e621988ca884701dc2308679084512465a8852115d910f61f68e5882531394094430d968241c45664077887a186c51480bd044201dc4fd84a708620c345068a7f0d8a187c506847111fe2fd2186c431037206c40c98471061a275c2b98bf4861b117c5768a3b02d6034c41b8833086620d203bc43d04420c344fd84a7070e078c30d80bd0862118422f85450b92165416e832b1c0e0a04007801100260eec3eb83a709f21354248863515da28ec5a88077167918d602981e308e20da424c8a7f206a1b0c3628e0b0cd6187c82084cd04d22b642978af28923283450a8a03092228422cac549145210c40df84610bde117c2ca430d945210c40df85e108c206c42f7845f06c60c342a4859585d21564162430d887a08840d88a290bc20d8c21881b9032a186c2f4846108be21ac2938a93061a156682e83e88a4f28240968b3289bb280c50d8b0289a7022c30c443d8862117c0fc81f71d2e3eaa211cb47168a2a4220dcb1d142e04ac5304419825a04bc50243f3817a366c7278a1a87e3014477e41d983b210142aa8762879f099c3a4437d80a60df21e4c10f1fc50f1e583829315210156029805506f90e6e8358b02855317d434c42a7807e3e12010c4dd00421c1a117c0e3079d083e269811707f9056e0ad85ab20a20c34277819b1d5107a630f902f05421b7a0efc1d701ad048e305852880d705c43ea87cd00d61dec091816383ae02fc134860b08ae143c37586e10d22192439f8e9104aa036406b811f0a52014c01584db092e140439987391c2e382c31a863f1ffe40bc03c901902822782091c7d500d61dec3e187cd03ae05c4134860b08ae143c78388af0246058c43a8c810832106c107416382e20a9c1cc839b06da02fc13481df02c63bac2b388b90dde1c340158055092e12bc38085011c8e1ccc2ca81450792108a0b1c171054e075c13484350832106c0f48f7d02c6380438984d683d30db40eb8171017e09a430584570a1e0054189834303d222dc26b83c7092e1c3401580551ce61aac38d8a8f045e09520f4c3810c16115c0b8850f068607bc0f582a90a52387c3a3873f0aa20fc45368e73020e07a412a42a9892e12bc6d587330e721cd4367863f0c3e40642678001080a0e2a153c39b03ae02fc134860b0a1e3a4475b868f1ce61c54323873f1612036408f85290056125c81b420f870205c4134850f068607bc0f5868d0a4e3ddc3a3855107e229b408381e985520b14153416383ae05c405f82690c16115c28783431efa3e9432183f31ce61c6c12a82a909a1048e3bd87d500d61f0c78387cd02e209a4305850f02461a3c3a38e91023e14a424b81e8824705c43e181d7017e09a432380d701b200ac305871508ca198422b83431e0e22bc045820f07e6069c0b1843d02461c22107c0bf04d2143c107873f1ce63a4412a8aa51c2a3962107c2690a1e047c2948e631c2a40220f4caa51c36384a035c77b0f9a075c3ea860b02e201ac54f80bf04d2143c29387470c8e0364015873f1ce61ba400a8313041e32040b886d10f8501ae2ac8171087202fc134856700e207a40f5806a8ab305c4134850f017e182c3e187791e4605c413480bf0a1e075c3bc868f04aa3a4427a84f70c16115c0f481eb0ab21bac32480d901ae01c40298639044e1dd22acc17104d202fc28787790d1e095474884f509ee182c22b834303be3c1c457836d0122016c36c86391efa22e432184330b5e1c6c7ae855b0ab2134236cc1710d1e3a44783809106da09a405f850f04aa12c427a84f70c16115c1a181df0ace10cc2d78aa51eba1c8436c85530e5118e63578015062605c41a181df00562a3c80c85930c721c840a2822e8ef313d40eb87150c8e1ba47ec80d901ae00ac783808b1c551dde204855505b22da236fd00d099d1b467f48d3b1ed62c7c55286df0db218dc3689027080e3962035c2270f59019e03580668d6f))))) (q (q (q (ReplayFast.packedGroup 6 0x12461f58e58890712645604471893240fa236c49915851186075802682ef050c2c88176884f1a24213445f8d1210b2228ccaf18b20a4c6a644299bde3c8482e441b8532314220cc295051635220abc293052e361a0aac15702aa009a20bc61f08d10fce0158e308617287418543ef84b2398471243d187a62f5211cc23902ae3d4c710406985fe37ba032c06900ca05921e6c0f30a7e407a1e3c05f00ba07021dcc4b115150ebe08d81031205048e2b1858a80cf03040eb8e010e863e6c091400d801a019a153c00d054d0e6e0068764870f003429d437d801a26da1b6c00d09bd0a8e0068ed68537003440a4095801a0252131c00d0a6508be0068e4c83f700347da41e1801a16ea0e1c00d1cfd07060068772837f003425f41b9801a1daa0d8c00d0b39064600685f882cb00340e140c3801a07ac2df85c30a0a12fc24940bd864a13ea04cc14319ed01de52784791d290156447867d12bd011e1508ba680872aec401400d808e003402183e30b9601dc0618099017a366c2388191151a2a44541803b09320dfc36186cd0d8a1b3c31b861f087a2a1c02a907d08ee059202ac9f900aa15da0c8c1bf008e003402185cb013202f42388d9b00ee0f9c1f18b6713f630cc248857303222a9c506419183c602f41be839b070e038c24c8b428133026415180470626030c14d869f0ec201dc00680430b9606fc22f8a77160e0ee45b38a0315b204b4069882d105220ac2c889c8818706c46cd80bd018601dc01c81e1001a010c1f181b9075e16c45a28a0d16862d1c5a0812d00aa0dbc071808b09fa06420dccb45141a28ec5a38b51025a340472b81908363366c061800d00860f8c5a28a3b16862d1c0d88477094641f45a88b3d1a0218a421e41b1968a026458180c31476011c0068043017a126c23885cb10ca15cc5694129894604a2061c00d076a010a023c00d0086011c0d88299018506c60238b45165505964328573099d011e02381b11522366c0b28a8d017a2a0c24c807700760dfc36186cf087a0e4c54341b1808e003402181b1141227e414c83e713e506c6023800d008606c41f38b3315220a643b741b1817a0154023800d00860f9c3b785770c6e1b3450d8595150506460178a0a82cb00341f18042808f003402183e3037e02640238b67140602f46cd8b0308e228a404c8a53005a126450d8a8b15b1011e0df8b670bd206e4023830f045e186c05e81bf001a010c2f981c108c214dc2538d9b1166287c140801304c607ec16e82e11d3211442e3837d113223bc2908b6e808f08bc0df8a29036206e40238191017a186c2388b671b36059451789f1005a28ec24c8ac482cb06fc5b3861b017a41c40b28a1301161a4c32086cd14fe28320b2cd9b017a11c430d907100aa0db40b28af086db186c0b480d310610596045836d0066078c29b8af301c6187433d8f9f05420592117ca29166229541b780e3045e011c51b9071165e022c0df8a2914aa2d9c504802d01320a8c0f8829b0d361a842f08461036202f46cd847100aa078c3568627049219fc7cf8fa115ce0d8c42b422f894e14dc0df85f30bd2070423081b9061e22cc50f82810026098c0fd82dd05c22b9c44c8b32808f011c0df85f30382381c74b84790436098452741bf854606fc53d8b45162906fe151809915fa14dc2f781bf1b36080416181658506004c0ff409981320a4403b40c387ce1dba04cc271054601dc04c8b11079a2d9c504802d017a366c029852700f218dc3668a1b1655026603b80c3017a0a8c006804307c62c6c1498a7b038206fc0d881b90132059458b84231639059615189fb146600cc25382a3001a010c2e581c1037e178423081b1037217bc58e858b0a9e120c58a907d072212641bf8a050832013458940c380ee0a4c138800d008602f406183e31b360f1c546842302ca27e402985770c6e1b3450d8a8282cb2a1c00680430b9611c483e8a8308ee120c01d849906fe153c36285730e51030e5b389fb00ee03dc6cd800d0086172c1f180bd08e203840f3849106fa0e6c50b8a0d13ca28544f884990a5e0dfc36186c50dda187c11783d1099e148c26683ef08121014290851d085222ec415816501850e6e006804300a60e1c2368499092e28ec5a38b510aee0ebc31784d316810e1e029847108c20e1c51d8b4701a604b42bb882b104e18dc2028731099d0e1e2388ac486fb02f45008aed15ea014c24c830d84fa39e42bb407780ee1dba151cd9b058e17bc0df8201058617840d8858b20c50a3611d830e8497010456840e78af22a9a03bc00d07ce010a006c1bf08c217bc03b80e7049628a41be8d9b04020b0c00682cb05b226f44df84070835003612580770bde06fc6cd8201058637ec07b800d145229ec5198aef1491092e12580bd1b361dbc073812f00ee0c345a3841714fe0a8c3618e0b10060e4c5aa424b8ede01dc218846108be0fa41f0906b00262bf40ff829314f5039e03b828d049602f4073849b0072392c58a40e7851a01dc2f781bf1b36080416180bd0496126c0f084710ede00341f28dfb14662c5458d8afd06d229f4073852f0d86132458c428d80ee17bc0df8d9b04020b0c05e824b08e20a343b78dfb070e15e41458b03007a2a9a146c2970497092c1468a0d0ea22a0c146c28d0076186c05e849907360dda1dcc9fb14610a3605e849906fe) (q (ReplayFast.packedGroup 6 0x1dac0ab804d1c6e2bfc48f88f502520614059814b122d06160ab81338a92152c2c48587201e1872094c5490a86152c2c48587201e15cc163874b00d601341c9807113ce161476c807d05ca00a41f18107035606ec1d78363062606cc27986df025212a412f85b90896142c0d28185123a208430581d30266194432a869d0e860a7c292821789362b1a0c2c939119e0abc49f417d95fe01320abc39305d6279c16380710a0d04162908de6809b1d2c02640ad9a26352c2118d7080c31b0c3768060809b01ac3b5804d068a02b40208ecf020a020c0ed805f00ba07840fd817d1d6a0d8c2ee861517460baa056c04d015a06143b588f51c6e055c30a8b730ee61cfc3b0837f0d8a187c22882171d3e1ce40dc8a730f12322210bc04d0ed602b447a8e3708a21dcc0c28b730e7e0dfc362861f0d861bb43b081570c2a15cc1a2839300d6161c12783bb09ce085c20e424f87c6018423e87891d86085e2548eb283673b647dd83e30776139c1d3415785d6055c39c87610af221f20c2c0ad009a1dac03583ab0766061447a905b03660f8420a87730ec21cfc24c83770d861b3470d8641042e04a40b7824f00ae2f8c5508caa849f2f645508c5680af0a6402b42178716085c5f1824f1961085e18582168717315c5528c4a86170a4c5fe824f82d60f1a10bc24f18b506ce2a48615068a048c6e386de830b128c175878d17e902b671b8c85009a0e4c4f3891f0e7501866548cad081a3282026c39300c2013405680410106017c03e8e370f0d02b6030804d072602b471b81b30a921a4c0c241b3827e3a7c2d889e7030a02cc36941859aae2ffc6b1841b0e722cec19982ff02ba057e0668d2a82af055c65740ad96ce018402682e50726279c2b980b30ee6061202bc2931a9101361c9807105da33b456f8adb1aae2ffc6ac8d6307160dec01b8007009a015c02c86cd010619040208c51016202b40e4815f0ccd01861c9905b08aa15cc03080410106017c03e80b3181235cc01b818480c311541d983ab09220e4c2a484a3027e3a7c82d876b00d6018410b8dc70365085e25183e90a92150c0cd833b0d220c2c0cc87090f2106ce4f38565058606cc22f83e080c33fd403087790c22085a0c2cd811ae635ec23181848ef3128c6e3833b1d863ccc4f38e210ef20f82248c45505ca16243c184a30a92142222ac3b30756416c1c982ed19da35746ad8d5717fe356422a808b0d861b3436786410f263b3c68784910e751e4e6ab876f17fe357c628816b01611e466528b451ac906960d2882101f620bc13488c08f1f1264802803720611e362e48e648f172d1439f46d3995e0a5c62c44eb8c261b4a273c4e709d50f7e1ef8b0c8ee71dcc01d803717b11bc6378847c842f08bc10b41b18a8e06c2055c0fb015513a627684e90a65055e0ab8c588f13311c1498d0c8f0f02cc6424783869215941b646df8b121b7a3bdc03d0ef516ee1a485ba8eff30b40b48c7e8edf00f43b7465981b619645ae438b9ac62ffc6ae8d571ac2356401b849d06fe12bc36186cf07160fac39d467b806e19ea3bdc03500722f7a311c0370112188a23dc47b0a111de60da845e8eeb17d41304773980600cc62a476f806e2f8a3b5c0131d891d9651189988ec732ec61d829119a11d8662e8cb30526354236fc58706da1072283c91910e224547de8910878f4064058808b1a61006600c83c68187141c06143c9880e0f2200bc06b002d1b7603586dc85a3182416846999fda1a622dcc06b0b7114f629e86de8b53073471443d18b520f4211cc0c504711aa6040807f08b301ac01341bf840206fa178c0310d51079622c82f0828b07940a2439d84ca0e7207cc0f913cd0a9e6118918830306240c082a68837355420d8ca28e97004471e4749819205923a2c3a107c11cfe62a8ca70526352a39ccca318a20a4c6a34175838e05d2399c2c10e960452394c5fd0af9096e12d887887ff2afc113411b82360ffa384c8f11a891bae5b88b248d3708947c082288adb15b40c845bd8d3616f44bd46df86060a0236cc1cb06ad1b4e2d081908da3084c4ca46ad8bce173a34dc32306422392349c90d10e20b3c48441bf848e06fa055c03701561152348c2831449132e24c84cb06ed19ee01d8bd687fb045c1fe44c38ad6130a324c38f004d18e627682408c6b13b40c846298932125c6bc4621807630d22fcc03f1c7a17e204fc09f16ed17e63a285f8858b08ec17f853f05890ff61eb83fc8b0718142c1461b8bca186a30ec36d0a11186e278853e8b5716ac31045f9807e335415340c7818e08ba2f9c4a3180214222f7c615024517a628385050a7d05d607d81748633074c18c45e184c63a622ddc53f0321031e2f28303058100166e38005018d16c6308822e8a4707dc0fc800f0a45169e21c8ee6842f06fc10b420f8336083a2cec0f5004d165625184e189c2169c249456d949615ac24945699b260a4c63e44c3871a130a2acc1d31049153e75c83ba8a7f15b42b484928a2b09240b885150a261072275c4eb032114ee2a684928a67161c2c481908a5f299412e44fd89ca124a26fc4fd0262137a293ca0715922aac59b452388ee085a27ecb8d025e2f1226fc12b18e513765dc8c451b49134e0da81ad03290ee66498ce700622dcc68483b90eb11326096827d083e1b3400486370aed12fe01e84af0905) (ReplayFast.packedGroup 6 0x329c24d8d76803f007c1eb811a811f279c1074021804215241514021854601bc1c98133044201fc10f84a30b8616fc01081af05d100862a285c70b8617242518221043e01ac16e836306f20edc0d481ad0a0a0eac4ac84eb0482028c33c808f01da17e42118021168a33a402d8c8c835f06bc12d42a3826617cc171806f0442128c35185890b0e367c1a38b75069625943c8428f851e313a0dbc0db159608c20d7c06b01b608c42dd84e504b906960db885080df06bc2a285bf0b86128c035806f069214142f4849305460692037c06f1c7206ba037c1af0a8a15242df85c30b92128c099806b068a0b741b181ab035a01bc2f6864b034901be035806f0a0a15b2037c32d06023944037434b81b608c41a5819084b719e4642413b827622020dbceed133106be03580631b8e0edc1d984a31f461b7c5ba833b036e06bc0cb825a8ab3259c4ca439b8ba616d207ac1d70ab1015e6298057194902e6035802701ea02e2099c13307351a8e2c38589094618721cdc2ed068a01ac00c83950be616fc282861307360c2a344c4411f39157e351855f054516d62fe85b48c5b0e34344456b8abe162a274ccdb1b160a2c6d3442389d22d1466c8cb91916334c2118cd689fb332c5a28dae81eb053c07a431985b20c62275c06b0ee911862b5862c874f11141d343df868a13aa08bc11707bd0dc60f7846083db07b427e436f86de0dc2033c50d00cd0b160f682c482ef10dc0bb436b86461ada14ec36b05391a2e251868a890700c42414749932e262c21b88de8e77240411446d38da6224a39cc97b12da266a1c5c38b127514be130852f036a3b02119c08920323a94119471f9b8e018c00b4709864e246a383c31b12151b4e4ce89630cfa265a34ec1030202009a349c8d304d22382348c8df11c21234418466781b614bc118465989ca2ae47a84655910a084c4464651909a264c13589748c6b213413589928717074c1c5451784d2216223dc5dd08f51386270830e87f7145c1fd462d871a0fea1a8c5d506a1188e604812d16f9186e25885b28a0f141c65445f999c2363c1478dbe8b7335dc5a28cb28b6331ec1498d908b0b03dc7f1457b9cfa2eba006c18300190a26144823e8a8708fc5a28a7087ff0b741ff4061968a018229dcbaf168a2e42293c03100762e1a178c00705e10a4614880571941149618a88c28a0f2d146b642b780ca0adc3a444f997c62d1460144d185da081c11344ab96b64062225c62d205d096e12d8247047e2b8c22585268433394410c4491844e0bb2244ccb1168a35d20d2c1a50729096e1a2834704b511f61c088ae88bf022c178425b91da23c412d43799bf6066c1f441a586da145c0c8416982d230c2047c4ab034a1d8c1bc86cd0c82023c5f4845f09a1023e255876306f21b3432084890522023c0b68cbe834b11f424881a488fb0a6423e44e99b7e34846dd8d89084636f2268d0190162022c69e402180422fb464c8ce119fe32f4678862319f100861478c131a7236546cc8d97006a0082244cc3d09122f5a255c77b0cf61d8a248c293168a3622047c29905221d8c5f2808f192912263838c4088fb0a3c5a28c60811f023c80c447b8bca17b42f8856c88bf336c61c816b17d111566df8b4519b111464d682d911290b3616682cb05b22582225ca0715c6034c51a442d8c0e2d4c303857a8837344c4018d6c881b2f040698c1c880738bc60b43ed90ce0b3c46a40258c0200941c143e1922a084c48642cd91020b3444843c794d218d443043af908e084c426400d820205ec0068026874f0f6c482438b83ae073440f4357887213e2185c5450a75097e751825f06150cb6342830107290c2e6ae840318b10c060c8839b0ae10b9672884c117ed0a9e196841084bf04c40978b88849f141424941f98816208a09fc871027e33ac0fc81c190c607020fcc13f054d070634181f9199104fe2b9813f1d3e3e0c12781c11b6e2eec6648aaf095619c46da861f08fa347c38f891f0b62097c486424f8a923a7c09f891b0f5a24540e080b3024618541ca890d071a093a12fc91512360c8c5ac424f883a38141e8891283f7143c64041c19642185411781b990e20b2c48441898506066c5d241819fbe066c29a4129991e0d5c45e89e28107191c71d4063891211ea02fc3ed09a10176159830102c901362e185bf0b75006600c805d0e96013475383450c2a076c2fc836280bb013401f808300c6006402f807d0e963a9c3b5805d030606240948e9f075a3cac1f0412985ca01343a58ea700ba062401f81830352020c3b5812880bb013401f808300ba018c00c805f00fa1d2c753876b03723ff40b281c10302054c1f041b9809a00fc041805f00ba1d2c75381fb05ca013401f80830372006402f876b0aca2e8a0dcc04d007e3b220d9c5ed0c35006600c82eb036504a61d6806313ce0f841f4842d085217944f440198372093c0268e97069200fc04185f902520064676841a8373013401f81b8849f0bb4094c04d069200fc035874b0ed6020c2fc8ea7022a017476f81db03f6177445989e8809b04a4020804d03731d2c3b5865882fb13a420e4129825201341278e9f027e05f448f86151cd606e40d6826116b9093e09481b39c6e06cc39d8ceb030906ce1c9807113ce330a0d2cc39168a31ba0c2cdb71992414c6d6415789460db42df85088253))) (q (ReplayFast.packedGroup 6 0x197a2ddc01304f61cca2b8cef30b6d150e0df82288a170a840cd400b82d6002a25fcabf1c5a3b72236cc6f0003150c5c680011d9630e46298c750a862e342858c770a4212fc1c98c708003314c2858c7718ea1484624849d0002313458787271c2e382c5a5400198ea314c62484b10a1631dc290849d161e11b459687270e562f740008e0b0e6e23ec556824909aa293a2a1c50b18ee314c2418c748a1731bc0108c5318c60edc5ee80370a162e34069825b18e9142e1c98c7518e231cc25780e6869700d424f826e869312c4285434584d202fc0ef42898b22274c7ec42478ae21a1211fc34b047e0a24516423f869608fc01b85bb048e150c56e84b106920d144508573154d150e2e78b670696150a2e7c34b048e16ec258823f06920d144ff900d13ad0a2614489fb14ad16ee1a58af88b6b1d44114434b8bd6178c2f883450695165630686d882db014c2bb416982d205b40b58c2082d305a46e74589871a0e522c1cd55194a106414b88b518a5095628782548afb124c288836d0b9d10a604784288ae32e9471682828adb1274721424384861d9a1c2c2e1003103d619589b4814703d4051436f870a0dba15bc349056d04a672f812887ff0ffc115429186260a42026c4a30099157e5f38b45182905e63058098826b04d406981788a730d042fe85570bb113463928576857b134417440ff8c22157a005c03306fe1b34326843b001603fa12dc49904b504c62bc81311c39096e178903483c3066412d418d836a06b40c9418b8332036208cc1190579060e05a802682f700342398ea0801b02d40c1818b02f606340358289008a3dd400681e1072907a636186c51c1607a2294ca1b1af1120e018848285133da405282888a17386481742798b2e09e43ef40cd9a36342c5f980cd1a2513c641182cb108511d6069847489c305ac06c44838a42125c241846f147102c60448e090c7a1cdc7ff80b1063e2882002caff01b6018c2708b5d1c4200140d683651f4513860318dc7094607b2261d06f0775114622882d705aa227a255c25908161b8a00fc01f0c910ff6304857c813f218404f43fb89e20c2a04fc09f0325057e6b18bff02be355a1f6c6eb073d0dce01a8a9d151109be80c8f711441096e0b780d883f7279c12d41eb845604fa0d8c19907fa0362088c201048e07ac0d840d990ce044445f826f11c60dcc170856503f63e5c06c41fb84de238c1b988df11c220c40fd8407123e236c46b8e6904d616f446e8f0a86e709bc47188df11c220c40fd879f11aa0dcc46b826b07da1d7c270821286e722fc13788e311be23840e981110c2a0b8c09188db080e135c38886a501b23f540d6826104020b2c7eb40d991be074c470883109ae1c4c3a18e010e1a39cc38c826f03f6239430087a10f3a234c349850f01b222da137c8df11c220c445f82590e321afc1b988d709860fec13788d487f7237c45f88e11062096438c86bf06e6235c3898e010e1a39cc20581d305420f74469869307f6143c748852d017e22dc03a902f0956035a270c40711ba236c1e983d108c210720fdc8bf11be07ec205854911c507ee27088d711be152447184c303f609bc46a883107ba1a4a0fdc4e111ae237c47082590e2638043868e73098616b40e9826f11aa20c416c83dd11a60fec74881fb00ea2db46ab44e185aa1a421fac7110d4a0fd21fdc8d30d263ac21e0c1d10812155416d8a78828b006409f411190ce237c0a288e30a2a238447188310222236c2f688d307823bac2a488dd07a20f4c1fd43c18c16036c28587a10f3a1c3438987191ce638043a1852901b3036408f414591be20c40a288d88223101c0884145828a102c433414581b6075c0a28e3b0182142c580870d0dc23cbc1e041459c021c4c12c88668223074c30580db0a161984640870d0e261b8470087430a52125c46c8a5f1e6222bc7be8075011640b431d80b081b3125c0e98457068602fc2968e9103be036402984b109b600ac04484cf0e4e382c30c81451f3e044433144c385ba219c33e88d4819f102c0e980cf026d08d626d8234897b1dec33d442f84ce29d421744b98bbe1ab224dc10307d1060619481808267126c466893d125e0f4c099449b893610e421a893307a624da24dc8c911a20f4c1ab4463872e3c1a21bc21f003102be0578bb088472ecc0968c5c87f3181c1fc424389da090a1fec3fd13221dfa1fecc73183e05ac6e543f98c162662179c8df111a2654179895c822b045417442a39b8e0cec15143d7897239b21d1c6d112f10d1e1fc84bd0a7215c2196ced10b050c5e6ba8de90a4237aa180c08b1cc506f60de852111350aa638388be854700542704105820a3792127c44107460eea120c3e71ee5055e2f285db02ad083e46e8748837b341c64382931b4103d618b80f481470c5c05181cf10bd06be570891a826710dc21c893481470c5c07a88aa80ff1804233406f92262454219891a8043128c0d7802100de15cc2b185890a921874123823f0c362be2037c021026601bc040807f043e17cc2a285c30b92128c035839313ce0ff404782e9004e0aa41b18659076e06a40d581ad1d9a138c05141af804204cc037821f00d6036c26181af05c6158c2c486670b2a0d2a0d7c4a3026601bc10f802101b6130c03585f30b8606f4127411b93262664447895f1446181c32b40ed88c6) (q (ReplayFast.packedGroup 6 0x2ee48a883903ae24642e98ceb04d9016630989590656064459f8e6505760baa001c917107224540eb89190f5a2bfc06d833f017605242ea85970b26166c2cc891b1226004c1ef80d90282153422e8911000627f421640038cc21c4c700870d0dc21c640eb87ab0f5e181409c84c7098a19ac487862f01823c9c45780df0cb63d7402c8003011601e406a414981760cfc48b8839122a198438681d712321814064851d085902ee159891710722454330870d0d5624645ae80db0ba615542ab8911121202ec0c381491cd2244a159c2ef05520c741594187922e24642ab89090ba6154441c89150cc21c3c39e87110e9e1c340eb860515fe036c15a801312360c742db818713fa0b1c2c042b585de1c3c32e80d9055219b448d83df10e20cbc48942b38026246a05cc3db01710a0e01b8031007a2de213dc07f0c0215c213bc2c911010466106811884eb071c16c869684df11dc23c841c84af10143304223816e02d42dd802683df0b4c42141dd985e1bdc5f641bf97062e5c13b8bd28367214442182d3109900be0178c9a81ff16f47d9896481f30e8421340ef812e3a9a02ec05d118a0c6c490405d86421492026cdf5092100fe2e583790b9600fc19588a8807f00fc02685c901de004c198827b20ce15342e585c903de03e47b3805d0a7e15bc3a281b280bb00fc2a680f91c0e07bc2e485c50026172c2e080670c9630ac07f833103ba017207cc03f0b9617142e485c103de03e4033864b139e03fe2a180fe81f30ad415d8222807f00fc2e480ef0b9622a42a683790026170400c827b0d52092c1f483bb074a3e7407c905c807f17242e580ef06f200fc1dd40f1922a246467582e7122100fe2e285c103de06fc15d803e81df153429b801304ae11cc1418cef06560bfc4fd80a501e207bc1d681b300ce192c13780ef05660892077c0ef04e90ace159827583ba0df2137c313122e20e44868703121d095e009853708e60a12128cb45196908a64b8897505ce25e20f6ce030cc105c612481710be9004e747801302cb0064026c13f0a920bb2009c0130b8e17240268f6902c9013602683b70025013600985c70b9237dc0f6804d1d1e08a42a485e507d908a603585870bd20ba20f6c545002616fc2e1819106da17242e38199009a3af445a8df9094601ac7478493097608947ed8e38809b004c2e485c71bf20664251806b09ca08a429b8dfb03da013429f84bb058508a600985c90b7e170c0358cfb0cb208a432581908453139425185ed0a6213ac0f641fb88ae09d20fcc4570a71070e22b89e0834f115c7d2418788ae146a0bfc4570e39057e22b81a68253115c31540df88ae198a06bc4570e41032622b871a80cf17142e081908027004c2a48e8f01461bac03380c902521af438a86e908fe0e8c32a83af1326103c1e0895d1306279c1c088af12f9032637580a312ea211c4bb888512f21984173867d0e1a25c44aa86e113ce0e04457896e80cf152474789c50a921d9474786eb0026028c09486bd0c8e1ba4033884d12fa030428683bf01ae0e5c0528eee80cf152474786eb0026028c09486bd0dd21aec3b280c90816214403389808193028c09486bd0dd21aec411888700cf1d0c245847d00cd004e2a48e8f160a03243b2801304d607e431a40c9802618d47478549160a22f437582310a9a028c03582e708ce2d6438883150e9e0b44064848d12d226144af8ebd04762d244f340c98a92153474788491086211408e8ebd04763b3406f40139d1e15243758b050462114c00980a312ea221433e82e712aa25c471681b7040e2acc1f280f304ba1994269403f89ce0c2a009c01313f6152401f80db1d1e0fb2009c03f01b6179c2ef806b1d1e16b40ae8013044a06fc22985cd156e2dcc06486eb0a82151c2fa80ff9cda0eea064cd571ac634ac5ff876f04dd004e01f8453094e3da406d85e70bbe17b40358e8f02ba1734481875103fe150c114800f0022004c12b88b30582176428980ff1142057a01fc5ed1d1e00fc22985cd0a920ba40648f69043607fc481801317450326229806b0c963a3c2a482e9007e036c1dd83d703f500fe229806b0c9612e40c3817f13f600fc11382b704a100fe25c818702fe3a3c01f81c306fa38e403582e101910ade11389b3012a0ada147c28f0c42329a147c03d0072315202bc05705220a3c61a41e9813a29fa0b2c4a51d2a066208ac3710e65032605a8114813b12c40f44065813a0194113409d892a26cc0b2809d01910b0e01082c2830701ac0c1447b895e345222ec3d108f50b4e30388230816074c08682d30aae11742c787110b52214c74787e101b116a649d8431054216a421980d9109606040d088448b1f181c205814688bb211c303840b028e1c4423f445788ba115c4be445b8dae2a8213ac2750b1e116a178c49d05e2277a2f5c151065206520e4c1c902ed16561e1872284cf099c12a8e750b29179606d8e21046113ae10584ea8bc7034c3b4453d856214f22bec0fb08d908fe11f857c80bb08fc02e417d847e05f20abc23f02ad139e11f84e68bc308fc2f04533847e14ca032c23f00c90e1e11f838686fb08fc1be436d847e0db214dc23f0535025611f809484c708fc13141c3847e070a2ecc23f0ee1064611f819082cb08fc0b2454f90c2153a275ce4909d5030e11f80c2817b10e405e45cf8ac6) (ReplayFast.packedGroup 6 0x1cc115407d864e1b4a039c01100060b74171804b834a015434a81ef04d221fc33e894080670a0c2248e111729009625e877b17d600cc61d40179d3e0642008c00300ce0b7417182c7002e1b4c02a8025132a224400880d90cda3e6415f896b131e290c33c401180060b8c16e80db041201ac0ed844f00e601f4008804b004202dc0a78027032a0d6c1c385e1180206f404f84331c42263c0dd80b8809701ac0c9814d0eda0664354804b043603f2008c06b002227643b6407d81b60824035864f0d3a388404b802101420eea039c06b065208e434e8004804b015436980731102257420581d3095621cc136852101b2174c13d8025063a10c421989530302256a039c6d300aa17fc12483410aae01f44268559111a01cc372807f0d421d343948b690a3a19e40bf85911486262a03fc88d0ab22134124863117c209c43de82f312fa102433988ae80e704340e785570ca61a7c352874f0c622f8439482710962131c3de80d901f60c9c340829f00ea01cc155407d85a6075c1738557068217fc0d0867d1106222403e87110e1a1d3c39485210a3a0abc06480d90b1a16444ab407d88ca3f6451e84311116060406c4055932601544cc406780ca028c32882c700d602f403e806704d62d6438284fb080e1af42188017130a1c5439c8fd9147a263408880d880cf02f40018067160a0194170809b01461944163806b12ee005c39c807f12e2158c08d8381017625bc06c80c10a1a10e442e411b8006036c20081bb04c2087c1ca40bb87020e344b780c10a1a217421989730572107203fc60b021a15742038f351e5e0fda03ec0bd0006019c582806505c2026c0518651058e02ec4bb860b002e1ce403e8971080e0f241fa807e80fb000c06d811b00fa173c1c0896f12e6030428686b0823701ac0dd82611c42082c0be40bb864602ea05ec847017a0c8419180d900261ce205ec84700ca1944163806b16b213ec20384311092005c39c80bd08660364425811182a60f4c24d87da80cf019c05dc0170e71026e0c5884280cf15cc2d68617058e019c00180db05d206dc10389ed0ade031412e819109da02ea033c5730ca2019c0ec884904d62612033c84703ae08a2032c7d3111d005e06d811104ba098404d81bb035a06d400b80030042046c17080671dde113475c906f0a0639a41ed86790d321aa4032804903ea0b140d840678026019c001411b802e38e2088c0170006036c103820b05d2161c088406789fe03bc11340178c26000c06d826300ce17242518363167e06b4105801680cf036c00182e30412184c16e801300ce0d8c59f81ad086e086c710811b08e623d44ac83c7029711347b9411b81b6184c1b181ad1c42000c59f820b023601ac11e830a8237000c06d8613167e082c1b181ab035201ac185861308f2167c0a581910d0e09041f1804b0b39019e2e580db00ce0cac00182dd05c6004c08d8eb90a9e0eec11e88a701de0e541a383e88237036c2e0800300d6097410583fb0006036c12e821b086e0b8c16e82c7075a06cc00180db04ba082c00980d90b5a01ac124830b09aa06fc06980a9023607742909073179907765ce8b45179d06fe5b981bf03ba2fc45a28c2683bb14842808bef054a2fe20dfc76503ba06fa0c5c95504d6257a0b5c0f7086205ac0c541c1882e1cd20dcc0031ad5061e2258a1a830b2bac7c58ef482f31d7c4424171838205e40e0822502e22eec341843e82f305c45dd821d030905c66db81711b7235742418dac82e301c46d683b7182e100c12d414b90ca3fdc288803f051905260b88e20827f00f42934039807600e45c04139911e208c43f88b71119045e192848e81ab127c1b940bb860e091202ccc5100b22f6c63280bb01aa2e2c069825b18d502ee6328c6d093a01645ed803706fe1b14363861f0e6e31ac2908a6280b331941db8c6d017601645c540f18a422ab423784ca81ab31947c08b45186d02ee635839318ce12bc6328c6d01762f6c628852115361cac39b856d075a31a205dcc6b095e0dec362861f1536314202ccc51090631aa002c1db0bd5000e48a805915fe000c30a891701b6001448483651bda0f2c1178b5d035a076c13883130606388406c890b045a0be2002c05915fe000c438861501b60a840dc80bb1222158c0c880051376168c06a4005854221c40dc80051226074c48b860b00b2242c078801301b20aa407d84350ba103c6489891b00de3f2425a40bb922e2bfc001805910e2074c086855d01761a9c150861503723064156890b04e226ec4ac80d4800b2bfc001887103a6016400c8615122e0014488810f027e0b1c16f89090aba02ec3538c19055a242c13889bb0a6a0cac06ac0d9057e246a05dc60b1ebd001648b80db15fe000c2b183df000a18540c885a51cb6182c02c8871003204fc08b891f058e0a1c4848f83021a16140a5405995fe000c30a87ad01b602cc2b1819104de01643168fba80b32bfc00180591216006409f891710e224542a4891b063a074c16f8909122601bc72e86af0e2a3a2202cc91515fe000c43886151376036407d891701b602cc2b18e5b0a92244c38481788007246448a8003081621c2001cb5d15fe036c001890b0176246c2d18058817702ec001890b122e20e448a86610e221d3c0eb891915fe16b467580f10856160406c89fd137600942ed892d00dd)))) (q (q (ReplayFast.packedGroup 6 0x16c0dc808b1ba22f240bd8c2103b335ac06982f11b8106ee5e480d3093a0ea422f8dc8811706e402d8bc902f630846b58dc10756372404583f30c821b340ec41b983722d3402dc05b1dd206fa02dc1bf00b63e046e8405b837606fc10e8d2302f630846e0839306f6371482f86c300b612dc6c68e0b16ad06ee6e081ef02f606ea0f7c2c71b8230847b48cdd094235ac75a8a890cea1b2c1bd80451ba107964fd8c20801300241ba41d986ee12847b48cdc837f33745a28dc0837b27ec0ddcb4519b906de4c0840b110d06c60a985cf0fb606ac52e41a581da16e4266872f0e621b2c33b837f0e2e329a0d1cf171c75042e01d8b38821304240858626833f0ed4790419d84b21c3c39e87110e9e0b64205831d05f614842554199912a03ec473419592f60b544494193825a09f437d84108323265c205899c83170dac191835080c715140314185849208ca0c0c4151a860d5c21a88d082ff0b8c16e86d282fb3c1c75d8eea82e702fc134856682d72fbc5f8852117c5053e6018c250a42309a081c1031342145c08189c2807b00f47328864829b1684223414b87fa1d545134039807230ea0a3cb8f05262eda09ec3490a5904de0eb8486826b0b8c2f74125864e15f208ec0030022012e16e804a820f00840838e6b0c2a1e342f94107828a041c7c081450f1a128c6e381ad0e3e089410c891f0be5043e16c8170820f1e340838a1907662fd450c8b98820f18545bd8a19020e0db42b1873a820f18542b5401f8ac6007a081c8551346099442d40fd8a42009a063c4df09b9026e28783ce80ab031c4c9809b00aa26142aa888f080e074c13640c796c2026e4cc80fd111e264c30a809b02060b2c4af8565018d040e4478055130a101c0b8409b813603f602a8985111e264c203802712ee0b54109405580aa223a002c44f0009015602a8916819f068c7dc4055932601544cc802707de25dc07e8055133204dc09a80558ac6264c2a4899b00aa048c0678fbb072a263421981730031033e02a8123058e15244cd899300d60e3420e80cf013625da067ce0507a2263202ac5491336264c02a85db0c2a24b44bb898d08660b54092405581b201544cd80cf12ee040c4af82cf132610e4092410380aa266c06c8027019e25dc51f86bd0d66047408389990b9e040a083c0551336036401380cf12ee28fc35e871504e6264a081ce2d0b2a2632067c99301b201544cd88731332158c30a809b0b15031e163858a80ab040c06c8055062615243b28171018e00840a540c78206264c063861301b201541898549133203ec0358443131a10d406781071d9a0f54226854d047d040e16c814e80ab264c07d8055131a02642a483f881370b8c48b405581360f4c7168054818f264c06c897705aa040c0928435131a026c5b18998804f264c447802712ee0b540a64027821e031c06c80131336000c03587b91d6a076c745899906260ca42ee85db063225a421981a1131a257c5b58689074e23f452e8026821f031c06c8003058e05344bb87b901f9031e427888f0006031c3b28407130a158c2a4899b0c0210e451e81730e32162c35f861512ee0b541a940c7818e10e44cd810f12ee05ac0a6410f818e10e44cd8549018e10d44c6806b0872266c06d83df0a9a11744c280fb039a26641fc82d91545031e00180c70626043c4bb813d02e6273209ec0c7021e25dc0ae800313320fe41c58711027a0b740a3895e827b0c4c7328327133504d616c8998821f0d3c0a640c78006036c09a8107021a043c4af898502fa05cc3ad813d16be08c430a89cd018e22ca0bec135033a05744cc838b0e1e19747c4413582ba04d44cc838b0e22194c13a41358a9204d44cd4173858e0b8c092897682d70b5c0a7c54913310536092834d029a03640a780110872266c2a4876502e1053e1a68230829b004c4cd8433131a08c4008888f026e26640b88e9f080e24b44c24137944605c2092c4fb02060c8c009899a8237076c0a982f7001a065204fc441089a244c06c8915039a10c448d811b013e3c94380870d01660e0a04fc0d9123620e448a8003013e3ea4487409f886224540e6860108ca1c3438087230e261d0c3708839023624443d580030152029c48b890f115e38fc1cc84f7013d046e48a84310006073430084650e1a1c0439183c30e261d0c37081430b2210943d587af121e0e6441c8e2d1212245c1a088af03ca38fc37784b30ab6155c27b819e822327b417441038642036207ec2dd00a903a6052816a817b00c4596403f8ac2162a01ec03f10c900be01e802e81772bfc1f040b98a9615aa051c7110e1e194c32e8137033a05ca04fc3c506dd026e2b1844280030a5c14a800080ff12640c24049876e22b2022c0451b8e018c11880150092193c36e4049a0aa01146e38063002a16f402480e901d600841f3868b041e13a2024c0451b8e018c118802305fa1b72022c505002608c400180db00460054568852f04160c2a020c6451dd5008e03f80410092000c1158023057a08c2011c04100060124115810300fe0114014857305c2026c2a48003044e080411582c701b216f419c809f168a008c2068822813f000c1158cdd17263344241802119bd008e5a2840d17823704423884310a6049410b875d095a008a04dc049020601fc2a485bd06721152033c067046101fe00180490082) (q (ReplayFast.packedGroup 6 0x14846728c9108ea2e6a023c227006616e45c88c89194e061c0238b38806b0f9400c8395086e092c04380210076321428380ad0ede018474340199ed204041f2800d02ba00845b980110076321403d804f072a10dc00c86a901f2063404280a109f2012c066843b194e35c46978d6d006a0d2c54781a100bd01ee010800d1011013e0088c850726013c0598edd044d013e006802100220e4c019803b00aa2dcc1f2801302ba38b4230838f02aa021405083a501e213e417486d305d610ec1ff84f5030a34ba025c5b909f2133c2d987311d02329a016cc09181a2df4016804b0c6e1b3450d8c02805b0234603802d17c60a5c1498bff079a2ff2016cc0d18122df43118a2b180600b43128bfe805b00b477a86c50c3e1b2437e86cd0c6e12642bc8e71082615dc03d84c90c1607340278051034e058409b408d89f2300c6068c0901ee1dcc77a86c90d8a187c37e86cd0c6e02345ff8a73025e15e45f98ead082230141f58ecb05c902366048b6716fa1894025c16d17e50046001801100ce1ee4025408780e6019a03fc4b100a61344267407780a60c32036c2b101bd00ee0dd8f691b0a18a401d8d7918be3b8c36686370d86382c055836900da0b1c5da802d15f6038465a80e31a36078c0298b39017a40bc82080870aee01e430282a10aae092405f8c0f0242049c03f857f00ee18643a98d33011a057a071c06d01c232d410d816881c32d146bc40d1808e40ba055c03b176a02ac65a80d1155d02ae03680e1043602ac74b8c0e815700ec5da86291af2317c81a8305000e02aa070c629007635e45da8a0f1a3501fe07180e11afe066c6a9406d9b0600ec5da8c5f1ac600b40368d1b155218dc36680e480db01fc6be8d6318be35e401d8bb5098201b4095802d1b0a15e40df82a680ff361462f803b176a358c0168629026100ee6c18d7918be00ec00c819f1ac60a5c65a821d1a3601fc6c2419f96ce094204ac2dd06b22b541408095193903963608d7881a319d43658528810f12c406580d10056014c0f18afb0c5235e41b48aa70eb22cb41ba86050d86382c8178203021a047c3a087470d4a057c31880e5010d0636258847a82af0eb40cf4109801a041e36d88a681f308842dc40ed9b6200246d980fd1aad03a60748009177d03a65de80fd1755039e0e18129205e042433f40c580a602c2061c50f017e182c0eb88af138e10e40b140b189b6022401580791dfa18bc3198e170cd602c413c8234814721ec26b85d7065900762eb801c80c711e403140918ab607ea045c1c70145018e24080f880531bd4422401583da077a004c1e50012008403180c30d3500262f981e5004213cc2b9854b0a92018c6e3850906761a6c074810709aa080472880151ed2406c21f8e0717ee00a41d983eb02460f442fd808b04be03140ae87b506660bbc0048d6f1aee35cc5d78d2f0122104437c86ff0dfa385c31b872d046e01ec346846880130a9c6c08c5900122ec2062c3390b7a21ac6b4408b820e13cc04585e50e720abc0c680d8802b079401085490d363944083854b067613cc00a808b0bca08c439c81b5035a031415783b701ce036200ac1e5004207ac04080710a921a6c728810700c6371c074854b0676055c2b9801516762894199815d089e0de42b281b9072603b407fcbe31966329c3c78ca881db03b45a284f906e635ba00ac10702ae008427980ff194a355400a800f1acd0796010814483b339ec115405b89de016a0decb4518f5068e00d8390827f15ec09f8d810c36345a09fc4230b6612c45cf812d188d045e18b8b451a0e148468240df84fe0a0400d904481070154041882f119a231c46283091e31020e0418927107e24ac0d18f1c8107020c41d8923124a030421c856681073c7408b86bd1252020c41e4039868602fc06f402f827e00bc01c41bb84a235e20d8cae9168a29ba035c06b0361007e035801e837301ac11140f980d603e20c0c06b047d0556035869c817301ac05c411b80d60c2a078c06b083903a603584e281cf01ac30140c780d61f6a022c445023500de0c0893706ae24d200ac0450946005420c85830a6e055406182a2801f0004007846d006e031c6628cd10af2126401d837f0d8a187c816839319a5031e2368037018e0a5c6d140c7a0a6000201bc0010042370c8298cde801f2f040de8b7f001e00845e5837b0d8e1cdc01b800101e22eb201bc573168a2e4c2538bad037a2dfc007802117960dec362861f018e1b1c39b803700021484235904f0b5a2f0c1d48bf4818f003c0108bcb168a2e4c00081fd175a2e842588a9a801f06f45bf81b908da03a45e3800f07662f2a007c1bb001e06f45bf81b9177200dc000837b0d921bf45e280c70af2039c20884a9037f0fac5fb41bb968a07fc5c941b983722d140dd41bd876e06e65e581b9000106ee82a8b92837303f45d6417b88de1bda0b4cf831969033e12c87131c02033a0acc2270005022e083865080131264004841e80b73c84121863902b100060df80011b522d9c5e480011b5200846e881d9184206f46e0400180b637040008cdd03ca3704045816909e602940bd83bb037635aa0bdcdc10116016c236803b1d0e1b340b48bc90c820ea46e785e31ad505a602d8dc100021d4466e408b80b637441d983b708da05a461083ab1b822ca402d846d1b82372401d89ee80b7) (ReplayFast.packedGroup 6 0xc4c04f80d901f602644898549003a246467a891080830bbc2a48e6505d63a340d585491232399400986130012113425c801904c6026c020800300923f6c14d847303c1012600180110032080410a806d13ce015c030852b02dd01061088b3e807302fc306842f1bb215e424b84c514d6099c71a8053007100d63308715012d00ce438802b0022208c02a85ad111a058c3c2878104d2002400980d90066222c0a6888701863c1c1c083971dde3a9c1ca402b8012004441180550082223444987810f0a224405e802b01b2076c01a84310866222c77b83d902a6016c52e8485050a220c0d0888105ba0464024807a806b143c134877d006a22e2015c269087201e418f802a80830044171813500820c4c30a857300aa208c444888d11261e043c280bd00f2036419488830b26022c219888b057202e2045c60b0a1e09a43be81731dd6277427b870d0e2a39cc056813c80f3182c13480bf068610e451e802b02e601e409b40418c2a0154008882304d202fc1a183610de6071406c888d11261e043c2860b08720104744802b02e604dc05b80798e1a050405480a701160bd2015c50f017e1df40b988b91dd613d4015870d1ce6095412980531d5633cc03c406180aa143c41788c90a5a3c3412b4035817e143c775906102e61c3424b84c51ce61aac01a8e90805305c40968088802300444a2887f0052185448382e3129604d42c585651292101c0b882cb128100a6014894a802302944a58061002102964a58549001225441918055069a08c442080a5128d028e1718615007e247c10c809280c3018422880298052253a030c0611082253c3038029112a096433e870d133e1b8400981990792269c4d589a508fa279a030c061002623ac1a68987137221040048321014a26ba030c0131082018444e834d031e00244348321014a225a030c60f0816096416d848d0e32004c35f835311d100761e9801d08c2046a00ec3a11e5100464a88841129e0044014801d113a0fbc4d5401d805200440eb801d0fd21f9c44a840b04b21c44386874f0dc211443bb80cf014609b426384c50bae154c64084f50cd21b5480388af13490076014801108a2075c300833d144e12343af818b003a1ad42d78575018d00a6483887f08160b6433e894105ba05c2008c02704d6035c388870f0e9e1cf4066852101a200440c785ad0c2e036c0ce80cb00c2040c21985511cb626a2008c0c5002221fc75a819d065200a206bc25910fd033606680d1881621fa066c58105b204e2062c0c501b1032e1cd8060818f146406440c5929e21cc43f40bd83ae074c41140a59e2a290438186bd086202943748463077502de441831f1125007600e814a8163004c4868003028a0b1c3af809d00dd02b61a0855d01ad02ae0eb850d1e62376c22d8300814314344578e6f1c1d022e0658129024203741f8407383e62212024c0b70305003602480730006003474b83b502ae083c244407381160ca4239807301423a7c77f80ab0622247c47a40ab81de13fc0f540a180e627ec115808b06520cac050830313f617dc753868900aa083c1da81170911028604589fb00e60cac19483b502ae083c27e82cd01160cac60083dd149e16ac056832b06520c4c052805501b202842ff80ab05b207244c740ad81160cac1ee80a105b22672039c08b065211cc1958313014a008457782dd13f6015406c88f500e600ec3b0851f076a055c780848901f6059c44981771115022e045800d801a0012045c08b06be27342ed80ac811711cc16e87d9011608e473d808711ea015a045c2dd02b611cc3ec82e3058e012405280d9014206cc10781250322022a056c4730162021c16e88f50fb202b2058c0b100920d740d4830f1802293a058c2391d4e0762056c9fb00ad012619585a30c260122045c05501f604940458eeb132d02ae425885302ea2142050c0a510fe223441180bf00aa09a428781d7068a22e400486431c0210c407a8e730e26224c1298fd9147a08b4445848501b102760a984451eb606ac52e80c6813711347b9854d0301025e134850f0d1e14b410080938b6a0892047c0c10c1605f47888136811b143c0ea860d06aa026c21786b5092e0d24126408981d202160768b4501da02143a88393198e333425784710a42328a042c0ed0ea200245a28cce80f7093c22c406185b2383202fc1c11559014604b80930bc9013e1bd837f00622df2025c21b0a45011e10d809d188d00e635a86ab0d7a191c3858a5b01622a5a01ac0c504a900ce3058b090e261d0c700870d0d5639cc38c8143086a075c1a1850f017e00e412a8e91068a05cc08f906100a212c404480a9092e039c058402396ce008c27c85070b720064780803507c600cc0478678806b13842444033815a01845a7402396ce141c2dc802100760064147818d034a146428f8b73058e0eb41da83e9036210a4780873f169e2d1436186c71942322465586cf1c161cdc0f388031cb213646d5811301220a7200cc01f0032041a00fcf69008e10dc0198035076200845b983e50032007c2dc804b195a329c6508ef50d861bb4011404b968a37cc33786ed1ae2352c011d00307d63b7200fcedd097e008c36d801f023a0442023c035072600cc023815900422dcc6f9866f1c162d1411385b9175e344c06886f0808f0154010816b008e012c1dc81dc8097))) (q (q (ReplayFast.packedGroup 6 0x409c2648439138d00ae02a8001003e00a40eb85ad006a025c33c8715005628f47ec840b01b202744c74029911a265416c808900360096084802301a63da42af40239ed20e7a00fc00100aa007c3dc80d9147a1c5404b85ad139a0cdc0008fd5035a185401f8051004600dc078401f800216b43dc89cd066e3a7c7ea81a90c2a0094020801f1bf60c4401b80b8804b015c0004021800222342ac80fb000a036200fc001111a2574165805901f603647848eb506521562007c40b021d001e087899480030054000806700020114049801f00d20024032801b1ed200a2000c00100320094000821b0ea2008401d80070071002e02a8d17030e02ba003c001004200ec24b800f05d20a84012875104360b1c02a804313f6011c0168049098a001c6898baf00a640bc5338576800f013c3618e0b001604b407d8b9f0876001c1024049801e0094000805b1121010e010803b092e01546b98d1718b207a4057400f80020064012800104361d44010803b001e00e66bb8bb318ba34646c0849d00ed003e2b980250ea2000410d802100760b1c24b803913f61dcc023805d005a016c442800f06cd00e60008025043635cc68b810b18b100960008019005e0da4000806b05d20a84010803b0b72125c02a8c851e02017c012853b009a012409684c90522208c4428781039600e2012c21f07260094021850680d700042b98021007616e424b80638032017e01785b91e020a3c77a86c50c3e3acc25484b100be009202dc751043604fa000c009000200a46b086291aae27ec7b48bff00b2006c005c00b00c50006049820100aa1bac5b880690a920a8400f81950a1e00043a88f6904be208c442839d06460232000c093041a159400481eb01020e4c02d8001022a02d4083406980e60b5413b406382f22232030c9c11835016e5b985b9005e0a3c00a822b1dea1b1430f902d00b5017e0178c85086e394429d8bf707d6064a02ecbaf00fe344a023c751171231745ec8c55008e0dea02dc3930a0d00a61cf802901fa330202bc249014500ce1248032805709240154001800203fa008c1490021014628a801080930af40084045849208c2020c3dd002100de11d8010805f000465340298002333a013c001196d00960008c8880473884008401f840e004200dc02900b1003e005875e801b135408d400380fa0362000c0010006003c5a2800c800307c4000800f045500360068d4b0516355a007c019001e00345a285b0801f0064010800f03e2000401787170ce2187c33a86cb001a286c39f85690a4205ec54d400f968a00340008146801b003c00c800d010e07c43c882991e01003600a800d003207c4000822a801b005400481f1001e2dcc29b8001005e089c6f9853d143e19bc33a82ef05fe385c365801b009a00340438a8109f200ec7ff8d2e803707c4000822711f2006c1e68537048e14ca007c00103e207aa000c01f00e2000400c800901122d1414a80228003007c0078001053206f2007c0250012003c07e8009168a31f2007c1f1003e01c414c80fd001e3732012cb45003e315414c8d648047370c6b280fd0001007e0118019168a007c03880890516008c01280091b26363c01383bd1a6e136c6c885790a42017a013c01f00e2022414580250012015a012cb451a95008e00f800900462d142b480fd0b61008e00f81f10f15007e01280eb1caa007c012802303e237ec0018045126208c2012cb45002a009401180270a6e025402886a901e60ed41f44027801201c4044829718fa008c07e8c7a804b008c00481f1004a00dc5b98df30cde385c3678e0b086e01040138009020a053c29083931a4e374c4fa843d1a8201a46ef40418012379c69483931baa10f4401850b1bc100de011800900e2022414b8c7d17be127c54486710c3e31ec0208ab48047008c5a280eb001200ec45a866505de34bc01b8e55180500de24f8a891d0a3ffa011cb4503e2002401d849f051e37cc02485370cde382c0118037002a10dc04a82e905420e4c20d40379aee14dc24f8df30ce2187c2b98385205a085c47a81891ada12a40d1402383e20a3c0248c03001200ec24f8d771ae637cc338861f072635b481685730cea18fc3378e0b0d9e10dc0118d13006e05741c480d520323672024cb450091015e076828b1b26363c6088d910af22b3a024c0ed052e3152022c24b065222d2020cc7b0af231e201bcd6d1a4a344a00ac9150092036401b81db00aa20e402b80450866000c2ff804910e21d5c020806f02a6297448781f70182016c48c8c9f0816033c00a80750155016e001806b0f0d011641c8057009200dc02a8eeb0e1e1cf406c804506260ca448585931d39011602b80370092036402e890b0b260cfc02a8eeb0e1a1b842ff804512fe016c48c89110aaa0324286890e808b00dc02480d900ba0154775870d0d562424485804901b2015c01b8045096a244a02ec1db02a2003400283e7032d016e02a89e7070222bc48740578082246a024c83902ba00240208915013e06bc02a8003011e243a01bc871008201240018915121a0b5448681d100aa323c35c86bd0d3e1c5441c848d1dd60fbc2038431006e04cc48c80631fbe03c402e83e901060cd425480f700ea0a7c10b800080932c8405d8915016202ca020c165122a01040098009013e03d448540418026015430588710082) (ReplayFast.packedGroup 4 0x1dcc0069072803f01640128088802f000402a800705ba0014001888d132e26544ae81cf0026181406c80fb1669001e02a8001000a001c01a8041059a05c2003c0071119001602a80010006185417180050042036c1348041002e008c00085630f7203640148407003d00a602a860b084215244b1402180060084011c54911250086000800505c618543dc80030036101c091801f8a92262200dc0d901f631647b48c848017247c0004005800615244cb40038002015400485ff0036021c17182dd0076007c0eb80030ea2012c1ca8381000a224444088870a1a030445789c70dce16bc0fc40058012021c00c82c70af604fc33e84ab0816002a001c0010012021c01d85ad190a19e4010889111020684441801914860014107888b00060a22010c055190a13dc2058062803f000402a80090036021c01d84f509ee0b7417182c70bfe1f3c3e5888d132a25741a0810d003e41ec36180210ea20e541c0897d0142143426280910cd50086043801900423c0200fc02f0ea200642bd401b80020154004801f005200ac02082cd02e219e4044802301a6006c084806080370004166801b112222040d08883000a290c06c8f991115008e02a81710112021401481d7001200ec27b8d570eb206dc36680c10c6e008c02a850d006205c42ff825f00b2)) (q (ReplayFast.packedGroup 3 0xb8c30a884d10a6048c42485a7001613c2001c015000200240018005001a075c00b88911126004c06c844d01ea001c163808705ba0b9c09d8ff7111200746a784351115001e0008003002e224c0048005089a03d42a685450c26001c735803d0cf206a40d581ad1c6600cc7ad82cd0276004401389fb0985005e000800d0006005c04382dd02fe004c00c80d9003603ec2058f010ea2012c09f401780aa0004006860b000a000c003800f0cf2267400986131cca036473583130b9603ec0d481ab01323d6c4c7400d800a000c004888d132e265400b801305b219e406c80fb003e021c00c803b1e021d444fd857b0b12) (ReplayFast.packedGroup 1 0xc41c80010006208c426800510a206cc16e800e800b00542a480010f720364001882301f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24524 : (runProg 6 (evenMask 217) (s24524,get4 s24524 0) p24524).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  intro h20 h22 h26 h76 h86 h88 h90 h100 h102 h104 h106 h108 h116 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24524 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4538 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z917,(R Z5976 u88 88),Z917,Z917⟩,⟨(R Z2240 u108 108),(R Z6948 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u100 Z183 100),(R (R (R Z4939 u22 22) u76 76) u86 86),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1283 u90 90),(R Z6194 u98 98),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u113 Z2530 113),(R (R Z7164 u108 108) u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3506⟩,⟨⟨(R u106 Z492 106),Z5185,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1479,(R Z6410 u98 98),Z1479,Z1479⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7284 u108 108) u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3733⟩,⟨⟨Z706,(R (R (R Z5395 u22 22) u86 86) u103 103),Z706,Z706⟩,⟨Z1765,(R Z6721 u98 98),Z1765,Z1765⟩,⟨(R Z3095 u58 58),(R (R (R Z7558 u88 88) u108 108) u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩,(R (R (R Z4057 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4734 u20 20) u72 72) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1010,Z6034,Z1010,Z1010⟩,⟨Z2315,(R Z6989 u116 116),Z2315,Z2315⟩,Z3321⟩,⟨⟨(R u65 Z239 65),(R Z4980 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1341,(R Z6238 u88 88),Z1341,Z1341⟩,⟨(R u49 Z2551 49),(R Z7202 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3572⟩,⟨⟨Z567,(R Z5247 u20 20),Z567,Z567⟩,⟨(R u26 Z1512 26),Z6480,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2872,(R Z7343 u98 98),Z2872,Z2872⟩,Z3771⟩,⟨⟨(R u15 Z734 15),Z5443,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1905 102),Z6768,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z3153 127),Z7628,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4127 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4784 u22 22) u72 72) u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1071 u86 86),(R Z6084 u108 108),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 (R u102 Z2379 102) 106),Z7049,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,Z3380⟩,⟨⟨(R u15 Z309 15),(R Z5058 u20 20),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1390,(R Z6284 u116 116),Z1390,Z1390⟩,⟨(R u113 Z2636 113),(R Z7224 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3620⟩,⟨⟨(R u15 Z621 15),(R (R Z5314 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6540 u98 98),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u122 Z2992 122),(R (R Z7450 u98 98) u116 116),(R u122 Z2992 122),(R u122 Z2992 122)⟩,Z3828⟩,⟨⟨(R u79 Z755 79),(R Z5650 u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2002 u40 40),(R Z6829 u98 98),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u122 Z3210 122),(R (R Z7694 u98 98) u116 116),(R u122 Z3210 122),(R u122 Z3210 122)⟩,(R (R Z4272 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4890 u72 72) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1180 u88 88),(R Z6152 u108 108),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7097 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3458⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5085 u22 22) u86 86) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1429,(R Z6356 u88 88),Z1429,Z1429⟩,⟨(R u113 Z2731 113),(R (R Z7252 u98 98) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3680⟩,⟨⟨Z678,(R (R Z5350 u22 22) u86 86),Z678,Z678⟩,⟨Z1655,(R Z6620 u116 116),Z1655,Z1655⟩,⟨(R u127 Z3049 127),(R (R Z7509 u88 88) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3876⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5860 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2135,(R Z6896 u108 108),Z2135,Z2135⟩,⟨(R u127 Z3251 127),(R Z7757 u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R (R Z4308 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4648 u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z949,Z5988,Z949,Z949⟩,⟨Z2252,(R (R Z6954 u88 88) u108 108),Z2252,Z2252⟩,(R u63 Z3271 63)⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4946 u22 22) u76 76) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1289 26),Z6204,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u113 Z2534 113),(R Z7174 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3524⟩,⟨⟨(R u15 Z513 15),(R (R (R Z5195 u20 20) u22 22) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1494,Z6436,Z1494,Z1494⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z7290 u116 116),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3749⟩,⟨⟨Z712,(R (R Z5407 u22 22) u86 86),Z712,Z712⟩,⟨(R Z1788 u36 36),(R Z6734 u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u122 Z3110 122),(R Z7578 u98 98),(R u122 Z3110 122),(R u122 Z3110 122)⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z4746 u72 72) u76 76),Z35,Z35⟩,⟨(R (R Z1021 u88 88) u116 116),Z6040,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2343,(R Z7006 u116 116),Z2343,Z2343⟩,Z3326⟩,⟨⟨Z258,(R Z5006 u76 76),Z258,Z258⟩,⟨Z1361,Z6246,Z1361,Z1361⟩,⟨Z2594,(R Z7206 u88 88),Z2594,Z2594⟩,Z3579⟩,⟨⟨Z578,(R (R (R Z5288 u20 20) u103 103) u112 112),Z578,Z578⟩,⟨Z1529,(R Z6494 u98 98),Z1529,Z1529⟩,⟨(R Z2884 u40 40),(R Z7360 u98 98),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3794⟩,⟨⟨(R u79 Z742 79),Z5459,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6791,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z3164 127),(R Z7640 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4184⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4793 u22 22) u72 72) u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,Z6104,Z1129,Z1129⟩,⟨(R u102 Z2383 102),Z7057,(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3399⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5067 u20 20),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u26 Z1395 26),Z6306,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2668 u36 36),(R Z7233 u108 108),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3637⟩,⟨⟨(R u15 Z634 15),(R (R Z5321 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6556 u98 98),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u122 (R u106 Z3003 106) 122),(R Z7490 u88 88),(R u122 (R u106 Z3003 106) 122),(R u122 (R u106 Z3003 106) 122)⟩,Z3832⟩,⟨⟨(R u15 Z760 15),Z5700,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2099,(R Z6836 u116 116),Z2099,Z2099⟩,⟨(R u122 Z3221 122),(R Z7709 u116 116),(R u122 Z3221 122),(R u122 Z3221 122)⟩,(R (R Z4296 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4906 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1192,Z6170,Z1192,Z1192⟩,⟨(R u49 Z2509 49),Z7110,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3464⟩,⟨⟨(R u65 Z437 65),(R Z5099 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z6361 u88 88) u98 98),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2739 113),(R Z7260 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3686⟩,⟨⟨Z688,(R (R (R Z5360 u22 22) u86 86) u120 120),Z688,Z688⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6668,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z3057 127),(R Z7518 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3880⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5906,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z6906,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u127 Z3255 127),(R (R Z7763 u98 98) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩,Z4327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4704,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z961,Z5996,Z961,Z961⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z6961 u98 98),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4950 u22 22) u76 76) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1294 26),(R Z6216 u108 108),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u113 Z2538 113),(R Z7185 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3543⟩,⟨⟨(R u15 Z524 15),(R (R (R Z5202 u20 20) u22 22) u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1499,Z6452,Z1499,Z1499⟩,⟨(R u63 Z2826 63),(R Z7309 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3760⟩,⟨⟨Z718,(R (R Z5411 u22 22) u86 86),Z718,Z718⟩,⟨(R Z1817 u103 103),(R Z6750 u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u63 Z3127 63),(R (R Z7594 u98 98) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4092 u76 76) u103 103)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4752 u22 22) u72 72) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1045 u22 22),Z6052,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2348,(R Z7031 u116 116),Z2348,Z2348⟩,Z3352⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5044 u76 76) u120 120),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1369,(R Z6256 u98 98),Z1369,Z1369⟩,⟨(R u49 Z2598 49),(R Z7211 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3596⟩,⟨⟨Z585,(R Z5301 u20 20),Z585,Z585⟩,⟨(R (R Z1547 u86 86) u90 90),Z6512,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z7403 u88 88),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,Z3800⟩,⟨⟨(R u79 Z746 79),(R Z5495 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1960 102),(R (R Z6801 u88 88) u108 108),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z3191,(R (R Z7649 u98 98) u116 116),Z3191,Z3191⟩,(R (R (R Z4192 u20 20) u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4797 u22 22) u72 72) u86 86),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1142,(R Z6116 u88 88),Z1142,Z1142⟩,⟨(R u106 Z2393 106),(R Z7083 u88 88),(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3433⟩,⟨⟨Z364,(R Z5072 u20 20),Z364,Z364⟩,⟨Z1401,Z6328,Z1401,Z1401⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z7238 u98 98),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3644⟩,⟨⟨(R u79 Z647 79),(R (R Z5326 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1628,(R Z6564 u98 98),Z1628,Z1628⟩,⟨Z3018,(R (R Z7498 u88 88) u116 116),Z3018,Z3018⟩,Z3861⟩,⟨⟨(R u15 Z764 15),(R (R Z5747 u112 112) u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2108 u42 42),(R (R Z6875 u108 108) u116 116),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3233 63),(R Z7730 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R (R (R Z4300 u22 22) u86 86) u112 112)⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z4921 u20 20) u22 22) u76 76) u86 86),Z141,Z141⟩,⟨Z1235,(R Z6178 u88 88),Z1235,Z1235⟩,⟨(R u49 Z2516 49),Z7119,(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3489⟩,⟨⟨(R u65 Z449 65),Z5137,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1452,(R Z6372 u88 88),Z1452,Z1452⟩,⟨Z2750,(R Z7267 u108 108),Z2750,Z2750⟩,Z3703⟩,⟨⟨Z692,(R (R Z5367 u22 22) u86 86),Z692,Z692⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6692 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z3068,(R (R Z7525 u88 88) u98 98),Z3068,Z3068⟩,Z3885⟩,⟨⟨Z864,Z5956,Z864,Z864⟩,⟨Z2197,Z6915,Z2197,Z2197⟩,(R u127 Z3259 127),Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4720 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z969,Z6016,Z969,Z969⟩,⟨Z2303,(R Z6979 u116 116),Z2303,Z2303⟩,Z3317⟩,⟨⟨(R u65 Z227 65),(R Z4960 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1305 26),Z6226,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u49 Z2544 49),(R Z7197 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3551⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5206 u20 20) u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1504,Z6464,Z1504,Z1504⟩,⟨Z2860,(R (R Z7317 u88 88) u116 116),Z2860,Z2860⟩,Z3764⟩,⟨⟨Z722,(R (R (R Z5415 u22 22) u86 86) u120 120),Z722,Z722⟩,⟨Z1885,Z6760,Z1885,Z1885⟩,⟨(R u63 Z3139 63),(R Z7623 u108 108),(R u63 Z3139 63),(R u63 Z3139 63)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z4768 u20 20) u22 22) u72 72) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1063,(R Z6062 u98 98),Z1063,Z1063⟩,⟨Z2364,Z7042,Z2364,Z2364⟩,Z3372⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R Z5052 u76 76) u112 112),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1381,Z6272,Z1381,Z1381⟩,⟨(R u113 Z2632 113),Z7216,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3616⟩,⟨⟨Z590,(R (R (R Z5307 u20 20) u112 112) u120 120),Z590,Z590⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z6524 u116 116),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2952 113),(R Z7418 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3816⟩,⟨⟨(R u79 Z750 79),(R Z5506 u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1970 102),Z6818,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z3200 u58 58),(R Z7680 u108 108),(R Z3200 u58 58),(R Z3200 u58 58)⟩,(R (R Z4264 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4838 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1174,(R Z6132 u98 98),Z1174,Z1174⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7090 u88 88) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3445⟩,⟨⟨(R Z378 u40 40),(R (R (R Z5080 u22 22) u86 86) u103 103),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u26 Z1410 26),(R Z6352 u88 88),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2706 49),(R Z7243 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3663⟩,⟨⟨(R u79 Z659 79),(R (R Z5346 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1644,(R Z6592 u116 116),Z1644,Z1644⟩,⟨(R u63 Z3030 63),(R Z7503 u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3868⟩,⟨⟨(R u15 Z768 15),(R Z5854 u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u106 Z2115 106),(R Z6887 u88 88),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3247 63),(R (R Z7745 u98 98) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R (R (R Z4304 u22 22) u86 86) u120 120)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R (R Z4933 u20 20) u76 76) u112 112),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1254,Z6186,Z1254,Z1254⟩,⟨(R u113 Z2526 113),(R (R Z7132 u98 98) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3498⟩,⟨⟨(R u26 Z465 26),Z5178,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1468,(R (R Z6390 u88 88) u116 116),Z1468,Z1468⟩,⟨(R Z2774 u38 38),(R Z7278 u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3725⟩,⟨⟨Z697,(R (R Z5371 u22 22) u86 86),Z697,Z697⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6714,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z3091,(R (R Z7529 u88 88) u98 98),Z3091,Z3091⟩,(R (R Z3976 u72 72) u76 76)⟩,⟨⟨(R (R Z912 u86 86) u90 90),Z5964,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z2229,(R Z6943 u116 116),Z2229,Z2229⟩,(R u127 Z3263 127),Z4464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4628 u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z940 u20 20),Z5980,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2241,(R (R Z6949 u88 88) u98 98),Z2241,Z2241⟩,(R u63 Z3268 63)⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R (R (R Z4940 u22 22) u76 76) u86 86),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1285 u90 90),(R Z6196 u98 98),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2531 113),(R Z7165 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3517⟩,⟨⟨(R u106 Z503 106),Z5186,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1480,(R Z6412 u98 98),Z1480,Z1480⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7285 u108 108),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3735⟩,⟨⟨Z708,(R (R (R Z5404 u22 22) u86 86) u112 112),Z708,Z708⟩,⟨Z1782,(R Z6726 u108 108),Z1782,Z1782⟩,⟨Z3096,(R (R Z7559 u88 88) u108 108),Z3096,Z3096⟩,(R (R (R Z4058 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z4735 u22 22) u72 72) u76 76) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1017 u88 88),Z6035,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2318,Z6990,Z2318,Z2318⟩,Z3323⟩,⟨⟨Z244,(R (R Z4988 u76 76) u120 120),Z244,Z244⟩,⟨Z1343,(R Z6240 u88 88),Z1343,Z1343⟩,⟨(R u122 (R u113 Z2572 113) 122),(R Z7203 u88 88),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,Z3574⟩,⟨⟨Z569,(R (R Z5260 u20 20) u103 103),Z569,Z569⟩,⟨(R u26 Z1513 26),(R Z6482 u116 116),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2877,(R Z7350 u116 116),Z2877,Z2877⟩,Z3773⟩,⟨⟨(R u15 Z735 15),(R Z5451 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1906 102),Z6777,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z3154 127),(R Z7633 u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4128 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4786 u22 22) u72 72) u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1072 u86 86),Z6088,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2380 106),(R Z7050 u116 116),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3392⟩,⟨⟨(R u15 Z320 15),(R Z5061 u20 20),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1392,Z6286,Z1392,Z1392⟩,⟨(R Z2645 u116 116),Z7225,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3632⟩,⟨⟨(R u15 Z622 15),(R (R Z5315 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6548 u98 98),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u122 (R u106 Z2994 106) 122),(R Z7451 u98 98),(R u122 (R u106 Z2994 106) 122),(R u122 (R u106 Z2994 106) 122)⟩,Z3829⟩,⟨⟨(R u79 Z757 79),(R Z5660 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2083,Z6831,Z2083,Z2083⟩,⟨(R u122 Z3214 122),(R Z7695 u98 98),(R u122 Z3214 122),(R u122 Z3214 122)⟩,(R (R (R Z4282 u22 22) u86 86) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4891 u72 72) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1181,Z6156,Z1181,Z1181⟩,⟨Z2477,Z7107,Z2477,Z2477⟩,Z3460⟩,⟨⟨(R u1 Z415 1),(R (R Z5086 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1438,(R Z6358 u88 88),Z1438,Z1438⟩,⟨(R u113 Z2732 113),(R Z7253 u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3682⟩,⟨⟨Z680,(R (R Z5351 u22 22) u86 86),Z680,Z680⟩,⟨(R Z1656 u88 88),(R Z6656 u108 108),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u127 Z3050 127),(R Z7510 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3877⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5869 u112 112) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u122 (R u106 Z2168 106) 122),(R Z6903 u88 88),(R u122 (R u106 Z2168 106) 122),(R u122 (R u106 Z2168 106) 122)⟩,⟨(R u127 Z3252 127),(R (R Z7759 u98 98) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R (R Z4310 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4680 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z950,(R Z5990 u98 98),Z950,Z950⟩,⟨Z2261,(R Z6955 u88 88),Z2261,Z2261⟩,(R u63 Z3272 63)⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1290 26),Z6210,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u113 Z2535 113),Z7177,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3525⟩,⟨⟨(R u15 Z517 15),(R (R (R Z5196 u20 20) u22 22) u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1495,(R Z6438 u116 116),Z1495,Z1495⟩,⟨Z2806,(R Z7293 u88 88),Z2806,Z2806⟩,Z3756⟩,⟨⟨Z714,(R (R (R Z5408 u22 22) u86 86) u112 112),Z714,Z714⟩,⟨(R Z1789 u36 36),Z6736,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z3122 u108 108) u116 116),Z7584,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4747 u72 72) u76 76) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z6045 u88 88),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2344,Z7007,Z2344,Z2344⟩,Z3327⟩,⟨⟨(R Z269 u38 38),(R (R Z5008 u76 76) u112 112),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1363,Z6248,Z1363,Z1363⟩,⟨(R u49 Z2595 49),(R Z7207 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3589⟩,⟨⟨Z579,(R (R Z5291 u20 20) u103 103),Z579,Z579⟩,⟨Z1530,(R Z6496 u98 98),Z1530,Z1530⟩,⟨(R u49 Z2926 49),(R Z7399 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3795⟩,⟨⟨(R u79 Z743 79),(R Z5461 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z6794 u88 88),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z3166 127),Z7641,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R (R Z4189 u20 20) u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R (R Z4794 u22 22) u72 72) u86 86),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1130,Z6106,Z1130,Z1130⟩,⟨Z2384,(R Z7068 u88 88),Z2384,Z2384⟩,Z3413⟩,⟨⟨Z354,(R Z5068 u20 20),Z354,Z354⟩,⟨(R u26 Z1397 26),(R Z6310 u98 98),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2669 u20 20),Z7234,(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3639⟩,⟨⟨Z643,(R (R (R Z5323 u22 22) u86 86) u112 112),Z643,Z643⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6558 u98 98) u116 116),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u122 (R u106 Z3005 106) 122),(R (R Z7491 u88 88) u98 98),(R u122 (R u106 Z3005 106) 122),(R u122 (R u106 Z3005 106) 122)⟩,Z3854⟩,⟨⟨(R u15 Z761 15),(R Z5739 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2104 u42 42),Z6837,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u122 Z3222 122),(R Z7723 u108 108),(R u122 Z3222 122),(R u122 Z3222 122)⟩,(R (R (R Z4297 u22 22) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4916 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1202,Z6172,Z1202,Z1202⟩,⟨(R u49 Z2510 49),(R Z7115 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3465⟩,⟨⟨(R u65 Z440 65),Z5100,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z6362 u88 88) u98 98),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2743 113),Z7261,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3688⟩,⟨⟨Z689,(R (R Z5361 u22 22) u86 86),Z689,Z689⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6676 u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z3061 127),(R (R Z7519 u88 88) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3881⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5915 u98 98),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2189,(R Z6907 u98 98),Z2189,Z2189⟩,⟨(R u127 Z3256 127),(R Z7764 u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R Z4340 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4712 u112 112) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z964,Z6000,Z964,Z964⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z6966 u108 108),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1296 26),Z6220,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u113 Z2540 113),Z7186,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3545⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5203 u20 20) u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1500,(R Z6454 u98 98),Z1500,Z1500⟩,⟨(R u127 Z2847 127),(R (R Z7310 u88 88) u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3761⟩,⟨⟨Z719,(R (R (R (R Z5412 u22 22) u86 86) u112 112) u120 120),Z719,Z719⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6753,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u63 Z3128 63),(R Z7595 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4763 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1046 u22 22),Z6056,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2351,(R Z7034 u116 116),Z2351,Z2351⟩,Z3353⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z5047 u76 76) u112 112),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1370,Z6260,Z1370,Z1370⟩,⟨(R u49 Z2608 49),(R (R Z7212 u88 88) u116 116),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3613⟩,⟨⟨Z586,(R Z5302 u20 20),Z586,Z586⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z6516 u108 108),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z7409 u88 88),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,Z3810⟩,⟨⟨(R u79 Z747 79),(R Z5496 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z6803 u88 88) u116 116),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z3197,(R Z7650 u98 98),Z3197,Z3197⟩,(R (R Z4254 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4798 u22 22) u72 72) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1153,Z6120,Z1153,Z1153⟩,⟨(R u102 Z2394 102),(R Z7084 u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3434⟩,⟨⟨Z365,(R (R Z5073 u22 22) u86 86),Z365,Z365⟩,⟨Z1404,Z6336,Z1404,Z1404⟩,⟨(R (R Z2673 u20 20) u36 36),Z7239,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3647⟩,⟨⟨(R u79 Z648 79),(R (R Z5340 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1629,Z6580,Z1629,Z1629⟩,⟨(R u63 Z3019 63),(R Z7499 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3863⟩,⟨⟨(R u15 Z765 15),(R Z5748 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u106 Z2110 106),(R Z6876 u108 108),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3237 63),(R (R Z7738 u98 98) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R (R (R Z4301 u22 22) u86 86) u120 120)⟩⟩,⟨⟨⟨Z146,(R (R Z4922 u20 20) u76 76),Z146,Z146⟩,⟨(R u26 Z1236 26),(R Z6180 u88 88),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u49 Z2518 49),(R Z7123 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3491⟩,⟨⟨(R u65 Z452 65),Z5143,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1464,(R Z6380 u88 88),Z1464,Z1464⟩,⟨Z2753,Z7268,Z2753,Z2753⟩,Z3716⟩,⟨⟨Z693,(R (R Z5368 u22 22) u86 86),Z693,Z693⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6696,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z3071,(R (R (R Z7526 u88 88) u98 98) u108 108),Z3071,Z3071⟩,Z3886⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z5960,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2198,(R Z6918 u88 88),Z2198,Z2198⟩,(R u127 Z3260 127),Z4446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4724 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z998,(R Z6018 u116 116),Z998,Z998⟩,⟨Z2304,Z6980,Z2304,Z2304⟩,Z3318⟩,⟨⟨(R u65 Z232 65),(R (R Z4962 u76 76) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u26 Z1310 26) u58 58),Z6228,(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨(R u49 Z2545 49),Z7198,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3563⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5207 u20 20) u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1506 26),Z6472,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2863,(R Z7318 u88 88),Z2863,Z2863⟩,Z3765⟩,⟨⟨Z723,(R (R (R Z5416 u22 22) u86 86) u120 120),Z723,Z723⟩,⟨Z1886,(R Z6761 u116 116),Z1886,Z1886⟩,⟨(R u63 Z3140 63),(R (R Z7624 u108 108) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4773 u20 20) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1064,(R Z6064 u98 98),Z1064,Z1064⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z7043 u98 98),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3373⟩,⟨⟨Z300,(R (R Z5053 u76 76) u112 112),Z300,Z300⟩,⟨Z1382,(R Z6276 u108 108),Z1382,Z1382⟩,⟨(R u113 Z2633 113),(R Z7217 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3617⟩,⟨⟨Z591,(R (R Z5308 u20 20) u112 112),Z591,Z591⟩,⟨Z1553,(R Z6534 u98 98),Z1553,Z1553⟩,⟨(R u113 Z2953 113),Z7432,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3817⟩,⟨⟨(R u79 Z751 79),Z5606,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 (R Z1975 u98 98) 102),(R Z6824 u108 108),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨Z3201,(R Z7688 u98 98),Z3201,Z3201⟩,(R (R Z4266 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4846 u72 72) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1176 u88 88),Z6136,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7091 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3451⟩,⟨⟨Z406,(R (R Z5082 u22 22) u86 86),Z406,Z406⟩,⟨Z1413,(R Z6353 u88 88),Z1413,Z1413⟩,⟨(R u49 Z2707 49),Z7244,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3666⟩,⟨⟨(R u79 Z660 79),(R (R Z5347 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1645,Z6596,Z1645,Z1645⟩,⟨(R u63 Z3031 63),(R Z7504 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3873⟩,⟨⟨(R u79 Z787 79),Z5855,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u106 Z2116 106),Z6889,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3248 127),(R Z7746 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R (R Z4305 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R (R Z4934 u20 20) u76 76) u120 120),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1273,Z6188,Z1273,Z1273⟩,⟨(R u113 Z2527 113),(R (R Z7134 u98 98) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3500⟩,⟨⟨(R u26 Z471 26),(R Z5179 u112 112),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1470,(R Z6393 u88 88),Z1470,Z1470⟩,⟨(R Z2775 u22 22),(R Z7280 u116 116),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3726⟩,⟨⟨Z702,(R (R Z5372 u22 22) u86 86),Z702,Z702⟩,⟨(R (R Z1735 u36 36) u38 38),Z6716,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z3092 u58 58),(R (R Z7534 u88 88) u108 108),(R Z3092 u58 58),(R Z3092 u58 58)⟩,(R (R (R Z3986 u22 22) u72 72) u86 86)⟩,⟨⟨(R Z913 u86 86),Z5966,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z2236 u108 108),Z6944,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3264,(R Z4500 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4636 u103 103) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z941 u20 20),Z5984,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2248,(R Z6950 u88 88),Z2248,Z2248⟩,(R u63 Z3269 63)⟩,⟨⟨Z194,(R (R (R Z4941 u22 22) u76 76) u86 86),Z194,Z194⟩,⟨(R Z1286 u90 90),Z6198,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2532 113),(R Z7167 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3519⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5188 u112 112),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1481,Z6416,Z1481,Z1481⟩,⟨(R u102 Z2787 102),(R Z7287 u116 116),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3739⟩,⟨⟨Z709,(R (R (R Z5405 u22 22) u86 86) u120 120),Z709,Z709⟩,⟨Z1783,Z6729,Z1783,Z1783⟩,⟨(R Z3097 u58 58),(R (R Z7564 u88 88) u116 116),(R Z3097 u58 58),(R Z3097 u58 58)⟩,(R (R (R Z4059 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4740 u72 72) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1018 u88 88) u116 116),Z6036,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2319,(R (R Z6998 u98 98) u116 116),Z2319,Z2319⟩,Z3324⟩,⟨⟨Z247,(R Z4989 u76 76),Z247,Z247⟩,⟨Z1355,Z6242,Z1355,Z1355⟩,⟨(R u113 Z2574 113),(R Z7204 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3575⟩,⟨⟨Z574,(R (R Z5264 u20 20) u112 112),Z574,Z574⟩,⟨Z1516,(R Z6484 u116 116),Z1516,Z1516⟩,⟨(R Z2880 u40 40),Z7351,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3774⟩,⟨⟨(R u15 Z737 15),(R Z5456 u103 103),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1907 102),(R Z6783 u98 98),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z3162 127),(R Z7638 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4160 u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4787 u22 22) u72 72) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1074 u86 86),(R Z6092 u116 116),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2381 106),Z7051,(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3395⟩,⟨⟨(R u79 Z340 79),(R Z5062 u20 20),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1393,Z6288,Z1393,Z1393⟩,⟨Z2652,Z7227,Z2652,Z2652⟩,Z3633⟩,⟨⟨(R u15 Z630 15),(R (R Z5316 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6550 u98 98) u108 108),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u122 (R u106 Z2997 106) 122),(R Z7486 u116 116),(R u122 (R u106 Z2997 106) 122),(R u122 (R u106 Z2997 106) 122)⟩,Z3830⟩,⟨⟨Z758,Z5662,Z758,Z758⟩,⟨Z2095,(R Z6834 u108 108),Z2095,Z2095⟩,⟨(R u122 Z3216 122),(R Z7702 u116 116),(R u122 Z3216 122),(R u122 Z3216 122)⟩,(R (R (R Z4284 u22 22) u86 86) u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4904 u20 20) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1190,(R Z6160 u116 116),Z1190,Z1190⟩,⟨(R Z2478 u40 40),(R Z7108 u98 98),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3462⟩,⟨⟨(R u1 Z423 1),(R (R Z5087 u22 22) u86 86),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z6359 u88 88),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2733 113),(R (R Z7254 u98 98) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3683⟩,⟨⟨Z682,(R (R Z5352 u22 22) u86 86),Z682,Z682⟩,⟨(R Z1657 u88 88),Z6660,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 Z3051 127),(R (R Z7512 u88 88) u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3878⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5874,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u122 (R u106 Z2172 106) 122),Z6904,(R u122 (R u106 Z2172 106) 122),(R u122 (R u106 Z2172 106) 122)⟩,⟨(R u127 Z3253 127),(R (R (R Z7760 u98 98) u108 108) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R (R Z4312 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4686,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z951,(R Z5992 u98 98),Z951,Z951⟩,⟨(R (R Z2263 u36 36) u42 42),(R (R Z6956 u88 88) u116 116),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u1 Z211 1),(R (R (R (R Z4948 u22 22) u76 76) u86 86) u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u26 Z1291 26),Z6212,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u113 Z2536 113),(R Z7183 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3536⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5197 u20 20) u22 22) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1496,(R Z6440 u116 116),Z1496,Z1496⟩,⟨(R u63 Z2814 63),(R Z7307 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3758⟩,⟨⟨Z715,(R (R (R Z5409 u22 22) u86 86) u120 120),Z715,Z715⟩,⟨(R u100 Z1799 100),Z6737,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z3124,(R Z7585 u116 116),Z3124,Z3124⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4750 u72 72) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R Z6046 u88 88),Z1023,Z1023⟩,⟨Z2345,(R Z7027 u108 108),Z2345,Z2345⟩,Z3328⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z5010 u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1364,Z6250,Z1364,Z1364⟩,⟨(R u49 Z2596 49),(R Z7209 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3593⟩,⟨⟨Z580,(R Z5298 u20 20),Z580,Z580⟩,⟨Z1536,Z6500,Z1536,Z1536⟩,⟨(R u49 Z2927 49),(R Z7400 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3797⟩,⟨⟨(R u79 Z744 79),Z5462,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6795 u88 88),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z3177,(R (R Z7647 u98 98) u108 108),Z3177,Z3177⟩,(R (R (R Z4190 u20 20) u22 22) u86 86)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z4795 u22 22) u72 72) u86 86) u112 112),Z88,Z88⟩,⟨Z1132,Z6108,Z1132,Z1132⟩,⟨(R u106 (R u102 Z2391 102) 106),Z7071,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,Z3420⟩,⟨⟨Z356,(R (R Z5069 u20 20) u112 112),Z356,Z356⟩,⟨(R u26 Z1398 26),(R Z6312 u98 98),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z7235 u116 116),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3641⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5324 u22 22) u86 86) u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1606,(R (R Z6560 u98 98) u116 116),Z1606,Z1606⟩,⟨(R u122 (R u106 Z3008 106) 122),(R (R Z7496 u88 88) u108 108),(R u122 (R u106 Z3008 106) 122),(R u122 (R u106 Z3008 106) 122)⟩,Z3858⟩,⟨⟨(R u15 Z762 15),(R Z5740 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2105 u42 42),(R (R Z6845 u98 98) u116 116),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3223,(R Z7725 u108 108),Z3223,Z3223⟩,(R (R (R Z4298 u22 22) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4917 u76 76) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1203 u20 20) u22 22),Z6176,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u49 Z2512 49),Z7116,(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3467⟩,⟨⟨(R u65 Z441 65),Z5127,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z6364 u88 88) u98 98),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2744 113),(R Z7262 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3697⟩,⟨⟨Z690,(R (R Z5362 u22 22) u86 86),Z690,Z690⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6680 u108 108) u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z3062 127),(R (R Z7522 u88 88) u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3883⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5938,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2191,(R Z6912 u108 108),Z2191,Z2191⟩,⟨(R u127 Z3257 127),(R (R Z7766 u98 98) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4356 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4714 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z966,Z6008,Z966,Z966⟩,⟨Z2295,(R Z6972 u98 98),Z2295,Z2295⟩,(R u127 Z3297 127)⟩,⟨⟨(R u65 Z225 65),(R Z4955 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1299 26),(R Z6222 u116 116),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2541,Z7189,Z2541,Z2541⟩,Z3546⟩,⟨⟨(R u79 Z550 79),(R (R (R (R Z5204 u20 20) u22 22) u86 86) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1501 26),(R Z6456 u98 98),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u127 Z2850 127),(R Z7311 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3762⟩,⟨⟨Z720,(R (R (R Z5413 u22 22) u86 86) u112 112),Z720,Z720⟩,⟨(R (R (R u100 (R Z1868 u98 98) 100) u108 108) u116 116),(R Z6754 u98 98),(R (R (R u100 (R Z1868 u98 98) 100) u108 108) u116 116),(R (R (R u100 (R Z1868 u98 98) 100) u108 108) u116 116)⟩,⟨(R u63 Z3136 63),(R Z7607 u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R (R Z4108 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4764 u72 72) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1048 u22 22),Z6058,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2352,(R Z7039 u88 88),Z2352,Z2352⟩,Z3357⟩,⟨⟨(R u102 Z282 102),(R Z5050 u76 76),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1371,Z6262,Z1371,Z1371⟩,⟨(R u49 Z2609 49),(R Z7213 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3614⟩,⟨⟨Z587,(R (R Z5303 u20 20) u112 112),Z587,Z587⟩,⟨(R Z1549 u90 90),Z6517,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z7412,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,Z3811⟩,⟨⟨(R u79 Z748 79),Z5497,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6804 u88 88),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R Z3198 u58 58),(R Z7655 u108 108),(R Z3198 u58 58),(R Z3198 u58 58)⟩,(R (R Z4256 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4801 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1154,Z6128,Z1154,Z1154⟩,⟨Z2401,(R (R Z7085 u88 88) u98 98),Z2401,Z2401⟩,Z3436⟩,⟨⟨(R Z375 u40 40),(R (R Z5075 u22 22) u86 86),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u26 Z1406 26),(R Z6340 u116 116),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2700,Z7240,Z2700,Z2700⟩,Z3649⟩,⟨⟨(R u79 Z656 79),(R (R Z5341 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1630,(R Z6584 u108 108),Z1630,Z1630⟩,⟨(R u63 Z3024 63),(R Z7501 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3864⟩,⟨⟨(R u15 Z766 15),(R Z5751 u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u106 Z2112 106),(R Z6881 u116 116),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3238 63),(R Z7739 u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R (R (R Z4302 u22 22) u86 86) u120 120)⟩⟩,⟨⟨⟨Z152,(R (R Z4931 u20 20) u76 76),Z152,Z152⟩,⟨(R u26 Z1239 26),Z6182,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u49 Z2524 49),(R Z7125 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3495⟩,⟨⟨Z455,(R Z5145 u120 120),Z455,Z455⟩,⟨Z1465,(R (R Z6384 u88 88) u108 108),Z1465,Z1465⟩,⟨Z2755,(R Z7269 u116 116),Z2755,Z2755⟩,Z3719⟩,⟨⟨Z694,(R (R (R Z5369 u22 22) u86 86) u112 112),Z694,Z694⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6702 u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z3079,(R (R Z7527 u88 88) u98 98),Z3079,Z3079⟩,(R Z3907 u20 20)⟩,⟨⟨Z906,Z5962,Z906,Z906⟩,⟨Z2212,(R Z6929 u116 116),Z2212,Z2212⟩,(R u127 Z3261 127),(R Z4456 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4732,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z999,(R Z6020 u116 116),Z999,Z999⟩,⟨Z2305,(R Z6982 u98 98),Z2305,Z2305⟩,Z3319⟩,⟨⟨(R u65 Z233 65),(R (R Z4963 u76 76) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u26 Z1311 26) u58 58),Z6234,(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨(R u49 Z2547 49),(R Z7199 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3564⟩,⟨⟨(R u79 Z557 79),(R (R Z5218 u20 20) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1507 26),(R Z6474 u108 108),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2866,Z7321,Z2866,Z2866⟩,Z3767⟩,⟨⟨(R u15 Z731 15),(R (R Z5417 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1894 u38 38),Z6762,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z3151 127),(R Z7625 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R Z4125 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4780 u20 20) u72 72) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1065,Z6068,Z1065,Z1065⟩,⟨(R (R Z2373 u38 38) u42 42),Z7045,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,Z3375⟩,⟨⟨(R u15 Z305 15),(R (R Z5054 u76 76) u120 120),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1388,Z6280,Z1388,Z1388⟩,⟨(R u113 Z2634 113),(R Z7222 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3618⟩,⟨⟨Z618,(R (R Z5309 u20 20) u112 112),Z618,Z618⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6536 u98 98),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2956 113),Z7436,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3823⟩,⟨⟨(R u79 Z752 79),Z5641,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1989,(R Z6826 u116 116),Z1989,Z1989⟩,⟨(R Z3203 u58 58),(R Z7691 u98 98),(R Z3203 u58 58),(R Z3203 u58 58)⟩,(R (R Z4268 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4853 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1177 u88 88),Z6140,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7092 u88 88) u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3452⟩,⟨⟨(R u1 Z408 1),(R (R Z5083 u22 22) u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1425,(R Z6354 u88 88),Z1425,Z1425⟩,⟨(R u49 Z2719 49),(R Z7245 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3668⟩,⟨⟨Z671,(R (R (R Z5348 u22 22) u86 86) u112 112),Z671,Z671⟩,⟨(R Z1653 u88 88),(R Z6612 u108 108),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u63 Z3037 63),(R (R Z7507 u88 88) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3874⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),Z5856,(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨Z2121,Z6890,Z2121,Z2121⟩,⟨(R u127 Z3249 127),(R (R Z7754 u98 98) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R (R Z4306 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z4935 u20 20) u76 76),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1274,Z6190,Z1274,Z1274⟩,⟨(R u113 Z2528 113),(R Z7135 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3501⟩,⟨⟨(R u26 Z473 26),Z5182,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1471,Z6404,Z1471,Z1471⟩,⟨(R (R Z2776 u22 22) u38 38),Z7281,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3729⟩,⟨⟨Z703,(R (R (R (R Z5393 u22 22) u86 86) u103 103) u112 112),Z703,Z703⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z6717 u88 88),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z3093 u58 58),(R Z7537 u88 88),(R Z3093 u58 58),(R Z3093 u58 58)⟩,(R (R (R Z3988 u22 22) u72 72) u86 86)⟩,⟨⟨(R Z914 u90 90),Z5968,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z2237 u108 108),(R Z6946 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3265 63),Z4508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4644 u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z948,Z5986,Z948,Z948⟩,⟨Z2249,(R Z6953 u88 88),Z2249,Z2249⟩,(R u63 Z3270 63)⟩,⟨⟨(R u1 Z199 1),(R (R (R (R Z4944 u22 22) u76 76) u86 86) u103 103),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1287,Z6200,Z1287,Z1287⟩,⟨(R u113 Z2533 113),Z7168,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3521⟩,⟨⟨Z512,(R (R (R Z5193 u20 20) u22 22) u86 86),Z512,Z512⟩,⟨Z1491,(R Z6432 u108 108),Z1491,Z1491⟩,⟨(R u102 Z2796 102),Z7288,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3746⟩,⟨⟨Z711,(R (R Z5406 u22 22) u86 86),Z711,Z711⟩,⟨(R Z1786 u36 36),Z6731,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u122 Z3101 122),(R Z7573 u108 108),(R u122 Z3101 122),(R u122 Z3101 122)⟩,(R (R (R Z4060 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4745 u72 72) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1019 u88 88) u116 116),Z6038,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2342,(R Z6999 u98 98),Z2342,Z2342⟩,Z3325⟩,⟨⟨Z249,(R Z5000 u76 76),Z249,Z249⟩,⟨Z1356,Z6244,Z1356,Z1356⟩,⟨(R u122 (R u113 Z2576 113) 122),(R (R Z7205 u88 88) u98 98),(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,Z3578⟩,⟨⟨Z576,(R Z5267 u20 20),Z576,Z576⟩,⟨(R u26 Z1519 26),Z6488,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R Z2883 u40 40),(R (R Z7359 u98 98) u116 116),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3793⟩,⟨⟨(R u15 Z741 15),Z5458,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1923 u103 103),(R Z6790 u116 116),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u127 Z3163 127),Z7639,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4176 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4788 u22 22) u72 72) u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1075,Z6102,Z1075,Z1075⟩,⟨(R u102 Z2382 102),(R Z7054 u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3397⟩,⟨⟨(R u79 Z343 79),(R (R Z5065 u20 20) u103 103),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1394,Z6300,Z1394,Z1394⟩,⟨Z2658,Z7229,Z2658,Z2658⟩,Z3635⟩,⟨⟨(R u15 Z632 15),(R (R (R Z5319 u22 22) u86 86) u103 103),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6552 u98 98) u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u122 Z3002 122),(R Z7489 u88 88),(R u122 Z3002 122),(R u122 Z3002 122)⟩,Z3831⟩,⟨⟨(R u15 Z759 15),(R Z5685 u103 103),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2096,Z6835,Z2096,Z2096⟩,⟨(R u122 Z3220 122),Z7703,(R u122 Z3220 122),(R u122 Z3220 122)⟩,(R (R Z4292 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1191,Z6164,Z1191,Z1191⟩,⟨(R Z2479 u40 40),Z7109,(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3463⟩,⟨⟨(R u1 Z426 1),Z5091,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1442 u90 90),(R Z6360 u88 88),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2738 113),(R Z7255 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3684⟩,⟨⟨Z684,(R (R (R Z5359 u22 22) u86 86) u112 112),Z684,Z684⟩,⟨Z1659,(R Z6664 u116 116),Z1659,Z1659⟩,⟨(R u127 Z3056 127),(R (R Z7517 u88 88) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3879⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5890,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u122 (R u106 Z2181 106) 122),Z6905,(R u122 (R u106 Z2181 106) 122),(R u122 (R u106 Z2181 106) 122)⟩,⟨(R u127 Z3254 127),(R (R Z7761 u98 98) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4696 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z960,Z5994,Z960,Z960⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6957 u88 88),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u1 Z212 1),(R (R (R (R Z4949 u22 22) u76 76) u86 86) u120 120),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u26 Z1293 26),(R Z6214 u108 108),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u113 Z2537 113),Z7184,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3542⟩,⟨⟨(R u15 Z519 15),(R (R (R (R Z5200 u20 20) u22 22) u86 86) u103 103),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1497,Z6444,Z1497,Z1497⟩,⟨(R u63 Z2815 63),(R Z7308 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3759⟩,⟨⟨Z717,(R (R Z5410 u22 22) u86 86),Z717,Z717⟩,⟨(R u100 Z1800 100),(R Z6738 u98 98),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u63 Z3125 63),(R (R Z7592 u98 98) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4078 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4751 u20 20) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1038,(R Z6048 u88 88),Z1038,Z1038⟩,⟨Z2347,(R Z7029 u108 108),Z2347,Z2347⟩,Z3351⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z5042 u76 76),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1366,Z6252,Z1366,Z1366⟩,⟨(R u49 Z2597 49),(R (R Z7210 u88 88) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3595⟩,⟨⟨Z581,(R (R Z5299 u20 20) u112 112),Z581,Z581⟩,⟨Z1542,Z6504,Z1542,Z1542⟩,⟨(R u49 Z2932 49),(R (R Z7401 u88 88) u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3799⟩,⟨⟨(R u79 Z745 79),(R Z5486 u103 103),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1958 102),(R (R Z6796 u88 88) u98 98),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z3185,(R Z7648 u98 98),Z3185,Z3185⟩,(R (R (R Z4191 u20 20) u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R (R Z4796 u22 22) u72 72) u86 86) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1141,Z6112,Z1141,Z1141⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z7082 u88 88),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,Z3432⟩,⟨⟨Z359,(R (R Z5070 u20 20) u120 120),Z359,Z359⟩,⟨Z1400,Z6320,Z1400,Z1400⟩,⟨(R (R Z2671 u20 20) u36 36),Z7236,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3642⟩,⟨⟨(R u79 Z646 79),(R (R Z5325 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1617,(R Z6562 u98 98),Z1617,Z1617⟩,⟨(R u122 (R Z3013 u90 90) 122),(R Z7497 u88 88),(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩,Z3860⟩,⟨⟨(R u15 Z763 15),Z5741,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2107 u42 42),(R Z6846 u98 98),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3227,(R Z7727 u116 116),Z3227,Z3227⟩,(R (R (R Z4299 u22 22) u86 86) u112 112)⟩⟩,⟨⟨⟨Z139,(R Z4920 u76 76),Z139,Z139⟩,⟨(R (R Z1204 u20 20) u22 22),(R Z6177 u88 88),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨(R u49 Z2514 49),(R Z7118 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3488⟩,⟨⟨(R u65 Z446 65),(R Z5135 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1447,(R Z6368 u88 88),Z1447,Z1447⟩,⟨(R u113 Z2745 113),Z7263,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3699⟩,⟨⟨Z691,(R (R (R Z5365 u22 22) u86 86) u103 103),Z691,Z691⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6684 u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z3063 127),(R (R Z7523 u88 88) u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3884⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5942 u116 116),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2193,(R Z6914 u116 116),Z2193,Z2193⟩,(R u127 Z3258 127),Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4716 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z967,(R Z6012 u108 108),Z967,Z967⟩,⟨Z2300,(R Z6977 u108 108),Z2300,Z2300⟩,(R (R Z3316 u112 112) u120 120)⟩,⟨⟨(R u65 Z226 65),(R (R Z4958 u76 76) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1302 26),(R Z6224 u116 116),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u49 Z2542 49),Z7191,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3547⟩,⟨⟨(R u79 Z551 79),(R (R (R (R Z5205 u20 20) u22 22) u86 86) u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1503,Z6460,Z1503,Z1503⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z7315 u88 88) u108 108),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3763⟩,⟨⟨Z721,(R (R (R Z5414 u22 22) u86 86) u112 112),Z721,Z721⟩,⟨Z1871,(R Z6759 u108 108),Z1871,Z1871⟩,⟨(R u63 Z3137 63),(R Z7618 u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R (R Z4112 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4767 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1049,Z6060,Z1049,Z1049⟩,⟨Z2358,Z7041,Z2358,Z2358⟩,Z3359⟩,⟨⟨(R u102 Z291 102),(R (R (R Z5051 u76 76) u112 112) u120 120),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1375,Z6264,Z1375,Z1375⟩,⟨(R u49 Z2610 49),Z7215,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3615⟩,⟨⟨Z588,(R Z5306 u20 20),Z588,Z588⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z6522 u116 116),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z7413 u98 98),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,Z3813⟩,⟨⟨(R u79 Z749 79),(R Z5504 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z6808 u98 98),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R Z3199 u58 58),(R (R Z7679 u108 108) u116 116),(R Z3199 u58 58),(R Z3199 u58 58)⟩,(R (R Z4262 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4807 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1168,(R Z6130 u98 98),Z1168,Z1168⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7087 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3437⟩,⟨⟨(R Z377 u40 40),(R (R Z5077 u22 22) u86 86),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u26 Z1407 26),Z6344,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u49 Z2705 49),Z7242,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3661⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5344 u22 22) u86 86) u103 103),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1631,Z6588,Z1631,Z1631⟩,⟨(R u63 Z3025 63),(R (R Z7502 u88 88) u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3866⟩,⟨⟨(R u15 Z767 15),(R (R Z5828 u103 103) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u106 Z2113 106),Z6884,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3241 63),(R (R Z7743 u98 98) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R (R (R Z4303 u22 22) u86 86) u120 120)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4932 u20 20) u76 76),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1248,Z6184,Z1248,Z1248⟩,⟨(R u113 Z2525 113),Z7126,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3496⟩,⟨⟨Z459,Z5147,Z459,Z459⟩,⟨Z1466,(R Z6388 u88 88),Z1466,Z1466⟩,⟨Z2764,Z7270,Z2764,Z2764⟩,Z3724⟩,⟨⟨Z695,(R (R (R Z5370 u22 22) u86 86) u120 120),Z695,Z695⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z6704 u116 116),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z3088,(R (R (R Z7528 u88 88) u98 98) u116 116),Z3088,Z3088⟩,(R (R Z3910 u22 22) u86 86)⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z5963,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z2214,Z6930,Z2214,Z2214⟩,(R u127 Z3262 127),Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4733 u72 72) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1004,Z6032,Z1004,Z1004⟩,⟨Z2313,(R Z6987 u108 108),Z2313,Z2313⟩,Z3320⟩,⟨⟨(R u65 Z237 65),(R Z4964 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u26 Z1314 26) u58 58),Z6236,(R (R u26 Z1314 26) u58 58),(R (R u26 Z1314 26) u58 58)⟩,⟨(R u49 Z2548 49),Z7200,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3566⟩,⟨⟨(R Z562 u76 76),(R Z5245 u20 20),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1510,(R Z6476 u108 108),Z1510,Z1510⟩,⟨Z2870,(R Z7338 u108 108),Z2870,Z2870⟩,Z3769⟩,⟨⟨(R u15 Z732 15),Z5432,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1896 u38 38),(R Z6765 u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3152 127),(R Z7627 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4126 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4783 u20 20) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1070 u86 86),Z6080,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z7048 u108 108),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,Z3378⟩,⟨⟨(R u15 Z308 15),(R (R (R Z5057 u20 20) u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1389,(R Z6282 u116 116),Z1389,Z1389⟩,⟨(R u113 Z2635 113),Z7223,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3619⟩,⟨⟨(R u15 Z619 15),(R (R Z5311 u20 20) u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6538 u98 98),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2958 113),(R Z7445 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3826⟩,⟨⟨(R u79 Z753 79),(R Z5648 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2001 u40 40),Z6827,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u122 Z3208 122),(R (R Z7692 u98 98) u108 108),(R u122 Z3208 122),(R u122 Z3208 122)⟩,(R (R Z4270 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4855 u72 72) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1179 u88 88),Z6148,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7093 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3454⟩,⟨⟨(R u1 Z411 1),(R (R (R Z5084 u22 22) u86 86) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1427,(R Z6355 u88 88),Z1427,Z1427⟩,⟨(R u113 Z2727 113),Z7246,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3670⟩,⟨⟨Z676,(R (R (R Z5349 u22 22) u86 86) u120 120),Z676,Z676⟩,⟨(R Z1654 u88 88),Z6616,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u127 Z3045 127),(R Z7508 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3875⟩,⟨⟨Z811,(R (R Z5857 u112 112) u120 120),Z811,Z811⟩,⟨Z2122,(R Z6891 u98 98),Z2122,Z2122⟩,⟨(R u127 Z3250 127),(R (R Z7756 u98 98) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R (R Z4307 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z1282 u90 90),Z6192,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u113 Z2529 113),(R Z7163 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3505⟩,⟨⟨(R Z481 u42 42),(R Z5183 u112 112),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1478,Z6408,Z1478,Z1478⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7283 u108 108),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3732⟩,⟨⟨Z705,(R (R (R (R Z5394 u22 22) u86 86) u103 103) u120 120),Z705,Z705⟩,⟨(R (R Z1737 u38 38) u42 42),Z6720,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z3094 u58 58),(R Z7555 u88 88),(R Z3094 u58 58),(R Z3094 u58 58)⟩,(R Z4052 u76 76)⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5974 u88 88),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z2238 u108 108),(R Z6947 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3266 63),Z4530⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24524 ok24524)
