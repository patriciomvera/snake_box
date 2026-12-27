import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s31402 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391821) (lf 57349) (lf 57349)) (node (lf 10773348927598900822020) (lf 8855337974269622157364) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 121509793849485) (lf 9002956940865608237068) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 115461874925636) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 3342709) (lf 13624500363) (lf 13624500363)) (node (lf 33538661834773) (lf 1117004865827668044) (lf 33538661834773) (lf 33538661834773)) (node (lf 1761367) (lf 1062942977795899428) (lf 1761367) (lf 1761367)) (node (lf 8121147507) (lf 1098993765584797778) (lf 8121147507) (lf 8121147507))) (node (node (lf 1220629) (lf 864776895999770652) (lf 1220629) (lf 1220629)) (node (lf 33539064504349) (lf 852063) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555817045) (lf 111062083518506) (lf 53332555817045) (lf 53332555817045)) (lf 1153058959936684220)) (node (node (lf 85837127663781805736230924) (lf 109964048269376) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127008023060679) (lf 14764703752) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315726437) (lf 909834881834975288) (lf 7315726437) (lf 7315726437)) (lf 3195157))) (node (node (node (lf 1204363) (lf 3424599) (lf 1204363) (lf 1204363)) (node (lf 102266259726474) (lf 9150485880549023481910) (lf 102266259726474) (lf 102266259726474)) (node (lf 12322920488879339913230) (lf 93468420816916) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1974385) (lf 8707854102468317904964) (lf 1974385) (lf 1974385))) (node (node (lf 112710479126669) (lf 12885426211) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915996995733) (lf 1117012562409111636) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798002144061571270) (lf 118753161838628) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 66528440393833)) (node (node (lf 1237015) (lf 963856087936303132) (lf 1237015) (lf 1237015)) (node (lf 516151) (lf 945837291111350280) (lf 516151) (lf 516151)) (node (lf 15101305051) (lf 945853783786061874) (lf 15101305051) (lf 15101305051)) (lf 2056383)) (node (node (lf 8117414157133615939732) (lf 136352864600136) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 57730333745221) (lf 666609717644263436) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986815079) (lf 14496235576) (lf 7986815079) (lf 7986815079)) (lf 3260709))) (node (node (node (lf 13221601413) (lf 3440993) (lf 13221601413) (lf 13221601413)) (node (lf 131403384971407) (lf 918839882737614912) (lf 131403384971407) (lf 131403384971407)) (node (lf 102158438020455122562727954) (lf 9002857866071852417044) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255332435) (lf 1062958370959196230) (lf 8255332435) (lf 8255332435))) (node (node (lf 13892722831) (lf 123154966773776) (lf 13892722831) (lf 13892722831)) (node (lf 1107989974220161174) (lf 9396019212) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 103972048137830297584173128) (lf 1062957271447273508) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 1153058410315284696)) (node (node (lf 118757994446996) (lf 117659421818926) (lf 118757994446996) (lf 118757994446996)) (node (lf 581699) (lf 891810587452260360) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 7969876243231931924530) (lf 1843297) (lf 1843297)) (lf 2105537)) (node (node (lf 1564833) (lf 16107044948) (lf 1564833) (lf 1564833)) (node (lf 99740291233316286277107722) (lf 9395699724) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1925227) (lf 107764756545596) (lf 1925227) (lf 1925227)) (lf 3424567))) (node (node (node (lf 1188989884648439812) (lf 3244397) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 133602945179827) (lf 9150503904843137646664) (lf 133602945179827) (lf 133602945179827)) (node (lf 51132995624981) (lf 118757188632596) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528305913909) (lf 134154512400466) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 87970662170764) (lf 102265050841116) (lf 87970662170764) (lf 87970662170764)) (node (lf 103916399648939) (lf 120952655151160) (lf 103916399648939) (lf 103916399648939)) (node (lf 104575551798932480008470554) (lf 990910671452045348) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 16846332093)) (node (node (lf 14698373275) (lf 105565330604086) (lf 14698373275) (lf 14698373275)) (node (lf 125907840311429) (lf 13153894408) (lf 125907840311429) (lf 125907840311429)) (node (lf 876647) (lf 11946229810) (lf 876647) (lf 876647)) (lf 3211529)) (node (node (lf 1319069) (lf 9150593962542034059310) (lf 1319069) (lf 1319069)) (node (lf 1679437) (lf 7748524300655548481548) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 129754989428796) (lf 1941613) (lf 1941613)) (lf 3227973)))) (node (node (node (node (lf 90119) (lf 3490127) (lf 90119) (lf 90119)) (node (lf 1499271) (lf 927840484922605620) (lf 1499271) (lf 1499271)) (node (lf 130305886822541) (lf 8707854071681992327180) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584210991) (lf 129755526299716) (lf 7584210991) (lf 7584210991))) (node (node (lf 42332338626571) (lf 3539321) (lf 42332338626571) (lf 42332338626571)) (node (lf 64324987412501) (lf 963883575726997582) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038939215151174) (lf 909824986230177828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 1062968266563846232) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981059645553156114) (lf 900805693018800156) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 106115557187765) (lf 16375513183) (lf 106115557187765) (lf 106115557187765)) (node (lf 51133398294557) (lf 118758665027626) (lf 51133398294557) (lf 51133398294557)) (lf 1056879)) (node (node (lf 103914386186381) (lf 117660629778496) (lf 103914386186381) (lf 103914386186381)) (node (lf 8486466157489772093634) (lf 990907372917112840) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7852630117) (lf 990899676335603768) (lf 7852630117) (lf 7852630117)) (lf 3375389))) (node (node (node (lf 1089541) (lf 3293529) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 1116992771199762486) (lf 1433647) (lf 1433647)) (node (lf 131405532684431) (lf 97866467393556) (lf 131405532684431) (lf 131405532684431)) (node (lf 1657386792662171752) (lf 9003074065242245660740) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 918813498284261508) (lf 109956800512035) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103366241173652) (lf 9150593984532266614870) (lf 103366241173652) (lf 103366241173652)) (node (lf 9076798001593970114710) (lf 134148203675684) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 66528306077785)) (node (node (lf 1237127) (lf 8043744272225569259548) (lf 1237127) (lf 1237127)) (node (lf 1564855) (lf 97859890610184) (lf 1564855) (lf 1564855)) (node (lf 15101305037) (lf 1062947375842525234) (lf 15101305037) (lf 15101305037)) (lf 1958079)) (node (node (lf 270363) (lf 119860458373196) (lf 270363) (lf 270363)) (node (lf 12101460469257547055112) (lf 882782497342259212) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16577781959) (lf 16375513144) (lf 16577781959) (lf 16577781959)) (lf 3244331))) (node (node (node (lf 1006706695) (lf 3539297) (lf 1006706695) (lf 1006706695)) (node (lf 1974447) (lf 1008911876090396736) (lf 1974447) (lf 1974447)) (node (lf 133605092909203) (lf 7969876226739257507860) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577896691) (lf 13556842570) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706439) (lf 810727103401459728) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023605) (lf 990873288258060308) (lf 66524816023605) (lf 66524816023605)) (node (lf 136904298930391) (lf 1062958370958917668) (lf 136904298930391) (lf 136904298930391)) (lf 8255135803)) (node (node (lf 1269787) (lf 102266661453876) (lf 1269787) (lf 1269787)) (node (lf 1630403) (lf 103358120001544) (lf 1630403) (lf 1630403)) (node (lf 12987084341976450695200) (lf 7453376416366379712562) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 17248952545)) (node (node (lf 1826971) (lf 136353804124246) (lf 1826971) (lf 1826971)) (node (lf 113813212455051) (lf 1062926485121597452) (lf 113813212455051) (lf 113813212455051)) (node (lf 8255266891) (lf 882808888037507132) (lf 8255266891) (lf 8255266891)) (lf 3359035))) (node (node (node (lf 2885787659) (lf 3285391) (lf 2885787659) (lf 2885787659)) (node (lf 133603213598867) (lf 1080973869248577608) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133264076869) (lf 134150351650836) (lf 51133264076869) (lf 51133264076869)) (node (lf 112434528969722038816768052) (lf 134154915053656) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5570207763) (lf 113260167282716) (lf 5570207763) (lf 5570207763)) (node (lf 138001394393259) (lf 13154115652) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003542139091) (lf 1098999263142838308) (lf 138003542139091) (lf 138003542139091)) (lf 17248985325)) (node (node (lf 33537051025429) (lf 123157516910646) (lf 33537051025429) (lf 33537051025429)) (node (lf 1026930679425286276) (lf 107759119400968) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892581) (lf 8117513246216660074546) (lf 1892581) (lf 1892581)) (lf 3326217)) (node (node (lf 1319057) (lf 7379562419573154644020) (lf 1319057) (lf 1319057)) (node (lf 59929625469003) (lf 7969903243938975268876) (lf 59929625469003) (lf 59929625469003)) (node (lf 13429734148749317144652) (lf 8117540273311982485564) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3162439)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227987) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 1080962874132299828) (lf 1400875) (lf 1400875)) (node (lf 1062962225558880396) (lf 846758097832935444) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194319) (lf 945863680867319876) (lf 16175194319) (lf 16175194319))) (node (node (lf 81000833945388945089052676) (lf 3359103) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339638464533) (lf 8265123242996786741326) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748167) (lf 990889780730806308) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130743) (lf 1099008059235991656) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312403) (lf 918820091528314908) (lf 10537312403) (lf 10537312403)) (node (lf 12685107357) (lf 9395339272) (lf 12685107357) (lf 12685107357)) (node (lf 53332555702301) (lf 134151828045866) (lf 53332555702301) (lf 53332555702301)) (lf 909407)) (node (node (lf 103914654638221) (lf 136352327729216) (lf 103914654638221) (lf 103914654638221)) (node (lf 8486466157489704943750) (lf 1098997064119549960) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852564517) (lf 13288128568) (lf 7852564517) (lf 7852564517)) (lf 3522845))) (node (node (node (lf 4630585349) (lf 3178845) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594852366) (lf 8265105217603160948794) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071978770998018190) (lf 882786895388934164) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194349) (lf 120959567364166) (lf 16175194349) (lf 16175194349))) (node (node (lf 1171471) (lf 95667175669776) (lf 1171471) (lf 1171471)) (node (lf 134153036538004) (lf 81370235961352) (lf 134153036538004) (lf 134153036538004)) (node (lf 66526426882133) (lf 103361072824356) (lf 66526426882133) (lf 66526426882133)) (lf 66527500640313)) (node (node (lf 14429642899) (lf 9150593952646429409308) (lf 14429642899) (lf 14429642899)) (node (lf 11806492703664705601592) (lf 120952453365768) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 794719) (lf 7969840214434912895026) (lf 794719) (lf 794719)) (lf 8658034785)) (node (node (lf 221207) (lf 13825114190) (lf 221207) (lf 221207)) (node (lf 118760746303684) (lf 1062926485121433612) (lf 118760746303684) (lf 118760746303684)) (node (lf 62129454243913) (lf 1098993765584617528) (lf 62129454243913) (lf 62129454243913)) (lf 3440943))) (node (node (node (lf 13355835527) (lf 3178857) (lf 13355835527) (lf 13355835527)) (node (lf 131954281660560) (lf 8855446067257749012544) (lf 131954281660560) (lf 131954281660560)) (node (lf 1089990970752647314) (lf 9002893894868871446548) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880275) (lf 8117540281008563880010) (lf 16577880275) (lf 16577880275))) (node (node (lf 9346855575561) (lf 900799095949033488) (lf 9346855575561) (lf 9346855575561)) (node (lf 1405189058732695604) (lf 1826852) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 16711885015) (lf 14093533220) (lf 16711885015) (lf 16711885015)) (lf 2056379)) (node (node (lf 10537361555) (lf 113261777895476) (lf 10537361555) (lf 10537361555)) (node (lf 46734412161093) (lf 134148203675656) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564942040) (lf 9002902918560800620594) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3187075)) (node (node (lf 8191210140627507527822) (lf 131956428636256) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129207314800843) (lf 107761535320076) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726091) (lf 891816087292264508) (lf 15906726091) (lf 15906726091)) (lf 3408193))) (node (node (node (lf 9597722763) (lf 3482023) (lf 9597722763) (lf 9597722763)) (node (lf 1089973376486105234) (lf 9150566955237920948296) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 48933972254741) (lf 9002956945263654748180) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905641320629) (lf 15838576744) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10403094675) (lf 123155772080156) (lf 10403094675) (lf 10403094675)) (node (lf 7010609527555859234970) (lf 13288333382) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003407855819) (lf 801734195918815274) (lf 138003407855819) (lf 138003407855819)) (lf 17248919741)) (node (node (lf 33537050976269) (lf 109963645616186) (lf 33537050976269) (lf 33537050976269)) (node (lf 98531217821735768226848834) (lf 972886377069330440) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925351) (lf 891816085010481208) (lf 1925351) (lf 1925351)) (lf 3326221)) (node (node (lf 15101075617) (lf 8265006135112823734324) (lf 15101075617) (lf 15101075617)) (node (lf 51132458639373) (lf 115458116829196) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175177963) (lf 108864805060676) (lf 16175177963) (lf 16175177963)) (lf 3293511)))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1597573) (lf 1597573)) (node (lf 102816082649227) (lf 7379562420672666271798) (lf 102816082649227) (lf 102816082649227)) (node (lf 1695823) (lf 990873288056274964) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 972885278631592004) (lf 16040911055) (lf 16040911055))) (node (node (lf 112709673787531) (lf 3539327) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325524299813) (lf 981902372551442516) (lf 64325524299813) (lf 64325524299813)) (node (lf 119311441649815) (lf 107756703383588) (lf 119311441649815) (lf 119311441649815)) (lf 16577781943)) (node (node (lf 12147990677) (lf 9150503880653881835548) (lf 12147990677) (lf 12147990677)) (node (lf 12685058205) (lf 882786895388639240) (lf 12685058205) (lf 12685058205)) (node (lf 12839366271999406669852) (lf 846774590507515954) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 2105583)) (node (node (lf 121508719730837) (lf 117661166649416) (lf 121508719730837) (lf 121508719730837)) (node (lf 40136939708425) (lf 666609713080860684) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 13556596792) (lf 16443547845) (lf 16443547845)) (lf 3522847))) (node (node (node (lf 2483200005) (lf 3342685) (lf 2483200005) (lf 2483200005)) (node (lf 1433743) (lf 900825484228100160) (lf 1433743) (lf 1433743)) (node (lf 47834460741651) (lf 81370840236052) (lf 47834460741651) (lf 47834460741651)) (node (lf 8255348851) (lf 9002956972751445442630) (lf 8255348851) (lf 8255348851))) (node (node (lf 5301985295) (lf 105562780467216) (lf 5301985295) (lf 5301985295)) (node (lf 11437512784544570728470) (lf 778248) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 53332287332425) (lf 13153894436) (lf 53332287332425) (lf 53332287332425)) (lf 136905775554777)) (node (node (lf 14563860629) (lf 105564793733166) (lf 14563860629) (lf 14563860629)) (node (lf 12953559201) (lf 11408850952) (lf 12953559201) (lf 12953559201)) (node (lf 1843423) (lf 9002857882564526833714) (lf 1843423) (lf 1843423)) (lf 8657838145)) (node (node (lf 86441664369572614215221262) (lf 136353267253326) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 50033081294923) (lf 97865930522636) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282160193960349040712) (lf 129749620686904) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3227955))) (node (node (node (lf 40133315338247) (lf 3309929) (lf 40133315338247) (lf 40133315338247)) (node (lf 92487031301390908245950482) (lf 7896125307828606435400) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610195) (lf 891794097059708948) (lf 64327403610195) (lf 64327403610195)) (node (lf 16309182643) (lf 118761349382226) (lf 16309182643) (lf 16309182643))) (node (node (lf 1224996691971784712) (lf 8265123208911926280208) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 32439015923739) (lf 882803389875388466) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885001) (lf 15838576676) (lf 16711885001) (lf 16711885001)) (lf 16846250171)) (node (node (lf 12550627475) (lf 123157382692916) (lf 12550627475) (lf 12550627475)) (node (lf 97926681115943859833552900) (lf 972880879511109640) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214564909216) (lf 9002920932959310135346) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3293443)) (node (node (lf 6509830173) (lf 8264952088618760306734) (lf 6509830173) (lf 6509830173)) (node (lf 8043708269824413548682) (lf 882782499758440460) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846250187) (lf 115461338054716) (lf 16846250187) (lf 16846250187)) (lf 3522881))) (node (node (node (lf 11476787339) (lf 3178869) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579237) (lf 963882476215369804) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327672045589) (lf 9003001981259928535060) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905641205941) (lf 9002984000946279481426) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14161207443) (lf 7379508363183486566428) (lf 14161207443) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 14496292952) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675162) (lf 107763548586026) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16443482301)) (node (node (lf 85837127537679366701088780) (lf 119859250413626) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 98531217821735768159698950) (lf 972888576092618760) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925315) (lf 972880879511109688) (lf 1925315) (lf 1925315)) (lf 3457297)) (node (node (lf 1315079680977813508) (lf 900818887158333492) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 121509793849541) (lf 129751768203276) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507057823949) (lf 7969903274725300846660) (lf 132507057823949) (lf 132507057823949)) (lf 3162443))))) (node (node (node (node (node (lf 90117) (lf 3359055) (lf 90117) (lf 90117)) (node (lf 1499311) (lf 918833285667848244) (lf 1499311) (lf 1499311)) (node (lf 130305886871693) (lf 8117540246923703418892) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584211051) (lf 118760409858116) (lf 7584211051) (lf 7584211051))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325524299827) (lf 8265105227498765598796) (lf 64325524299827) (lf 64325524299827)) (node (lf 48934106587207) (lf 97860293378084) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147495) (lf 990910672257384536) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801187861) (lf 8265006121918684200988) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738221977629) (lf 1826920) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332555817037) (lf 8117477213021594533930) (lf 53332555817037) (lf 53332555817037)) (lf 1153058959399813308)) (node (node (lf 86322065875085) (lf 112163071557696) (lf 86322065875085) (lf 86322065875085)) (node (lf 118210990497927) (lf 851976) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852597349) (lf 13153894456) (lf 7852597349) (lf 7852597349)) (lf 3277077))) (node (node (node (lf 1597579) (lf 3178841) (lf 1597579) (lf 1597579)) (node (lf 128655344124075) (lf 918834385179476022) (lf 128655344124075) (lf 128655344124075)) (node (lf 131405532717255) (lf 6936777493816350752788) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856946281) (lf 9003002007648207601732) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 112710479093893) (lf 12885450816) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702859460787) (lf 1117015860944044116) (lf 134702859460787) (lf 134702859460787)) (node (lf 8191327264458147414166) (lf 120952453529636) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 66528440393785)) (node (node (lf 5838659603) (lf 981870486714220572) (lf 5838659603) (lf 5838659603)) (node (lf 516143) (lf 81370839941128) (lf 516143) (lf 516143)) (node (lf 123709890977949) (lf 972875381952938034) (lf 123709890977949) (lf 123709890977949)) (lf 2023663)) (node (node (lf 8117414157133615939724) (lf 113263388508236) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 48933166948361) (lf 9002677717688710758412) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274567) (lf 14764703800) (lf 7047274567) (lf 7047274567)) (lf 3309861))) (node (node (node (lf 13221666949) (lf 3473761) (lf 13221666949) (lf 13221666949)) (node (lf 16040452239) (lf 8043699256020504772672) (lf 16040452239) (lf 16040452239)) (node (lf 102158438020456222074355730) (lf 7305793440084505690132) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255332403) (lf 115462277578826) (lf 8255332403) (lf 8255332403))) (node (node (lf 11745222795) (lf 131951059927056) (lf 11745222795) (lf 11745222795)) (node (lf 35737953558581) (lf 882786897200971796) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691792317210438565960) (lf 1098986069003108388) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 136905708437720)) (node (node (lf 14496743572) (lf 123156980039726) (lf 14496743572) (lf 14496743572)) (node (lf 614467) (lf 11945787400) (lf 614467) (lf 614467)) (node (lf 12987084341976450695256) (lf 8117450195821876772914) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 17249018097)) (node (node (lf 1269911) (lf 16643981396) (lf 1269911) (lf 1269911)) (node (lf 99740291233317385788735498) (lf 945832893065134092) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255283307) (lf 7748515319844572790844) (lf 8255283307) (lf 8255283307)) (lf 3211577))) (node (node (node (lf 1188989885118226438) (lf 3260781) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 133603213615283) (lf 963880277192114248) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327135158341) (lf 120956211920916) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724918087124272316500) (lf 120960775323736) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1204243) (lf 105563585773596) (lf 1204243) (lf 1204243)) (node (lf 103916399648923) (lf 12617244732) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357961242) (lf 118754235842596) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16846266589)) (node (node (lf 8043618171440365453450) (lf 109963377180726) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1026932878649893058) (lf 945863679390810120) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 942183) (lf 129754318340146) (lf 942183) (lf 942183)) (lf 3227913)) (node (node (lf 10805813393) (lf 7379517383576880857140) (lf 10805813393) (lf 10805813393)) (node (lf 51132458688581) (lf 7969885229540465754124) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129722712141) (lf 134153036005436) (lf 62129722712141) (lf 62129722712141)) (lf 3260741)))) (node (node (node (node (lf 155655) (lf 3539279) (lf 155655) (lf 155655)) (node (lf 1892535) (lf 8265069185507607035956) (lf 1892535) (lf 1892535)) (node (lf 130306960629901) (lf 1098955282677825548) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449731119) (lf 134153572876356) (lf 7449731119) (lf 7449731119))) (node (node (lf 15944059559941) (lf 3187075) (lf 15944059559941) (lf 15944059559941)) (node (lf 33538930286629) (lf 981897974504915022) (lf 33538930286629) (lf 33538930286629)) (node (lf 103366625961301253300994070) (lf 11945787428) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712130803) (lf 1098997064119681112) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182981059645083369476) (lf 8043681221830785957916) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953559227) (lf 666609712007053320) (lf 12953559227) (lf 12953559227)) (node (lf 51133398229021) (lf 120957688315946) (lf 51133398229021) (lf 51133398229021)) (lf 1056863)) (node (node (lf 121506572230797) (lf 119859653066816) (lf 121506572230797) (lf 121506572230797)) (node (lf 7896134315035445444742) (lf 1098993765584617480) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315693637) (lf 107759119401016) (lf 7315693637) (lf 7315693637)) (lf 3391773))) (node (node (node (lf 872488965) (lf 3359067) (lf 872488965) (lf 872488965)) (node (lf 1360147564766552106) (lf 9150548930943806783542) (lf 1360147564766552106) (lf 1360147564766552106)) (node (lf 1071978770998051014) (lf 801722104512135188) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1657395039200723052) (lf 111063962566726) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 918820095555379338) (lf 85771570872336) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 134153036538034) (lf 8855446081551400173658) (lf 134153036538034) (lf 134153036538034)) (node (lf 1777753) (lf 12616957988) (lf 1777753) (lf 1777753)) (lf 66528306077753)) (node (node (lf 1499287) (lf 8265105201110486532124) (lf 1499287) (lf 1499287)) (node (lf 1564847) (lf 3758391304) (lf 1564847) (lf 1564847)) (node (lf 15101304989) (lf 1098976173398360114) (lf 15101304989) (lf 15101304989)) (lf 9445859000902036996286)) (node (node (lf 270359) (lf 123158993305676) (lf 270359) (lf 270359)) (node (lf 12101532535098123517960) (lf 909804095509135372) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 2023655) (lf 972892974139195448) (lf 2023655) (lf 2023655)) (lf 3326251))) (node (node (node (lf 1543577607) (lf 3162467) (lf 1543577607) (lf 1543577607)) (node (lf 1581201) (lf 1116998268757901376) (lf 1581201) (lf 1581201)) (node (lf 1089990970954113218) (lf 8117450179329202356244) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846332147) (lf 129755928952906) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892968591) (lf 7379562399781945344016) (lf 13892968591) (lf 13892968591)) (node (lf 1405158271937331252) (lf 81370840555540) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 15101272279) (lf 13556596772) (lf 15101272279) (lf 15101272279)) (lf 2056435)) (node (node (lf 3959660571) (lf 105565196386356) (lf 3959660571) (lf 3959660571)) (node (lf 1663171) (lf 111055640920072) (lf 1663171) (lf 1663171)) (node (lf 12987084341976450662432) (lf 108863597101106) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 17248952513)) (node (node (lf 1237135) (lf 123159932829786) (lf 1237135) (lf 1237135)) (node (lf 129207314784459) (lf 1098955282677432332) (lf 129207314784459) (lf 129207314784459)) (node (lf 7181262891) (lf 8707746011679214305340) (lf 7181262891) (lf 7181262891)) (lf 3277117))) (node (node (node (lf 5033271307) (lf 3375473) (lf 5033271307) (lf 5033271307)) (node (lf 837769598330101906) (lf 1117002666804412488) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 64327672078421) (lf 7969939277134040809492) (lf 64327672078421) (lf 64327672078421)) (node (lf 13724904574675183108148) (lf 14764802140) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 5570256915) (lf 10469670940) (lf 5570256915) (lf 5570256915)) (node (lf 102816351084699) (lf 945863680263340100) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733439131) (lf 129749620686884) (lf 121510733439131) (lf 121510733439131)) (lf 17248985309)) (node (node (lf 33537051025421) (lf 131953610063926) (lf 33537051025421) (lf 33537051025421)) (node (lf 1026932878448541828) (lf 1062957271447273480) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925349) (lf 945853785262669874) (lf 1925349) (lf 1925349)) (lf 3178765)) (node (node (lf 1581217) (lf 7527136372163099492404) (lf 1581217) (lf 1581217)) (node (lf 51132458688525) (lf 8117477196528920117260) (lf 51132458688525) (lf 51132458688525)) (node (lf 1639371844329750604) (lf 972880880585080892) (lf 1639371844329750604) (lf 1639371844329750604)) (lf 3211591)))) (node (node (node (node (lf 1106053) (lf 3277139) (lf 1106053) (lf 1106053)) (node (lf 10994736881380318601250) (lf 8265105214304626065460) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1062970472097464460) (lf 882786895388770324) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194287) (lf 8707809066472044118084) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887797105876965343236) (lf 3383707) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64325255864357) (lf 8855419053356566134862) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804250415315) (lf 97863514603556) (lf 135804250415315) (lf 135804250415315)) (lf 16577880279)) (node (node (lf 12147925139) (lf 7896125283639350624284) (lf 12147925139) (lf 12147925139)) (node (lf 106115557138589) (lf 81366276538376) (lf 106115557138589) (lf 106115557138589)) (node (lf 51132995575837) (lf 8117513241818613563434) (lf 51132995575837) (lf 51132995575837)) (lf 115457138689183988937637950)) (node (node (lf 121506840682637) (lf 112163608428616) (lf 121506840682637) (lf 121506840682637)) (node (lf 1646665) (lf 1098999263142838280) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 945864778902454328) (lf 6778560549) (lf 6778560549)) (lf 3359007))) (node (node (node (lf 1409392645) (lf 3244381) (lf 1409392645) (lf 1409392645)) (node (lf 1433771) (lf 8855446063959214129210) (lf 1433771) (lf 1433771)) (node (lf 8781650092016033906830) (lf 9932570644) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952557) (lf 13288407110) (lf 17248952557) (lf 17248952557))) (node (node (lf 3154255887) (lf 98965710602256) (lf 3154255887) (lf 3154255887)) (node (lf 1499191) (lf 97862910623752) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 1062952873400696868) (lf 53332287348809) (lf 53332287348809)) (lf 113643749955258445950943320)) (node (node (lf 12282159239) (lf 98967723868206) (lf 12282159239) (lf 12282159239)) (node (lf 96718788228421268288241696) (lf 134148203511816) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 778331) (lf 8117414167024857743410) (lf 778331) (lf 778331)) (lf 8658034753)) (node (node (lf 221199) (lf 119860592590926) (lf 221199) (lf 221199)) (node (lf 14497161414) (lf 1098955282677268492) (lf 14497161414) (lf 14497161414)) (node (lf 66528037642341) (lf 990910671452045368) (lf 66528037642341) (lf 66528037642341)) (lf 3506479))) (node (node (node (lf 1237127) (lf 3211625) (lf 1237127) (lf 1237127)) (node (lf 1466419) (lf 9150593972437638709312) (lf 1466419) (lf 1466419)) (node (lf 8929206034056095482002) (lf 108861583835156) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880243) (lf 8707854105766852788298) (lf 16577880243) (lf 16577880243))) (node (node (lf 18143082815497) (lf 8043708236831480463376) (lf 18143082815497) (lf 18143082815497)) (node (lf 1531963) (lf 882798991828877354) (lf 1531963) (lf 1531963)) (node (lf 136904298930377) (lf 14496235556) (lf 136904298930377) (lf 136904298930377)) (lf 16846315739)) (node (node (lf 10537361547) (lf 12080283700) (lf 10537361547) (lf 10537361547)) (node (lf 97926681115943860034904130) (lf 882808885621522440) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1013431976714764448) (lf 111062620389426) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3195139)) (node (node (lf 1318945) (lf 136354475212896) (lf 1318945) (lf 1318945)) (node (lf 120410416439435) (lf 7748515293456293724172) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906726059) (lf 9002902924058358759484) (lf 15906726059) (lf 15906726059)) (lf 3440961))) (node (node (node (lf 10403029131) (lf 3506545) (lf 10403029131) (lf 10403029131)) (node (lf 1089973376620322962) (lf 8855446071655795523656) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 64327403610133) (lf 8117540251321749930004) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662517) (lf 16375513192) (lf 16443662517) (lf 16443662517))) (node (node (lf 12013707411) (lf 131951865233436) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029098) (lf 14966898758) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 120410684874907) (lf 6936777505910978658346) (lf 120410684874907) (lf 120410684874907)) (lf 17248788669)) (node (node (lf 51129237020685) (lf 112162668904506) (lf 51129237020685) (lf 51129237020685)) (node (lf 98530627489893313900199942) (lf 108858631045128) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990887) (lf 909830483788398648) (lf 1990887) (lf 1990887)) (lf 3375377)) (node (node (lf 303139) (lf 8855301945472603127860) (lf 303139) (lf 303139)) (node (lf 59928551661581) (lf 118756651761676) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873101) (lf 7969885260326791331908) (lf 132507057873101) (lf 132507057873101)) (lf 3342663)))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 1138823) (lf 1138823)) (node (lf 129205167055019) (lf 864791189650931766) (lf 129205167055019) (lf 129205167055019)) (node (lf 61028197556295) (lf 81370840072212) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911023) (lf 8707836088069808390212) (lf 16040911023) (lf 16040911023))) (node (node (lf 112710479093899) (lf 10469269532) (lf 112710479093899) (lf 112710479093899)) (node (lf 64325524299797) (lf 1008923970718318676) (lf 64325524299797) (lf 64325524299797)) (node (lf 135804250415255) (lf 108856349229092) (lf 135804250415255) (lf 135804250415255)) (lf 16577650871)) (node (node (lf 12147925125) (lf 7896134290838605381660) (lf 12147925125) (lf 12147925125)) (node (lf 864795044787683484) (lf 891794094777597960) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 12839366271999406604316) (lf 882803388063350834) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 2105535)) (node (node (lf 121508719730829) (lf 119860189937736) (lf 121508719730829) (lf 121508719730829)) (node (lf 57730333745223) (lf 7231790286609372577804) (lf 57730333745223) (lf 57730333745223)) (node (lf 134156258156740) (lf 1062960569982206008) (lf 134156258156740) (lf 134156258156740)) (lf 3178789))) (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (node (lf 1958063) (lf 8265042170506912530496) (lf 1958063) (lf 1958063)) (node (lf 102158438020456222141603906) (lf 1098959680723943444) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679251) (lf 8117540278809540624454) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956875) (lf 109960827043856) (lf 9731956875) (lf 9731956875)) (node (lf 12282388631) (lf 1826824) (lf 12282388631) (lf 12282388631)) (node (lf 66526963769429) (lf 945863679390810148) (lf 66526963769429) (lf 66526963769429)) (lf 141303956283609)) (node (node (lf 14563942549) (lf 109962840309806) (lf 14563942549) (lf 14563942549)) (node (lf 17248559293) (lf 972870983906312200) (lf 17248559293) (lf 17248559293)) (node (lf 1827035) (lf 7305793456577180106802) (lf 1827035) (lf 1827035)) (lf 2105593)) (node (node (lf 1319067) (lf 14362001492) (lf 1319067) (lf 1319067)) (node (lf 99740291233317385855918146) (lf 846753699786588172) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13282196222757368004680) (lf 134148204068920) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3309875))) (node (node (node (lf 1188959098322862084) (lf 3342697) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 92487031319405306755432466) (lf 8043699260418551283784) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48933972369429) (lf 111060607123476) (lf 48933972369429) (lf 48933972369429)) (node (lf 9224480056519836713138) (lf 120960372670546) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1224996691971768328) (lf 95667980976156) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 67623924949035) (lf 11946156082) (lf 67623924949035) (lf 67623924949035)) (node (lf 1117015867454570696) (lf 16375513124) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 16846119099)) (node (node (lf 14698111123) (lf 131953475846196) (lf 14698111123) (lf 14698111123)) (node (lf 125907840344261) (lf 103361072824328) (lf 125907840344261) (lf 125907840344261)) (node (lf 843877) (lf 115460666966066) (lf 843877) (lf 843877)) (lf 3318163)) (node (node (lf 4362346513) (lf 8265006131814288850990) (lf 4362346513) (lf 4362346513)) (node (lf 8634004080183119200394) (lf 8707745985290935238668) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250155) (lf 118759872987196) (lf 16846250155) (lf 16846250155)) (lf 3547567))) (node (node (node (lf 13624270987) (lf 3195253) (lf 13624270987) (lf 13624270987)) (node (lf 31339638579221) (lf 981896874993287244) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 1062930883168501780) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547829) (lf 990907373722501202) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013756563) (lf 7600869292068403839004) (lf 12013756563) (lf 12013756563)) (node (lf 1548349) (lf 14764728412) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029609626) (lf 8117450191423830261802) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 15906611389)) (node (node (lf 85837127663781805736280084) (lf 123157785346106) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118211393167559) (lf 990902974870536200) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990851) (lf 990895278289027128) (lf 1990851) (lf 1990851)) (lf 3490065)) (node (node (lf 1315106070263537698) (lf 7896107282434980642868) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 130305886871749) (lf 134149814779916) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177933) (lf 8117477227315245695044) (lf 16175177933) (lf 16175177933)) (lf 3244363))))) (node (node (node (node (node (lf 155653) (lf 3408207) (lf 155653) (lf 155653)) (node (lf 1433735) (lf 8043699249423435006004) (lf 1433735) (lf 1433735)) (node (lf 130306960629957) (lf 972854492306014220) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584211047) (lf 120959433146436) (lf 7584211047) (lf 7584211047))) (node (node (lf 1155085) (lf 3424633) (lf 1155085) (lf 1155085)) (node (lf 29140480991253) (lf 8265123241897275113548) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426781003847) (lf 846774590507466788) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147479) (lf 8707854113463434182744) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182836931262867980292) (lf 7527172387765978988572) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1423172670715281460) (lf 15838576703) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 53332555816989) (lf 9002920928561263624234) (lf 53332555816989) (lf 53332555816989)) (lf 1126034063100707004)) (node (node (lf 103914386186389) (lf 113262583201856) (lf 103914386186389) (lf 103914386186389)) (node (lf 127008023109831) (lf 15838576648) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047258181) (lf 945863679390810168) (lf 7047258181) (lf 7047258181)) (lf 3293461))) (node (node (node (lf 1597587) (lf 3211609) (lf 1597587) (lf 1597587)) (node (lf 128654538793098) (lf 981884780365381686) (lf 128654538793098) (lf 128654538793098)) (node (lf 113813078204559) (lf 7231925398996240449556) (lf 113813078204559) (lf 113813078204559)) (node (lf 70926084186217) (lf 1062957271447568452) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 702640716170477700) (lf 13422362691) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 134702322573461) (lf 8265123247394833252438) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571222) (lf 6979780644) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 66528440295481)) (node (node (lf 5838921751) (lf 1008892084881096732) (lf 5838921751) (lf 5838921751)) (node (lf 1581247) (lf 1062930883167813640) (lf 1581247) (lf 1581247)) (node (lf 14832853197) (lf 990889780730855474) (lf 14832853197) (lf 14832853197)) (lf 2023615)) (node (node (lf 8117414155484147122316) (lf 13690896460) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259970569) (lf 801717702841630732) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 852024) (lf 16040911047) (lf 16040911047)) (lf 3326245))) (node (node (node (lf 107762072780933) (lf 3490145) (lf 107762072780933) (lf 107762072780933)) (node (lf 1581231) (lf 8265060184905422045248) (lf 1581231) (lf 1581231)) (node (lf 133605361377491) (lf 107762072190996) (lf 133605361377491) (lf 133605361377491)) (node (lf 7718199347) (lf 118760812511306) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706443) (lf 136349106503696) (lf 13892706443) (lf 13892706443)) (node (lf 66524279136309) (lf 12819005460) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691900407449987498056) (lf 909835981346619428) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 140754200477912)) (node (node (lf 14496825494) (lf 136351119769646) (lf 14496825494) (lf 14496825494)) (node (lf 680003) (lf 97863514603528) (lf 680003) (lf 680003)) (node (lf 12986944728738600517664) (lf 882803390479368242) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 17249018081)) (node (node (lf 1269903) (lf 123159664394326) (lf 1269903) (lf 1269903)) (node (lf 120410416455883) (lf 972854491232010252) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742795) (lf 7969876248729490063420) (lf 7315742795) (lf 7315742795)) (lf 3277113))) (node (node (node (lf 1188989885118226436) (lf 3309933) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 133603213631667) (lf 981894675970031688) (lf 133603213631667) (lf 133603213631667)) (node (lf 46734814781461) (lf 9932963860) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724918087124272316468) (lf 14496366680) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1543675923) (lf 109961632350236) (lf 1543675923) (lf 1543675923)) (node (lf 138001394393267) (lf 909834883244310596) (lf 138001394393267) (lf 138001394393267)) (node (lf 104576584825608357357895706) (lf 1062968266563715108) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 16846266557)) (node (node (lf 1286173) (lf 113261912113206) (lf 1286173) (lf 1286173)) (node (lf 918844288368394372) (lf 972885277557686280) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 942187) (lf 134152364916786) (lf 942187) (lf 942187)) (lf 3260681)) (node (node (lf 12953329821) (lf 819754093865517108) (lf 12953329821) (lf 12953329821)) (node (lf 59928551710789) (lf 8707754992490189996044) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429734148749317144652) (lf 7969939299124273365052) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3293509)))) (node (node (node (node (lf 155659) (lf 3162451) (lf 155659) (lf 155659)) (node (lf 1892487) (lf 981883680853753908) (lf 1892487) (lf 1892487)) (node (lf 1062970472097464516) (lf 9003074034455920082956) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175194347) (lf 7969939303522319876164) (lf 16175194347) (lf 16175194347))) (node (node (lf 42333143965709) (lf 3219847) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538930286613) (lf 1008919572671791182) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038939215151126) (lf 945853783786012708) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130791) (lf 9003074076237361938520) (lf 16712130791) (lf 16712130791))) (node (node (lf 83418980840616371454885892) (lf 8265042150715703230492) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103916399665309) (lf 76968229961736) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332555767885) (lf 11409358890) (lf 53332555767885) (lf 53332555767885)) (lf 1007735)) (node (node (lf 88521223348365) (lf 123158187999296) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486430125394151096454) (lf 118754235842568) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693605) (lf 1062957271447273528) (lf 7315693605) (lf 7315693605)) (lf 3473693))) (node (node (node (lf 1409359877) (lf 3391835) (lf 1409359877) (lf 1409359877)) (node (lf 11142328850567594852366) (lf 9150593966940080570422) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 999912930287337614) (lf 9002812830075578630164) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1657395039200723048) (lf 115462009143366) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 918820095354028164) (lf 7084252365015470014480) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1098981675319574676) (lf 9150593986731289870426) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 53332287348821) (lf 972880879511109668) (lf 53332287348821) (lf 53332287348821)) (lf 66528305946681)) (node (node (lf 1761431) (lf 9150548916650155622428) (lf 1761431) (lf 1761431)) (node (lf 1581121) (lf 107756703219720) (lf 1581121) (lf 1581121)) (node (lf 14832738461) (lf 7305757427780161077298) (lf 14832738461) (lf 14832738461)) (lf 2105473)) (node (node (lf 270351) (lf 131955086458956) (lf 270351) (lf 270351)) (node (lf 119310502125765) (lf 9395535884) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892551) (lf 990907372917112888) (lf 1892551) (lf 1892551)) (lf 3359023))) (node (node (node (lf 4764803079) (lf 3195235) (lf 4764803079) (lf 4764803079)) (node (lf 1974465) (lf 9150548936441364922432) (lf 1974465) (lf 1974465)) (node (lf 981902380672499858) (lf 882786897804951572) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443662547) (lf 134153975529546) (lf 16443662547) (lf 16443662547))) (node (node (lf 7600842263877932630150) (lf 8265006115321614434320) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1405189058262908980) (lf 1564708) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 136903762043081) (lf 990902974870536228) (lf 136903762043081) (lf 136903762043081)) (lf 2056427)) (node (node (lf 6107144219) (lf 109963242962996) (lf 6107144219) (lf 6107144219)) (node (lf 1728707) (lf 458760) (lf 1728707) (lf 1728707)) (node (lf 141302345474265) (lf 8117459203021131530290) (lf 141302345474265) (lf 141302345474265)) (lf 17248821441)) (node (node (lf 1564823) (lf 131956025983066) (lf 1564823) (lf 1564823)) (node (lf 120410282221707) (lf 103363488743436) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040960235) (lf 9002893916859104002108) (lf 16040960235) (lf 16040960235)) (lf 3350935))) (node (node (node (lf 2885804043) (lf 3441009) (lf 2885804043) (lf 2885804043)) (node (lf 1089973376620331187) (lf 8265105225299742343240) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 51133264076821) (lf 8117513229723985657876) (lf 51133264076821) (lf 51133264076821)) (node (lf 13724918087123332661300) (lf 129757136912476) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 5570453523) (lf 117658213859356) (lf 5570453523) (lf 5570453523)) (node (lf 138001260109995) (lf 990899676537126980) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003542139083) (lf 134148204068900) (lf 138003542139083) (lf 138003542139083)) (lf 17248985277)) (node (node (lf 33537319477269) (lf 136351656640566) (lf 33537319477269) (lf 33537319477269)) (node (lf 1630279) (lf 1098986069003108360) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 8117540267814424346674) (lf 1990885) (lf 1990885)) (lf 3244301)) (node (node (lf 1843361) (lf 864790090139303988) (lf 1843361) (lf 1843361)) (node (lf 59928551710733) (lf 8707773006888699510796) (lf 59928551710733) (lf 59928551710733)) (node (lf 1639370194860933196) (lf 9002983988851651575868) (lf 1639370194860933196) (lf 1639370194860933196)) (lf 3227975)))) (node (node (node (node (lf 1138821) (lf 3293523) (lf 1138821) (lf 1138821)) (node (lf 10994736874783047434250) (lf 8265123228703135580212) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8707854107422429315212) (lf 9932406804) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943823) (lf 9002956971651933814852) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887797112474035109892) (lf 3441023) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 64325255864341) (lf 8855446074954330406990) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441748119) (lf 1098976173398310948) (lf 119311441748119) (lf 119311441748119)) (lf 16577880247)) (node (node (lf 99516339626131) (lf 8043699236229295472668) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953559221) (lf 801722100888010760) (lf 12953559221) (lf 12953559221)) (node (lf 12839366271999406669900) (lf 8117540263416377835562) (lf 12839366271999406669900) (lf 12839366271999406669900)) (lf 2105595)) (node (node (lf 103914386137229) (lf 113263120072776) (lf 103914386137229) (lf 103914386137229)) (node (lf 48933166964805) (lf 129749620686856) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443613413) (lf 1062958370958917688) (lf 16443613413) (lf 16443613413)) (lf 3473695))) (node (node (node (lf 2483134469) (lf 3277149) (lf 2483134469) (lf 2483134469)) (node (lf 11745452175) (lf 9150593969139103825978) (lf 11745452175) (lf 11745452175)) (node (lf 1728595) (lf 945837291111645204) (lf 1728595) (lf 1728595)) (node (lf 140753663541484) (lf 129755660517446) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5301739535) (lf 100065222246416) (lf 5301739535) (lf 5301739535)) (node (lf 65424767508531) (lf 6375800840) (lf 65424767508531) (lf 65424767508531)) (node (lf 66526963769431) (lf 1098981670956531748) (lf 66526963769431) (lf 66526963769431)) (lf 113643749955258445950812216)) (node (node (lf 14429642887) (lf 100067235512366) (lf 14429642887) (lf 14429642887)) (node (lf 11806492703664705601568) (lf 93462246801416) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 778327) (lf 846774593460338738) (lf 778327) (lf 778327)) (lf 8657969249)) (node (node (lf 188431) (lf 123159127523406) (lf 188431) (lf 188431)) (node (lf 14497161412) (lf 93467883945996) (lf 14497161412) (lf 14497161412)) (node (lf 66528037642313) (lf 1098997064119550008) (lf 66528037642313) (lf 66528037642313)) (lf 3522863))) (node (node (node (lf 13355901063) (lf 3228009) (lf 13355901063) (lf 13355901063)) (node (lf 32439284441139) (lf 7600977402648716738632) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133264076883) (lf 7748524305053594992660) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846315731) (lf 1098989367538286666) (lf 16846315731) (lf 16846315731))) (node (node (lf 1224988445433233416) (lf 8265069165716397735952) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 33539064487979) (lf 11409285162) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101272265) (lf 14764703780) (lf 15101272265) (lf 15101272265)) (lf 16846315707)) (node (node (lf 12550643867) (lf 117659824472116) (lf 12550643867) (lf 12550643867)) (node (lf 97926681079912863791333380) (lf 891816085010481160) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9445746397716005191840) (lf 7969903264829696196658) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3219847)) (node (node (lf 2214830097) (lf 136355548954736) (lf 2214830097) (lf 2214830097)) (node (lf 129206509461643) (lf 7969876222341210996748) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943819) (lf 111063291478076) (lf 16040943819) (lf 16040943819)) (lf 3473729))) (node (node (node (lf 11476770955) (lf 3539313) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 9150593976835685220424) (lf 1482805) (lf 1482805)) (node (lf 64327672045637) (lf 972858890352525332) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712114405) (lf 134156257230956) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161191059) (lf 136349911810076) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029082) (lf 13556768842) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675210) (lf 846770192461004842) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 16443613405)) (node (node (lf 51131384569877) (lf 12482936890) (lf 51131384569877) (lf 51131384569877)) (node (lf 98531217785703672605851654) (lf 13556596744) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892547) (lf 12616958008) (lf 1892547) (lf 1892547)) (lf 3408145)) (node (node (lf 352291) (lf 7527172400960118521908) (lf 352291) (lf 352291)) (node (lf 59929625468941) (lf 120955675049996) (lf 59929625468941) (lf 59929625468941)) (node (lf 15906726093) (lf 8707755023276515573828) (lf 15906726093) (lf 15906726093)) (lf 3375433)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 129204361715851) (lf 8265006136212335362102) (lf 129204361715851) (lf 129204361715851)) (node (lf 43435743043599) (lf 1062930883167944724) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040714415) (lf 9002983993249698086980) (lf 16040714415) (lf 16040714415))) (node (node (lf 86321394720901) (lf 10469531676) (lf 86321394720901) (lf 86321394720901)) (node (lf 64324987297813) (lf 1008926169741606996) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164807) (lf 111055640920100) (lf 135804116164807) (lf 135804116164807)) (lf 9150697582724241866934)) (node (node (lf 99516339626117) (lf 8043708243428550230044) (lf 99516339626117) (lf 99516339626117)) (node (lf 532543) (lf 909808493555515400) (lf 532543) (lf 532543)) (node (lf 12839352759550854397980) (lf 891810587452309554) (lf 12839352759550854397980) (lf 12839352759550854397980)) (lf 2056439)) (node (node (lf 6936696433977169445004) (lf 123158724870216) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 48933166964745) (lf 81373255860236) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 1098989367538040888) (lf 1892455) (lf 1892455)) (lf 3195173))) (node (node (node (lf 4630814725) (lf 3375457) (lf 4630814725) (lf 4630814725)) (node (lf 16040452239) (lf 8855337980866691924032) (lf 16040452239) (lf 16040452239)) (node (lf 102157552558725185994768402) (lf 103364025614356) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852679219) (lf 972886378143219782) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956871) (lf 112159850332176) (lf 9731956871) (lf 9731956871)) (node (lf 16577388723) (lf 6980100104) (lf 16577388723) (lf 16577388723)) (node (lf 66526426865737) (lf 990899676335603748) (lf 66526426865737) (lf 66526426865737)) (lf 1153058410315284696)) (node (node (lf 10738647188) (lf 112161863598126) (lf 10738647188) (lf 10738647188)) (node (lf 1153027620231151776) (lf 97860293378056) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1827031) (lf 107764085456946) (lf 1827031) (lf 1827031)) (lf 2105585)) (node (node (lf 1319063) (lf 14630469716) (lf 1319063) (lf 1319063)) (node (lf 99739700883462732043010058) (lf 882782497342423052) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282196226605860044872) (lf 1099008059235991608) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3326259))) (node (node (node (lf 9740205138888510980100) (lf 3178861) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102816619602099) (lf 8265060189303468556360) (lf 102816619602099) (lf 102816619602099)) (node (lf 51132995625029) (lf 909808495569223700) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007157) (lf 14093713490) (lf 2007157) (lf 2007157))) (node (node (lf 9731956877) (lf 98966515908636) (lf 9731956877) (lf 9731956877)) (node (lf 67623924883483) (lf 97863514972210) (lf 67623924883483) (lf 67623924883483)) (node (lf 1794139) (lf 990907372917112868) (lf 1794139) (lf 1794139)) (lf 16846332141)) (node (node (lf 12550627467) (lf 136351522422836) (lf 12550627467) (lf 12550627467)) (node (lf 112713432342661) (lf 1062952873400696840) (lf 112713432342661) (lf 112713432342661)) (node (lf 876645) (lf 118759201898546) (lf 876645) (lf 876645)) (lf 3350935)) (node (node (lf 6509830161) (lf 7527172397661583638574) (lf 6509830161) (lf 6509830161)) (node (lf 8634058123378647646346) (lf 9002893890470824935436) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15772246187) (lf 120958896275516) (lf 15772246187) (lf 15772246187)) (lf 3178821))) (node (node (node (lf 11476885643) (lf 3277173) (lf 11476885643) (lf 11476885643)) (node (lf 64325255864371) (lf 1008918473160163404) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632852) (lf 93462246801444) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1117027414004498612) (lf 9003002015344788996178) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14161240211) (lf 8264952078723155656732) (lf 14161240211) (lf 14161240211)) (node (lf 35738222026805) (lf 852031) (lf 35738222026805) (lf 35738222026805)) (node (lf 9224371956382669815962) (lf 8707746001783609655338) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1153058959936815324)) (node (node (lf 85837127663781805736280076) (lf 131953878499386) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127007486189767) (lf 14093533192) (lf 127007486189767) (lf 127007486189767)) (node (lf 1089999768121016514) (lf 1062952873400696888) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3522833)) (node (node (lf 1315106069256880132) (lf 8043681235024925491252) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 112713566560397) (lf 8117513225325939146764) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 8707773037675025088580) (lf 15906676941) (lf 15906676941)) (lf 3260747))))) (node (node (node (node (node (lf 286725) (lf 3457359) (lf 286725) (lf 286725)) (node (lf 1892527) (lf 8265060178308352278580) (lf 1892527) (lf 1892527)) (node (lf 121509793800333) (lf 8707836057283482812428) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211023) (lf 13154189380) (lf 7584211023) (lf 7584211023))) (node (node (lf 15944059559947) (lf 3449251) (lf 15944059559947) (lf 15944059559947)) (node (lf 64324987412517) (lf 9150593979034708475980) (lf 64324987412517) (lf 64324987412517)) (node (lf 47834326425623) (lf 882803388063301668) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147447) (lf 9003002018643323879512) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981046450943836164) (lf 7600959364060951412764) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1423171021246464028) (lf 15838576735) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 51133398294605) (lf 115460130095146) (lf 51133398294605) (lf 51133398294605)) (lf 1153055660864929980)) (node (node (lf 121506572230805) (lf 12885590080) (lf 121506572230805) (lf 121506572230805)) (node (lf 118211393151111) (lf 16375513096) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047258149) (lf 972885277557686328) (lf 7047258149) (lf 7047258149)) (lf 3326229))) (node (node (node (lf 873778601320824964) (lf 3277145) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 128655344099466) (lf 1008906378532257846) (lf 128655344099466) (lf 128655344099466)) (node (lf 131405532717199) (lf 7305712375291212873748) (lf 131405532717199) (lf 131405532717199)) (node (lf 13577380161132323242088) (lf 1098986069003403332) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7526974222789667537028) (lf 13423370312) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134702859460757) (lf 9150566962934502342742) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798002144061472918) (lf 129749620293668) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 70926621122617)) (node (node (lf 1237139) (lf 1116978477548601372) (lf 1237139) (lf 1237139)) (node (lf 1564859) (lf 1098959680723648520) (lf 1564859) (lf 1564859)) (node (lf 14832853149) (lf 97863514652722) (lf 14832853149) (lf 14832853149)) (lf 1958111)) (node (node (lf 8117414157133615890572) (lf 117661435084876) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57730333745161) (lf 76969572335628) (lf 57730333745161) (lf 57730333745161)) (node (lf 1958119) (lf 15838576696) (lf 1958119) (lf 1958119)) (lf 3162411))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 1433745) (lf 981890277923520576) (lf 1433745) (lf 1433745)) (node (lf 120410953375891) (lf 7748515297854340235284) (lf 120410953375891) (lf 120410953375891)) (node (lf 111830139851395719213236274) (lf 120959835799626) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 11745222791) (lf 7379508356586416799760) (lf 11745222791) (lf 11745222791)) (node (lf 66524816023607) (lf 9932890132) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709622509769) (lf 13288128548) (lf 123709622509769) (lf 123709622509769)) (lf 140754200461528)) (node (node (lf 14496825492) (lf 100067638165556) (lf 14496825492) (lf 14496825492)) (node (lf 1614019) (lf 1098976173398310920) (lf 1614019) (lf 1614019)) (node (lf 106390194929471084095537184) (lf 8707746006181656166450) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 17249018049)) (node (node (lf 1564827) (lf 131955757547606) (lf 1564827) (lf 1564827)) (node (lf 129206509478091) (lf 76972793724940) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315742763) (lf 8117450201319434911804) (lf 7315742763) (lf 7315742763)) (lf 3326265))) (node (node (node (lf 1138699) (lf 3342701) (lf 1138699) (lf 1138699)) (node (lf 133602945163411) (lf 1008916274136907848) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327135158293) (lf 129752305074196) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724918087124272185396) (lf 129756868477016) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 3422724115) (lf 112160655638556) (lf 3422724115) (lf 3422724115)) (node (lf 103916399583387) (lf 13153894463) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733439179) (lf 1098997064119549988) (lf 121510733439179) (lf 121510733439179)) (lf 16846135485)) (node (node (lf 15944730714125) (lf 12214501430) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412634141899923931268) (lf 990899676335603720) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106994141370981130044981282) (lf 7969939293626715226162) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293449)) (node (node (lf 15100813469) (lf 8264961099116549947444) (lf 15100813469) (lf 15100813469)) (node (lf 42336231399437) (lf 111060070252556) (lf 42336231399437) (lf 42336231399437)) (node (lf 1639371844329750628) (lf 8117513251714218213436) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3342661)))) (node (node (node (node (lf 548883) (lf 3195219) (lf 548883) (lf 548883)) (node (lf 126456052433030) (lf 1008905279020630068) (lf 126456052433030) (lf 126456052433030)) (node (lf 990904631520952460) (lf 801722100888141844) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194343) (lf 8117513256112264724548) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887580933094851559428) (lf 3416479) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64325524332597) (lf 1117005965339295822) (lf 64325524332597) (lf 64325524332597)) (node (lf 103367511432038939215052822) (lf 972875381952888868) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130775) (lf 1098999263142936668) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182981059645553156100) (lf 9150485866255372320796) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12685107381) (lf 882782497342062600) (lf 12685107381) (lf 12685107381)) (node (lf 53332555767837) (lf 129753781469226) (lf 53332555767837) (lf 53332555767837)) (lf 974959)) (node (node (lf 103914654638229) (lf 131954281152576) (lf 103914654638229) (lf 103914654638229)) (node (lf 8486466154191170060422) (lf 1062968266563715080) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564549) (lf 1098986069003108408) (lf 7852564549) (lf 7852564549)) (lf 3490077))) (node (node (node (lf 2483101701) (lf 3490139) (lf 2483101701) (lf 2483101701)) (node (lf 1360147564766552078) (lf 9150485882748046737466) (lf 1360147564766552078) (lf 1360147564766552078)) (node (lf 1071978770998050958) (lf 846758097833099284) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1657395039200706664) (lf 118760544075846) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 918820095555379332) (lf 8264843985735028801552) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 134152566751380) (lf 9150666047623862812768) (lf 134152566751380) (lf 134152566751380)) (node (lf 48934106603593) (lf 990895278289027108) (lf 48934106603593) (lf 48934106603593)) (lf 70926621024313)) (node (node (lf 12282159251) (lf 8265123215508996046876) (lf 12282159251) (lf 12282159251)) (node (lf 11806208975238779568160) (lf 294920) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1008927827197264028) (lf 103366038880306) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 8658034801)) (node (node (lf 778273) (lf 136353133035596) (lf 778273) (lf 778273)) (node (lf 13490503876) (lf 990868890009763852) (lf 13490503876) (lf 13490503876)) (node (lf 66528037642343) (lf 1062964968028782648) (lf 66528037642343) (lf 66528037642343)) (lf 3408175))) (node (node (node (lf 1171591) (lf 3342691) (lf 1171591) (lf 1171591)) (node (lf 1974417) (lf 8265123235300205346880) (lf 1974417) (lf 1974417)) (node (lf 1089988771729391762) (lf 8707745989688981749780) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662515) (lf 945866979402203210) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187857) (lf 7527172381168909221904) (lf 1187857) (lf 1187857)) (node (lf 1405189058732695606) (lf 778276) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 14564384969) (lf 1062960569982205988) (lf 14564384969) (lf 14564384969)) (lf 2056411)) (node (node (lf 6107389979) (lf 112162266251316) (lf 6107389979) (lf 6107389979)) (node (lf 1613893) (lf 129749620293640) (lf 1613893) (lf 1613893)) (node (lf 123709890961569) (lf 891810589734125618) (lf 123709890961569) (lf 123709890961569)) (lf 3162371)) (node (node (lf 1564815) (lf 136354072559706) (lf 1564815) (lf 1564815)) (node (lf 129206375243915) (lf 7453367388276404027404) (lf 129206375243915) (lf 129206375243915)) (node (lf 16846266603) (lf 108864268189756) (lf 16846266603) (lf 16846266603)) (lf 3375425))) (node (node (node (lf 5033517067) (lf 3457393) (lf 5033517067) (lf 5033517067)) (node (lf 1089971177462849682) (lf 9150548940839411433544) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 64327403610181) (lf 945837292588253204) (lf 64327403610181) (lf 64327403610181)) (node (lf 16712114419) (lf 134155183489116) (lf 16712114419) (lf 16712114419))) (node (node (lf 10134659219) (lf 119857237147676) (lf 10134659219) (lf 10134659219)) (node (lf 138001260109979) (lf 13289119814) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510733373595) (lf 1099008059235991588) (lf 121510733373595) (lf 121510733373595)) (lf 17248919773)) (node (node (lf 51129505521677) (lf 105565599039546) (lf 51129505521677) (lf 51129505521677)) (node (lf 47834058006599) (lf 13288128520) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876163) (lf 882808885621522488) (lf 1876163) (lf 1876163)) (lf 3293453)) (node (node (lf 15100813457) (lf 8043645206227906461748) (lf 15100813457) (lf 15100813457)) (node (lf 59929625468997) (lf 9002920912068589207564) (lf 59929625468997) (lf 59929625468997)) (node (lf 1639371844329701452) (lf 1062952873401057340) (lf 1639371844329701452) (lf 1639371844329701452)) (lf 3260743)))) (node (node (node (node (lf 1204357) (lf 3342675) (lf 1204357) (lf 1204357)) (node (lf 10994736881380117200906) (lf 8855446060660679245876) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1062970472097415308) (lf 945837291111481364) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040943791) (lf 8117540277710028996676) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321394720907) (lf 3506559) (lf 86321394720907) (lf 86321394720907)) (node (lf 33538661720085) (lf 9150593980134220103758) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415303) (lf 103358120001572) (lf 135804250415303) (lf 135804250415303)) (lf 16577781975)) (node (node (lf 10537312389) (lf 8265060165114212745244) (lf 10537312389) (lf 10537312389)) (node (lf 12953559197) (lf 81367618715656) (lf 12953559197) (lf 12953559197)) (node (lf 105180088500219139439820828) (lf 1098971775352242218) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 2105591)) (node (node (lf 121506572181645) (lf 13422461000) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729259987013) (lf 134148204068872) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 1098987168514752568) (lf 15906676933) (lf 15906676933)) (lf 3490079))) (node (node (node (lf 4630618117) (lf 3293533) (lf 4630618117) (lf 4630618117)) (node (lf 16040452267) (lf 7527172407557188288576) (lf 16040452267) (lf 16040452267)) (node (lf 50033618231379) (lf 990873288056438804) (lf 50033618231379) (lf 50033618231379)) (node (lf 1990771) (lf 134153707094086) (lf 1990771) (lf 1990771))) (node (node (lf 3154239499) (lf 102264245534736) (lf 3154239499) (lf 3154239499)) (node (lf 11437512784544570728498) (lf 1564680) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 66526426882121) (lf 909834881834975268) (lf 66526426882121) (lf 66526426882121)) (lf 113643749955258445145505848)) (node (node (lf 14429905047) (lf 102266258800686) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705568800) (lf 882798990016725000) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 778319) (lf 8707709977384637136946) (lf 778319) (lf 778319)) (lf 8657969217)) (node (node (lf 778255) (lf 131955220676686) (lf 778255) (lf 778255)) (node (lf 1663051) (lf 801717703244398604) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860044900) (lf 1098999263142838328) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3162419))) (node (node (node (lf 1630343) (lf 3260777) (lf 1630343) (lf 1630343)) (node (lf 92484965266054652776169490) (lf 918844280784126024) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 48933972369477) (lf 7969885233938512265236) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846315699) (lf 9003074068540780544074) (lf 16846315699) (lf 16846315699))) (node (node (lf 1224996691971784716) (lf 981863889644453904) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 67624059232299) (lf 860290894866645042) (lf 67624059232299) (lf 67624059232299)) (node (lf 16711950553) (lf 852004) (lf 16711950553) (lf 16711950553)) (lf 16846250203)) (node (node (lf 14698127515) (lf 119858847760436) (lf 14698127515) (lf 14698127515)) (node (lf 97926681115941660810297348) (lf 12616957960) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564941984) (lf 909824988243640370) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3285391)) (node (node (lf 4362346525) (lf 7379508373079091216430) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478226456770) (lf 8117450174931155845132) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943787) (lf 7969903270327254335548) (lf 16040943787) (lf 16040943787)) (lf 3506497))) (node (node (node (lf 13624254603) (lf 3424627) (lf 13624254603) (lf 13624254603)) (node (lf 33538930286643) (lf 927853679062138956) (lf 33538930286643) (lf 33538930286643)) (node (lf 51132995510293) (lf 990873288862040084) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114357) (lf 8117540285406610391122) (lf 16712114357) (lf 16712114357))) (node (node (lf 12013723795) (lf 7084360458003596869660) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150619963546) (lf 14093639762) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8191345281055680184474) (lf 11408965674) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 16443613373)) (node (node (lf 51131384569869) (lf 117660227125306) (lf 51131384569869) (lf 51131384569869)) (node (lf 98531217821732469624815622) (lf 945866977925742600) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990891) (lf 945859281344233528) (lf 1990891) (lf 1990891)) (lf 3440913)) (node (node (lf 417827) (lf 7600959377255090946100) (lf 417827) (lf 417827)) (node (lf 12249124504285601153092) (lf 9396092940) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16175177957) (lf 111063828348996) (lf 16175177957) (lf 16175177957)) (lf 3424585)))) (node (node (node (node (lf 1597575) (lf 3408215) (lf 1597575) (lf 1597575)) (node (lf 129205167022219) (lf 900819986669961270) (lf 129205167022219) (lf 129205167022219)) (node (lf 12322920488879339945998) (lf 1098959680723779604) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8855513644349823500462) (lf 990899677141106756) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 112709673787525) (lf 12080144436) (lf 112709673787525) (lf 112709673787525)) (node (lf 93091568025196665124454420) (lf 1080983764853276756) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804116066455) (lf 458788) (lf 135804116066455) (lf 135804116066455)) (lf 2039929)) (node (node (lf 810733704834072708) (lf 8265069172313467502620) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516155) (lf 9932275720) (lf 516155) (lf 516155)) (node (lf 123709890977997) (lf 11945836594) (lf 123709890977997) (lf 123709890977997)) (lf 2056431)) (node (node (lf 8117288054694580748428) (lf 131954818023496) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57729259986953) (lf 7748299120674179547148) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 14093533240) (lf 7449944167) (lf 7449944167)) (lf 3227941))) (node (node (node (lf 10000375941) (lf 3408225) (lf 10000375941) (lf 10000375941)) (node (lf 11745452175) (lf 9150485886046581620800) (lf 11745452175) (lf 11745452175)) (node (lf 102158438002440724053245970) (lf 846758100785922068) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896979) (lf 8707836089169320017990) (lf 7986896979) (lf 7986896979))) (node (node (lf 11745239183) (lf 9664364560) (lf 11745239183) (lf 11745239183)) (node (lf 16577388695) (lf 9395757068) (lf 16577388695) (lf 16577388695)) (node (lf 66526963769417) (lf 107759119400996) (lf 66526963769417) (lf 66526963769417)) (lf 140754200477940)) (node (node (lf 118757994446996) (lf 11677630510) (lf 118757994446996) (lf 118757994446996)) (node (lf 565315) (lf 882803388063301640) (lf 565315) (lf 565315)) (node (lf 1827023) (lf 7748515314347014651954) (lf 1827023) (lf 1827023)) (lf 2105569)) (node (node (lf 1319055) (lf 15033172052) (lf 1319055) (lf 1319055)) (node (lf 99740291179273090748661770) (lf 909804095509299212) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196226605860028488) (lf 7305793462074738245692) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3424565))) (node (node (node (lf 9740205138888510980100) (lf 3195245) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 100617462112403) (lf 8855355999663247949896) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327672045651) (lf 115458653700116) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528306159701) (lf 129756465823826) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10805715085) (lf 100066027552796) (lf 10805715085) (lf 10805715085)) (node (lf 94905178124558541550665754) (lf 778296) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398278219) (lf 1098993765584617508) (lf 51133398278219) (lf 51133398278219)) (lf 16846332125)) (node (node (lf 14698111115) (lf 102266795671606) (lf 14698111115) (lf 14698111115)) (node (lf 125907571875973) (lf 891820483057057800) (lf 125907571875973) (lf 125907571875973)) (node (lf 942181) (lf 120958225186866) (lf 942181) (lf 942181)) (lf 3178761)) (node (node (lf 6510092321) (lf 900815588623450158) (lf 6510092321) (lf 6510092321)) (node (lf 8634058124478159274122) (lf 108861046964236) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224444023324234301610) (lf 12617318460) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195205))) (node (node (node (lf 13624369291) (lf 3309941) (lf 13624369291) (lf 13624369291)) (node (lf 33538661834789) (lf 1080976068271833164) (lf 33538661834789) (lf 33538661834789)) (node (lf 102762974726248130400518164) (lf 11408850980) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023543) (lf 1062964968028962898) (lf 2023543) (lf 2023543))) (node (node (lf 14161436819) (lf 7379562406379015110684) (lf 14161436819) (lf 14161436819)) (node (lf 35738222026781) (lf 1564776) (lf 35738222026781) (lf 35738222026781)) (node (lf 1810525) (lf 9002902914162754109482) (lf 1810525) (lf 1810525)) (lf 1153058959936815292)) (node (node (lf 85837127663780156267462668) (lf 136351925076026) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 113812943986823) (lf 14496235528) (lf 113812943986823) (lf 113812943986823)) (node (lf 1876069) (lf 1098981670956531768) (lf 1876069) (lf 1876069)) (lf 3178773)) (node (node (lf 10773348927598900822020) (lf 8265042163909842763828) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130306960629963) (lf 945832894541742092) (lf 130306960629963) (lf 130306960629963)) (node (lf 1080994218402152652) (lf 9002920942854914785348) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3342667))))))
set_option maxRecDepth 524288 in
private def p31402 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfcc5f74fd198a2387422d8e149f9f31e471184651cf93f3638b871d0df9113e32c844e9f8f3f1c47a4fcb8a7a1a5c1c084a6889f03fc2274a878a12143c5564919950e24c42868918950f143c2898a869f9314c439c85471e820cd2270c14d086e13827e3c99105fe25fa7e2c03f1dd93f0e29c84d503da1cfc2aa4efd80823bf217ac32705e93f060dd81c302793efe26a81ed0aa91eae3e687aa86d70fe41b54fbd9f6607840e181a09f7703d42284fb984e6009c10c815d05ed3ede29d853d08953ed62d585a70e5509660fb82589f67078409e4fb1869a03d42274faf8da20bd260bcfaf182e117460c4faf88ee119466e4fad8b8e07d478e4f378e7a3cda7d5c74106793ea61a6844e9f4f168c02685bb00c23e9642c876790761d9a7d1c1e902893b6619281eb062a0cf23d6ced90f593e86059822e85ef0c9c17b4f9f864e1b4417b4f9d82aa068a71ec5dd0102089a70cc5850b7537ce30d86170af930260fa8069042d15663a4855897d72fac70c839f1be52fae1d283991c792f3e5e78beb17ae0f946044beb979e2fac1f18bda97db0e942c2835697d70fa45e7cbed17d60fbc5e74f9b8e3a1c543624f99825a12927cbc3270c96193c17c4e2187d60f9c7104f95806e3e2a7c9c1bb1f23070c09f4f8f864e192c32782f29f1b07d403782169f17162c1ac47e590761f927c4c1bb038605125c9c0e900720a742338ef717131e0c085478590761e123c3c7cd0f0d2d9e5c48b9308c62d9a7c3c10302f53e1625d85469f070c943a681f106793e063a685569eff18247bec323016620f444987ad045d08b63048323016608b27bdc5310e6a15227bcc5890bd93dde2c685c703ea01a478c82151eeb1e9c3cd4f739eae1cec3954f6f8e9a3dba7b8c06f04291ede44587b69edf14e40f885589edb07a47b5c0c101c1051e337857c8287050c0de81469e7f0c7479f4f6980620d52133c0270266099c1604f6780ee0f627b2c15702a60f627b1c44715153d8644987ac839f07040e780e082f314c42a481791ebf20fc3c5c88f0f153d760f58f5b825a05127acced910053d5e36686cb0af93d5628289a8815f175430f40ab815600540574f5380ee0f6a7a6cf511c123d346fb4f519ea20f9c1f28bf89ea3392c1f98be69e9f1b3c29387029e9b0fb41f28bd0885f14fc065842e9e9701dc1ee4f4996c22e141f98b109e8f3d1c70483f117f13d1e1f783f517a13d165fa8e6d07e638127a1c53103be3cfc2a48f418fae211642388449e7f077c19b4f3d807e03bc0134f3b825607ac0a242df8d92053c16f4f39864e1b6479bc60d0e553cd602183669e67196407f826e834f19242be868d0cf906960d281bb034d3c762b38f1d0bd93cc6144847b01ce04320ffc58703fd3cbe0fe8f2d80be3cae3ce8761911a1d82794c03f032a047a793c04d00c11b1e368872a8d871b1c38b86c29e4b1cf437e4f2390c21e7a790c3f50bd93c7e3a887dc9e3b2174445884a9e3711e43354f1983e600d41004f178b8a17a278ac5c70bd13c4e0f581409e2307840a04f0f814a060c0c681d09e1b0d542f68f0b8fc2218644188609e130a643354f078bc616e23adc7e50eb63c163d181fc8eaf1d5c43e866a9e071a6c09b82c08ff31fe444587dc9e031fe4445879a9dff15ec2b68efd880e0daa77dc6570db609c277cc46701d2043277bc591053a080277ac69b026e1292779c1d90372151c3c9889310793bc608687838f4221a43c14eef8d9e13e2776c07501493ba629c85588bdf0d2c77445eb8bde15742f54eeb8b8a0fa42f64ee98bba02041ed47558b061d843b387550eb621ec42c86690ac616ea773c5610b713b9603a8ee384660892077c0f101de0742217c61d085d1c1e0cb81950e090d961a383648e0b1c1438a87069d5f0a947574ee18d56366276fc12b02793b7629f842e8fe320ec3f84edb8e2618b44488ed9912621aa76bc88b0ff11fa61a3836a8ea31d443f448518fd2222c4284ed588123362760c3471d811e9e44587a69da7008408f4ec78b8e3b1a003c0070006171c10a47c7825a07423aec75d0f8d204e3ab88129da3168c1ba4ecf880a0daa766c5bb10a71d544294ecb8b76158c33147eb8eaa1faa764c7fb110620421b4c34706d13b1e42e85ec9d8b17b4761c7f911162172760c59906d51ee6079811e8f531ee444187a89d7f03d408f4ebd90861de643887789d7704c409a8026826704cc09780269d7304a409380269d6f1b3c0ab84f89d6b02cc06c4335863a0cd2759ceb305fa25e44bd850112e93ace4c3898b0a022632758ceb108aa11a46c24eb19b0e11746d54eaf81e63ab6327826e9d5706f40e181a29d5307846cdc12b028936067548d9b07e63602754c3ed07ce3632753cdb70532328a752c47508ba36c25b8c397074a0e845b841fd83e607f2751c57304ca083a750cea31d4a3a8274fce9f1d4e09dc1458c8a9d4f34bc13c8caa9d4b3a9465a82791a713a8e751828f04ee0a2c64a4ea584fa0a4c6424ea19d423a8e75182830532320a751cca904fe34aa750cc971a320a1c6bf4e9f9a3e327c13f8d749d3b013c02981d09d2b010474a4e9b807e047a74cc45708d231b25ccce971d3200ac0178b989d333a5c589803516153a5e016803300722c32742ce97180e0fc47424e9787e60fbc6014e9587fa0daa749c1df0665) (ReplayFast.packedGroup 6 0x1cfc2949024a09b0804825c7a50fcd41260e5813c8d931b241dc84e4a08f02e421050458db613f2821c689024a123a820c12b058140fe059877aa07b00fc053477b866a1dec06b42698daa056413482f88f1320ac3c4503b8222009a81cc1bf039604fa81bc59706c540d60f3852b0aad40ce0ab84faa063181c20f502f8b5a0e3a816c1c501c140ae1e284faa053163478c90279e4617b2812c1ef0aad408e1e48082a0430f14217470982c21b6c27d462f86f610b2314c62f0e1218a280fc1d7203b1cdc19a477b8ef61f5a80dc739066940667af817ca02f21143d950158e720cd4809cf410a914046437862ca01f01dc056500d82fa3d7c2a44fdf8c0e0dbc21048758fb221d27e8c1ed09aa3ba27d3cf950a953e862a48f95908a21ca7c5c8130fc53e161f38cb89f03072c0a24f719d7a03627b4c07901023b727a3c1b9109d3d1606b862b0efb1df443a4f438c2210c279bc6110c693cc61bd84a69e5f02d406c4f2181fe19641384f1b8026007408f42438656090a0d5c50903553c3e01f8f0e84cf0ca413341478b2a051a779c5311de53c3619f8f0c9d97160c7654f0989763e1277bc39f1f4d05e60ec81789da300bc7974e9398d63f42270c53309c138862c48f1a97db16447844b938b123c8244cc31d1e85225e7a38f44912b14cc7ef489387da3882448c3f31f29223e0188bec911b1b3479b436b86960daa445c3231f4114e629c8f80910f07cc5c94883867e3e2a43ec33f1ed121de2e58f7090e30d04768484780723bda0ffc1f303fd20ee01d8f3084af07dc12b41f983e607e219bc31d066d084e0fa8212842f07d410b421583ea08521e1c343078520be0ed8eb48a9314c42a4437186820dc21bbc34106ed0ae619082b8845f0c8c11743bf86860efa15bc321056d08c6191823084570c8c11541fb83e607ea100c1f30401096e0fb825a8fb70c747494333863a0cca198c31d06610cbe18e832e86ab0cfc1aa4353867e0d4a1acc33f06b110fe1a2843e86e70d041b9437586820dd21bcc34106f110ee1a2843a88870d14221443d868a10f2272c53309c9107e29b841e8f271f6c3c947d98fb61f623dac7db0f691df63ed877c8373211c0dc478f908e1e3a404c84710111f36423882e8ef7211c3bd47a58f9a1e923b8c7cd0ee11da63e687688f7b1f343de40119076004241bc83b106d20a641d88288edf20ec3b7481590762052437c87110dd201e43888068c8f221c323481b910e206a3dfc8870f7d208644388208fef221c3fb482d911e20b240cc88f1031200644788009097224c425475991261d62415c89310552076449881c9007224c40147c991261f22434c86910f920d64348834904f21a441347cb90d21f2a3e2c8690f8920ce44188328ff7220c3fd476d91061db2412c88d10491f0e44687c28f33222c3cc474f91161d3a406c88b10191c4e44c8712909f225c389484d912a1c4a425c8910e25191e43b86468acf21342b347999096159a3cbc84f0acd06e63cb81b88f2b1e540dc47938f3206e23acc793037100463ac80108ea71d4c008474f8e9e0042805c41707b9402602187e889c714cc27144898a6a1222246c5350919122e29a848a891f14d424744218a6e10821dec34307790f061a183c087770d0c1dd4441868a11022a3c5310a8d150e29885428a8b14c42a24e9988e23a62767c3471d9d3fce29d8ff29fd7077c7f54fdb864e3f6a777c53b1ddd156629c85589f570c947d54fbf8a723efa77ec3471df93e6629e8f989f5f0c9c7d74fbb869a3eea803c1dd1ef53cfe39c8f3e9f1b172c7c64f6586963d927b3c34b1ecd3d2e1a58f4a9e33163478c42df863e0b7a7a9c34b1ea53bfe0208efe9e6b0d1c79a4eb78a4e3ada219c53f08653a561a58e9486cf0d1c1b344f58a7613d21b1c34706c50f7e1a583de87b30d2c1ec43d786960f5a216c53f085910ae29f842a886314fc218444b869a112a17cc32705f10bce19382f285e30c9c1784453869a114a226c34d08990e3e1a4838e895314f425444a78a7a129a252c53d09490b0619482c087230d241c8438d86920e321c4c34907110e2e1a4838a87b70d2c1ed43dd86960f72228c34d08a1128629e84a0894714f4251433d864a0cf22aac5390aa913f629d84fc89f314ec27c44f78a7613da27dc53b09f5154e29c85528aa314e42a845578a72155a7f8c3491fe13f2e2678fca9f6f0d347db4ef58a7a3bd2781c3291e0540160218ec0a00706140e847c1910e1f02800c04f03a13ffe1ab87e510fd3ff611a8ffb80f208927fcc78510fd3fde2d586be9d9f165c7674ff58be217dc2be4ff382be3bba121c72b048607427f8c0570b5a0e427f7c6d10d9609ca063c0c70186009a1abc33f06ad3fb6194869102560b027f5c5310e72151a7f4cfd90c6931ae635845908e611bc6234fe785fe3f92635cc6b08ce118c6244c6b98d611ec706444f869a113a7f2c50f1f913f2e0968fca9fc7075c17f814b02f506ae0a585351fbe10dc415882d1126223c3c4881f02f606ac2464fe18e6212ec2878fd50f230764424817b0fb61e427e4c1df1f913f7e0a786c9086e138a7eec1e902793f6e36882f2982f305c65d8c1308c232f22a5c5310a953f66307860d0af93e1629887311f0a1acc7ebc841110b221c4424fd58a62076428785469fa708cc1114bef87ca)) (q (ReplayFast.packedGroup 6 0x240268d97071a0e3c20c8481087e10f42b284dd07ba367467fc3ed077d017e40687510052005c00a8013068a1d3c034806b1aa209c402f839f19fe0e3c240843d09ba0f746ce4cff99fe0b846e9405f94ae022402f4d51802a004c6ac83dd07b6137420c843d09020e3c6a88871873e21c28f0cc6523be3a446768c0b23c2478e1488dbaa3c303a401491daa3bf221c66b51dd8f0e205a7bac5c703fa3dd460451db97123c628ecc12d0945475e1f98354a3ab19ec37f51d380fe020417b50ef8d3643ba762c06b0b8a0fb476283bea3a300d40178b0ea39f03b413f825b238608028e6c2a5219d472e32691c989ce3eea8e3c593007a08028e2c5910c7a080412c91c38f6e1e6a84cc1d72131413601e904ca233446408651bd81da46f28e0c593007a07f28dfc75b06b146f63228440a377039c08251b9801a096a8dbc2d5129122263ec8888a29710048a547bd84b61ef43cb51b58e661ad444487d9066d46ce27391a908a146c61f78882a35f137c22047878f0e042a8d6c017004202a28d5c01b015146a600b8021014d469e78585e8a34b18ec33551a3819e016a8a9d153110146863558668a33f03a408551578806455a5c9c5c71725465e26f83c095df3c8c2f44acd8bd245744334ab7a32e2b3457f858703fa1e8c3b38aef156e46761cf8f26a3371ac42dd5199a09607fa8cbcacd005e2ada8cac3b306d144ce16a9132a327168c2dc51918c9a3ea28c7c64d0af946360ca80aca3170a4c1005189864e0ca419591598446456411051878cee1afa8c2c0ed0e9d460e2b485710bfd46060798272a2ff441c3d6888aa2fb00c47934f538ba23d4a8bdc4e708951c6e38d87250d7d45de01e9177040143f601c90fca2f341c42db51778f3a214c88b51758eae1e828b9d16103f945c60348092a2bb1e940fe4aefa2ba2bba8b7c04d22c145b61cf804d0ebe01828b5c02f050e07fa886d10d1c41159e2b385baa2d3171c3cc5167802e1fa28b2c5910401458e2c3907303fd45867958060a2bf3cac0fe4815902a1e8a8aec3290656456e2d68057041d447e01c8291223d45662b8801b041d455e2e88f4aa2ab16341008f231dd5454e3d28200a2a300fc0cb900ea29f1e3c0bd514d8f461dbc04a43718b460dc28a5c4e71e95452603785cb0781451e0358094a28b1aa42398668a287166477e51418f4221a4332513f88121fa289ec31911c544ee07f865904e544e602087e8a26f21842f3513588120d9a899c003000a085c3d4825aa26321ac316422b8c1208ac3da8712a25f07340e0813ca2230c9c19591208f7718f4073912f04b244443dd512f858e3fe60858ff90cd144b6327826ca25741fc04a512980d20252893c2d5224b171c6045123832e3a6a890c0750441447e085878303fd44762cb840506c50dde1cf85a3009a0dda88dc039222544663c18200a22f0e5c2d18e18a22b12447d8511397120802888c7850215443e334910d90d21e82885c63d0cd144263268fbaa20f1824315477b8e6e076c3bd51058ae60e34224c449095141de32b9076a20730cc6d4829d193d440601c81f8a1ff18243165079817241e209fc12d027d107e0ee80b5083e152a87ec0611e56080287dc1610db613e284ec0bb017a009a29cc73f213907c60f88538a1f30ee472350f783de3ba287ac1dd0a9543ce2c9835684bf04cc013825f05813cf603a8f3ca03340642a342b98d0e0ae2878d0f11b721ab474850f18d521ac46de50ef826e12a2876c6850d69394e5e788931bf60fcc72950eb81fa03e40e850e983463e740a982269d0b3a1470b50e782aa0c340ce50e5864e05540e850e382aa0bda870c4d506d102860f180a1017a0382844cea3211142ce11286152165437e30e90dd819610c2811c153018a408a86dc275218a3a8286cc25121af079418b8faaa1ab01d4869c5d3044942161889084a037077c80d505b8a4a416a868c1551f5d433e327867ca19b05342848f86a10f212c84350cb9d7a035a849c73503ba424a3cac79501ad431e863815b04d5431e79990c704d943262ed82269df709c477d865909f1431e32b84f8883f107c403c80710850b7e12a82dea18b03cc13550c3826e129a860c12d094d42fe1e6815f09f542f61e287150e3213ec0e28edca17700fc05250b9825a3cc285bc253058142d60e284fa8acf214c2b347e78ee21f9a831c8530fbd079e0f39062a167177476e50b18b520e3a815c6cf205542be3a48fd0a15b0dfc21650ab89aa3dba854c73f1fa1429e2b585770cf942964108840a1471c0c850c71f0c69427e39f9054a13b14a42ab509b905a20fa84cc33502fa1e3e3c787d6a12f02d406b5095a0960d5a849c607016a3d12848c12d0951423e329869ca11b05440a98026a11719347d85089857609ba3cac7790f2920164168804a10f21ac315508582aa3e7a841c5990cf9420638b871d0e0541fe3b88866a0fb1a4c395507b877241e6305841ea0ef194c39550758c1608c2839c5bb20e3214c3ce506f8fae21142a5506d806e0252835c6d905ed41a636785210e05419e3a7879b0401419605986091e89418e3a48556a0c3174c111505f8b320da23e3c53d0f8d40ee08b903aa0bb132c7ad50358e7e40d282dc6cf02ae40aa82cc1df20293e9e7d3862aa0af1cfc294905583da155a829c85310bd41460208364a09f) (ReplayFast.packedGroup 6 0xf41aa51f78b0a47da927c04107fa403a926c0692497171c10a5249874611c41ab52478b1e0e8c1ab524589ce0f72921c0ef023d49061e480c50859430e34d90c283cf148c0f3523f82ae13e291ec291052a2cca91dc1c3037a067a882c01d0262441291cc5d507bd48de2d2838ca46b01440e8523383c602f40e85231a46248cc916839f1c0d48ce9158b60a46348c49158b5ea46348b46f8522f96722c445c28f77165d2bce0738af28f0f1e1c142829d1ac91e1e3c38c68a45b0e941cc8e32a4572e0c1cb8b6ea45341dc138453f8a7e03040e851bd87c6137c8de851d244f20cc40852258bba0204296852707b9488e30a857ca17b147c1e290bd0aae06ec0df84fb0e3e3b7244cc7391131488605a86070841487e03f84ef07b9121e01e8486a43b01d4113521b8e321c7c37e52198e761af20f2c1e50679426e2568895213615120bec1d902f9485e22691678ada459a90ac63d04b146be2cc9138a23303a48d74af380724462568c1951f892aee5798abb073e2b44017916f06c1484e26c867ca4231d6c1ab520f8522080267fc4df19fe345a241c48314c548362f187f18fe21e8a579c53f0a7a3fc4579520b8b0e0a4488f800b21f948260ca90baa40f119c3345195807e16648ca47818ec21e02889c03901d2444a902c0750449480e2e98ee4a4033fc41d748a988ba0f8c45451358b2e010489a51ff80820da28b4c1f50b0245a28fec26f05f11ef607686450f7947ee0158ef6a3f318ec33451f7874a21f28aec58722b92a860ef8739066e3d047f547e78fce0d520b7caa115461414493405d82de034c02e4ecd9d9a21ea8fac0f304e147ce119820ea3e300d40fe51bd89be46f28f7c64f01e60a9413847cd8c761f3289fc0410b2e44fa8f6cfd70d6d47ae1f285c51022204c3fd87e30782000c44147578eae1f8a8f4c4092009479e20291e58b2e4022826c3e706b13d1e00b844c890f41341ac4485810217741ef441d8c9e09c220dc487090a107420d8f46a3c7006c05251e180360f7a8dfc03d237d47761f88358a32f0b04130820b0af941d605c9074a2eb0fac0b989128edb07648af85488ec7130c048c8250fbd017602e80910eda1d8a8b2d011066d457e7ca862ca02340443ea5145a2be01927dbc64d1f6d418e07a844ca05f17441eb502d8db6058417b4f0580ae40ba77cc30f1f5d3bc63a186c48d8f1cf43634e3fa0c616e26e9d0eb1f5136760dd902c9b2f160c8a24d1780d60fac8cb4b2996520a1c1448b1296532c5414e8b2899ff15942204cc98ede3c12662cef11e31139602184e5163d326e391863496170a6410044e5970e13945974ac58d9e13d2454c4df14f51f3677c87ab8f0a21fc33544e580521392341c5d30bfd1396272829d22c91a0611990d289cb164414e84670c7645d21b0c58703f90d7e2e883da82cf17741ee408f8082010c0148015002616642cb836106be017c3d58467170e004c00a80290f56023c2338bfa811f004c00a80290f56119c66d8013002a00a43d584671cea004c00a80290f56118422d846702ce15fc2b481fd0f461d9c047919d005207f43cd8ed70026393421f8e3708320e32047c0290afe07f43cf88610f461dbc3b387850f3620343a884670ad615a400a801307ba0f6c20c85e3011e13740748e37071e1204221856509ca0414148910289cb02342f6408f8ad600541ed83dd0a7603a4233845b08c215a40148013011e04140b88ab71cde39a471b8de309da0e3c21184970de61caa047c10300b6002404741678afe15a47488ced1816478c0098f190f421f143d187850f3620340f980e900520d14454820f056636ec1658105059a075c399817102ce0cd43e987d7110a1f34359870d0d0a1a0434184430f32171427248a9845208cc7bb8d168f57319458f857f173a1eac634856b0afe15a460a8c5b07ba0f6c0fe879b0ea210642f1845f08b218ec62981fd0a761e84434838f08462b146318c6109da125c39586f3187a0a6433286ab18651eae6338c1507da17142d8d02703f9042e005806080bf00a400a801323c2017c0858b9d18ce15ac2bf8569182a31a40fe879f10c21e6c0f983450c761eac62d85c507da1e642f485b114ad21c618882708f5718ec0fe879b101a1d441ee83db09ba1064220843b001612041c7887118a51e1e1438c28887f01ac2e28cfe821715fc5928b13164e2c2c31d810b1e321e8443486690d562c5a085c293162d017e0148017002a004c02f810b110e2cba085c0e90afe1e1c21f8d970ad615a464582890215178e2d1839f009a0dd2085d19f0efe2034085443f8ad215fc6ce863b01d215b42b58345198a09d414d829504e21eac3f9881710b610fc220848109ba0e3c1ee8c9b0b460e7c02683750b7222a452b83b90f2e178c66747ab85a61eac6538c97224a0b8463e4cc58ad215fc6ce80e90ad64774085c63b01d210fc220848109ba0e3c1ee810b0f021d84662919d19913316662839f198d331652b8f2707da33126cec0e91b2f0a748894b89873e38fa3c3c0e91712444c5c487870c76220433486ab174d1e1e5c480e90f0d356636886fe97130a7414a8ba680bf017c5c44d518b460e7c2dd4b8981d22ecc88f8bca80bf39d45c3856d0ad615fc2b48cdb01d200a400a801303e607f488f879b0f463b5c4068767171209d4142829700be))) (q (q (ReplayFast.packedGroup 6 0x4cde39185cd048e093c98285fd265607a497f813d0226046c99a840901320ebc2d2861f06fe4b5a99ac1e9260a4274070532da65a23c2999c5fd048e093c98285cd0e521c7c3938719061e3ebc1318fb50af94cc638c8723230d4cbe17f897ca65b0bfc4bd532ba32e4ca404c809f02654b3e09b91969f5f3f6c9678faea65306f40e580e0a5634c4c09e92f5023602b292bc68509112f265e48272a01b0f9c6cc4e5385ee495c1794dfd82924ac25e7c1dd2019224e5e78e5311260fd41f88dfca01b0234288900ca64f3c8487750338a4640ca876cd6f1afa0f946b94889911243b2992c4cb02814c8e14b8c68a64336943548da8a63f368473486ab1cc930be6178d19050a325a98ec1df0a954006394872725fe400410750b9899e42e298dc0ff08a14c6629086fca62f2e3414993159c1638dc1cc8b86a62704ac97f531182323eca987c1bb0aad4c366d48c33053635d2985d07103f54c261cb919282fb052c0be4bc98e521c9c07b8bc8a60f0e3c216530586920d2c2ba9303818210b2528c7310e662942768c04d1da14c062c690fca5ff014c9734e2f96fe38bc1cf8e6484bf082412f4deb9bd60e841d38b529bd737241d18b5a96b337ac6e283a516b14bf6282850f14c94bee5bf8e03074a399297cc5a5071115e62b485789d770824133434d869a3aea510c2c9144115e62b5861e8aeb15d42bc52e78e521c7c393871925cd4bde2ea83daa5eb1ca439392f380e601c40e852f180820292977c05107192fae342836f17d6123a976c5d704494bae1d783b5099e0e42974c4cf21814b9e7da820ea5af3ae496b8026a5cb04647de4ef3896a049477952e3830602b277cc25d1df2070c16052e18026006c0564269804a09a47ec4ef38a0a053477952df8e3e1c6437f840b0e014b7618190cca5b704ac7d152d9827a044c08d909ca24703cc89152d7822604f296ac4450cb549961649264a5a715cc2bb861e877325441dc8956a5a34b4446e82ff12914b4618182fd11c14b360aa92cca3b70bcc8ed82f4a59f057411245798af2187a3dec1f70f794b3638f830d21c64b340ce4f8782960c047c352cd8bae4812965c71f0e320c6437f52c98e521c9c0c3811d213a0742963c5cd0bfd488e30c9222a58b19bc37e528f85864a3a961c7190e4613643624135894a128409a838c869b0d341a484a0a5830d3432c857ca57f062c056525d858e4972130c26120814af695e89d30966272295ec4bf096e271275dcebb094d4aee326867ca57310dc71652b782ae114295ac0cd03a122b60ec88aca567149427d417d82fa1512958c43509f94abe18886fea55b0fd45ea4c75894e31d425048059f5213f20a7c14f100a1b22955c52720654aa6398854aa54f023447252a58d92266a951c25d1e054a8668683a519f14a7e092848c9ebf1bec0f84b338e321c8c35f47918f2215223c3c78719b630541448c8a82fb3d7c0be418183022cca94ecbf70d562fea94dcb1117ee0e945e85299858e275263ac13108a12f5e1a8851317ad315e6248c57072e31d294bc25d1df11d4e3b08752a02713ec27a815b1f51189e2da81df0c4d1f6e39c90130fb54a567dd8f98a5271cd42a54a4f8a0e293a2a1c7350a854a4629084faa51f0c0c9314beb836a10825b8cbeb16e14a365978cb9074a335a313c4bf0c4d4a2e2d19162a4f700f41ac5145a4f62e12313c7350c4e152a6c0c02f22892f2607d81d0977f36045e48bbd07ca2efa932c30324c94a260b0815908a14a1e01791d1073e01347965285970a39c41cf8e348eb700f43ad5137a26e1e7a003c85d10ce1e9c3d2800703f949ee70483991c692d1e6c18b4d07323642594c0fb24f51d6e3ad9250835300d4664917083032ca45938285168d05fe0bf81a90301475638f871923a94a0e0a581031fc14a0614e847b241d49fe6dc8b4f074a363293cc40706c9333e0399278976333045d883e7199d47b639891eca4e7149437e4b3396522cca5c6cb2f24e632e25b8cb8d16e22d9293ec05509320e3a93dc2e304e1478e00991e2a4d7336c13e8c8a92db49ac4b682c3132149e60c480a4a4ef0f9443e526383be498a93ac4cb218149ce1cc8cc6a4e3123c40e87f4a4df00b4596526d85ce089a935c2c505922582934c0f304dd499e0cd80aaa4cb3fac7a087daa4c71ce483787da9d1b1aac74652618042029292fd0eb08a547b625f91ed0a95497634386b69faf3f5c2a54627908621bc313525ba4b632dc1f68ba8a4b70fcc1f28baa9caf01d40544c0d9c52395c1f38c0ca4b303dc137525781f609ba71fce3f06a949560869253801a02528edc07d04491ef61a287bc8f9b119c3e651cf8c8a473a662c03519893ede01a91da9ba73edc6e947bb852a1eea2bdc5d52015099e2bd82669e1b162c78651a18b0646828dec45d2379426e280909aa38b0a1c8e2517f8c1245fa8bbc58522ed43f614890fca113014c844503f83b640fa923c46f248d48ae916922aa41f164c24351dd8072483a826c0372099446623091188d8f0c9c363513d806e477283dc31522791b2605c907a829f053c364501583ba4052270c50909c149462c99250a3a300bc1b0505d807a4742224c693089140ae292902a912307b482e488f867e224243bc33f111d07d60fa8876908f07cc42347db8e721f6a76cc7411db13ade29d8eb6a4a3) (ReplayFast.packedGroup 6 0x1d243088557037e10c2612ce9d041d3016643829d050e30925f1cbd517c60e5c60253878b5a0e32864c2e92191321e6098289190d4e1632a86510e5532ee22f8cba99bb118c66e53838c961924395488983b61ccc44483368fa31b4417c432f8f161f4419752ff83be4bfa87fc68d0d1615f23bec737105e1df487f53818ba648726d5c7431fea1a2c33786be8c57181c3154d879b5636d42318d869e630dec79881cb086131d636786cb0e3a133490c867518ea0e047ab50f58e6a43d21e9c3d308654dfe39d86fca6fb0dec86f537b8e5e43d44208843110a21bc35984a78e1e18b2032c66f2431018e34784a68003019400080629077163c41d863d0f554de61c492f926ef16a43954f939f26067a9bac413081e4dce2cb8368a6e33adc367908b0df92fae25b8beaa6df1d1426b85549d03117423a8e80a6db045c088832b018e07440a9903aa6d7076c43a53698ad20da29a0c1db06691eb6304822f0f5a1ece39793408c17182c83c87b3045d2fae303872f0b6a18b4436887310422faa3c1c03904021e0c0824beb90122faa9a1d34308554d9e326844a92eb261c4a982fd12e94d963038874914f229c01353638c9e09ca9a1c38f00a23b72889c04306c941be39793429e7f47d409e4b038e66077c79f84bf20dd1ece40487b295772aec581410f83da135c3a28ee88213164c2329112800b043c00281088edb1cd43b64d3f81d2039c69f5249805a4922844c0f721114c0e2c99302a68f1b449a34a518e5e2942948c6cf2521411e3059046a20b1a4c88252478062491a9b0c02f03fd4aae2c691f084c31a5413050d18d9e4aaa224c131089129b618890d0883714dc20d405d80560172115c3230455298e5318a6d14ea12b4537535f85521bdc157535d8df61bd4158535b97820fcc6c14e518bca3c2c1a94c039c2e300c1f38e50a6b30fc45e04a6d94c612ec5364a6394ce29ac25a8a62a6af17541eb4e939d2637c41cd8e069d270e541d08e3298d73a4c635847108ae31c29aace3d081d4d4e28a87e190661f829a8c3e317cd142e285851115394d3e03f84f302c54d3628088ee97a7119c5e95349807600f460a4fff8b1e00ec23d8fff0cd94cf603b840301594cd672e8e2d073e2df27f9d01306be00847d48ff29f431cd47d0862a9bdf161c1cf804d1bdd4cb61f98f0c9bd74cb44c64b599bd62d6243ad01d10ea4caa997d32f131d4c6e4c388eb05fe25d2989c2d5239d4c467f9835e971711d422e8b8aa60f165c96350959d723f7261dd1c70b2600f484a4c358b1e33b2618cc311876118c61a504ba38e412c92853058dfe450c38153038b16161467552f58b0e16342c98e24a5b333641f28cca964f2c9c23d84651b612c9e6c784671b092c8696c8b191642118c59352d9a5b211ec2328b8aa5b32db42338b62a59b18f43354a6d896229b2848d09109b54b2e33d86731fb14a8630a8f4b260547566c18b4d074a36928ccd2a11671413e5ab8ddf074a37022b7c2470ade07a498981449e5b0a9c0a14def805e3cb41004bc99d7205122b7d3310add1ca631d86648e4f196498d457980722c622bac58d040115be12782470ade15d4089811b266915d60f49329027915be5e481e9049e091c2ba904f0ade1ca438f87270e32026406e809f260a4c4c09e81d10226009c02b8579075e101c38182a70df915e639184db095215e46f7852509e610326f7cfbb02c615dc99e457987fa0da421685789b970aa437c82ae9967161c87e4b5d96ba37bc6598dcb006246648fb5099858e2262808c67b0b3528ce51989808aeb15d45e4c247063215bc96581e3259a046498881cb02562f222bad3310ae905f60ec817c94631cdc808901e8aeb093c1238a310aea475484c52c9858e237a958c4cf1eb5475612381e9256142660f480e126524b62519c8e505fe25c2518c24f048e15bc38f871914621bf433d8673260a488a518c2470ade4d248ea81e90182093c125871f0e3213fc9838f6d010a14bc9a680ad00424bd40398077025a10b427e836d086a3ea43398eff0dfe0bec5188a33146b12ac1da4a3391c626340ec92c9132128c651884ab0286040451a817f0f161f4480f901b146528d682c88f094633f244788fc914661cdc80f90990fa6052c4108a3124ae28d2519caaf14661ccc0a59098a69b046c989813ca60f4d24983534b89b63e22983c1e901823db49709307015a046c99f53078c324bd403b812d260d4cfe09e8143025a136a8eac615061e4d2c8ea92ed00464cfa9a5c71f0e320c3c816852f0e054d2630c861501821c640f785570a423db44488fd11e964b849835347861e0bda5e4c71f0e321bfc154867317914b3696682a521a14d16875844ca65f4cbc4795343a52616d48af53418b6a18b2636cc6d08c6312a99bc737066d4cce2c9875a856f1a1c15b532b8e6e18aa7cac5430c533e5431452ffa0de3cfa2b7c7230b9a15bc2fe8247049e4c1499581e9209e4cc499992ff262204f40a293370226046c26d85cd0e521c7c393909d01c20744201840b0132058c27a84450b4e15f299fd223267b0c3c1318fae8adf093c12385cd0bfe15e40f48f6d0ade4ac27d3c7351f4d4b2639885471082208492b89888adf0c640f1871f0e3215a42b7867b05621c041558115030e4b2415d9000a6770464158533983be1ce42a58f412035)) (q (ReplayFast.packedGroup 6 0x85a1eac3d51db9023e1b2808f06c53ede096868f09a21292403c0b509663f7c40390f49e0f076428285489ad714b420b4d6783ba4aa26abc4e70e4d35560f58ede9aa716b4781820e80bf0fcc02f8d3c9a9b4a9c45d4d498bb213b41ee4cc5810217741124c89a70a114221ac4ef030e14ba02fc05f086a30a41f09112886b10d41a0805f07da0fd41f083931abe30a46a99009200a15fc2b68d651ac2472464585a31ab607cc31d8b4323a24e543ce879910a63c1a21ac3e107ea0fb402f84351ac20e4c6af8c291aa6352c8049005075a15b46b28d5d19161aa495587a10f3a21a44298ecb08b247246ad4435a22630a202fc3ed07ea0f8402f801700421fa42b58c89086a5102646c29d1f6d32261f0805f002e0d941c98b431912322c6ae8d5b1ac2116ca1d4c8987c2017c00b87e90b320d940718b4302020eb46458d610f0e352c6a49287011a331202fd43d16860f8408083ed07ea17840428d55191a12ac6448d4d06c64fec1b2805f1ab535361fa83ed168650f464684ab191200cc6a64c8d9aaa2d0c6ab8c8d0726322ca1d8d60991b2d0c1f081010bc202141b193fb06ca017c6b38c8d288635aa6abcd57287a0fb4a1f5443874e50ea6abc3f51abd3556a1e8b4307da0fd4a218c891aba35265a183e1006635241b18d4d9ac20eb46458d5b1a9607cc8e8834501d20134943879b01121d3a6a4c5991aca119c6ad4c899f5235242488c891abe31046ab4d499aaa31046b64c899f5212046448c411a9a3242644cd491911510ea1e83ed07ea116c6ad8d5f287f31046a94d49a87e35226a6cd4d287f4e4c1bb543d96860f841f683f50aee15b43f48363002a50fca1e845b2883357c6a992451ab550fe1f683e11ac2322c6a98d5d23a20f6c1d6879b0832352c3a885e2a87b35845a183e10ada0d8c1c98c8b2877160401991d10f4636043c28767011a018400581069a731934620c4e708a1308e1438299053a308a616cc2d050a0a5c69c4c2d988209fc616543989b2050a6cdc1ed1b353b0e7619396a86f143c44c433d8e8e0cf2993d3271e05449e1c98362a0fb01ac0bb83eb0129400e23a913c9ff3449c13f87a70f363c6268cc57708a12c2e12a8d188a7b14f483e47d5a0ee09ca35bc63b01d23fe22a3c0ef023e04e480141ad85c609ca06dc5911615035606a81ad01b5129e39787d30faa221443784a70d6d11fe2a3847f103220fa779c7311de518a631490068d933d64364543588064f2aa19c6770d8550c634886c4a85f18248afc73522be43d2618c4e908952c9e5938c30a85350a45fd542d8e4e43ba9cdc0ed2735470e07691c3273550ae2c381fa9f0b3e1466554299c160fcc73a54279c0e0fcc73854258ba20f72806cbc1201a360aa11c72722120aaa61ac585186950861f98cd8a83f399c72283ed17e5073634882c0838307340e08144a83b00cc0b88094a837163457792aaa8330d3c44b54178cee4862a0ac5c70bd9469683f9128a2a716448a991a4888303a4233863b08811d6e2c983a30eb53d062c391d120e23542416d0f51e824cda3c4c509219a1e2444a481f905a207a30dc32b0c361caa80cc1d92031504e39f85210aa150462908eeea81f133c7cc540d8a4a42fa9fcc15f27f13c460968f10a8171cf431a47e18fc2145aa04c3ad27f5501e21593f51db90f46369857d07a213eaa02c24b1471500e2909054a7ff0584822844f27fd50060b093ff8db60bd219ec1eb06794ff62ca8634a7f716641b1530f8c320e14218434b869616649878362a7bf0d2c2ca93de9e631c6438b8f30a7f3056c01353f7879614942fa840ca7eb071421284fc8f1f07b42ac43338f1e0cca774c73f1dd14fce1be861908613ba60f68ee8a61f0f1c2be52918e3a1c5435f50b5885610b438f90b4a08b058482246d78e7e148498792908da71b4c36b857ca7e3164422f829923494fbe0608430a7db010c1b44f8b8b1e3e2a9f5c723084612a29f4c4cb15394f9e24884e7248a15dc22553e581ea149422653e3906a145a9f0c5cf0ba213d2547c6a9151d4f7e2e8857ca7bb00dc9d887f906a94f6e318872a80df14dc299806f0b960f0a548c5370a6614d42988aa506f62a4287bc73f21ed4f669da93a927814f5e30893d58e8618d235ec68f0d794f4e3d1876700014f463a48634a5df109497753cf8f4a4aaa9e6c82509854cf601f933c8fe31fc41b853cb80ee00fc05453c988064f1e03b80a8a78b0a749b053b18a6e14cc9d853c388f60a7400253c18a6614c428a4f8b88c60d5c7c593bf8a6614d431d843aa44f14cc29a863b08be4efc913843aa77f14cc298845f0a294ef6299853508c618ec4418f8b08754eee3a88372a77314d4298845b098610f44068822a76f01c403b8edca76b14dc29985c507750dc629b853506e14ece41384c2a76301ac1de53af9f1610f29d6c1730a2d10f6299853501d210f29d5c3bd27533b5c41853a7881202aa9d2c7490aa14e8e3a48f36a74301341b9539f8086165c1fd87e8a67b065499e539d8c8a110a9cdc64504b14e6635883a70b7d4e5e2e283c0a72b1e6c8e853938fe64e463d291d0a14b4a4c852848e9ed318447b490d28c1716242f340b98172182a3edc1df0fb54e3e337867524454e3619486910e55059e0408166a70f015c9c3538b83da154a9c4c3190e093a7634786be990f) (q (ReplayFast.packedGroup 6 0x1e0a8b0d16126c152fe3ce94bd90a6464aa28c64504b505360a69450a97700bc8b154b9896a2572a5bc5730cf952d61f99332a59b115c1d19210a267115c9084cff9dae203467f44878b260a442434f5585aa44ca493d1ef033d20ee2c8828725990a26144883a9243249449084b5124d2456025875292233d5448a8501122152ce2bb856d0bfd46ae00991aa9fab12ec7ea53db86ca0d8c009856907194a7e290902491071a2494f45f98c664f6a2f9c5f30bf215f229dc53b0ade19dc39d86cf0dfa1cac428c5f50bfa43fa33cc6790ce215f23abc1911dd91ade428837689470a5435b44a18b1e11d41f78757110504c62508131094552c643488531d9552be2009266a95b0e3c91854ab974e2f2c1438bb6a4e71b3c9394c4b98e63a646254ec7a2923b5c76354a993f627fc25689f8a46b015491a54a7a11a067a850c715214152960f08fc10339528e65a8289190952860648026a93f025c04e8eb889431284861869304dd527603b804107fa02a42cb85d12911526e36786fea5c701cc9715481a70e4c9aa1dc28b03f516fe08894808b7b12b499c455b8b7e156c2de5377805a01822d2c5a526ed207e40f932a80330064a1d43d180320f42369c0190da54fe600c93f8a11b00648464c75803231d26d5c0191b5543fe00c90fea6db00649b6538f80324e3a5e4c0191791425600c9094a597006496551978032465a967c019259d097e00c825ea5af006496b52238032488a84ec019213940ee00c903a9e7b006479e4df3803237ca7fac0191fe93f6600c8fd89f7300647dc4f7380323dca0a3c019028d069e00c81a69eaf00647ab4133803204ca75cc0191d71009e00c80268afb00642be4f319e623f42229c65509d2114aa4cc7e907611ef62d187bc8393071c0e4547183b251c2a3ac46b28e90a0e17d82829aa7015c6a953dd87ce4f72416c1df1059525e2c3918aa63b1ce498e4c318caa30c26cdc4d51b3506b607d81aca5671b3c95940db806a036a801c58f200530d62c98c34a92b161c8ee4fa382523e8a032c68b00c90f5630a83d4818f0064063479183b21e42950d2a127dd3aee34a8eba800f16340034dd38c9a374a133c69504cd142e289850aa003169c80052dd83ae4b7292ec73324b903060608edca0cb1cd483250698e7e41a2585c1d91ef50bf617e82c3161544ce3229133239d524e0f58faaa92312ac0a247d18fa20c6aa47cc8b193e09ec60a548d83b64cda9b2c1db26c9207e40f8894a9171cf479b5489849e17faa43c1df10e952163678700a907125c1c75481803207a408b903b213a025c070547f8032367404e908ca8fb187497b547b89223c12a3cc2f505e2176c9024fe980321d0c7f454778d721aec395503d832e01dc81e51a78ac2469a749c47708ca36b25b8ce9316e104fe81e813e9e1b171c0188f0ca8eb11bc22c8e0e9c2b11ac23484551c2945965e68ddd02e630f2466c1d903ae07544664b5b8e6e45925a9cb5b16a60e7c6e44b5b87320e5c5ad54739b3a0672a36c58f06ad41960ee9064a5ff1ce497f532b8d1251b2364c6090d924caaa38c50f1f0d51ae0fd87c30599461e39d91868f871f0c3ce48898e3e1c0240cc7470e8609423d7c661059222221a4c47d10321eba1a3c1eb28c90066a358347069248c400c43f78bc20fda6ffc687058e1ad2606c71d0e012fbe6068bef1bfe0fb45ee546f8e2a155a3a9c75300c1519e5e8946717e151b621b929ea8d70d1c1a483ae90a321446a85469811a2f42a33c46317f551961858faa9ee307747b854638c1210e2a13c45b1c1d46fe22a8c46a29f509c23784571b611ea632287a89f2307847c8819ca08f0dbc8235067908a3c1a71dd14f268107260e4872a8f5303b416a825b0f523e32221c5350a66110a6fcc1f3006a01ac8334c038b2646fa5f4ce171c760e5c7414bd598062fa46fc83eb17a9348e69182871b692b36017858d15992fa61f183f117d151862e283e50bd149de2318c3a914f162c93b40258b1617a4785887c80471c7438a86c0803f1c7437f4019804a007c0118019114d31ae2558c6aa197077406b506f83ba432c2a44c2d83ba3e82611cc23185940c618b833c9eb339b47028c9187ca391a3a7cce9192209f4651462b8c0e3e9a246c0b507ce0fcc8188f590c5510e625f906e82471d3c091843909194dbe0f6936ea8bf39dc70b84631d0d517663184651cb5516e1248224a8b3107479080fb1ddd496e8289113033d43960f090e49763496c5d84c959b52336c1458de2983f16542ff428385060a646164283992a307c1418c0e992b0a0414d8c9489e31cac2788c88a8af1bbc371872aa8ab19e436154538a1e4062a28c1d90a0a1e42a27cc6908ca3982491c5030a221434491544d80fe0f7aa25c419077d51261a883a8a31f0d241c0918f1ea5511e2e685cf0e554ad697992b4a423164c9084ded85260a2c6f654458e761b12a21c3e51b3151061488471187550fe3268450a87b1c8c38c86c487ab03141ea52f5a5ea4c0c6608581197d50ee33786750af9484601e921099c7338c3558ce69d1b3a3474440c38656030c03f81d09ab31d046ac54279b0a11646c7539598a211ac62552a98b521a3c1c852a780120852943d42717ed3d4e34784a49927100c7a9409380d6024a60dcc1b0502324a8dccca50d5232a27efc2d52372) (ReplayFast.packedGroup 6 0x568631a8f372471567e1cf8b2eab3b0e041c1954299934fe427b41c7838e33223bfc4610efd566e0e18083026551fea3f81a0ab2b56545aa559985de03ec139415985ee0564a7582f2aacb00841af4a7d9b3a073c7b59564924724445428a7d0a12245a488c9231221565e1d785a525d5565679c8d9c9f0b3e145d65359a6b2368aac9c32703a14c1639e86350e3e4c12ac8c03f2465015602a812d0721326e38b8c9aab1f0f7c2778416ab1b01fc9fc83de894700b4251558b852630eaac4c09f004d39462c584751ca1050675c802701de0502ac3c63d19b52ec61498bb093d727ac99c8a06ab0b07a49718fdcab07082cabe55818e7a1bfaabfc657055555f62f885f71eae554aabdcab70dca53e2a84d50929e353c41498c68aaf31a5416055778d2a4102abac04326e555ce0a58790a4db01f4936557185c209b42bb921caadf1274395556d813e026484a4c79964631e2971c11b25ad3ce601f92e28d831c8c38c86c084bf1a6c12f4a539e72294aab4c71d2ad155ae6c186ab1c153fde7fb86bf0d22083aab4c5df0d29559e2fe85f50d29559655d8390aac74e0c7d4556187923b72a66c7472999557e55d838eaabb0084066555ba6f219f42b4869c8f7b16043de55599f6a3092449d477112531663738c58aaaf404c22555558be21cf42fb86e52aa71a5439555518e3a0b941604f11899e3c42aa7cabb071555365c78e1b074a3a22aa5c691230d552639d924282633ccc0984a41948e29042818a48988f11dc6234fcf988e11ec7e755478b9e294e36a857c8d2f14f434b857c943b287452952d580322cca7f1c1eb24653a3673a86ab1ce131ee8788e8c989f1b4c96a4b2598f6313c1d28b249803124c2254ba388ca11ec6004b9f9fc63ea25cdcb9b1746118c5cf4c598de61caa5e2cbc50d522f1a621c47b08f2385a591c47108e611b47114b1b8b4a0e3258ccb19189a2c8c1cc8c5896332c641d2839716352c6658c839f188555163558e37073e2e1a34ccb4d1b4a0e7c6c846958d321a542be55438da613ee9fc84faaa83125c7f8553f844e15dc13945d98bb21caaa9ec679055d54ee34e872aaa73174c2be5537852645daa9ac72b05f241dc34e553386561bc42fa85fd270615f2a98c6e50de21caa50cca19058a28fa611c1bf0396308c09e449f80aa127aa97c079019954b60f0819caa5700dc71f47ab8d563732086c7ab021954a6365857ca5fb2d5ca948dde9213299c97e89089b7f43fc35f4b55827204ec0e84b5396a62d546df5529873e373a94ed29d1781549e76e9387246154961d784990769548e34e9384aa4317bc7a6551faa2e1c748c3547980ea51e4110551d80fe0d7aa8dc0730149546655b9077057a4e342be52bf80e64afaa8bc6772a2b1cec37f5513838a06fc0d055118326062c0e8449b893616ac15f950f89b21a72a86c5630b71542e20c85eeaa1353c460a4dd18522446a5aacdd1074a2d52a83c1e10f8d54163559071a92e41c42ad55038b4638faa76d4ed1bc5540687f8f72a9ff1ba49bc54fd808210240544e3f8b0a38faa7dd2f3015153e67da820ea9ef1d0c36885f721fe1cac3078daa8e1b3bc4361859521fd138e84681d0891703cc013448981be03740e841b1908220f4410882b0912122c38681b109c553d67ab86fc9463181c5184a1d858a2872a79c96d128e252c163895c916b22e445a82c71189495692a87a289eb1b4c27a525580661e143b79254a9e30a4414a8cdaa29b45340fc4cc98e4213ea171c2e302c5024e01a8cc9006a024aa77c827098153b614e8c3ca9d741dc13754e98bb20f7a1e5c3cb0bbd1dfe0748173006633fc3bf810ca98718ec88c4a13a98612fc25b8a12879b4fe41e68082a9cf1d1c36054e5a9ca0a4413c8c28a9cb30cc1428d1ea9c733540b98baca57b4af453154e182ba537e0ac8026a1631b04345826e893f127c858509da13a0382824c1bf20915376194812b03a150c634884d928891d1626b87452861536e8168726a94704b40f0936d0279308e089811b018d304661194a3182153661d6947aa9af0b8479045558e7e14842aa532583da04b4992527b8b2649eaa6ac2331989014e029804f03a1534e1d28c3a98e301341cf937698db48cc628c18303a1311e6368c5118e211d46234c5188ba117c6284c6d98da31e2a68c6d106161c02a67c07d03a1533634886bea8ef0f6c1ec85d909f1515e34784cd0d8948d62c681fa95772aec91a45a5957616922fccabb0bf1511e55d947681872aec06152b595764ad29c6cabb288d13c655d84f099132aec64450e5957643929c2cabb28ad151e55d85468fab2aec3ea461b9576186a9a2cabb268948a655d9228a6db2aec9b652f395764bca9c1cabb27094de655d9382a5bb2aec9bc4c2595763092921cabb271948ce55d9242a1d72aec91946c795761b1a83bcabb20ed3cf655d8f3c9fc72aec87542439576090a787cabb1e1d223655d888c9f6b2aec7da4f7395763dca79ccabb1e7103be55d80ee8e572aec39541d195760742199c1d705fe0ccc7f1432f83ae0c0c19792dc9f2707847c9452b8a563f0a92fcabb270a497aa65c73d0cee461c38e868d1b561bfaa64d0ff0d8142ce21790b2a98f2aec91a838ca98b2aec36e86e90bea3ed42be4ecd8b063b3433444c98e8a132435e54c393fe12d44fd54c18016))))) (q (q (q (ReplayFast.packedGroup 6 0x3ecab40c50f1541286650c9680a99f01e4a67568192ba278c16389e89e4717ac7919234a4c3005c930567f8b8a40a2b3ec0a301363ae2b3dc1392cf34bcc85d567781e648a2b39cd4d1325128e35585830945557e1c796732abd59d624b962eace7006c0b1567180ee4d42b37ce5f08ca319ab36cbf108ca2e72278c49309e159ae00e80cd2bbd2e3e3468b8e8d8f599436356699f522c9ab33c6e1288d5996306860f25a9598e76e8e9901920e3ab30cdc11baa0f946f0557faafe4602577c5c715dd597e14c8d8e9e1701ec1ee43559e160d52acdc1cb2b35597661d8c9eacb74ce4b2a56598332486ab2bc24919895956471808d1171594e7cf902d2b8d469e20891d32b1e0bda71fc355234e38fab28cd832096327ab27cd892096328aae5cc97209635ba8a7d5cb0561029e97980a69b0f453c6c34aef8b1a2bbc1004b1796a20a7458b4c898fd2005c644564da706112ab25cd1b19320a1c6c756499ade0fbc6be518185564604158564780260e3ab22c3f5178144de89b81fc98f331e46c156439ade4ccc64b5641803a58b23c4c8bd134e239c4d489a5129e25cc0ea87888f870b443e18200ac7f1cfc37d8550ac7b065c055563babbe09bab1cc40b0155509e9088d6e9a3f509c68f4db5808648ca656ccad1b69556e370955b0e5558de8408f989e1f00fc03a91111d723c3a67bcda719ee3ddc5e05635a0b2260ab19c19501552e3e347838e97133a245c48b8eac634fb4208562f8e56169434e562d8036058c029562babbe09caa77c7e30d5253ba336d59d1f75199e336855f0ccd2f165e28bcaac530a646ba54df8b2a52cc33e52ed80ea08de11b92eca84f36a41438c9e8183488c0604fa78c123e9a6f6c0fb05ed32b66f68cad051e339a6dacca11af20a646da5359abbe09c28dfd3591b053a66911842a98970bcc17a821929bd2abe5288aae93af275c5334c499d32312423691be98933a64a138c4a93fb312459144f389d613cc20744ed882e104427694e893af2a8451c46c993fa27d44f489d714021b244fb4d2f9a5e0a1461e560399a2119460a55e588c2370a991c299264553b6a768caaa6a318d479b92f6924b57949a896028a17142c492562791e2052c4bd5587ab0e322a748c5911d21589670582871a793046aef8fb885070a0c6085623975e32c2b10c6e90dba554a9a8c3f126a1587e1be83c70af958762178ff0ac371b4c27c5619832206240e855698e4655a2b0bc27125a648a2b0ac3e12665577e07b95deac2736ec1438d26987330e465282851a4d41ce2c3907303f94916922857718815846756864f2b2703ec07b959304d9583e65c9421175957f6afe8cd2ac1b1cec35f4147828e1b0aae0c7412b81176696993788bab17542ec4d199a320f7ab05d4e92472490ab04c3f91d81581e5078aa113d95816273844cac072f441f58df6abe7381caf98e48ac031b7c01155ff8cea3dcaafed3331c0557ee1948691271957beaf78cc4abf31cec6df55f78e761c02aa9c3292aa557d66ee8bf502e2318aaf9c3e717ed57c61e38390abdf437c2f74c6198c22fcc0b88ddaabdb1c8c38f865b244539e622e8e78ab931cecae455eb9c06412c66955dda44610c269ac71f08613336a628cb78b2a1ba49c685fe888b1114a114c3f8ade54c25d7cbaf052e09fc6154baf9a6a0a1461f4bab97562ebc65e83eb17512ebe1f183e7175d2eae5d58cb707e23332a62c5fd298956661ce8f268947119c25147af89621eba7c0c1bf1f0100961f98024a6db07849b64c4388e6310aa90c58d282937fe3998dfe851311ec14452cf8d364b3a36ac6d52bb949e60209278a9a31d04a68529f8e7e4a7a7eac7311fa943ce01e90f2a07b100481e4f31898e3cc2a21c6572b31463e27383f90ad60f74010856d08a138ee0ea8e3a80c7463c0314df9868637e2012c5c700493bce1908ef28f130c043c453718a4e4dc29cac3e12a4131e6a218da6989311a463c4b2398922c8c9ca4c499c2e387423c8c4898f311bc63c5103aa12440aaf4cd83186611ec6d4558fab1e1042af3c133058157967238bf507ce381283ccf61100641d483c8211076e177aaf1cc9f2422360a510c65925123c8227ecfb109f9286650c82c3144157866d38d8307de368aaefc0fb03a1577613182f2abb7318c23d8e6ea3fb00840ae91fcabb3193c17a510584d6441413655d7a70613d2aeacb811c0a0e9473555d393022684164894caba326844c082c712c556c697992e2a5b70ca496d95b10e55573e3479444ab8b3f6439555a793025714ad355838e7a2adcac146978d2e1caa8c6c03f231957364ce92ff1301572e157830f04e5572687f94c90dba1caaae3c07f07b1571647295c386062532ad5d5ab2b86267425e89d2ab8712e425d89a0ab031b44ac055c18d9e1caaadfd2ff13a556be38f8702822b045408e8026939337845e683f31b810cc63998330937726ec4e489d3096227124e4d5af095a27224ddc9c3137626faadec11b0226009aaddd339129556e64d59339130556de2b487e8ab6b44dc100549f827a527c99455b393024ce44ce45bd930226744cc85bd132d56c634d84da9f6b2adc7da54b992b252e44aa55af897626ee25a89baab5b264447a89c3065e273aad5c997138612fc4df55a992b24bfc4a555a79302498c4ce55a583121222ad1c5a52abd) (ReplayFast.packedGroup 6 0x524c1284ea79b462e047378e6b1c622fd466a802b0d56164477b4cb1a9265a7c75382512d6a0f4420795ad07c20e4c65884cf05620814900813b07924b8a658c95d04a232c4119969b05e653ccb4b4ea7ad6a0f44b4f82512b5a135425583e107263a9aad6c2052d6d312e1318c4aab27180c30287989d4f09d41288ea10466564c13a94f32b5a58a475386612d495ade7de8eab26d95ad61e884cf04a20ffc54f56b3852635bab58c06b07815abe8ad83b2ad5b1874b55c37f211d465e34a9196ab970a6c9348ea086ff0dfcb124cb1ab961eac8258cb0ad5338148258cd4ad4f423c1c8514d806a45320d1d08d03455a9665a9629284e05dc14c8ba6abeb23d44dc89d3118a27540ea862a9bdb09bc6f6826c9a5f34bcafa4a4581e62912707cea51b1d29169348a4504d50f461e8814323ca0ed21e8c3d1099e0ac48f281131db2383c6e4d69f1b91383ea59969f1c1e5a3aacdd59b0581372654f968e996b238c47888f3105a22aa3d5c7ab1b9132c66588cb4aceb023445f502d8ba63ebc8304e0f84660aac8c08fef205a383a4d8c9b1117d4d968d680ab210a09ca4d8c9b1130e270498d93648a571bbc371967527090f46a4990a92d3e0f4429596a3a9e65a8a1e8d49307a252cc750969f24d1424e8498a0887a30f440a156a392a6252c4ac943711b90f46a4996a3225e3f0414d84cf09aa52cc8c1869d04a208cc11d8f9f270a281c3678eef1c220f442cb895329e657a2b51cd552d3d072630e80cb03915a86137826d01f63e7ab4fc20304a15a6e968894aa90b1cfc2909484848309047fd4f11847a0942295d4b32d363c440cb803f181a4f2472b90d1210a14ac7dd940f0306063401f80a900e2537464a8a07a972141a491c923140e283a788d69b235a52cc29581e11e220a6c76f826f14da3ea4a5c8eb70a0d5a6ea5290d704a25a6c755969d840a4db2b4dd4a5065647947eb83b4ad3347d4934812b21c9141e4a48955129e254c4ab8507128d465eacd9196ad2f578c6cfcd9f1b5158a665493331b1d536e38b94da945712b45154c95ac523254147829319555a564ae931fa63e4c86b4a9320ac533254b148c9ead2b1ab43588e72a84f509c64b48ad83ba22b2658c6ab19613a9e7538d7aaad7165c1da4b67aad6381a50aca1516cd5a4e09596918d2a465ab47d15b075d5a36aef826a89cb13945be47259bba378c6ea8dd908be137c39255d7873e38c20e3c573038e575a30ccedd085a18641c7565bacb611e422f8c5ead17488c76e516581a21eb2697cd2f22c95a2660a8cd108ce336ab43d65b1cb6119c631565b98d239842308e6e99872df46688e2d1e82397265fc6931f3132ee7318e6908be396261accbb186a330c2c18cbeab1b0714218958cac4b46d4218561dac4a32e2ab0c32704d5423e01391b52ac116a62d4908eaadf18f41439140aacb32ac0bb8baca28345040fd554f8a7e553a812c73f20492d061cb8b40aabb311463283a5163d34be0ba8177173930a6697829704fe30a235ac7310d69528678d92332aba047a274d38309d12a7eb0e83ae92231aa433245138dd2176433e450b9222144c2854a8b8922113a46bc4911fe106760e281bf03391c9654588d7148e4d9454f44a59f321c9425252fba5f652841d083a716c1528670383a31705072617781c903a151d61408c14a8bf377c5ab8cab1e82373a988c5b526f54a2621183ae9c1b383439551b5818a5282817ce731c160e945c34f9d83ba18aa740d1f51d41222638c88889cf3577c3ea4c0d8e2e303270fc68723693856988902e9c23112c7d495652025383e8e994249c1b3ed430f44e99f7613a4ab78cbc9bf7164467dd141040133a672483a516e9337e7038e5d08c639ca19fc33f068a380266ecf570e01291632b90e294872914286850114850bbe0e882ef26b132ee61a85910b0e389a283c507103d2e2e5c58cdf197532f69c18fb0949f3a0465e47a99a8633ec70787a91bf528165028a4e997732ec6614cbd9c22117c7134b8b99d2337465e4b639d1e387c2318e7a942b2e2c5b1845f16d9281e50685031405281670a8a0508ea3832502ce151cf23872491ca15140a1404503450b9222142c4914e7d83c23e72252c12d094a388e38b965a85e740b439382f2949f517ca3a8e2308ae39f2179c2f305e219549444a45949e2912289c9230a0e144c497565b8e3a1c8c34b4a158a1a141c50a5649ac921c9a7cec1a51f3a47d2b24d02d1e41564e81690c6a69f03f49a74cdf88ea117466f54f799f234f46fb87a91c0153b6006941ca9b71c7439187250d2d4c8eac9826e9c1b117c7064bdda9b644ea14dd4ed2646336c14d8c1497a740ec7d945e9831a53ea1aac3550bd127a64ff933913d12e8e2f894f6973713641da4a2983323f3250dc73d21421bfa4f2ca1b13ca0b241618a2894972e8c5cd4a1b93ca286c1628a4a97472e8c5e98bdc9faf044408b8187018e2d525f7d65b14392ec65d88bee9b3f360c2318d9e943b230404688f093db59246bd49e7943a25744f882c713cd1ace3988fd70e621aca4f2c95d13da0b1c4f24a4d80f22d52516c98d13a60b1c4b44a2b94560b0c5264a1d943a0b0c1648a2ca8d30d44a345301809a4c0251bc94f135e22f44d389830f5e2692467ca3714ae233c5308a590f5e27d2b42c96713860b1c4c356839d72)) (q (ReplayFast.packedGroup 6 0x4b8c02b8489007e136c12f824b09565adc0a4810109560becb5a8698817b562428540bb895607a4127932901c236747b58fdd017602f405f81010462224426a84d72a9e073c1088ffb198a434c97185710ad615dc27e93ed2c6248c49ca890514b229844fa89dd14aa29dc52d866120ea142421b8348839f07a411884d526522244aa784d71fba0904aba923126523f740f480e1017e02f405d8f6b039e367412592e30a26409437d85e1049e415c94f8f9f29663a0436442418462135426b81e926523f7412081e91122038405d8f6b049e415c94f83d91345090629c911284634ca47ee81e901c202fc05e80bb1ed6073c6ce84ab04ce3fec1208221198a434c97185710ad615dc2ed82310726136426792eb0cfa13f402190090916104c17a84ff05f6175c62c869d056615ac0f485770cfa3dac127854305e628c22a1d3291fba04041278fc90a8625744f796a311ed150e9948fdd0202093c0678b3b1a3e00043b287610f8a1e74167854314a2291c0a6890085e74ca47ee85771f6215c40f48a7d0ad619f407080bf1ed6093c06782f313e227cc50589d920f21f3c80f88fc85e751d459d8d1f00021da43b0885b0f3a0bcc2a18aa9155a354495c4543a53a3a3433092ab19b50bce55182c9149108c610881e901c202fc0588f6b039e367412793ed298e58c49ca923114ba27744828a5714be1824118850f202e150a133c26703d2038405f80bd01764ca47ee8f6b039e3674255824b25c60bcc26c84cf0a264804021848b0fa229fc7508b5a85e707a49948fdd01c202ec05e8267017e0bcc97196c32a7d0bce125826703d2038405f80bd01764ca47ee8f6b039e367412784db25c6144c9c38a792b4e0af4877948105e62a0637896c694f33c0c3e88a8084cf12ac53c84d9099e07a407080bf017a02ec9948fdd1ed6073c6ce824b24024b8c021848b0fa229fc5ad8ea1296e3094133908296b75a6c4a9895911ba3f944a54a7983d24ca453c84d12a9e038405e80bb1fba092c5ad9113246223944c085bd25c6570a5adca7903d24ca407080bf017a02ec7ee8f6b039e36741278b5b09da1044a9f86b90d7617547064b5b80864fb424585691fda309253cc4ab14f24ca47ee911303d2038405e80bb1ed6092c97193872462523a53cc4db03d2038405f80bd01764ca47ee8f6b039e3674127824b25c629e4b5f94b70ada1664a638c25082e10448e490ee94f34b8c26d8a792902441418d8a819d422d6a53cd38709b629e453f95a71d4643bc9398fba94ff1f441784a798e2e1c5438c909105ee3afc62c8043082d29de52b8a7714fe29e45f58a80986f36247498c3685cf46240f4873b1eaa5454aac82e722b15b2655b8edf1f823092b63cab7271a5b12518c8f1131a274451889b4ad8b1bc4372953104763832969cb9f25a6558aa5bc569296d5b0e2ca8f1b0dd21b74b5f8fb50d720064b60cab727195afe26d91cd0cfa3c0cb4b56bd858e2612844c31b1fba3f0484487d0ad773d5cafb56b9937e4ce44c356b7aba25732b5ad685145a4ce44c88fe111c55a962878790aa7f1cec7fb49099212275a7b6c07d2bbe0baca9f4513849e16547b68512ac7734bc14d88dc942f0bc4141969b25fa25324f9c9f31f92285a254d4db0951588e32796a0813f026404f8eb8ab8f3c149184b7986360c9c12396972c761f44902857118492cee5c38b2f050e2d0a0facb3b03ea2de25add4f316b5569eb4b9268a91f574cad35317a9ca523a60dd317168d2ebe5d78c1b2c45268e7a689a289df13bcae3430192de0c0447156a394a20532aa7cd9d039e553aab4d56920815a5e2b9820e99d751d4675858919d951d62c385830b0233ba253c5b5094d3a467398e5d19ae221c6324b5b92b623744a6894b1266257430485b503ae2d6a4d3c2010aea3a424d1c9a7135e264c4d68beb134530a66148c8b28ea32aab2fcbf918ce05c46f04131a18604c2b29c0ab032653ea708ce111c290d4e2c28352abeb26244b0898b103e25baab0cbad17f60a745ce54ebaac253aa0a7c951129e24cc4ab814f129117a6055803f0bd13bcea3b84f692f3252c550895892bf25e4779895ea4c7261c93189beab835394ae08c14ab9711846c255c184f6322aabed103052609f48fa8c8aaa87168c85640839f123e040415535a71a3832a93cd7b194609fc692547f9f6a083a9a6c3ad08594c2e8f282a896c74c7c64a895c847f08fca974a4f949e2d8a699ccaf1a6609e46bd4fd79fae572c750832720ed4b6e03d95dca1b712ec258892a82171d9c08550ad8b0e4c2c2dd50239e3641049734f419c622e0466a8f411cd53f8e145965e9ca30ca47284fd7a1b60a6a4fec4ab13f931261958fd68bdf17bcb294a4389563122520ca4309fe2902064c0c921593f3e04d90229ab30c94ae045d786163562120c5d704813d56aa492da8da70c9ca9a44fd8da613f2449c3e111253a9e1c995269ca31cf4abe4dc983c651fa636c03f18d914ee292853a996309fc7aa4063899a018a623c3ef1ca12e8e1928fe294870d3c7e74a41869e311a4d8ca4314811c961938ba284c7524c13183d1080610242678dc884c70f4465883ad07f610142cb835d09aa12ac444842b0bc256b41228205040e080cb5b95430bea15f464a8ea72bea4a74b5182b10556508c1318725136237ac0bb934cab5b) (ReplayFast.packedGroup 6 0x152639880a1115607742a4883d1ec20934479824511b629fe0598a7d8c1208ba539c24511b528f65398aa1147929e62e88c1e94ef08943e844ed89da1044057872a94c7171c10b47e7806e1f9c8364a5f8b224502526ca4d1d0929767048df707d2381252bc3ef192129567588d891b5a115c6d94a518e3256ba526ca4d255a386a526c3f107de301a524c2a10f71291e017917294573ae45154a31822e0444013908d149928ae1138225018e439250bc73f0a5217f466e49f393e63f1a505c52d0e09277639889dc93e716d499749ef968635841d28d3c93bb1cd44ea470f8e1e47b24eccc651ce60a7466b49a78812101c38249a383c651ca482d65b2d0d24061cf8bde8f7b23c499c88e28f5356fc4c8439d874e0e747204301a5a20c04b4d4495892a2e7a050cab701411d964f389e5297212ec51545bf8ad25b22205c7190e3e1bfa0f4d4b32306548a050c09f03d2102c08b81110b7e427405081291e7243aa205c09f03d2527a0a0c45508d6398205dc787140d027e05d81c1017607a40a293290eca050404f9050828302ec3b281e9028a4ca47c081432b22091c125812b1eb63e2412792fb0282027c612918321ee547c53196b6828302ec97d876503d20514123824b26523e040a19591007e04ac7ad8f891f46093c1538f050d86309497396970282027c2d5918327de3ec403b840b18b228123b2c1e901760514123812b2d5d1d862c69027255515be39f86fe8a7716941c744fda5b232e227ac50f11ed0f2e6c48dc71a8609dc3d442f38ad24fb2175c38b0712004c9b442e78b8e4a9a070c44f055d02fea168f02817b5a1493140bb8176037405f9111017a56545aa82e703d20374888959104ea0f84077803f00ea091c12f912121aa48147b682d302c217042bb8fbb019e175c07042e7817a02ec05f911101ba2d54123912102c2418c90285c105d60b4c0f490d52b2209d4aca83e11e7a033c02b80e1879603842c68267a04e07ea070ccd7198e33443de8c8a817b13f412580bd01c2136426b80bb01ba091c17940e1817e02ec03a823709b2135c88890c9288e091c90182e6817b02ec05f84f52ada57bc0f4856f22220374133853b0562374c03a9095055207a409e81270562193c76f827305da411413a8041025208dc888824721aa48142b8869d0e56038437580bd1eb25aa229dc267017602fc0f48fc11dbe0374123920528f215dc9914267817607a409e81291f823b7c29d8761048e099a3b0c0dd03d22de229dc0bb017e01d484a804109ea0ebc26d44fd825a3f7227ac4fd03d23b7c09e84f50a7513f61d684fc8adf02ec05f83930ade1d84772856b27da48c23b0c1e9017602fc88880dd0ade03bc03a803f0bad1c6e1c995c68adf0e4c0f484fd027a48c429dc12d1e0913f605d80bf23fe15ac123920481c3409439f914f0ade1b7c39540bf81c202fc05d80dd20ae2adcaca444588be3972070c247017e099c070440b94ee28e450f8a6b058e31e2133c1e9027a04a4093912f1dbe5a5c8a790250e7e1b7ca7c40e1817e135c26a84cb017607a409e81291f823b7c123824b01ba3c145bc96972d924c8ca5b8a16817f02ec05f913f01ba07a41238ab701c20ebcb47853b00ae04acad8959081c32adc12380bb017e03740f480e104ce0bcc01f81392b2a03bc979840b004e175c10684450cee17f4b5d444589b62adc2fa85fd1c4615f4222909085e7099c0f4933f0cee0ac2133cab703d2564476f813d025a099a070cab7048e092c05d80bf01ba07a437b80e10e360bccaca80ef09f91c6e05d80dd0496091c55b80e1017e07a426d933f2b2a2adc61f85f50bfa388a070c1e901c2564499f45138506144a2a1c40325be3b72118c4772bc902fe05d80bf0462150c1d780dd03d214ec01f813925e603bc2ebc057004d150e19583292d1d14ee0f48edf09eb091cb474231817e02ec92784cf01ba07a41238ab70a8604e4aca8b5525e60d6c2038c6d02265614106823105f613d417d8704846302ec123854302722adc0f480dd18da4bccac2820d0226565420380bf06b62d5492784cf04621c1427ad08b054a13d47ed816284632adc05d80dd048e150c5aa81492b2a101c05f835b07c207a409c92f3049608c4020924f099e13641c980850956093c067853b04ea044c15382a1004e55a410685d720c64b4c26e872d0e3628b4b42945311ea4b2483d471b8e362d3c5958b3516961634763471b80021d7c3b08ed70f3a1c6c63e914919391c6e0179361134d175e27a830f02c5150e02081e92d9255b4adb453b956e07a42a390888a273f6cb4d43cb9c6a2e1466c8def1ce108c6927934c817f02fc118951f017e08c412380bb01ba07a41e58113054e1c6caca84fdaa7e0c3c29d962c8797091c179c1e92d9216ac8c34231817603740f482f3065208c2179c0bb01ba092c12380e109a20bca1a4d2912a290bce12380bb01ba07a455b8267027231b2133c1e92d9255b42b990512646571c120ce9f129903860f4831b0e760c9c36880e1046304ac6368ede81c30c9c0f494f92ab23c6c7e040bf83d24cfc09c80bb007e136c06e8ab718da4bcc244959501de4b8c12f820d00ae02fc07082a5039e2adc808856f0ce63f6c7ab857d079658b20e7c59927d903861558bdd2886424438b86fe817f07a499f813901762adc97980dd18da))) (q (q (ReplayFast.packedGroup 6 0x163401a828b0f5f1ebc3cf820091d30ac4473c0a12c7923962ca88e1288d238e1fd903691c3173ca9448df8f1e4af2053c0a1027604e405348dd8b3247fa46dcd531e0922ae148810891534f4ca4a489d82e2036244dc3a3187521ce2368175000921b601a82930962159481448458b2200bc8c5482f805a207614e91529017165c1fd85fe8feb04ec3fa48098b0e47441cf94be900f161c1cf804d148d2006348960c8fef028408892608feb0284b3d47c9814209423decfa51e4d1ebe43094148f5b16042dc90531e291df62e385c51a091dde3bb8b9716da0e845c847778eee0e8c1d28e8a8eef389c1d38e1c8eeb1a5c29d476b8e56511c85381a68c5f46d4317474d99d61d26a3a858d1ce1007e38b801e8e8b163489b46c5802e00748d694a68d0b0d8c1b285692c8d184e2b8856b214e53d22f9c20504a116ce11c82508ab337cc1284549892a074229cd1b516a912fe94886fc897b4e1c8774007800e548225bd03104a112c62c8829319f512be894907f28290fde29386cf0e820c5c38043abacea26921d4d1b90d621ab467643379e6643ec86342df87660d8a16ecd731aee35ec4548d6e83832adcaff4159840a081c625857c8247187412840d991d60b7447884bf11d60b7447881ed01b214e447340d991d60b74478815911e642bc472835107c2036447484bd04aa1e3c26588ed06de0ea43fa881d24ae023c5b040d9866e239c47582dd11e2056447981ed0ab2132c4768685215e239425e8aa902460954475815911e60b744788749215e239482a84ff03820d440f68559099623b405088ab03b620bc06c88db036a437c1b69271075107061a887770eea1fdc400944906da10ac31a83b707ed05664758255014222ac1d588e305be23d40ac88e5097a16d40e0877d058e236c10188de82b323ac16e815911e10eae25b88eb05ba23c425f88eb05ba23c41d585b511ca05666cd815887571cbc47582dd11e21d3419b88e704aa18b443687f707563f4447243ab86a212f41d5433791d60b7482b88f085bf23ac16e889a84ab23ac16e88f105be23cc05088ab02b21d146cd88f511ca080c46d80b30f590706253948c82b3237c47582dd11e21cfc0f68123112223b40ac912f027a050c7e0812709ae558c47a9411066e23bc47184371db23e0c46e955b0cc20b146d8415991d60b74478889111be1cfc091815911c60c9476c8f8311ba0c2c47090c504aa070447a955b0cc20b1469541c1a6de135c37c86c282b30b74478889111da237c39f81ed066e23d49b784d7288a1b0cb0081c1028a019434686770df204a48f98158866f028445582dd11e21cfc25882c7291a1f4c253882111ca4cac7df852111dd0b7e47582dd11e212fc47580a111560934471854911da0cdc46f85b311d60b74478812302560b7c9e8433791da1a1405088ab05ba23c485788e5049a238c39984af03b60b1c09283370fa62084442848f073e49722d9c7af11b9152647582dd112223c225fc10f11e90b7616e84ab097612b425c88f511da23947db868f02461cec63a941724861cac46e8f3311be0c9419388e311c24b4418d825515ad108634784d10d890b7616e88f30a820934471931d107a20ac3de92ff05f6108447a94cb097e237416188de88430b74479824d11c64bfc39e812305920b1c46e88df025618d416fc5f10bee5a4216ec2dd11ea028445581dd252618842a0842111c632d416382df11bd108616e88f5014222ac0ee9293108621bc3bc883d1ec21cd42a4824511b6108411680b3285e441c2e380d70b6617b401591a485bf02844558f7f0406236a16ec0a11156077494988490fb21cd416e88e326820bec41e882b108612fc46f86210a8232d416188dd11d621bc420882102461cec33b8e9d11da410c995836d11de526c2f091070c56236c86e88e885bb028445581dd252620f43e4882b097e237c1908f610e6a14c4091833d05f63b6418588dd11c20b7c4778d590cfe1a3c4768125048a236c304822d0166212c16e8758897f3fb409195490da21b3c47588e111de1c9c28088951f6e23b2086c63d01ce043217ec6bf0c6a1a2c34685f282b3237446f81231bda056417e88e0896f182453944219d6a236a091c80711ea048c4728421097e12dc478889111d910863b588f30c26236c30888e9049e22ac09188e50c021084478889111da411c40587b5111510863b588f30c26236c12788ab100e23d430084208ed7201c47a812311ca180439187b310e6211440480a111561dac5f5922111da0db48609275095643d44784807900e226e08788f0900f0284455812311ca1c64391966511e650f435f84d111da201c9c788e882471c640918fd111e1048e44d889d11d2028445580b503ba2ab409180d6913b106444d876b1545226e96188f48ed723a430e88db0166226c3b588f09137187446d861111e61c647e887ad11c91dae474861d11b6184447986010e46077421c88e5217223b425a84219efa359a091cb3503ba2ab479780b50e6218046b3841f107a200c210836d009a359c420882100d600ac391889d11364ba447688eb0d0a2cec04a81230ed52cee6b3883d1ec20774300850d07da3e8447986131116236a59ac4bb11d52ab605a86010e461dcc3bc8803108610846b3836d096a4ba44764aa9849a238a551c0a1115515262a4850d11d5) (ReplayFast.packedGroup 6 0x3d344c941c1956e51140e09667067a0c9e10387c885df2adc337826509b219d439d801901421c7c2d3938f1be60bbc6e894f90a5a004c00d91e306d213b2132cab71999006600c833d1f222adc348960d0cea3fb4327888d064d006600c86f7100100667f6801904ca35548f7880084cb0d1c00cc6c702563fb4348801904ca5544aa4943110020bbe2d386f90cea4e3c6c28df3015e10348ff84128033552c0958fed01420c6c29681e105de071402780190dc24a4200ccab70e761a449218fb504861bf400c8615256a249a177cab70e764d6417792c48d8f552c7f688010c9e1b1c1a381eb02563cfc7f646c79fda193caa580a11f2e1a4405086c72d3d3e8634894449f2f0c6c13891f50df207843624f9181425a7a7a0c1191f21294e6d18e6f1e821aac7354539956e044408b81870a711c3e38e8a52887310e42da870e866711ac1994f7f8ce619ec2be44e3956e07842714f7da20644b498b4eb792a62564287850101b23adc4ab4f6dac3e5a2a7b5c4571875295e1c994ac87c7295c72583e31cd939f673e87b89ebf0ff49e34f598bc644c27aac47518d13b461cc8ed08d03174c34085ad1fa601f42be95472bb13cf60509672844b2adc1124c0f851609dc1468c0e99c700d42c684ae9943119c8cf43ab875603621d4c3a919c6328279cd083075d3cbea4a87a110d20a4435584790ccd3c3e3558c6891df1e8443488ee9d8f4fb42b691149d7f0a740854eb582e6001257fc3f915fd3ac632691149d4b1b7c3758fb48e1b16543868fd9288d3a8e248919086bf202c7a1835e9d171aac6a84e87a36a10b2742c3a726ed041e92981069c4f0fb47134e3f892238fa740c3ed1e2d38661ab87df10a61f8c43486690ac6386271fd60500424f9a713c5c500d63de483f941c98872c8c62189fd08ee3a1a711d2bf0912594a710c24f117538760b394011c79374e53a8c15005a2cba099c097030604cc244429fa16e0a7a194c3290d3622321cdc5a3073616ea6e8c57d1eae4e343814c8d880e499a5bcce3313b22fdc1f08b79200a31941fa94091cd6399476080171a72335c72e858d01d2116c6e88da496f32fdc1fa89d907c239cc5bc8c65008638cc73590092226463c1d68cd71cba399431d84591ba61e844348bed191a377a6e9c58923e132360cc8a491076017a5bcc3f513b20f848ef8b791c6639ac7328e5d075a463c1b14b79a3be11cc1fa89d91cd639742738cd70e4e3234073805e95ff463c3f48015002e49121bcc79b0f421d4443483790ac638824eccb791c920f947038dd319ae0f840208aff13b2399493c8393075a38746328197014d38765c18e33009a383e2c690fd1b4927666e991431ce6335c2c683e120a20e4c4738c6513b211cc5c1810b8072211c88d810b0f453836159820e9ba739241f48e6a8907149c3934395872a120a04fc12d25e6027a24ac193092a54426e3c0a101552e7e050926688830a742c4863b08ce110440688790cd52de65cf8bf6868b0d145bc47f5956e1fd2476cab711d936ce2c594609b5b161498445e9956e17a2390c1192d310bbe39082ee9b3b02847874d2b8e7e34aa1e9c0c507a508fe027823e9b37028472b4d898ba63ff26c2cab70e7a5712628c03f014a30460c68ab718a122b60ef80a111590cae1958c109ae7160471f4d67a446598a278c4f12ac50d562c583549acb0fccb3743cd87e659b209fc01b0799027e04f813e86ff004c1bf4d598b2255ba488c58312210bbe32b82ee9a872adcb3c46938ae61a4a69fc5952c41006600c937e9a571b3c98c4225a99e08920d1c1e1034534160218ebe99f70f7496d83d699db335cacf8cc6996b4e049aa4c9d9ebe3e0a648c73f098e54ea63ec0a107a131e62e6861e98eb0784a534a75805e00e458f4a3f874e2dd2417c467105d1cc651f87310e6628ea51fca750e7228fa636cc6d19ae161465c4c6d8b0e164c7034c4fab7a0ac2625cf9b287a177a357c4dd272d1236357848c90e352cc8d68871015530fe8ae87fe983f1ac477b4c0784f23592480cb1112022fda5f5ce2b073e2dd25cfc3ed1c9122deb2a808d05fe22da349c693189d2e5e69f8104864b0c6c1929530972354647814b7983ee46125b6ce5d16a30e945be4b4f969e383c6db4b4f969e36b42318d88969f3a9422f8d8496971e9c9534b3da10229447b949e98e2e1c74391876a8e4b065cb1c455f874e158c2af919a860b1cdc1824327841615f217ac4dd0e4d04c6098844e84331c9410c814285e352a44f4421f9e2e01ac8954219843207840aa8725022e2f2408c8ea90d863e6c7cb91fc8433078439281171792086403a821f062243a210cc11902221c940aa8199067a0c9c17a82f10f92045c0f0821917910bc60aa8a4505e10c9e08b81110e4a055419381e10142537402980c7236a54bc7cd90e285eb1d0c7cd82f51d5e42c2392c155064e1c945aa9085009e28c2392c0a102aa0784188833d034242143928b3b8466094259acc5308ce38da392c3110e860c9c39295810dbe19bc33a86b92b8922fe05088be95af39ac5c08cd529a63812556cb51050e2cf2554c7ab1add2a8e6ba8ddf0d56378a539c3e11d81258601a917091eb50f4ae4480b8ba2202a18ec321063a2582479c41d053523c6a708f9e836312b421b850103623faa477c63b240d23b60cb87f491d7)) (q (ReplayFast.packedGroup 6 0x2bec46a8ac70e162364584858f0a32118c9ee835315ee13a4471849127c927861cb8b0089d32c242c7870b11b214642318af727ba0f9c29884e929661bec7dd9485135513a6319863109d2238e580839715e123660c08ac086a71c2c388818111b22c22048c5350a621aa41d084c101220d4a46ccac115d22be42c7846f0a311c2e3858af491ab1c4438581810f762c220d7c5350a6206ba469c5330a620fac9d647f98fc605cc9f147bb95822bd4574858f08f61462388c70b03022c242cb8ac115ea1c4488e8afa8e2314cc29883eb27621ff441a93ed158e11e49d6470b83022c24560870b11c62ba2385c5d116021b6c57d83ff0dde1bec571870b08c61c4457b94b309ce3e5c30883d68e170ffc01b81e715e21c2c3d080db159d1c4623d8463158e472457b470b8a6a14c44098827277e2bdc71f8af90d520e8426046db8a6614c480183f108ea4d4a28cc3e727621fe482645158b1e38621fbcac115f60fc457441e7872e51b40dbcf1f06e106be1d094ef28d9060605081e70db602142f08b090a6614c40c081b7035e02acb1c83e115aa2bec57a847500de4ea428a41b7810a17840d793a715d106be3888533035e06dc3858531206a43445558f4511b106060f386db16121744a4e9157286a4f2420185ff002e00a4a5980ab0afe149c1fb8165206a09441019365229e06045768c0515862b6423c810c83032c2446981810a322b2c1448adc83032c242988181156a2ac455987bb13e114662998531074a21dc3f187df10d220d442985191d961aac57048d388ea11ec56441e7a27e2b3c5748b010db62b54584803d11a6079c57a806f0ffe1e94a4b8ade83cf093c8ab840303ce02aa469c24f0a6223040428249036e06bc06b87731ec22ba43198adf16122c04388853105261aac8bb8af11116015c7fb89e08db743541248b090bc2021405086db11a601d4a7e85d315d23ff4859943515722b1c23d8acf16020a74a6948d38e2214dc0d781b70e1614c446a8f4515291b6e86a80a1010a178438885370a6606bc0db870b1f9a338c201842f0db6234c7a28a929f9b092486a4ce3a06a371a36dd3810db6028438490332c7128ae2c591d686e714dc29a804d07320dca503c3e52769148e29b843f279e1ffa225c44b1f52148c8d4453990a2461a113ccb72c19053e235883a8177055c81a81e1280e02ec8489039086102ee1c784250f8d01e603c83630ad60d9400a9113011e4fec81b856d07ba005c22894a50622089c0b296891cbe390c5f88d0707da338a03ccfcd09fe02ec08c8111022e402480291e70332061c2b5856d003e3eeca07807923ea14e450380c71d42053a503c01f023240d40f08b5529ba48643904539a06a066400f81190a72486475487219d42281a03cc117022229b4842872100f228aa05dc14309b2133ca528fcd206a078418c86f906223b7c05d826b22ce09b28b7d21708953f368b78fcd22260d8c9fd856d08a224127e6c1e11f9a010c8ae517193b239c2792d0a11e493f367e6916f83c2028408886c49f9b3b043f485971f9a486ca0580af0e0a0c5c9c4856d206a1144a079171075a45ba8b8c1e101420ecc48285b30a8d45be4dd8cbaa2bb3f040cf514189b21b0a89bd0df04a13d1e91891311e8e0d92898d231011e4cd2897c6ab22f2525a895c71f1a923b7255dc0a123550e2e55d838a8b6316342d85129a9d21b74209512184760942888d55329d5441e2c8810ca20b081c1284619802618620ebc0d903ae075445c50efa6c200bc8b74ec39d8617aa55bc69d0e55027e55b809e99232adc6484133956e04ca711cab71c451c3655b870c892b2adc24a50eb956e58aa4f4cab713d123d655b88f4967b2adc59e40a7956e029a874cab72ab51dae55b876a8eeb2adc3ba48e5956e2392644cab7191114ee55b853aa1cb2adca9a4a31956e28c20f4cab703d1437655b96c49b6b2adc6da50c9956e5a32863cab72aa9072655b81c88a572adc2954cbd956e32f2274cab709d1430655b94a09cf32adc73c44f1956e13c285bcab72ced42c655b964ca13b2adcaaf5095956e5442844cab729f541fe55b962ea0f72adcab15079956e4d6283bcab72c8141d655b95dea0db2adcb0c45d5956e17522eccab70bb132de55b8cb6a0a72adca984697956e1a5a823cab72b45411655b9596a0872adcad24c59956e31625aacab716a92c6e55b8b1aa04f2adcaac5025956e53fa80fcab72a0d405e55b950080a72adc0294489956e12227fdcab724bd3fae55b94c495772adc55d45a5956e16922fccab70bf13f7655b94469f932adc9c24547956e151a3eacab70fa914f655b853c9f7f2adc9a24fa5956e48a27d1cab725e53e5e55b93829ee72adc9bc4f55956e4b72612cab7184914fe55b853e9e7f2adc91947c7956e1f1a769cab720ed223655b888c9ba32adc7b940ef956e03ba395cab70e55074655b81d08a932adc2a44115956e060c08a818d157536161d991fe9af32adc1078c2501be478a5a4cd6f1af2325c5a492cd1aed333615287b89857265405c893a924f11dc7aa46c78cc231a230ac279052230aa276cab72c2e0084b35432590a20c92057c0af2c190bbeb508fda84cb005476941c1867a0942057cab7288a134426c866f0cea1cec00c80a11e0a09940e0871f0b4e4e3c6f982ef015e53e49fd91ab2462) (q (ReplayFast.packedGroup 6 0x2445748ac7013e0d6457d817306f24fec5608afb02e60de429b85330a6a0f0c1f2891d1236131ca0943e595822bec0b980910a6614d47989175122624a457a83f528262c1ca048c8710150f0e0b980910b3214dc29a8531122e247c49583eb07ea2bd458385d129b642e21bcc0910b3214dc29985350a620de41ae9057123e24bc49583c52b3a42d21bcc5370a6614c4483890d217a242a1acc35907c20fe42028af5160e4ec43ff87a508850d661f28142813f0594560809106f22be455c844115f60d64a048acf15e22c049c9809e86b30f841ac883110723b5c3d283c3160e110e9558ace888314b41f2c09115722b1ca048acf16022bc42c3804d21fa2b7a1bccac715820244299853106f22bec9dc8af715fe1bd457a8b0721a214b481a83ed15090de625584ff1f250a26560809105122ba480281cf07c20eb455c8b0115f200ac1f28afb159e11041bc816506b24e4441c44418a6a14c413a81ff15be1e8c358882909890de629a85311a0a0de457b880f08aa4f321f2c091200a0f84021859923ce0dac5838af5276a1ffc3d291d1159d0a2657880910a6614c4574900507c22c041b887ef0fda204c41a87fb27622bd41fc8afb05122b8c153837902ca146a1bcc043012214cc29a8d05199a047c57b8adb01c64e721acc5330a62146a144c5330a6205dc28d409f86e2027c55e41ef8c8a03b42214181874216141ab40f98ff64ed204fc5370a6a4e82037c07700ea01ba048c09103022c245838ac106f203e404f8ae908de11ec57c8ac7007e065c05080a7157240f41f08adf159e2bd49da8f011089027e584809115820de407c8041080e0d945678b0103de2b1c0cb809e83df14dc2398af9075a2ae4578920d2789027e0488ac101f20de4020840706ca2c240f78af715fe3bfc29b853101ea3ec4053809f0c5e07b4361931f152d07be231845908ce2ba457c8ac70082101c0cb80a681f30de40488ac103022c1c584828915d203e457b93bf101a21e440b87a50c7601042998acf08822c045f68ac715c6065c5248ab922d62b6a07cc37901222b041448ae9080e010429b85330a6a14c457f836501f22a3454e8a9b088e18ba07cc28915d20de40488ac1080e01045808365161214dc29a80f91512131c2648a8f15f103e677f840700820d94798916f1f52112c27580f903de14fa144c37916120604583858901222b042998acf007a120c57b828906b21f7476b8a0715ea1004331428989062bdc1f28af509ce452c2bb8fbb158e211c3d187e50b1e0a241f28af5229615dc1f091b28b1f0f9457a83e109ce3d9c9508e3f15f2491c55c4483807a14cc9df93bd23d60f842208af522a22b1a144c165032e2b1c144848315b50de60c08b0715f6163c1bc8ae907de4f042aec8350fc649ec567437995f6163c0c08b071612024456085370a6a01042ae8ac70e160d94567829d16021b6c57c83ad15722bc49e2804d06f11c2e1f083fd0e15157657d858f1612157457c86db16011c2e9ec8af48db72ae435485350a620e9c2608827104a215c43d8eca8abb163c0c08b07161202445608b010db6157457b46db8a6a489c9df83e1101e023c3f58ab9075a0ddc578458f83022c1c58480911582117c23a846b08f22bdc5748af9158e15765678ab90aba4024889856d099e3ec22aec02f07c20ff457a84e98b8a16c216fcae301b706543fa409196120604583809115f62b3c1fa80db158e11e40dbc173108e0a7492a40db81b62be436d8ae909d22bdc16f8af1029f0eb476340db89d22bdc23581b7107220d441b87a510c621fc78c80db1726053c13a8ae315aa535c56d42df8a6e2c0416f8ab881232c240c08b0709d22bdc0488af9159e163c57483f30e162b1c07a855d15ea355cb028adb09220a1c57889e12095163e2748af715fe163c57a470b89d22bdc0488af9010a14cc29a8531069e11ec3dd84e727d22a62048c70b15d20fcc237809116011c2e2748af715fe2bd4567858f8a6e10fc3ff87a50ee20fb42748af7006a211c78c91470b1e2b1a274c4e915d2157457a871115f61c2c57c8459277e203c41283f90a6a14c4047839309851c461fa92268e170fe4385455d8a6e1572385cb01011e2ae45678393075a47443f88af089d300dc274466389ce29ea2c7c27502ca34122aec5891d8913a61f993bc86a71aac43642dfa41a47420f3c06b0a6e14cc1f593ab11a506de1fa93c0835f06dc5154181961206041a982df15d2163c1c98ac127ba2bd40d783ff09d106be01b8b0103ce2be423781ae83cf0e4c01b8f8b15ee163c9ee8af50ba22c042ae8ac703ce11d457d84e7239238fc1eb8f0b1e8652ca2aec393006e3e2c57b858f27ba2bd423d8b0103cf00dc0f38af11c7e13a636d8afa85bf0d4c1c9818116120b7c1d68ac116022ae457883710fe61fb43d287fb0786479456393c5159d0f0e1f083fb27622bd216fc3530726060458485350a622b0457c82df07c20fec2028af515f64ec423593b30ff90b7e57c818115820d4c58482df15ea01ac27483c30d522c021e1c3930a6e14cc29a85310982208c4128ed710f60f0c2ae85650cc513a623991e5158d0b7e57c859706a62c2429985350a621744405873d1602532435482df13a6504c1eb837b154d0b7e2cb82de80df2b4c0378ae486a71c44574870b1612163c46c851908ea) (ReplayFast.packedGroup 6 0x794128418f8dba1ba404e872b0bf208ec0a2c0a121b1027604e86f50dee4b9204ec6490b2a19f402ac67500aa1b7404e85f121fe17e204ec73b0cee015436e809d0dee19d43b595cf0cde1cac34693df21a24d9c92195391bda421487f85c110a2435c37a903502ca051489f818f03460f2c1068caf16b234cc7b58de6841b25d452a84571ad2344c13b91b68347248c4d88eb305ba0b0c0d1846908aa370a0d1ca23144e140c512418f831e248c7598de51b8a375c8de8d30831f37a470b8ce11d0639dc6b68d150b0a32c20a2ceab0289027633786751be6027202ac0550e46068ca22409d814212da02ac1a3013a08340c785230cea120c64d868d0d1e0c5c17d90350142045c5e4825121fe4db41ea80550766073c298d2fb0b79148e009801b1791146e9f791368483252c4ac8eb720b1083604e820d03461be47c9420d813a068c0ca8142834702743708fdd0d725994057409d84320274a52809d0cde19d439d82410142045c0d186df0e5637cc7ec84b683472cf410681a2848347bc33a86770d7242042969009076a4bec120409d813a065c840809f015d027604e90d70cea19dc39d809f04a244841038f5703c71dac0a1409d8cde19dc0f180dd20f2091c2918247012e02740f186b90a36579c528818b2001148e39d94451f364204348818b204d146e33a86770e761ae43b58dd10dbe08346e4451981d21e0a0a2c1e125ca1dac0a2405180a2421a28bc0511db508ae028822a89ef01443ca44e380a221320dcc0510371131e0288758898b01443c944c380a21c4a260c051109d12fe028884a89071bb4370872a889719cc33d9222888f137c761444386320ac2220c1e122b910f639d84be87730ee44a743f78da24aba1f2ca29003d0f4e08b84e28787366ca599364872f36dc65182871a490dc64fe8b231886249c63941ad8c62431c124915b20a61bec2e881ad0ca2385421881c51dde3c2a0d6c24f0ba217dc37286fb218e414c0d68249049a1a5c37b8cfb1c220f4c21881c5037e3bbc65e907b0d8a0abc53b41ada1fe1a5c76985a9089e06b427c8cfa85fb431c31a42df933a22ec20f899483df028446040f980a204941908841107a20843ac8dfd1105027e03787430cde19d47ec863480df01bc33785f101231b74386406f8c6209243a1824f1fee0bf48d5405181f22bc455c8051013e2be45678b0115be0dc457481ef01222bdc037845d158e534c14582de8123014457c837115d202447588ea3158e038c23b911e83df2c0455c805115f20dc457483a5159e161c56f809f012207bc57b84911d623a8c2278ac701c64c5c454904b0f06033c1f08165235107be0378ac7072e09e48e3881503dd0dce14880e908c2446a1b8c09f012201040f3c3ad20bd06062e893c908065222037c465275e21da028cb0100a201bc238803b0a6a14c41d08763030101be5748051013e024429a8531228616640208afb08da0dc41c984c310461fa489f8e951dae0f8458393b515e90146563805106e601bc0dd81e703da2ba404f80770122073c80292b31521079e04f81bf037a0284628406f80a2027c01f84ab00de3ae4a48406f813e0244038807700e653743e38eaf21160f0c8a1806f15d6079c56c43c38a6614d429884f70aa62a921b9c0f915e101461b98ac7013e024405080f5221200fc02883c3037606f40c683e5004e17a404f807725650f968f1809e80a3027c07a803f01f201c4013805115e10f0e04f80a10786070c0398c508787024432687c71f610dce5808acf074214d42988af708ae43cc3f1882709821ac456f40f9957203e457483730fe61da41cc917c81f303e41b8c0910b3247fc04f40f9813e0104048859907262c041b8913f1d823a543f68b0707c203e457a4397813e024456d8afb054a448a1bcc5950dd217d42d2857c86b328744d54289a03e045c8da41e79d9207ba0d7d1ef054a193c66683111cf9027e04f81af03ce2c020d7c1af160e2b0404f83f326662b3a0f3c3a5157106be1448091035e2c1c0f386f715c5079e0f38afb013e0d3c1fb8ac10a6614c40bb855d0a2d079e0d78b0701221bdc5718afb158205dc04f845d15ee11a457c81e7158e0244326911515e20d3c1fb89e1159e027c56085370a6a164c92887e70fba00249dd41af95f6027c0f38ac701220d64234845d15f22bdc326911515e206bc5804359813e0d3c57d83f7158214cc2989353111d079e560809f006e14cc2988359160e0fcc0f38afb08ee1fe48d841e7813e0d64583858b0122079c57b864d158214dc2998b01035e2bc41bc8af908e20e8428c8af51a7245ec2738f6306f629921bcc359160e2c040d78af10122079c57b8ac1013e0fcc2c5864d069e14d42988ea3092203f48bd8c3115ea10449ee8a83072615342a79046835f2b0404f8037072e06ba1accb01013e0d3c56085330a62161414483f715f611dc0b987e122790a2637a809083cf2b0404f809108ca10f440987e3111e2c1c37a809f08ca10f44088833069e2b04299853107ee4eb457d409f9582024404f839315d2073c2cc8379158e2c041b48ab906b22b3c00b839f15f22bc47518af703ce2bec88e83f905122c1a0f3c46102e60f84299853103ce145c57a883907f61e949558b0686f302445748599224e027a1accab9074e2c02144caf50a462b3a04fc2891582)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e7c158907909120ee406f810c87730ee472644898772316a06fc29b08ce0ee472140dd8396388a04bc0970a4e371a056c4892351025e05680bb227215b404b861f21a1025e0ab80dd01be025c2a4923f1a6a3bca056c041015602b4970924f01ba037c03984fb199219542a4410d8f9a04346ad46858772391a12ac39f18c906de8218191211102ee1d69037036e02ec72f83ad011d06de1d684910d0902ee05d83ad011e0d8c2b4836500260e3c2488cd128120eb4828808f27b610641b1856906ca004c1c784911cc2125c8898b9917e20954721842318b22fc43628905036e396a12ac43f0ffe1e9461f884718dd02ee1d683630ad20d94009838f0922023ca048e61075a023c1b1856906ca004c1c784911bb20eb4047911306c615a41b28013071e124462f9409075a4144047911306c615a41b28013071e124424b80150ad64f6c5f88b7d1c4e05c472192ef08460f7437e8e5b2256134405d82548dfb178427f87048db700e414b9154836f317c66881b71cc11b1672d83f517e1198e36e86e91ee60de22a8c293180d13261d983b50f1e43dc7b782510aa258fc26445518e7e1bd42a844c9a1ee202c21784c907a210149c544c989923fc2317c6f50df60f420a0c1411cb61164737461f80823d7a04cc0992209184e0178b84820f1dbc3c2817307ea041a275cf47246244c41b28363231e13ac00b856d100918462688fa88bd32e7462283f318cd163e8d28f1489871ed42614585875a050a2bdc6e90e5509c6267950e835b4b04abc419d8c6606b2097c2e1243a01d4ab88577033a09c45949079002e04bc24487568af300dc018803d161915762ae94f1162d1576595923d16251566124880a8aa73c0c7f8409da1020274606453f8dbe1bac39540919b5617c42fb8573012257e229bd0ff1f9114d626895ce8a67160c75f45318d5200e414e884722c61e842b188691b2d148e22f91f8848715cc3258243041d140e80280430a5a333222ac9d12672263a20acc5908790f8e7b2947687ab0f541d183a117290f5671283a716d50cde7fa86fc865f0fbc66a42fd805e15e216ec1e1267d09a640694c2848f00e440e423da0aa136a0d0c3e314b904c609c813b1f461fd4628804f2075048e13c91c32469027e091809f076a027c091864f05462ca437c86f70b3204c433e823d24b209bc79983371ea6005c010801d1d82122420981a1090643fc34695f1076508f615181e38c9e3e8433e409f83c600640f186750df21b8437b864f054609bc00b8369225a1bb400e81231e6649647a9853b06160cdc757805505f602842a8809f047a290c06c8967137a254c4c389bf058614143ed423d81b2293417e826883c7048c15186f90dda1bdc327823d225a09bc19b831106160084123867d0c261664050809f149a0b740f142478df2048c37685512b5508f6123823c85fb2f8c5f48c5702e60362134c997133a143c70b933319c1091e37b80a10262033412381230c9e0a8c37c826923de09c407b8f13063509a617d830b22424e94298424782460a8c37c86ed0dee1b84327869b1dea430c24180ff1e42169430984510e12108c134824f048e187a134c69b0906048c86182a31dea3c8437c864f01fe114438484230dc21bb458d801b25ee1bdc33e8599013e105a091c0a1024505465aa804482471bdc0668123054605448f78d550635054637b81310df2027c376830b082e225c25582fb20aa56e2091c6f70142054432782a31652027c37c826f00423ccc0988123112644b418583370dc203341348fdd03c509a632782a31652027c37c826f00423ccc0988123112644b418582e1066e033419782fd04d10cbe32782a31652027c37c826f00423ccc0988123112644b41858337019a09446f982fd8cea078ea7980d9130626a44a7832f1349055624b907e8247078c151912d06161be437686e10aae05540df81230dda1b842418fdd21d2125c21841e3854644b418586f9095604c404f82fb112e56e20aac61127fa1daa0a8c131013e1be420b4131813e0a8c37c864f0b3204c4138826d28b2005c010867d1d82054420941318b32193c15181311fb216649ea867c82630a8c09880f30b321bb437081e30c9e0c2c2cc85588263193c151826f0b321bb40988fd905f904c6327830b0b32156437c864f054609bc2cc86ed0dc2490c3099552813f0a8c066864f02aa0c2c930826f2d3e193c15180cd02aa49848f180ab06162ca437c86ed0dc2027c64d84830c023f643088599081a0edc03b95a11dde04c416fc3af1d460ed2098cb1b246204c482b84ab0e620b7a0aac64f05460334930827082a31bb43709243271e582a066c64f02a20c5c18c831104e209b4010801d025e055483680cd047b0af424142219cbe33646d38c67115638220d0c64f0af648e42cc9222819b08f40668f10833b08d4110415582a20c448f7864f06321be41388017003a31d20a8c64f033a19ec0aa827102a247bc0f0952d034214b48d640cd8c22033216ed00b082905560aa9085033a19ec2b581e11ffa5374b08419d8c9e06740f2cfd9281506760f286eb0339083675e90f483cb4b9402a90ce834755749468297209d06760d186df0e56435c12881e503c206720f2c64f0a5a0af41199364833b015486b82510c9e19f40d191cd033a439c1018e788347193c38c8fd91be6) (ReplayFast.packedGroup 6 0x48c4977927d084641b49708a57092e414a3b8c5d1033a17fa3b5c0a115a11da603f81d08ec70e3426683908eb305dc06c475789ba452211ac7330e5e263a0c6c42b1d0e03ccaf641839f8a01d40c1818d0916009ca3c823501dd140e2d19072835f140c0d7474f91de211a13dcc3d185e0a4413d8c848e6359146d347259aea1ac46ef47138d624a2a299c473074e14ca388c7a129621e72384d1e7008647a40d746fd8b220a4c356910f10891a7614986ab2515154e30e93b689ef1aac28a436791ae12448ad917b085d0afe024804b09ed092e37b9493226d071e1258245038e169c63c41c7848a0afc8ad81c70ad215ac2ca85fd0b2e083c00d83db2d1e435c0559231132659cc8068f852be64a745fd8bdf2a6e2f420e3c1c729250c967b98fea838f154c12282bf22b6435c3a086f7062a0c2c37d86e506723ed4813947f038a004c83b91e3038e0c94a8e83671d4e24944c941c7838e0d9c37e41c78e8217d42be81c7076e202c9188c2a8aa7091415f915b21ae1d04a49831506161bec372905306723ed4a3f801320ee154c34e85f50afa1c240e3469d8bfe52cc9f0869d092652622a9d0530dca1beca2b83250d163fca15fc7410412082c22c85530ad615dc2e785f52d8257ec5c89519057e0e4438887130e023ce498583ae8e27082c10485530ad617d43a095fb2d820afc1c8871106723b7c8f283ae8e23435c05594930dee0ce437e8f350279154e63c85530dca524a2a9cd3f299a435c3a0872b2aa60af4ab385970aa602ac1d786fda1ae48c4b39929d134115ee36e857a8daf04ac92c4695811a036222cc20b05321beca498f90853318c472841598df602842fd8159040656b20acc4050bf6028437d86f502b21164961829888b3028437d85fb02b2101437a8fc910a20a6613183b482b3056437d94930a5217ec2fe85f501421bbc37186f52bf2136c890869682b31beca4985fb0bfa17d405086ef0dc61bd412894c916c60ac408d8113055608ec0ac87d480f30a642028459076a1bec37a86ef053217d42fe8dbf00f21c3422cc0a10dea1bbc14c85f50df617f46df852900f21bf437184ff0bc2524c22c84ab09b628f434b8601133a2a8461688ca88b336fcad58da085331bf422c8299014259cc38842998dea0a6436180790df631f222cc6f505321b0c6d080790df611641e883b5227e479c4d14459a06a4af40f08f5a853301e437e86f509fe12ac14c903521ae116488e89d70d2a051222cc0a100f21bec37a84d907a10a6614c80a10e210a6603c86fd0df61bbc37a82991d3a1b5c22c470990160eba36bc6f50dde0a6474e80a121ae40d425580790dfa1bec37a84ff07a2094488e89d70d2b3124af4429980f21bf437d86f505321a7c34a84d9028a447462487088d2b0a6437e80a109b259ca14cc0790dfa1bec37a829908b302841e8967285331bec37a870d0e2501e637185f7012217c42fc94db00f240d44dd8da100f2435c81a85f10bee1bec37185f90d2a18c437a86ef09fe12ac3988fd712f101e603c86d70be217dc37d86e30bf2536c34a86f5012217ec377829908b20ac415591e70b520eba289c155075d116631884591b4213247eb94b888b318c4127845923ce3c6c7e88139027614bc1d7904527ea501c90f81d088b330cc06c81711afe35dc23383aa853317c42fb86fb0dc617e4a6d86310dea1bbc7cb8fb11aea0ac4227824d049240b42894079849e1c4422c84ab0be217dc37d86e30bf2536c31886f50bf61bf437784ff206a435c29390b10e4a2f2c5dd8bc30e622e9c14c92772c0e01e45de47318dea046422147258be217dc37d86e30bf2536c37786310a4e42c486b903509561bd42fd824f09fe025c392829b164e110cb0344598dae17c42fb86fb0dc617e4a6d86950c621bd404885fb049e1bbc6d084c90e62435c29383b3216216a453684590e4a0a6c47494b888b336845e58bbb1e822f0c22c89748e631b5c26485f10bee1bec37185f929b61a5437a80910bf6093cb1c8bbb178a0ecc29785a9292650047e346d78be217dc37185f929b6024436b88df1b411c46b1c8bc08daf17c42fb86e30bf2536c31886f5012217ec12786fd0dde447436b87132c7259cc3884713a06a136a388cbcb177a2f0c23189968daf3e5c858917b0dae136a386c0a104c51c2e45688cd12051c266198da91b064c347ff46fd872644748ea46c58d2232dc40046858aa21d3a27dc28f051a31a224ac0a10c3d122661b8e932b950ee65568b2a85cb00ec01c926e857740d406c41cba21a211a0dbc80b260e10aa0c5cb812bae39aa099c0fd256d025e6e3804102663b0499d80968267371c0208195032206dc0e591391d8215b404b830d055e41d413982bb055d04366318da31cb62e0473584a31cdd037e39582e51f49025e06e809720a2010405d91390ad6371c06f8195021a062c7508195148a04cc098418b94a61354491410d9ffa367206fcdc7012e44e42b680dd0082043406f8451004200746e480a881bf025c89c856b1e96414406e8dc7021a544c9a6829b120a280c5068a0901be43e2086cdc7012e44e42b58f4b01ba414402081b703964d347a591030d0a037e81a892281bb025c82880dd09aa14ba06ec04101ba010482880971d823bfc77e856b0142395c0cd81970536374c0c5819302ca3d2c2bf8495269a)) (q (ReplayFast.packedGroup 6 0x3868c880e084db4604136406380c6117a24fc23b22b5117e26686c288ab1cec74e8f048867133c227436f88be484a0d8c0f300a6047a0b0c9c10362271c0b080d9206a014c0f089d1095a0dbc4c78455263a0bec42088211f7a149c4e6932b1dbe25aa1b7c16121ae03620b0c1610e7e3f440d8836f02ca02844618651015626b421989c1138e273421b899f17e245bca34443383da059405080ab118619444d689c10aaa148426a899f093e2f5a1b7d05702c3028446181d5138206c44e389d10a1e12b42a2883f0f1605840f58ed912b63e1ca32897c82c306c44e389d1095a05944c7845502c250da181cf6d2bb906c60d8889113a106c64e081b101b2143c181836f131e226421989d5097642641648fe712d6256c77c897c88670064268941712d60b0c4ad436f86060dbc05789d486df3b644ad850f0142230c0ee8fd5107e1e2c7c3834712f90c0e287867f0d361a3c4b589d51faa12ec42088852132263c76c895b058a198435a41b1938206c427f90d7131e0c0c44c869b0d1e4a644b541b1938206c486b8303828a263c10180af12d6275416384bb25fd06c62a0868f013a275417d8317097611520b0c98f0606256c99782fb02c206c494b896b058e275433b9140836305747c48fc109b256f44ea82c7041225aa0b0c0d902c2267c368898f252e25ac05082c711862754a8f873b0cee2ccc38086012c724474328929a82c3263c39c899f038a05844e685051e0e2264420883d104220ac32a89c7138212e40d884e126560db41db896b1df21c8c1b78433136d1956951896b058e275439d86771d39194634a89ac8c1f1fe44a743378c1e1c7c39e8a51013e0cda2fcccd920963822254cd1f0ed249aa216c33904a106de1f080ab124903261d780c58b2e202c217842d036e03141ae842d037e03240a2904925ae34140c6449fa7f640dc695444d814206ec0e18d431f810f9605080cc8153028405443d380a6050a144cedf04925a3a0e0c097075d061e0299438830b015479241578432014c00c8f7c8283014c2204119828232ea08bced707d24e5a029d0d700a6046408b80550d8504ce5a98b8d05162d1a08cc0a100a60154b06849f07c9045e09c969c82233e2461240c79cea39c45fc8b851c6a01ee2c191fa80a7014c095820907a602840888117236a031c0f080531d5201ec958820b02323fc411f8251210a1cf414c813308be3ce2099c11102320f948208fa52cb2102a03dc111022e046481a84db041242345188289210a5202029c1c1089a40d426d813902625a748ad8053038a061c0c28157013a424488481330e09014e8ad813903c22d540298c25207615a42b8857300f612a48688fba889b070408c903503c23d6c95e8da114323c1471741c1838207849589035137507060f092b10222046481a80a1038204e4b4e825122b611342fb85fb20120eba226c2510e7a1fc49b8826b089a17e40cc8f248bf3282c390444da96e30940c294b704a2309439e8187214507066d0811929e5054e05081c08267078408b8153179242340ab81852aea044408c8a210266113432a86510922081441c85f90bc2103c750842d24621b2241ccd19111210c241ac0850bc232544648a112126283a419c1e10882209c04d967d17a520c68788c7b1b410c0e18180d88943311c2b284a090531aac66d47ff8aa2348a22fc56d0ffd037620380dc864b1ba4192424788be091a098c0a102611c562c68f148e1f1c543874827825204f2412c5831d1504fe00a813e8fe30c443f840cd831e033217ec03d05f9208e2cc92ba86ff00741bf46938ada1a4a2ecc5d90af9207613a957c89a7134c648481782ca22da40ac3ed2cfd204e391902290231b0c5b140a7807e029a407d4eb057a037a402c29d1b751ffe2bb864f2aed1ff67b993de8f2752ac2a8879317651fee34a88c48ff31a5445947f389aa050a3f8ca6d049e0334ac045bfa15e07b488985bf06c51fbe122820e834b34bc0d280d88fd71fac3f6c6330c62165c12491e50fd244e400980172b0651fc7f7957b0dc61b749af81a52c75095612a8c528fd7165c804814323ca02843f5911d28721f9a3f5c7eb0b2e460c9638dd10d1e23844728801101652cc8f287e92aae005c8818905229e280a3f5c59706c602842cb92c70fd632dc82982628fd7202c2cb80a1017652cc74c9183038e5a7c13847e78c5e40da3f1c05508791f869088da108e230ca3edc291051630f214ac29505263072111c5d323b6088a3e7ca1f14720b0c4fc47cd81661ed687a87b510791eee059873726821f3c3dacf6114f90cd619a901d155d1e562b9838e8f2709f45d2478f8b263b423b4c5511a3d1a1601a8b108af315e482e8b2d00562ea2300c73b10a21caa24fc091096d126e8da80270ed23b72212c68d28890e5e326955686e31a141cb419d88060674a4e8371075e100c2e885ff06e255aca598c93084a108c82980a10156126c83643718806460ca4e933d0dee324c8ab86fb0bc21e3c3c983712826299c30092ef0846414c24f87b48c0329a417d808521be1e544ef860120ca521ca0288d08f27100c37294b32306324c8ab86fb0f261e5421387bb038606f42a484f88f77324c21384030f6b41b46e347958a364fbc18b80aa8f27324c20192ef24fa108c836905325c2520a3c7c4030ee215a4649839325f6) (ReplayFast.packedGroup 6 0xc6c13a82a71b06382c31e8dfb0fea1ab4701406980222f4416a8dc119720b6c2e3858d15ce360c13c80691c1618f42c682010f3607cc18a87e71bf6227c0ccd59303a501a66c1832d032a32e415380a10fea3d7436483b50f86284c70140119972004470592ab0f3e218403480850bc2548437c889680d30044705808505a6370416a8d3d23de10e2008c0691a7a00446228cb9006a021416985c70b1a17845738d83052608047bb879b0f421e7c76b88690f8a21845c98e050332370416b860b0c12074c39484a71c01074e35186a70d56145a0ccc2a1218a0acc65c8d83052619740bdcb67059901a60348cb9006a171c2c681f3050e18f41008f770f361e9411487b702f60cfc7008797068a4e6c2ce80471c1905ee65c82871ff237040088c45006a1634100879f10c22e4c702819901b203d43d1876f1eee08a416c8253010a0b4c2f08d83087605ec0e981d512c23d349a78c412c0a15cc7818c24887700d41438f770c7a171c3c6886f0b1a08043d088690fce1994355862c802332e42c685c7006a01a414e8f77087608a4423879f10c22e4c702879b1dae02142f080111a7a129e6ab87271bee3d343ab40119972211c3d287a30f360a74080865d04a60044157889e802332e414e87b701ce4854159863d03e600443cb80470b3a083a21dccb9110e380221ccc450a6e227220dcdf11c0e48c428144098f52573421c898d266e129c3d443bb877601741dd802b0b2208043ce8853104a0434202859708124fb49b9890518a6004c00b84910f2a3ea2204c6ab072652ec1dec56309610eee2c8859718664fb41d68da5005608043d18767233a364202ec3bb0056164410087a110d20174355866680bb0eec015859104021e8c3b3805d18ca03ae2cb93ed029e0e4c0158f271c6501761dd802b0b2208043d088690f36203476b806b021a10141f0859718ca4fb41c983ad15fa39ac72e8e3309be33fc68b85230c7601341de843b01d61724353805d08350eee5c3810d07d610141dd8b1f08f22e021ddc10d07d6157459783bb080a0fec204851d163e2e043bf8b7c8a3b2dec58e824716ed1026086840907d62cbc1dd840507c22e0458f8b990aba164410087a3106e05cc5798b430e4e137428e43eb965e2d341dd859727da0eb41c98b87006a164414982010f4221a41f58b730d56458c272c5630cc90fae01a869d17050eee08684091621061626e83ba821b04340c28ecf0be213920c2c10d23ca025c3f58b8116220fac5ba85970ee20692086d1e5021a17c466b8cdb19a2327c2518c14821b17c408691e50176025c255818486bf39cc72e846718c906160c287eb06be21e42cb87e9002640dc2f080790dc61bbc9ae845929e251fc124821902c23e544ac435f8b2e1fa400a904906bd06162cb87e9002a1fac27f88770ee20d7ca1282b105361f8c75b410d910617c401791e5017640dc1c980a1111e188444985f123ca440c086928b0d3e0612449d1031c6e38b44279152911f00bc2c3910303fe1e7442991930ab636443558e368be3223c2cb87e9002e1cf42f88631191241ec3678696911f40dc2cb87e9002e224a441d1e50176025c2cb88830fd240dc0098017111e224ea5984cf1f51223e2cb8633049218c4ac18c890d9e51fa334c5872976158c33448838b0e220c44794f1108a1aac3d187a10f3a1e1443488530a46209462a8be108f23ad2447c02f1866211c12387a31b261d9c8ce48839b5231a42c394f106e638e443fc39f21dd21e643b8c771cf6221c747487790ee0fac5ff8ba1048e302a43bce5518ba091c727486d8896198c125484f966a38b208cc143263e1b0c4d092fb109e010c9c3842f06d2444c4e1856d20420fe47dd8118909f3ba436195ab1c5d2136361931f109712a44ae4839a116113c155427d991e09f467348358336065c15443ed97be38d41f68e2a90171b3ca0647f99b322f046d38815193d1fc602987d088bf117c49047e78b1a56d23f1c1c5037e51bc27c4769992e483c6b74489891230ca172c2e518251ce60f886f91f0518b6304872f0c59007600e8f1b2cd11c8683690950e091b2681a905701551ad64e48f4b2cc11a3681880d903d6091476c868d02ca1a6c35a468d8d1a02ba35ac019041d1a6e78d88268d23007484e465580a63eca2fbc4030155141e0298a48896f014c682445586f60322178c18f015507de0f981f719150ab637d909e843313542644185880a1f9a0abc1db0e6e3d12048d0310122015494895f7030a0c6422a82fb0e7640d4599872b0c021a3c81b923102ae0bc2048c185012240d402a873b0a5a149c37d911d08b2014c10c8e9d0a6e0a6c8ab91ad096e52cc217827308a20ab441a8c6b0a0d14de02994a4830b014c02a81850d850fde02a80232a29061681887e30a4e14b425580550e760fdc0c295090886134400c8506830b12ac81a80550886440cad440918122599429b40918122061229bd40b0bee17c429b41c183820eca328cc1518a631944038b1e8b432d5c6ef83a71bb50e661cc8b4116890e661cc83a51a9d001623b80048aab1a942d09162857f4ddc15f8d8080bf2ee402f8d62847b1c5c348823c8a8b014c7e245418996430a282c9652d7a26e220fc6070e6a107a270c8151c911336a1591c722023132256c94b12ba2564581894c88bf436c49884ad1259))) (q (q (ReplayFast.packedGroup 6 0x11ac8d040f7969a368c9b0846b0e21035e13a913f01ae22043d293610d0a525a06bc5631221033e5c38e7319b636a401794bb26c2161c3e1859f0f461e743b38853000203069b5855a816f028477640ad8b02336204dc7f71e51020602181b080eb20e425b400f80d2382465c80750af2003c6fb8f4d09d1003e00794d519f101d60078cf9197201d413a80811b8204bc69e82791b05020665c828b1b0501d60078cf90102177404d80ad0df2003c67c8b610102177404d80ad0aee15ac2b892ed1c1601d405b876b188902de7058b611972381c2998e030aee4fdc62c882f1802380203ac19b001e33e403a92ed1c0e32e4933918d25c2033c0608c451bde14cc6f88e030722125c62c40ad801e33e465c8e070102177404d807500d23814206918d188a02b47058f2f1b0502b60078cf900ea02042ee809b00d210348c68c45034238142ed92ed134a118423684831c02380c2498396813732e40348e0916c200bc6fb809b22aa381204dc0b700d2003c67c80810bb6026c1da92fb129a545c77480ac8137003c67c92ed0102176c375872b00d238246fb85c501360f844768c4516c2035c0508cb91c0e4d843d18785005e02ac0b280cd172d035e24980a1235a464205bc0691c1237dc2e2809b07c232e40078cf916c202042ed85771c1654542b780ad11da31144178e01014202ac8d690d108a102b670183b52b55026e65c80691c12381c5b093610f3e218463685ec8103003c7728cf880db0cc43e988851bfd01a60078cf9010201a45b386f7001e33e46c180b701ae1e8c3b38b6100d22d9c2ca80f70d0237c49188f2680d303dc03680691972360c0078cf9015a02dc4ae809b083608cc111825d22b503de0e98cb881af381c65c936116c1026e6c180ad016e32e40078cf9014231b404d91dd0402311456885788137003c67c80ad00d2360c05b895d0612381c636879d10a6035c310809b0b3a16da06bc00f19f2028459d40b7801e33e465c828b04f237041708d3c815b003c67c80818ba63f4a036c0691b06003c67c8cb900da382c5b3829312ba02b49c08080815b0bb417482aa8137174c310945b0492156c00d8f6907260e3491840819972381c6c1806d1c160a4c2bc81ff0f461dbc5e8800f19f231b4040871f0e3a1b8c82985fd0d9e38146e0816720fa37da040c0810af2026c34186e30da232d204dc621049244bc830859d0e1d0206368938080db1c7c38e857a80d3003c67c806d00d21b74948406d8e4608dc31892ed166632dc04086f5081d01a67038cb91b06003c67c8d890ba60284034881921aa434c662872b0af2006c76e90ff255216546f892310d3a382a034c00f046633e2008d387085e236a007c00f1c1200446e086f71b062d9c7058b611c0e32e414993610f3a214c4128df10f4221a40178c6d09621ca42b1855f1c0216ec701839328f500466c1821119720bec14580111c1616447038b672856297c6ac879d0ac618ec69e88530b7638041c992310e4e59245ee9485057a51ec8c395ab1c0500460078e0900222f440348cb91b060a2c703942b0f421f2c37a830702ee3812034c011001e382416982d51a7a47bc17d86f5034900460078e090dba003c65c8e091b060a2c042806905f6381ca158b610dea38143d187850b2a08444038df10022311401f8eb103021fd4a7b90e323dd01a665c8b61005e360c703942b0f3a214c3d187670f3631b40f98e03076a4bec358855f2732229452380010f86564c0248156802332e40178c6d05160dcc0ba88731c02041470180e31d45003e5b08011001e171c65c858d005e026c5e881fd0f361e8c3d38767042e002403380691b82468c90440699972003c017858d1b0607f43cd87a71f1a01a42e382130c12085c03680670f421f2c3db87510022026c5e8803f15ce0a2c18280ad1a7a03cc05c822f0bae3d847ac8df0815b0a2c10b806d001a084c7ef8257056a190c261822e813732e4017800f0b1a3dd2034ccb9005e016e2e387448023003c2e38cb90b1a311401c8b611b060a44100879b0f461e7c3d387850ece218489282170426002400680b700b604140ea80d70ee63d8453e85e6801f0b4c034800f0022026c700913b056632e47058c45108e1e843e28d83052605ea04dccb91c16221c6224011801e382c65c8d83052601a416985c70b1a07cc57380f30022431489d827305420cfc31b8dc105ae48d452f879b0f3e21840cc860a802301a40088bd1007e003c7058cb91b060a4c16985c70bc202b48fa8ebb0f7201dc0cb809b0342253a056ce0b1972360c14992350f3e21843d087c510d20acc01f85e1054237047bc83e1015a065c70281a127e201dc700825f107102b66c18e0b015a029c70140ad99720a4c35682cc801f360c65c806905a647bc6228e070c9e00445e88291292a1e843cf87c510c20b64007816505fe54841f082cb056609cc07b80fb0159003e03482d323de32e42c682db1c0e32e403482d323de311414885c700721f9c31186250b1a0b6416b94950f421f143cd865d04a62b9c700913b05661e0c166800f0d4a16bc271864722d10b6e6228cb90522146216cc09f1b8101a60088bd11972163469e8069188a00e414282010f461e148dd816505b216343d742d987c2371a034ccb900d2074e0178b6080d300445e882d51b8206541698cb900d2) (ReplayFast.packedGroup 6 0x15842b185af0b6212c41f090051bc5031e2c08ee70e890196063951f076601941fb8f1b0d86166480294451f020c0c95440c7875a1a7ca2f40c181ea19b47d440b1819e16b47f8842f041d01f6076945080f7003c023804f039e010c64a911307c24fb42b6857f26e601ec20383f900fa02c40638bad19ae332c2e2806b1ef221744318ed710d20f0426e8fbb19a2030439440c7801e011c02781cf0086325403d93732226101c05883e107f201f49f6857f246a1e7c43085ed0aca171452f8ee11c9102c60e7804326e6444c20383e107f201f49f6856d0afe336473881fb0f361d445c280b1029e3ec471a848106ed02c60588e8d1b4d03063558c9e809f073c021807b23ce444c20383f906d20f8498f8c95102215fc03e804f03f6297c3cd879f0aca02c476b88611ef2508c5fc8e4b09ba5ac2058ca5f0c7602c45f8404f839e01ec8f386c3009e334a058ca5f006a159431d85b11cbd01f673a8bfb1c9a59fc66d407baaea073c382404f80860da42b68365039e007c82b8525252a4af2023c00f00ba03040e780471cd2368498f86c319a60a4c4ae82a11aba18f452f8cd2808f036c9f6856d0afe15a402193732226073c06082fb020202840298139149212a402381c5009e08e446d820f05663c0c16081cd09b63ec433f871d0e4608f41fc851f085608fc03d82f90161011e0e7804300a62924254813902764fb42b6856b0afe4dcc06082fb02022d542a3804705663c0c16081cd04123c147d8867f0e464b5c9fc94e12b1a01f403d80b18162243c5358a2f14de06ac53840b18d3251ac676407b895203dc94e80b1005601ec34c8ced2a8a4a1499a81231ac101ee06b8a47001601348e28d4a808f04ec07793ed0ad2444c021804700ae0e3424f908e808f010c0e7911327da15fc2b5805314922d549b984a90202011c03d929c81632e0c3558b4c80f705241f082fb24da01ec34c8ced2a8a4a1401a8d0d17063ddc5779165035101ee06c89971fc2415c4ce40478086073c88993ed0ad215fc2b5856d00a6292409d80ef008e26840e7804300a6292425480f722264fb42b4857f0ad615b409d80ef008e030417d869919da24040fd80350f421f0c434832d267201ec2658a2c80f74fb42b6857f1f621ca4661404789524dcc34f84d10c22043c78280f71986031c31d807b041e011c00d8ee3087a12a407b83f9013602c406bc0f118fd02c65238b832a862dba04dcced120220545f58e4880f73c1417d82450b7a297c676405d801e010c04d83ad01ae02c41f5913f00a6292425480f700ba327c6638cd7175a1aac03d405da73e44fc8f381010b2200bc10087a30ece04646d28bf71cd6392402e80eb088904662c8802f04021e744298119077638ac4128d9882334a746a88bde81e307dc64f9587198e335c66586ab0682168c2c185cb0acd02c604d80530fea003c04d83ad01ae02c413a80f7022604ec26a84d90142030402180f10232053408f812f07f2589421a9000829b04e409d80c3040a56f2097c11f07f20dac27785691849047e0508ed91e4a094208cc2fb1d0e03ec4dc89d3118a02d499c8991049a058412287b5128903ee3fc929d1d1a1aac2708cd681ef2e1c71b8cdb10fe39ca078c0b10272028415082c119360c54b4f40b181ae0eb406080430362028402984d50276047c2a38021016203c4af38c9b047212a40b0895911661ed449940f180a604ec05080430a8e3c6c0d884b70472083c86085690ae63a64254836b1d6e294a06bc4d9054e16644f4804306de420c3768053027604e408f8f1b01e2090a04dc00f01823684732839316fe026c669802f0dee39a498f8293077a458a04dc00f0182399c06b82a7013e357406084b71cb20ecc5bf8da11cca334c017827903fe1e6c3db939b0566456c1148233013634247bb8bf281af003c0608e651cce16045bf8da1072639a498f8cd3005e0a4c42291630f4221a427240cf80ae0eca060c0c10d3e12ac07d9321054e420c25b8cbe8183030406780d707264fb405084ab008615a42cb80f70222083c8ad81ed085a006c95e8c9b069903de2cb80a100863cecb4f8c9b0a0e410206bc4ab0726073c08c40cf81820e4c0e780ce8183030406b84ab05f6028402980f701f63d7444889a106b6270c462899113a6246480a40fb81ae12ac77489ba81ef03ec089804300a6292407b93ed201204bc0a68fb104c2055c7f896ad22b5053607b804300a6292407d812f27da044c2558fcb11220ecc0218a491e06402417d81010bae127424f8c5929ea202c39680d9139e05344e9412fa0124fb408984ab008604bc8ec8ef507020e0c7cc84a50bae083c24f871d043a0f3c2ef412fa0124fb4089804302ae16b4097415789560eca097c0571fe257b4b5340fb8086014c524884b01ef12ac0218599054e027c37c867d296e12dc9c58649197e41040298f811f12117c5d1961b0eca368c543816e81af12ac0678599039e0a9c80284b707663e047db8ff100ca0c0a067c4ab0d850306255804301821bdc283884c81830a84153827523ce178417d80cf0182335c6d28d611cd62e0c31e846b0df9030615082a704ea479c2f082fb0b06035c64f958719163354597846b22163b343aa8001110221ec2cf875d10a6030416840d78b060a8413a91e701ee035c2dd94bb10ae2d0c5c088690c7a)) (q (ReplayFast.packedGroup 6 0x166474b858721fa0e4c480905f06c6005c1f08ea317e211845fa83f9080a2f9c2748bf881c73a5c00580e901c62fc4588825d17e612445fb890119662f0212ecb1117ee07fc7958e8484af1ac45e04255a236161c5fb40e381c603a48c88bf084972bfc1fc8bf127f6116c1c98b1117e63c9c05d8bde844b192424141ad84664562048c0a1012104de09580bf0f9104ae10195d0817f04dcae880bf2ba604ac95e95b2825704ac32a934b252e28ca09bce21026e092449d4137aba201bc9d1824f130226544d08733026e0f841124137930240d410e89932ce6425c81f877305f6200c83492a4817f2604ae8824b041604dc781848100de093c39e940b06523cdc9c384bd017e19640d683370afe14940558f3d17be2c445fb8bad0d6e0b2443f424b826e1952112c06f0e7e3cdc9c3940b0c1a0924095854103da415482b86c90b7e04f411288cf0a424d5c808811b232d08fe11f806f0142092c2fa86dd0dd23ed4374806f0afa176411d902484a302841254243a462264a11fc7eb2462264c3f583ae843b07540ed88fe841f335c27b8cda80df01bc10e8393041e48c211ec393245601ec12a8b1e80df17ec3f685fb00dd08de13a910309523254079880e846b15cc105926880df08741d7824f046a01bc055903500a60b7211ac21d075e18cc124800f049e18842bc82352ce6014c29b81e11dbe209cabd423597be2c445fb87bd1b5908be8e081f9285600d45ec4223801e367cb2e421d849216b414c915a842f08ec87240b1875a02c20e3c59720ae1cfc10b84c9258e52cc2ff918323ca173c2699519038d085e82b9036842755d4108c1c7041e44d40dc82af025a165c10884050bea57e45cc895d253a25340b085b519ae39ac7398d6118ca11e40b991068423071c81b420f8bf640da104d1350a6e44d437d844083a7181c31341c7814208240e981b9075a0314157810d0b2e17d4afc8263038e10147e08833048a08cc3e841c7838e0942104c1b9055e17ec086884c83a706e4157884c8373028437a86f7031e4e9c0d241818dee447489a81a4825b06043c3812d0dee09ea0c0c181033f1bdc74f41819d420d3c02e9574825b303c61982970502320a07cc2ab039e0aa207bc09b027603dc0e786c281ef026c09d81e1037e03dc07c84b71f6e3c6c8028599076610941c8866f060503e604d81bf01ee166480286710606044c09d804300c60ecc7cd85d71fe242fc7dd8fb681ef026c09d86c28137026ca1c80f70086026c0c384d90d8619dc79f40f7813613647c0409b81363fb4031936f014204b400a80170052010c0208143209204f425584d12476067c0dc9291055e1e1c782843101ee27e446389fb140227fc4f189f711f224140ea9293016a107c7df83b701f103de07b80630d3e062c676859104021e844348523266a0604b0641b9828641240cf84d1232206e40e2cf05086106e60a18fdd27f63f040318eef2251067e39180ae825b018c9b9905f0879026e096809b0086014c6669140825b06ac04dc14309b2018c09e8fc10136067cb3e925a8137412476f8063028613442278fc1038a026c096869f220606e204dd075025a018c9b7850b0136214405741c589f243ec32b90ea8373318c7378cd51cb616443a7412d8c9e04f433b86d681374dfc76f8fee80c7026c26c86c3287a450c2cc81b90086035c8f3836b07663e0476e84d91fe2354c119812d1896018a0dcd4390137026c36181cf0285026e268809b038a41240e981b908620fe405d41d396664fec82f83f90c3107169f69113039e15a41fc8b332685026e88e84d124f20d3c34f82eb00f6026c0e981c4813749e41a7911d00f62e6426882eb0d3e026c66c8cc70b023bdc597409b8b0e13441759279069e1a7c03d8b990136364477b8b4c813749e41a7807b1732161c26882eb0d3e026c5ef81cd9dee2c4204dd279069e01ec5cc858709a20bac88e869f03a6026c0e641d387f22bfc0478cc2839b38d477b8b8481372e643288291013620549458e2a838b2fdc7388da518ca392466b8291102906e676e934305e641220d7ccc51a1906ae1a7807a8353052c0dc419ba57a136c6d041998d0e13020cbc3a5001d060638b849320f505ee817847b2ab905de1f083a702ee02ec1f68aff226105de1f0941f15fe023c72c416f87f2392a0abcc671cbe091c736414f97f20d3c7a48f4d112e0f8401d810126060e4c1ab9249079a2fcc71f83ae829b343c1f98bb4825f592c1d183b8823f00c41ab4119ac6a26aa07ec737046a264207dd3fb021903c67aa838b01fa114a06bc043035d007e050807b2152014c023800f00f603b450d80650e0a13fc00f960d2926035c2f9804304a208cc478969f08160eb428d85b311da12ac64a816102020c040eb8fc71bd64c6c8c08b550e5e11fc2bb93f9289a03ea06bd31f04a2014c06b40ed80ca165c07590090bf6479c60680a12c1a014ca49826304a24c7c06bcf891f8e08cc7cf406580ca035c075d0050e120c940c785f50b4e08ec7bf881281af019406b91e7252257da06bc06516ae44fc5e6802b273e165c8048ddf1bc6160c55191e71bba014c7e18ef71b9e0eb46ed8f8908d64acc0b740cf814242ea032cb57195600bc6ba80651bbe37841c991d10f3a214c06380cf20e61c945518ddb0b3247341d68e9f10fe373a067cb57005e) (q (ReplayFast.packedGroup 6 0x16403e409380de09541c9807b18ce037412b405981760f8401c816902e639b41fc8e4b012601640b780e901ce078a0b7c3e102d205cc7368df902dd092e12b8255001e01bc31088091c6a0eb403d824b18cd095e0378e6704aa003c2c38c9b0c422e141d3824d1b4e3bc49cc80bf10b61e949b0814f0516011c032425580de188412a82571cce0e84358825d0ab5095e0378257074a2e1212bc25504c200f4037862104ae39d4746907084c301bc71a834f19b248c405686212326097642d87a52381095e0378cd9029a095412b813118cd095e0378b8519b205341a780ad049e040414890fd04425304751816524c109560378da6849701bc0568cd9049638d402690fd1b4d092e255806f075a09349c381ff2746573206ec393250a0e94a3d800f1cbe037446e8e6d048e39d20f1ce5f1516358a0e6c097028506be1f0834f200a007a0b6c10107c201f4015824902da216442d87850ece1e948ce80610002002c0468361020a327c6638275220657048ad80bb0b32078a0b6c3e100de02b4310855b232605b464f8cc70d6202ec669416d815a040403e8a471b020234a60829122060a5c3988da30df235d2063c07d25561e74429879f10c21e6c3a8858d006a031c2f585e717060f845bc89d90ac2171c02683752a1634320a6c34f0492188403e814d07e6506ca5a85c50b8e33a46629198829b05340378e7118ce2e141d2816d035e0a446d341af98ce0d3c03e8c3b2096359423883e11ea2225c71f8e66829b06bc2c9834f049201bc310807d039a52d47388e751b4e05b40ff83b51d62397c8f893330f361e747a888970f4e214c66285b9029a158460486f905a637848f78cb11ac505b60b6807c83ff01bc126938727ae02fa0e6c06f039906be1a7806f00fa06bc0e6c3932462522c9c341af806a01bc31094b51ce254146d3416d8b2601bc31091f1296a1e7473894bd1c6905a69298782815b161c056414f99b2477463341238b8a171c0d78e4881c70efc20c92ea80fb2f040718bad0b260d3c2bc812317f60a4c100879d10a61e843e2807d17ee4a7488b82cd17be0acc8ad412380fa05a4071834f25362fdc5888bad0b2615e440381fd24224ccc5238bdf0f3600243d38bc1024651ec46d8bf1115611745ce8bf523de1bd41698bf91ea2298ca6a8bb482472eb4071834f25362c442c98bf7100e2f7c5e0915b056615e40fe879b0f4e291c00493332422053c5ce8eb117e211745fa86f517f23d440918bb923de0b4c5318cc5176905a60718b1117e60e8c5d68169242211a437a8bf480fb07fc03e8bf301c62eb41a78bc116220e8ca208b9d02da11bc234845717f62fd45f891cb085e0ed49c3416d9782038c5f98bad16220e8ca208b9d1136562c13c8bfb1772080c757416981c60e8c5d6834f24224ccc966846f08e23d4444b8bf117f6472c5ce407d80fa1a7c0718bad0b260d3c2bc816917be07345fb416980fa08a45e08b1101c62eb42c9834f17ee4a6c11980570b5a080c11d8bb50ec610bc0b48bf90b8e47445238b4b0f3505a62d68bad01c60d3c2e890170ada16545fd958b08ea519c1b38bf480fb05b45e0824501c60d3c5fb929b0466080c5da95d1029e2e744b680e3069e4a6c5fb8bc116222eb42c985790402534c3cd87b700fa2fec94e946702d203d42488bf52c0a2a7a03ec0e31d623abc5f88bb908ba01f45fa82d50df22f320a7cb1101c62eb42c9829123ba482c82587a308f611dc3f28bfb17ea1bd40a7416d81c60d3c122816d246204ac5e041ff97ee2f7c5d68807162105b6071834f075d05a614984750a29038e06b8b9d02162fcc0718bfb175a211cab084730f4221a45e086ad0ccd038e5d680d7173a2fdc0b481ff01c605b20ffcbad01ae2e7414282971772027c5e6416d82da2fe45e880d7173a3a5c0858bf303fe09543cd87a308b611b476b876720be4fec5f88bf51622005c1f083f9074e4ddca1f8be700121aba0b6c0d7173a042c5f98bd1223a2f045fa829108da038c12a416987262eb40b480d7173a042c5f9809f1772039c142825508da1be45fa4169975a2fdc2c380d7173a3a5c0858bf3157e2f3414b81fb0f461d9c588825d298205b40b482be81af042c5f98bd1008e01ec0768bcd07262fe4125900501ae0f845dc8bad0b1a09fc0fd879f10c217b42b08bf704ae42b2125cbfb008e2f345e0828f02162fcc356807b07262eb452f8563215a2fda085c10b0496011c5e880d700f60eb45fb8bdf16222f345dc8bc104ee21fc5d6424b973a2fdc5888bad0b0e092c5ef8901009a43f45e0424b84962f0212fc3f90021092e5ce810b17a2079c00b8ea317e203a405d83e1075a09845fc8bf7175a161c5888e97052252541b9911f04be1e6c3d18bf500123b5c3b3824b17ce4e1c2e2944a84c32e740858bf7175a161c5e88b1104222f0404f829101c621fc3c18bdf1a5e0eb488e410b975a2f445fb8263021609d4040956082172fdc5fd826102162f42131cbfb04c22f443c9810b82162e7403d83ad162221fc5ef4261872601ec5ce884717a23a5c3d18785053a32845f894d91201042e5fd8bd10a622fcc085846708f22fc45fa826117f21014086410b97f6161c0858b1084c32f4474b847917ea2bfc5f383430b8a0984a6c8bde84c307fc3cd858703e6168c945865f0f31097e5e08bd104aa) (ReplayFast.packedGroup 6 0x75a15ac0a122410a660508358851f02841e1428981420eaa143c0a109d90a06050887084f7028440b427781424bc2139c0a10b6509a605085f284c7028486042618142353212ec0a124c1095e050965484ab02845f7424f814222d2125c0a1146d09260508788843f0284a8d421d814252ba0ffc0a11199079605091ac83c7028466740a5814202920e6c0a1118d06be05088b28353028445c41a1814223120c1c0a1116105de05088ba82df0284457416d814222f20b4cc99053a363a0a7c31f0351053622c86e300f214ec91895d08247000c0b0411f80ca073a071c6b1073503766de82871a5103361cc8d451a760e7c59f40c783ba087481a8a3a81831d1c21040bf94da0c440668704817318fc32084be8157014c7de409d8c9a0302049c06f014202ac178809d2c1a0f42035c0a10a89016e01f818280b301bca05403d91e630a201dd44f08c611ec62f4025818e3352001c24900de000c73880250076048c0018cd700de39c43108acd170500ee03780031ce2276403780031ce2093c1fa83ef17ee187c00740258076000c03786210e7a09241268e7119ae39ac79b8da5004a286c73982fb052641647918939130a27641db80b8804b000c66b806f1ce216346d2873d1e6e18d412486f92596377ca1d828b0f3e24cc4a88861004a02e201dc24d0e7a000c0378621049239c466b8e6b0c6a3cdc6d29665007626344a189b513a602e416483b722e23c8a01dc06f0e7a3cdc31a90a10a52224485792f909d602fa012c06f000639c431083b722e23c5a001c249000601f402c803d0c42009401a8745000601f402c83f5004a053403780ad007647c43ce8853001e18842b085c70b722ce46858393101205da01ec025000601f403780ad23e21e7c43080590c4217aa001c06b0006003c01291c10f461f94127806f015a037431080590f3e21846d9803b01260fbc01e83e1235a016c0078d011a162ce48cc8d39023e11946834093a3821e7c430809281bb000c007803b004a016431091c10f3e218406e8093001e01bc12783e107de06849e58c6281bb000c007862100b2009401e803b049e03741f0963d00b6308206ec00f004a47043cf886100b21884049d3330e2a4662001c06b0b32450c127861f004a0164037862101263c8c00182750c9a3fa44114093808229ca001c5eb10ce1e941b091d100062dd45c0844716f901ae0358092818f576c908409380de3c92035c06b004a093c0a78c8d24ce5854007406b8076093c1c9806b0c3e49e41c9834f00f6374c01280590c42024c0638e4d1cde2e1c3be83e91599031e14e80c71a162e0457783a707c2025c73140c7853a1d142b281ca8127374c01280590c42316c2e2874480d7009400783a5012601648cc85c700d5024e8178293169901ae012800f007a016431087e6807701bc64d803b111a481201dc02500b218840a6800f018e3314012814d0c4201bc056805900fa47c43cf88611d02003c5ba806b101200ec715406b947e391201dc62101760f842f5402580b201bc0568621007601f45978025001e03741c98ced074e334c05d83e10126332c03585c501c621742f240e381760f8476b83bf08324e1a049c03b01ba33b4012800f165e0e9c66980bb07c2024c0238c1500fa00ac124805900de02b431083f9198a538c2c78c7e81bb024c0128047182a003c01d8b2f02da016403780ad0c4203742dc87ad10aa31fc43094d51e2e332a06ec0250126011c64f800f0b46331c2c281fe804b00ec597807d00b201bc0568621069e50841d2887d004a1f743ef8c7f1dae214c8c985b929aa327c66385610b3a332c0ff805700d6038a049c03b00fa2cbc015805900de188406e942101250376655803b00fa037460a817100de2cbc0158059015a1884007816919da0e9c66980bb07c2163c10f8c7f2cae332a0b4c00f195600ec03e80dd182a05c40378b2f00560164056862102da163c10f8c7f29aa332a06ec06f007603740d7960e81bb01bc02c80ad0c420374007807b072617ac42f88532326156c66383ad19a61ac464f40dd807601f4597802b00b21884049c3a506aa1584a95403b81ba00ec60a8c9f00de093c3108b2f02d24824023963300ee0d3c04980312a06103466388ed076a07fa0b4c03b182a053c0b483e1012640140074169965e016431085eb00de21943f291f7260a003a0a7c06f143500ee037803b001e053c0b483e109fa1d2cb38403b8076040420381cc82d30374080806f193e00ec127834f029e0f8427e80ab00ee4d440c98743051202fa0a7c62101ba04046e98d7300b100ee0a7800f0076016419780dd00b218846b9414f99aa053c037859902d219340f2416999aa0164127861f19960fa42e280dd00de02b43108cd10bca217442f880d10a6543488c414f81ba016403780ad049e188466d8169001e187c66585c507d2053c2f28cd104d221720b4ccdb020200ec88184a0829f17141f48c470bca003c42f88532326156c66386a929b2334a06ec05900de02b4850824f0c420e4c6768b2f251a0e941d3861f00f6334c6658c15017649e446e85c507c2335466d85e510ba2034a618cd1092247fc2b6955681270d3c02c806f049e13f481e832e80b301bc66c806f00b2092c5c2405980de2e140378da704aa161c1c9807b029e1e8c3b78c670522095c00792850126))))) (q (q (q (ReplayFast.packedGroup 6 0x26d20adc5e1131a26244c28991096a18aa02ec181000a067c02e86cf037e03ac034810d078a40ac3808ac502b646420dfc6cf00de0324afb870d1f124acc0dcc3fb076903262fe83e10ce60de411f405d833e001403786f701920c543e4902124020d3c2ac805d1f824aca064c181000a01bc0758069078a416c064902b158a0eb422684f2833f067ca49819f000a1bdc2fa85fd062a57e426d80ea833f00142fe85f5033e1bdcafc86cf00de1f240c082b5040e54cc9a584f8833f01bc002880b04e63c1413482b508620c94627806882df22b40b782ca833b1a344c341818a4a001206fc33b01bd043603786e90de21cec386406980d2060437b819f072604348818081270e306a086c069030204342fa819d0dca1bc40dc8ed31f6a15f20dcc06f00d2060408685f50371067e0348181033e04344a69057037e01a40c086f100de0704a328245050d070607580690866060417d8240837f01a40c082fb01d60ce42198240821b01bc0028281206a04320cfc06903021bdc88180f3033a1b94378806f033e17d488881b98e4643720cfc06f258e08da0cec1810df61bc42fe9055000900ee00793490076088c61d820e8303060464a819d000a40d46e3810c833b060403481590bfa06743658f570da2082c136419d83023254075806f0bc257dc380895d0e7e1d04386819d270e48c49f69135041234bc0b088fb11ee074c47e414d9dbe53ca034c19f213e06fc0cf80eb0a9a07b481a84cb00d2084c0dc869b029906fe64e819e8373067c26b80ea81e3003c01d80f12461067e03481b90426003c0cf819d270e48aa0dcc069270e12a41099231033b03ac255806f0bc205840e689ff1f3a27da0cac9e713ca4ce40a084f4831f00141f0837129e6593a034c21901d6136400283e103020e4c075806f0e1a12a44ae8311209601a40238210830304bc03786dd0b2a03ac4f486e9042e0c920a8c595047d04be2ca80eb00de27a465b411d9b421ffc13e41138aa204bc3ff40fb9f121fc2075c0eb01f62132075c6f72926044c07581b882270ed437a811d2716044a08ec6f701f604740c785950bea23d40a8830103022d64ae941818dee063c07d815106021bdc6ba41518bea3f6c1198fae823b073c0c040fb82a203ec08e826f0ae61cfca7581ed047604420a8c0fb023a09bc3298ead04d601bc0028147056a414c408414782b2534208ec0f3028503ee0378f3b1f2102fe03781bf01963eac3e440939ee243d2002c093066e024c37b806f000a06fc7d58272800b0014049806f022602fc53c80fb075e3b74aa04093800a044c26c8092821b0b2403e40938226043400280bf01f61c7438b806f2966024c86b811d0f91024e0a3809300f9051e037800518fa044c08680bf01f61c5ca5981470f920c5416480bf046d051e38e8717023b080c28940fb80de089c65b905318f902fe002806f260e1c8c65b91830b9a4b5463e8a8125120afc15a94d11fa60c5419c823b012652cc08983af2d1e10a483c82c12b36070c0a84093800a371c05f85d1033a3d2c2938092817f00140378dc721ae1f2411c82d90226025c55d9183038210bc3b180bf18f900160898147032a01bc6e390d70f9202440b282d9157603ec034811d2206257415a8f9106220c1c8e387a30f0a528c9e1800503d239ba0cac0531b8d051e03e8147022603ec0ca899300d24754946955d090e05ec23b86f52ba9065607d806907e20f9c0ca92312baa33a49c38f050dea1b8c3778459084614f474e852a832b01a41f8819504920984ae880911e7909860378f908493435c130414780fa044c07d8069028e014c79e83510511065603c8da2828f01f408980fb00de12ac0a382fb0dee56e4a598993205e435c185831523aa20741644147822603ec03785e1230605844c9816d13561cd4918904f23aa4a348bf938700ae49f4145893d0196253c30e813b02360bf2089c06f2306092408981950ad6051c98f8341051d0b4616889ae868355ac0cac1130d860654124806f0bfe17440898341057e249498f89ae86834c7c147d2fb134106560898195023b371c86b806f0632110c155811d1f220a3a0cacdc702260d040ca88108683044c88186c32d290926089834f003e050a089c2d90226063c37b86f506820924ad5434180fa376c3ac8e6284f7559466a4249822650f4037918314f20b640c795cf00fa40dc9a1838924623cf2089c06f0b2a1a0c1c98a790dea52cc36e82d9031e1bdc08986c52b9e50cc19b82ef2d420e5c809850b01b209241e58bab17aa44cc6f38bfd067a09ea089c06f0dee0b6453c85950d06537c0a194930236044c0418269004d0cde37b82d90dea47940d241b3836641ba199c7cf12110cc6037866f0dba0de4128406d858e01b2197c64b0db215f2194c14301ee0ec213bc16504ed0c1e1838c6486230c1466b43079e1e30ca182c829193d0bf6077849a85f33d348bd889685e7109c97b42f188e60cca176c2ed05e2328c1468cae85e30a5c1488d7a85db30643ed8c3282df076c0b742e5a6920bf417242eb892e4bea174cd631cbe336468793131bc10b86007945d15ad02fe83682072a4a0e42050c0a1017d016e050805a85bb02842fb42db814221b216cc0a105e106de05081b685af0284b1942d181421fea165c0a10e150b26050860e857f028431741d78142) (ReplayFast.packedGroup 6 0x33ba0e9c13b0086098a0e8c0730231072e17d805481db03b405241b39b8e41b424c8f04833b362c6528db9296a2f1a0bfc1710f0a1dbca76810482a70f4c0b74135853a30ca066c2790199043677480a72226224481a807d2b8e3cf2046c1cb2871018e288808d03662f3a00ec0310232135c002843d00c61cec35f868b10020e4c08680af09a212ac048805505f604d40a982c3003a2e3c5a3415389ae0e4c05f805505f612ac08681351fca25a209ad339137d046601886c2821b26340018161000a00c421e84ab21ea20fc3c580bf012205bc057800500aa0bec018873b09fe067408190cd02fe262c12a9273023102fe04880d8815f01cc26c84ab0122001402a82fb12b256ec06c81d900aa0bec018873b049a0c2c0b08949087a1cd40a584ff20320b24939895712a6426c29a895480e71364255800500aa0bec018873b062a0c3c05793312a9610f409a84ff0d1e018cad980bf24e601ccadc40bfabea4ce44e2897b12d2207c4e540af8956015418a82fb2d710166018843c80ab00c405f83488063043402c80310e3a02ba018c67700aa00c49b780051e3619bc33a873b0e06027c7f6947f1be609141198fdd01f5043608686b90285043602c80ae806300c40318b9a8063054c36f86f90cde19dc02a873b00621cac7ee868f00c6050c78d8fb10a76376c0078dcf021a3762018c66f0cea488c0a986df0dea1be439d80630a6a3d540078de10b16373c007869f16ae00c477b8dde82a71be4337867503a237cc7ec815283a31be419e86750dbe1cec39590ff24861be4337867700aa0c04177821b039b000c3e441cb81ee0ed202cc66f0cea3f6402c41c7849a1a3209ac483026903f631080fc838b027cb1141c1820e1c820dfc1071ad506e650b8004833f133c7ae40c783b6031a0cdc1c70009066610c8004832b041c383418f993a0012053c053014d0606029952c82b7041c9c44159820e3d3a050c107014105567b7800482a3041c18b87411e9d041e81a8004806700cc083414782aa1caa09ad053082904a61c99130824f0a740e5410d88ae0e52076c0532d050326943800f074a3d2205fc10f000901ce1a8800e80df0c840cc405d801e40bc66f846316a101160ec81d503dd0016037804500ba001405f86d10bea17f403992cf29b61f2406486e52afd011603980050bea01742fe94db00de02fc3e480c901da1bc4022810d1f323f2c0944045824e03b40a386f10e7601cc00285f500ba17f4a6d806f017e1f240648207047204d42a180050e3201bc05f87c9047201742fa85fd29b61cec1038135086215f431b80730de208cc36a80c9055603cc9f692cf02b209d41f08579008a175c7e78151142a293c5a78b8b2ba20e944f98dcd0f5612c20a8d68526361da2022c073000a17f49f68044826b4e1c8488134828f03b43788073000a17d402e85fd29b601bc05f87c90192081c094d2c10555049e07686f100e600142fa805d0bfa536c03780bf0f92032415840ed80de001405f85f50bfa017415a869681931ba436e861b1efd02fe76c807380ba00142fe8069017e0e147ab80eb092201bc03987c90c3a198c21783fb0c02080c0ac80c929e62d3a064c00500ba01cc03787c900d202fc1c380eb0bfa0e147ab861d0c02528c21783fb0192080c81084ab066627948ea407380e61bdca494073800a017403485f5019217f405f83851eae0e1c3a0877501d612440ac8423158a10a486b857d0932536c0a387010cb60ce483a81d102c600540399374817f001402e85fd02b201a403790df04a21f243a080ed19ba02fc98740ed80ba0014037806921be1f241288147264e1d0486b92410bea17f4a6d86e520a60ce4911844904d61a4c0b19026819301a41f0806f06f6054422a40c5841a432a022c11b00890176002806f019203b4093805d062a1f24217826903350176076815b024e04ec06486f70302031400283930dca1bc417d85fd0bea056402e806f02521f24afc80cb0c3a10bc1818ffb2aa63b4c201818f046e06545a795e2832b12ac0ca4129848a0324002818101da1bdc0ad80c502b2049c86b87f5081e0f24a68813b00ba04a421380ef02c62d52094c0050bea03b42fe86e50de2554c0c080ed0dee03240ad80c52d1d049e06480ed0dee056c0c080c5000a17f40ac805d20920c0c0cf81b9067253446aa813d1f7e432409381292bda423c76e8403008906e600280c901da06042fe815b20920c0c0cf93f302b220cc7e084d90dca1bc42fa806f0f920c6c30e955304661b4a0cfc6f100de0c543e4861d1da64d7a062c06f075a03120c0c00501da1bdc0ad85fd0bea57e426d415b81da0324002806f01d60c543e480cb0c3a071403787c90c3a032c0dc8edc81db0324002815900de02fc0ad80ed01d60b6c444818102860dfc76e819b879256f20c0c0c9000a02fc037815b01da03ac16d8159111207120adc0050bfa17d419895f881db136c00280c9017e17f42fa83e100de1c34086830302a23dcc3279577093d032600280690192056c00281590bea17f40348181033e5a4ca49819b028603b41da419b833e01740cd81432d0a418c0278a04833f01bc38684da830319dcafc40c98dba03220adc06f02b605820b7c1ff02dd056e00282fb00d20c5418c853900ba01bc2f080d903ae03f40ad8875203a181c3eb89b320ce)) (q (ReplayFast.packedGroup 6 0x174002801f1f06073486f80692462015408380051f0609d409b8d752ca201e451983e10bde06da034c05d000a007c7c1806900d7437c0e6405d800a007c7c181cd020e1cfc9c3842f08460b7403e85ad00ba1ff40dc8c9505910176002801f1f064e1c2d681cd085e17447bf81b9021a0ac2016c05d241d007e1568004801b003400f8c9f005e2d3200fd13f003e025c46e800d005a0d3c6e9804700ca0ff41f0806b165e2dd4145858d0b8a099a035d13f003e025c02081e7001a00b46e983fd07c2101c0178cd51996335c66380ad00d62174775402d8c263362006c09707fa101c89f8075001a00b40738b8517022c7c5ba86db16ad039e016800d00ea007c46e83930082079c04b83fd07c244fc0738c671ce238d46f0829710fd039e0ab8c3d1b9e4c046ba402d801a01d400f88dd072601040f3809707fa44fc0168e4b18b62dd46cc93011c5500b603a801f013e025c02081e3262e00340f988dd0726079c1fe913f068600b45c28b8316de2d0c2c685c50aea168c94587a50f2e1a7c31b864521062df4959831904ba1142016c01f013e003403a88dd072601040f38097080e44fc98b80e70016458401640e7a27e039c71a8e311c66314c6c8858d0aea482c87e87830f361424004811681cf44fc026887f005b39c47078c64801b01d400f88dd072601040f3809707fa30546658b2f198e0d0c026800d013e07dc64580e7262e00b40938752801b007c66b80971daa0ff466585c50082079c6638b2f080e335460a88dd07260f846558175193e0a34638802d0ebe003407380e91dae0f0464582f519a101d600f88dd0082079c1a7809707fa0f84203913f008e01940ab8ccb165e335c663916d00d733541a780470ea23b5c1bb848100ea334426f914900d631fa0abc1571ce22e1471a8da7051621fa0abc5b10b8217142e38ee51a01007e04b83fd07c244fc00f8e4d1cea171466d8b87005e16c2028cc671cbe39c45c284a31b4d007e1a7801f00a1049e033827680a3025c1fe8407008212ac0288ed5182a3354665858908f23bac42e880d2986334466b89a705f6078c82b92b32d721c9c0e383150f0e0c144ae4051812e0ff41f08407227e1d240ab805102b200e462d8eeb10ce1e948819234807300e409385650b6101463a48c671c9639b47388479053a211c3cd87a11dae21a40918b050cce19ac41d872f0d42159431c8d6300a21c9c303818482af025c203913f02ae025c20383fd07c205640b085c514ea16c20b0cc5b048e390a0acce4718c6171401c85b0820b19cc0c6402d805a04143c08f26828f08a40e640b9833201e402a84592ba100f601b842f0df2060201bc6df0dd600c401e80b907c20fe4010867b006e051c1e3844b1efe1a5c2d284db257a48c4afe41478dea00f405c840100420fe497a803704ea14941f08031090a15e4ad5814719a6399c3d78d08828f02e401e852d01b2011401b80312b56048c37586df004219cc33d83f91db210240e68203026e37cc0a39230806f1bd437586df0172100401083f9006e16941d7403787260f847bf85c104ea01f4007803720964cb466c4021817200c485394b707f214941f0803d034e00840e1853f03920e3c24b816102b1072602b81a68387108c8f09236837733046a391cf1c25008637c81810df21bac05c8525034e0fe42968401007a1b7c37a8245076a08cc2558031214e06ec5ad80210c3a3dcc10181468377469c7c78f9f1fb6394c0dd81c3057a0722010c3df234e0084132841d1851069e05c83f9246214b41f0803d0df200c427f83af034e12ac06c899d1342253493294931301069e1d7923102b356acafe40b98dd61be40b381591b8e02e20b0c2eb14ad02e60b380310172429c37586f902b200f436f84ff0cba05841ed82230a7e3dcc33f81a70b32089c03e82370246036414482d1053216d40228f08846f01f41648f3d06f641fc15e8e9e844f48c403e83af1e79088ea3e8181a92607320b6c0d9134a040c4fa41618042474c132841d00fa30a416440b98dd61be40b381591b8e13fc01886f50df21bac36f803d02ce139c0ac867b017209d409180d9008a597c03e8b9905120b4414c84bb18c205840b68ea51efd05b625d872f0dd61be427f865d0b82175433f86b30b6a4cb423f81711956373c43f8b5682c309d42d280bb1efe003c2e083f32052580a05cd1cd2802401408082750cba3874091807d067e003c2bc828905a20a640b0872f0976210441e881b08fa4bd417483f302da25cc9bd831f0c4616d42d780b920963eb463f4167807a14bc029803d02ce14bc1f28dca82cf00c485386f9243e3d2c01e81810a5d00f637c86f500621484294903502ce1ce411190a7243e0f747cf801500420994b04803d06021ad44a742238a52148436f86eb0cf619cc1118f7f0b4a33ea111c6730e7214a429086df0dd61be401885d504460a940e6822707b2437c15e93250b51089e00a801b0042080c7dc42238dd614a46e58fd10219000e00183268437000c194408d800602320cdc0030335026e001809a8433000c19a42178006277204cc0030131051600181448427000c28d421180060ad2107c003050d08360018f908417000c1394209800609a20b0c00301b20584585829883ff095c4c1418d9eae177c2be40f59d0e03d40c640f7800603da0f4d4f1052a) (ReplayFast.packedGroup 6 0x1bcc07a80f917622efa07cc43505e62d5207ac2fb09aa12ac7d2834704aa01f201bc52f0df247bc01b93fe81df1354031805301b21364267813b020203ba065c06309aa02b41c98131019503be12589a513563eac1a382170a1e0becab989728197001402980d9002a01f40078e9f09520a2414c86f90a1e225c9998cd4815b005480280810951018e03180cb047202b2065c0f500c6014c78d826502620054065823909aa00145aa958f0ae24baa065c4d5000a105c09d8053078a03bc0658037002e2d5425482e3192903d626a800502620054208834f0102011c74f406389aa001409880f900c6024420b406381f2014c37c806300860d6c1d681d307f203d2031c0f90df2073419d805304ca1354002813102760054208834724e60424254805301e642dc862816300c5042600a820f095103e60e6813b1f5502b6029813b1b6900e6014803900bb003c946955d02122db201cc029034500ce01488910e3500a60198393029a01740a88599072602b401480150cfa193c5d74029a0be00a401c83e111ba09d403e8c6502ae335a056c39320be00a401c83e111ba16640aa827501f2193c03e80ad02b207f467685ad270e0d2c01e841282b31e8c3cf817f10c208f463385ed0b5a17042be415782fe1e8c8804155802a19f43278c2882a305340154033829a0e4c01c805d006600342d04039a7f600aa019c3931956053461e83e102a2106497e85a100fa3784955879b0f463b5c21f8dd507f2377401c80331bc6118482f8dd9002e3a8a0a8d2fd07264e1a0a6c393035505064028c32826b00ac9b1809281cb034426380e5122903be065861d01de5aaa094c04b091d01ae5a6806b1b41049e0348b84822f0f54aa6410f832e39c2078c2ab1d42005206ec55101b903b60389049219103a60f48ca7026a36f2057d5bd0029028e2d385ab0905020e04195bc81270aa4614801481230d3c0234071855e1e1c00a4063884e5372011c0530fee3a6c01f8053043e029403881eb29ba008c2b482451af1008e02987f5007e02dc052807729260a9c038821f004607ac3e394dd1b8e3dbc1f0827500c626ec97d95ea80c700fc1b480b11b09008e0aa94e728aa1b0401185df21fd01460288e7480570a6c15880158042254c0158933035e00544ac806305f640540514063805624cc0518959002a048c0d7900710921f6403180d9065a5234074869f00a607840a6401592b21404015806301b224cc4ab801502a20244256820329e500ae0318959015e140401580d902a2255a015c959015e14340318123129606bc01584bb097225744a6818701b100ae05981df0c124c74049915f1f4e031441e802b0b023d84257822c815f08a44ac81af03ba03c2031c0ed12ba25640918735015e043c19e82fb035e018c4a740af81da25744ac81d90246143c7bd883d1056001402a873b015e00c406686bd021e0c2c4ab8955112a2522087c0ed12ba015417d895903b2048c2878f7b10921f6480d894a820f16bc302876c8207143c32f86ab0c521db43018f1c81db03b44ac81d90a1e251c10180f081db03b44ac81d90a1e0914078c1af12b2048c7bd883d1ec229fc49940ed92b212ec4a582c72d0103a602a895c802b005486840e7815e0462066c03124e502e667293331c35028e122894a8143197423f408f865a073203cc0311efe19cc30b8ab680eb03345c6406b8746362a010d0571dd21cfc82a85211fa2043444880a300424fec04780bb22de33447168b7d100e0d7a010c73f1fa240d4035807500f2028c4489055021a14846e380a100423d32051cce3206a0a2403e40a1912e3d342a7809705f23efc2bb8f0a812f292c6b2800e80f340d46e381ed0e7e155c290806b206a043c4488fd1021a025c04780bb22de4cd403c4097934a025c050816d13ea1b1c53040a182f6003a04bc0d90df24d9c03c904f2aba05c403e4079934a05b452d8a59086e317a03ac18f03361cfc0f6889120aa3f4408686fb0dc602e49188fc1208d01ae034909f20ae1cfc7e8810d00f201ac37382b080d701e482b873f1fa2043476c889103da427c03a90350ade0c3c04b806b0b4a1a4429d40979b8e3d5403e82891e7a03c48b7812880f31cfc7e8889120ae40d46e3909f00ea19cc33d81670dbe4fec7a682430b4a359c7aa40758e7e500a02cc1032d4900ee999800e803700141ff81f0802b435c00a8037012d005601d807500b2149c1eb83d90ae215ac00a801b06d64baa02cc079007601d47b290850282056c03b81e51ece02a477d805880eb14b40a080a300e9025e0a0803b012e01dc24a81e505be0f8a04bc141092a01e4083839307c2003c9998cd918fe3c345974079a44a028471e403b80f2073430e821326fa080c1e983ad0076050426c85a918b214da01dc1cd012e01e430e8213072606fc1da81411c7e014c3c3803a80f301e40738097806e025c37080aa81cf1254083859a80f3073430e821306fa3d5c03c8097839a1874109937d006200dc10180ab0dda089483f4079832a110c0e680cb038201e410181bd01964324119908480f3073406581c100ee3ae402cc495146a028c0ca9035020e01dc24a805909fe08746a4819300aa0a0c37f8741029a25e202cc195206a041c38282fb062e01643c381cd1296080c99c89eb13ce578203ac07701d901a60cc805d8336))) (q (q (ReplayFast.packedGroup 6 0x510c195856d20120da487096ad0372048c07e84ab00660314b4240278406060200fc01f0542050c18a802704ea07340098233006708a40068cf6804f0a8401c802706720c241228032804f00e415182a104ea07341048027061a44ec0098233001a08a403e80511eee308468888871a0d009e00982330452082c00684ab04ea0a8c3a481fb0f461d9c15082fb00920eb426a807d04aa56e41ae96b900d603fc393813f004d01ae006807d245e01441af884f1eee31c46104049861e004c00684ab05460a8417d913b004201cc09b824f00fa01440768e910d2a0d4a01cc2a11aaa0832019d0492d9215cc8754013819a091400982030066005404f8f330202006c7578cad0d8601ac070913329e648442378db080670334101823b040a08cc122801300662f7401c82a5009256f403f86c31b0e0ed4095407f80a603cc08080cd0406082c5aa814902be057403f87d50e5a025c2678a9e818b018c0918a2d0a0a143c0bc862b102a107a04bc0d902ee2604519899b0a1238ea024c039019a0814122820b2b7a4bec066823b023900e606682330026080c0198bdd04ea091411d8207045200ac32780390286031ca1c87f3099e09c403480490a7e1222024d2f5028612ac266879b0f4e0c74091824f145a0774949884110862124410877901d2025c523804900960314262808502d614dc06c409781aa021429b80970d2a412a074c4cd0f461d9c1728b57187a377c1189059148e3c9c2aa81291311031e255865d02ee258c4c080c700aa04ac70f89a08073004c01c403384ea03341028233048a004c07482a5186a07ec3d08869006630ec097811b00a623c498d412f96ae377c6e68aa90cd100ce07482a5019a048c101823b040a09141058013072656f402981d7023a1b0c0199685024b56ac204411d827204ec0618ea681d303340918203048a004c01c81430956265ca1c84d5137e22fc4c39685105900e69188143072651ec7828fb7007103867f196b31b9903360098180813f00543ed8b4d18660a5c6b78ddf074a00aca1396430fc2119423b83e1025e201c6bb82ed21da38fc6b8405d801e48b4a3d805c804b088400783ef05c1004e01282a100360ed404f8025054208d400d81b10026033479d87ee819b00941508101003601ac070820d1e6657446c3899680d700543bb8293169a03341d3806a81c30094150801b0d863e847574025813e050c070800f004a484499983e1173e371c52081890322196486b820b0a910386012800f01d200540bd920f07c2371c18980e081d31574a7883a502810386105839302f648ac90783e103650096012855d29e201a461980e9053a05a45e594b5074a36ea04bcb0f16d6493459b40258286007c070800f209630ec49380251e9a355c04b40e1802a003c070817b250e483a070c3a50192300c59080ff01c2124498a92811631043630a8c388213453403e40f99c361ac471240f5801e48c482540ef8632110c1f2809281db048c1278a2d26724c444c840e5848a0162065c245003103060f78ed9131a01544e98123018207341068969145a52343e987c1056e0ae41298121046619547ed8dea818307bc76c898d03b601544e9812304ea001410c87d30f8207341068233045225a45168cf5057235f464b8f77036a1dea04dc1ef03523f9445f408f80b20732031c1a903de093cb4088be80b342ac3a081eb028a067c06594931db20d1c05689bb00b23f04076900121d1016600a801b218a047440990e8803300840e68059011e032c49d80c1128212cc00c89350246018c0928689214a0db40f5809b2461032e00c84d922b6086a047c0590196251202cc08f13b6524c04789db06160162045c0691cbd016649b802121ae3b64a4980d9002a0bec4a1812302961cd402c893e810f143c25d81dd063e052c0be8fe1010e022c07240cb8196037e76c8014819b368400d8c328197032c0a280d88197524c1a382fb127e4a0c49b40ad9aaa006c79d4075802a32b400d802a80c7060c0ee81d50576250a01bccfd2666320200dc0531e3600dc255801b0b5a3c1409180d91122134402280630fde53cc2044063803600dc7828891000a125c9c3947b00c604c409c8f03041a03cc040949301be4fac208401b815a006c0318037002a008400280cb13423fb403a8962819700dc010899d00a603644cb801502461cd4255817703aa152c41f878b28e225c42879265068e260200dc037015a265c0298f1b01b2006c021801700c60f8409c80150956040406589a10cc2033410682bd01de0d1c8f740ef802a2684330812302ee080c49d860901661ed4445899d0f623e0c3df82fb053e4ccc70540cd9d5e258c16296288197005425584d7003226741378963251e15cc3f78980815b006c02180150266306c04f803c80eb014c06c817703aa265c09184ab09a2135c4cc899d0e6a152c9478841130220843a3932b019a266a01ec075168d006e029813b1e7e06c478d80370472073400d93ed01ee15a43f78f030042136a00dc13b00a63cfc11c81b11026098c0e6806302620054215801b095200f420b4063806e014c098807d1e7a444c00a806323aa4a341458293209e1be4817406380a604c401b810d00fa0a2479e911301b201f4aea850f053100de03184d5015a014c1328005099e04c400a80cb01e603bc44b8037192a) (ReplayFast.packedGroup 6 0xe4c82580371a8e0b540dd40598b5a236c93e823918221fd201ec02f000e09d4007803b25ea08043d18767000245148258f271be900ee001803f0002001c006803b007a01440e79005054e16648a183fd013a008c106963701610146009804b812203c201ec00d232a003441886c30766268201dc00d0002000c0098393007a236c9c38053249e10ba007c00f0002001c13a85f90002003c087402d9a8e0d14709400f8002000c017800704ea004c0fc879b0f3a1edc429803b005a073c1538393001e01946b18e711cce161c52386b10abe1f0c004800b00a20422023ce892b323902021c02f000e09d40fc87a30ece00046dc919d1b2900f61ce8b88807700bc003827503f21e8c3b380030086000401681cf03ce0e4c7938e34805b004c01e80f0801f369c000c03b00020f84017800704ea15d43d187e50f361e9c0018047114e0fbc007803f0046366c47380a9039a019c03b82292496340a007c03b005900060078001076a012a028c2ff04b5012e01d804b0005013e08a80ce8097001c13a904b00f500ee007800125f5003e00181310002003c064802d808e52d403e400f800200ec0078001030208cc0cb8ddf002627bc8cc8ff900f9003e0018001000e004c15380db001e4a1ca14935b00be1aac6ac400f800e000413a80490006001c153800104ea0e4c918947b005a003a024d04b001d011e000800e807b02440014001800200f40014041800e073410882070466041201ec34f005e001c009807b076616b402380f1200a0f842d885c11efd0006000800d069e000c0178013012203c46ef900507c2035c6b08ff90b6234342e294d51c9100e6119801880030d3c001801300020f84802804701e1000601c802f000e09d42ba800d069e1e7c430800300f6035c1d685eb0b62189431185610aca170c85687a30ede1d9c3cd87b7005e001c13a80130002201c03080d301a2352c004800b0096096412d8095029e01ba01cc14d0007000c0a14033805e4672001c039005e001c13a81f90f461f94001803d009200cc61d8477009e0214020404f807a001c13a8013005e07e43d187e5000601246e5941880670d3c0194049869e49448fb839324fe4514592947b115639fa01ec00f0072007c0068003002600bc003827503f21e8c3b387851ce2358c0858c71237638d40b983ad04be39b201ccc67000700bc001803907e60fbc01e804187c2001c13a801303f21e8c3c2809300fa371c5cf81652376357a01ec00300720fbc1a7801301260f842f48b9f18c500e6001834f005e001c13a81f90f461f9492880338726001c13a805c803f004c0388093000e4fec00bc3150065000e00780130006024c18a80068007005c0098071000e08440018fdd0d9a19e200bc017003e00ce00980710126001c0e6820d0422081c241867304e1007e00980710956197404982fb041a258c4c0806d1341005e00980071b96004c0498007062a0034009807107264fec209905f002e1634003801f00721aec35c85d52a7a169c2d684f100661a6201cc00d002601c41c993fb0826001c01c85ad270e0f1c7bf4039802601c4255865d0126009c34c4033a66a0dcc0c5402785f6008410680ec803f004c0388393012608f47829387092e108c2414007802a004c0138051002a009c00f801b01d6001c0118245067200e40038015004e007c122803d009d009e00382450302001c12280150672009c01980eb0286008c01cc073014602b40884033802a006c03580390026016440388db0065009e00a80270286010401ec059039d009e00a801300365392003c0150026001c0138050803f004c0864007800e00540098587004e024c00d80eb00fe474400f803d0f3608a411987a700920a2c13c8a471a6e0b9c67940498092004c7508093010209fcb218b4913da472c876408180fe004c0498d1b1a521d6ca5a83ef07c22edc473952680ff2d5c1458b4c807b01240098ea1012600bc8e887a30ece467401e827f04f235c45a48d53211500f601791d10f461d9c2c3879d10a646743d087c5007a00640098ea1012601fc14586b1273234b46c087bb22b60acc167407f8026347468d8d53259a422c690403d80260e4c46d803c80e7004c3c980dd022652d4b0e406b8072004c5a68291162901466ef828b04fe349a027c0130aa2584a003c0150026009c0498ea1039a08341148233000e09fc08f4007802a004c0498ea101ee40141f08015002604b4a798d29000e33c2024c0131b420a2c13c8d30804f004c013801b039a08cc07d4041802612a201cc279050a30ca019c013184e0a4468e40278026539400a401f80262d641d283a704fe3502009c01f004e193c00980312105009e00980270056007c0404027803e005400991030086141a00fc013004e007c00683d2803f009c6e380130082029401982450132087c05b825d003e080c01c82a5134d00e615881350b320cbc17b4027804e0a940a18013004e166432782a5003e00cc11982070476080c2be8fc120d604d400b905f04e214fc0d24033803e0602013c01f0a6e007c01580f30026010c0138f8900660604119820517ba122c0418039201215b49a391808073010c02796ad079e0ecc1ad84a51fe100ce79d820c804f004c00f802b01ee03640798043020209d409d8027030209141198239040e08140eb8b550292)) (q (ReplayFast.packedGroup 6 0x419c80050196048c00184ab00361f3400080b30246182419189d3133a1ecc86b830b10d60364b138045098e048409e40058232000c00d80312205000e06f80018042000c00283d31f1200440a3800100720834046896d00263e7c01d40058006054c0918001041a04644b681248007000c0088001003612ac0a380390086024c106803c8007000c0278001024612ac0a3804b041a0824019896d02de1022001c00309b212ac00080bf003a072c04d400389b2000400d84ab2b9a56cc01884fa800300840038001000a050c080815307a63e2400881470072048c06c80fd004e0124004834f00064c6c7e3850f263e12ec050400980020ed4002400780020234002c0052b56000400440058232000600384d5000a0044267804700720834104801f002a0364005800d001e000436f86eb0031005602980148017001c26a80470072012400f80350246136407e84cf0956036403180230202005c09c8b55027602bc478800b0292057c0179685007e143cafa85050f223f9c05a8fc712be25da011c4d5000a00b47ab84cf1f82024c01580270866006400186eb00464c6a003c021009a051c09184ab000a013c0128029006e0bec106820901763c1401983e103ae036405e8063000e28b40768fe50a1e19744c888a111461d340838102804b0134012804f895604dcae6404d89ae039a025cf05006d005607780148093030400a40478452023a00dc2750035010e13a8074808309d40564001800209ea00cc01900f2005200ec275003900fe2178018807b09d40e2403b84ea0c0201bc00119d900d600c8c23002900cea518018805f030c00c402da0220052013d34700290096000928c8047000460b401f840e006200bc11b0029004e0008c968023073410180110026005400584d912d9004e00080110956048c0e6820300420bec1c9831903a20c3c0eb80d901fa133c03196b9001628b499c854b0a1e26444b788a3114220f4afa817d010e07fc2928b30802307341018119002253cc00540118002046401082fb063203640088a2d02865a14153850f075241644c840118632036418781190002368409180fd02860a9c1d48ca9132225fc17889c2801f00040e6822919d60d3c1d68311245e335c66391fb0215002e0008c9e8013000466940078812048a001ccab000301a4000800900160ed4000800f000e004c6e38835015600040018011001e07947518013000e371c41a800b0956002413a82fb05ae0c4c26a80252b710046005800100120eba005c001001e002c1e98dc68017000400780130016029c049400b8002000c00580068013000c8d7800e8007003c00980f105ae01c2000c0030002001c13a83e107260122000c00307c2003c00380130012004446d93870002009c0498553009d000697a800704ea07ec3cd87a70026236c1198229001e000403886c3009e01dc01095ab03e900460008b4d000e09d497a8b7103f6412c3ce8b6916ca2d7c42980e28013003c0008b4d000e004c2558011002e01640048092802f000c1f080168023003c00980f101b601c2001c00f00260ff400f801106b6000c016809300460102016c003001e0034013cf2d000d007e007800d004e050a007c069005a003c00382750002004c00f88da805b00040038275011e007e1148233245d003e000800704ea003c00f905d045e2dc43d187e5005a3d24928402d96e200045a6800704ea2d945af871316d1007e00f800f004f0d3c1d9807a803f050c007c00f00023d2400bc00704ea03d2007c003001e401400f400f87c2000c1a78001000e003c15381cf16ae0e4c0008b4d024e042c4758b39007200045a6800704ea049c5c1810b1e461d8431280350b861554115400f801e001c00980170125003e00380130126000c005c4ab00022d34004c315006204dc32e83150062009a001c013009601c2000c0690016003c00483e1005a000c0038001005e0ed40098010805f00fc03b8115201d0006005802f001e000c0168007054e000408b8033076a004c78288db1e06091402a95d08067000c017800f0016002400091bf1b1a36845df92cd239636ba017c0010016003c08b88310d860ed44d0402d8002003c005802f000e09d497a804304021e8c3b380471cce307c71a400f800600241f080a7005e001c00592f5005a000c00483e10002004c00782a71d623d3470e82e8801f001c13a800b005a003c00483e1000200cc61d8f4d2852225c71f8463011500ce009800704ea36346a38e251c5218f43558a5e805b000c00483e1014e002c00492870012001c13a80030002002c01792f504021e6c01b802d0076003c0198751024638d43c79177091a178a01dc00704ea0004005802f25ea080400787a30ece3c9c5f2402d8ea200bc0098e2517b637d40268def06ee0224240908b005900de017800704ea002c97a82010f3a214c0078009000200cc9439429104a38d2019c02f000e09d400592f504021e8c3b38001033a00cc6ca400f8006002c00480010726004c8a280590191002e00483e1000640140284009801e00ec0008003005e001c13a801325ea08043cd87a10f3a1e9c3db87c510a600f402b8117209602e46c68d471c4a291c07c855f0012002c83982cd04b6158415982d322b606b41148215006d015e02b92f5000e09d400980db01e22d74758805b00b2) (q (ReplayFast.packedGroup 1 0xc0f78123000a068486b80d9008a518c023817680070004072800129260014ad58001000e001406581231b421f34000800313a60b140208968800f) (ReplayFast.packedGroup 0 0x1080010196)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31402 : (runProg 6 (evenMask 217) (s31402,get4 s31402 0) p31402).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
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
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h68 h76 h82 h84 h86 h88 h92 h104 h106 h116 h126
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R (R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92) u116 116)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u83 (R u65 Z853 65) 83) 113)
  have u19 := (R u83 Z917 83)
  have good : Claims4 f s31402 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3672,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z889 u22 22),Z5548,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1959,Z7026,Z1959,Z1959⟩,⟨Z2806,(R (R Z7748 u40 40) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z239 65),Z3849,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1294,(R Z5800 u106 106),Z1294,Z1294⟩,⟨Z2189,(R Z7200 u82 82),Z2189,Z2189⟩,⟨(R u63 Z3019 63),(R Z7841 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z459,(R Z5141 u106 106),Z459,Z459⟩,⟨Z1506,(R (R (R Z6643 u40 40) u104 104) u116 116),Z1506,Z1506⟩,⟨Z2349,(R (R Z7461 u40 40) u104 104),Z2349,Z2349⟩,(R u126 Z3226 126)⟩,⟨⟨Z697,(R (R Z5363 u22 22) u86 86),Z697,Z697⟩,⟨Z1799,(R (R (R Z6865 u40 40) u68 68) u104 104),Z1799,Z1799⟩,⟨(R u49 Z2542 49),(R Z7644 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3719,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5615,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z2002 u40 40),(R (R Z7075 u40 40) u104 104),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2859,Z7764,Z2859,Z2859⟩⟩,⟨⟨Z288,(R (R Z4269 u22 22) u86 86),Z288,Z288⟩,⟨Z1320,(R Z5845 u106 106),Z1320,Z1320⟩,⟨Z2236,(R (R Z7233 u82 82) u92 92),Z2236,Z2236⟩,Z3073⟩,⟨⟨Z512,(R Z5172 u106 106),Z512,Z512⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6742 u68 68),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u126 Z2377 126),(R Z7572 u92 92),(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R u127 Z3256 127)⟩,⟨⟨Z720,(R (R Z5380 u22 22) u86 86),Z720,Z720⟩,⟨Z1832,(R Z6898 u116 116),Z1832,Z1832⟩,⟨(R u49 Z2596 49),(R (R (R Z7668 u40 40) u92 92) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1171,(R Z5718 u106 106),Z1171,Z1171⟩,⟨Z2108,Z7127,Z2108,Z2108⟩,⟨(R u49 Z2929 49),(R Z7794 u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4795 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1390 u92 92),(R (R Z6075 u40 40) u104 104),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2263,(R Z7255 u82 82),Z2263,Z2263⟩,(R Z3120 u92 92)⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R (R Z5321 u22 22) u86 86),(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6809 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2454,Z7592,Z2454,Z2454⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5400 u22 22) u86 86) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1896,(R (R (R Z6975 u40 40) u92 92) u104 104),Z1896,Z1896⟩,⟨Z2700,(R (R Z7690 u40 40) u104 104),Z2700,Z2700⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3813,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1265,Z5759,Z1265,Z1265⟩,⟨Z2143,(R (R Z7153 u40 40) u104 104),Z2143,Z2143⟩,⟨Z2981,(R (R Z7822 u40 40) u104 104),Z2981,Z2981⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R Z5076 u22 22) u86 86),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1478,(R Z6479 u92 92),Z1478,Z1478⟩,⟨Z2317,(R Z7283 u82 82),Z2317,Z2317⟩,(R u126 Z3210 126)⟩,⟨⟨(R u79 Z660 79),(R (R Z5341 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1757,(R (R (R Z6841 u40 40) u68 68) u104 104),Z1757,Z1757⟩,⟨(R u49 Z2514 49),(R (R (R Z7615 u40 40) u104 104) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3352⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5504,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1924,Z7003,Z1924,Z1924⟩,⟨Z2753,(R (R Z7716 u40 40) u104 104),Z2753,Z2753⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3686,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 (R u83 Z951 83) 84),(R Z5559 u106 106),(R u84 (R u83 Z951 83) 84),(R u84 (R u83 Z951 83) 84)⟩,⟨Z1969,Z7032,Z1969,Z1969⟩,⟨(R u63 Z2815 63),(R (R Z7752 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z251,Z3864,Z251,Z251⟩,⟨Z1298,(R Z5817 u106 106),Z1298,Z1298⟩,⟨Z2210,(R Z7219 u82 82),Z2210,Z2210⟩,⟨(R u63 Z3037 63),(R Z7846 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z482 u12 12),(R Z5150 u106 106),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1527,(R (R Z6651 u40 40) u104 104),Z1527,Z1527⟩,⟨Z2355,(R (R Z7469 u40 40) u104 104),Z2355,Z2355⟩,(R u63 Z3234 63)⟩,⟨⟨Z705,(R (R Z5367 u22 22) u86 86),Z705,Z705⟩,⟨Z1812,(R Z6870 u68 68),Z1812,Z1812⟩,⟨(R u49 Z2546 49),(R Z7648 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3451⟩⟩,⟨⟨⟨Z35,Z3730,Z35,Z35⟩,⟨Z1129,(R Z5636 u106 106),Z1129,Z1129⟩,⟨Z2022,(R (R Z7100 u40 40) u104 104),Z2022,Z2022⟩,⟨(R (R Z2882 u24 24) u40 40),Z7768,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4561 u106 106),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R (R Z1335 u82 82) u92 92),Z5858,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2241,(R (R Z7237 u82 82) u92 92),Z2241,Z2241⟩,Z3085⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5178,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6751 u68 68) u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u126 Z2388 126),(R Z7576 u92 92),(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z726 15),(R (R Z5385 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1840 u40 40),(R Z6907 u82 82),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2634 113),(R (R (R Z7672 u40 40) u92 92) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3764,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5734 u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2125,Z7132,Z2125,Z2125⟩,⟨(R u113 Z2940 113),(R (R (R Z7800 u40 40) u104 104) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4819 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1407,Z6155,Z1407,Z1407⟩,⟨Z2274,(R Z7263 u82 82),Z2274,Z2274⟩,(R u63 Z3140 63)⟩,⟨⟨Z618,(R (R Z5328 u22 22) u86 86),Z618,Z618⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6818 u68 68) u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2478 u40 40),Z7597,(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z750 79),(R (R Z5406 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1901,(R Z6980 u92 92),Z1901,Z1901⟩,⟨(R u49 Z2717 49),(R Z7694 u116 116),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3823,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1280,(R Z5771 u106 106),Z1280,Z1280⟩,⟨Z2147,(R (R Z7157 u40 40) u104 104),Z2147,Z2147⟩,⟨Z2989,(R (R Z7826 u40 40) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5080 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1482,(R (R Z6543 u40 40) u104 104),Z1482,Z1482⟩,⟨Z2327,(R Z7289 u82 82),Z2327,Z2327⟩,(R u126 Z3214 126)⟩,⟨⟨Z677,(R (R Z5348 u22 22) u86 86),Z677,Z677⟩,⟨(R Z1762 u106 106),(R (R Z6845 u68 68) u116 116),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2525 113),Z7619,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3359⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5532,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1932,Z7011,Z1932,Z1932⟩,⟨(R Z2776 u22 22),Z7723,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3701,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R Z5569 u106 106),Z1023,Z1023⟩,⟨(R Z1973 u104 104),(R Z7042 u82 82),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z2840 127),(R Z7756 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z269,Z3880,Z269,Z269⟩,⟨Z1302,Z5828,Z1302,Z1302⟩,⟨Z2217,(R Z7223 u82 82),Z2217,Z2217⟩,⟨(R u127 Z3051 127),(R Z7852 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z486 76),(R Z5158 u106 106),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u126 Z1536 126),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2363,(R (R Z7473 u40 40) u104 104),Z2363,Z2363⟩,(R u63 Z3244 63)⟩,⟨⟨Z711,(R (R Z5371 u22 22) u86 86),Z711,Z711⟩,⟨Z1817,(R Z6877 u68 68),Z1817,Z1817⟩,⟨(R u49 Z2550 49),(R (R (R Z7653 u40 40) u92 92) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3742,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1155 u19 19),Z5694,(R Z1155 u19 19),(R Z1155 u19 19)⟩,⟨(R Z2028 u104 104),(R Z7108 u92 92),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u88 Z2889 88),(R (R Z7778 u40 40) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z300,(R (R Z4784 u22 22) u86 86),Z300,Z300⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z5959 u68 68),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2245,(R (R Z7245 u82 82) u116 116),Z2245,Z2245⟩,Z3091⟩,⟨⟨(R u79 Z551 79),Z5188,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1628 u24 24),(R (R Z6760 u68 68) u82 82),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7583,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5390 u22 22) u86 86) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z6915 u82 82),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨Z2653,(R Z7677 u92 92),Z2653,Z2653⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5747,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2134 u106 106),Z7136,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2952 113),Z7808,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z354,(R Z4861 u106 106),Z354,Z354⟩,⟨(R (R Z1420 u12 12) u20 20),(R (R (R Z6208 u40 40) u82 82) u104 104),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨(R u76 Z2278 76),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u127 (R u126 Z3154 126) 127)⟩,⟨⟨(R u79 Z645 79),(R (R Z5332 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1723,(R (R Z6828 u68 68) u92 92),Z1723,Z1723⟩,⟨(R Z2501 u104 104),Z7604,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3318⟩,⟨⟨(R u79 Z757 79),(R (R Z5412 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1911,(R (R Z6994 u40 40) u104 104),Z1911,Z1911⟩,⟨(R u113 Z2732 113),(R Z7702 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3830,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1286 u81 81),Z5781,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2151,Z7162,Z2151,Z2151⟩,⟨Z2995,(R (R (R Z7830 u40 40) u104 104) u116 116),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5084 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1494,(R (R Z6575 u40 40) u104 104),Z1494,Z1494⟩,⟨Z2338,(R Z7411 u92 92),Z2338,Z2338⟩,(R u126 Z3218 126)⟩,⟨⟨Z688,(R (R Z5353 u22 22) u86 86),Z688,Z688⟩,⟨Z1786,(R Z6851 u68 68),Z1786,Z1786⟩,⟨(R u113 Z2530 113),(R Z7634 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3380⟩,⟨⟨(R u79 Z794 79),Z5538,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1942,(R (R Z7016 u40 40) u104 104),Z1942,Z1942⟩,⟨(R u126 Z2781 126),(R (R Z7734 u40 40) u104 104),(R u126 Z2781 126),(R u126 Z2781 126)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1063,Z5598,Z1063,Z1063⟩,⟨Z1977,(R Z7049 u82 82),Z1977,Z1977⟩,⟨(R u127 Z2849 127),(R Z7760 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z277,Z3886,Z277,Z277⟩,⟨Z1306,(R Z5838 u106 106),Z1306,Z1306⟩,⟨Z2224,(R (R Z7228 u82 82) u92 92),Z2224,Z2224⟩,(R u127 Z3062 127)⟩,⟨⟨(R u76 Z497 76),Z5163,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u126 Z1545 126),(R Z6738 u68 68),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2371 u62 62),(R Z7567 u92 92),(R Z2371 u62 62),(R Z2371 u62 62)⟩,(R u127 Z3250 127)⟩,⟨⟨Z716,(R (R Z5376 u22 22) u86 86),Z716,Z716⟩,⟨Z1822,(R Z6884 u82 82),Z1822,Z1822⟩,⟨(R u113 Z2575 113),(R (R (R Z7660 u40 40) u92 92) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3749,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u83 Z1161 83) 88),(R Z5710 u106 106),(R u88 (R u83 Z1161 83) 88),(R u88 (R u83 Z1161 83) 88)⟩,⟨Z2087,(R (R Z7115 u92 92) u116 116),Z2087,Z2087⟩,⟨(R u49 Z2917 49),Z7786,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4788 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1366 u19 19),(R (R (R Z6003 u40 40) u68 68) u104 104),(R Z1366 u19 19),(R Z1366 u19 19)⟩,⟨Z2253,(R (R (R Z7250 u40 40) u82 82) u104 104),Z2253,Z2253⟩,Z3100⟩,⟨⟨(R u76 Z595 76),(R (R Z5316 u22 22) u86 86),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u88 Z1646 88),(R (R (R Z6786 u40 40) u68 68) u104 104),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7587,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z741 15),(R (R Z5395 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1873,(R (R Z6964 u40 40) u104 104),Z1873,Z1873⟩,⟨(R Z2670 u20 20),(R (R Z7685 u92 92) u116 116),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3557⟩⟩,⟨⟨⟨Z148,Z3799,Z148,Z148⟩,⟨Z1259,Z5755,Z1259,Z1259⟩,⟨Z2139,(R Z7142 u116 116),Z2139,Z2139⟩,⟨(R u113 Z2958 113),(R (R Z7818 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4894,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1464,Z6411,Z1464,Z1464⟩,⟨(R u76 Z2288 76),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 Z656 79),(R (R Z5336 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1737,(R Z6834 u68 68),Z1737,Z1737⟩,⟨(R Z2505 u104 104),Z7611,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3325⟩,⟨⟨(R u15 Z762 15),Z5427,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1919,(R Z6998 u116 116),Z1919,Z1919⟩,⟨(R u113 Z2743 113),(R (R Z7712 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3842,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1290,(R Z5796 u106 106),Z1290,Z1290⟩,⟨Z2155,Z7169,Z2155,Z2155⟩,⟨Z3006,Z7836,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z447 65),Z5105,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1499,(R (R Z6635 u40 40) u104 104),Z1499,Z1499⟩,⟨Z2344,(R (R Z7446 u40 40) u104 104),Z2344,Z2344⟩,(R u126 Z3222 126)⟩,⟨⟨Z693,(R (R Z5358 u22 22) u86 86),Z693,Z693⟩,⟨Z1791,(R Z6858 u68 68),Z1791,Z1791⟩,⟨(R u113 Z2535 113),(R Z7638 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3395⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R Z5544 u106 106),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1955,(R (R Z7020 u40 40) u104 104),Z1955,Z1955⟩,⟨Z2791,Z7743,Z2791,Z2791⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3680,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 (R u83 Z948 83) 84),(R Z5552 u106 106),(R u84 (R u83 Z948 83) 84),(R u84 (R u83 Z948 83) 84)⟩,⟨Z1960,Z7027,Z1960,Z1960⟩,⟨(R u63 Z2808 63),(R (R Z7749 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z244,Z3854,Z244,Z244⟩,⟨Z1295,Z5803,Z1295,Z1295⟩,⟨Z2191,(R (R Z7215 u82 82) u92 92),Z2191,Z2191⟩,⟨(R u63 Z3023 63),(R Z7843 u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z478,Z5144,Z478,Z478⟩,⟨Z1512,(R (R (R Z6644 u40 40) u104 104) u116 116),Z1512,Z1512⟩,⟨Z2350,Z7464,Z2350,Z2350⟩,(R u126 Z3227 126)⟩,⟨⟨Z702,(R (R Z5364 u22 22) u86 86),Z702,Z702⟩,⟨Z1800,(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),Z1800,Z1800⟩,⟨(R u49 Z2543 49),(R (R (R Z7645 u40 40) u92 92) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3725,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z5618 u106 106),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2015,Z7096,Z2015,Z2015⟩,⟨Z2860,Z7765,Z2860,Z2860⟩⟩,⟨⟨Z291,(R (R Z4271 u22 22) u86 86),Z291,Z291⟩,⟨Z1321,(R Z5848 u106 106),Z1321,Z1321⟩,⟨Z2237,(R (R Z7234 u82 82) u92 92),Z2237,Z2237⟩,Z3075⟩,⟨⟨(R u15 Z525 15),(R Z5173 u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6745 u68 68) u116 116),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2378,(R Z7573 u92 92),Z2378,Z2378⟩,(R u127 Z3257 127)⟩,⟨⟨Z721,(R (R Z5382 u22 22) u86 86),Z721,Z721⟩,⟨Z1833,Z6900,Z1833,Z1833⟩,⟨(R u49 Z2597 49),(R (R (R Z7669 u40 40) u92 92) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u83 Z1174 83),Z5720,(R u83 Z1174 83),(R u83 Z1174 83)⟩,⟨Z2109,Z7128,Z2109,Z2109⟩,⟨(R u49 Z2930 49),(R (R Z7797 u40 40) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4796 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1395,Z6131,Z1395,Z1395⟩,⟨(R Z2264 u12 12),(R Z7256 u82 82),(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u92 92),(R (R Z5323 u22 22) u86 86),(R (R u76 (R Z615 u68 68) 76) u92 92),(R (R u76 (R Z615 u68 68) 76) u92 92)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z6811 u40 40) u68 68) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2475 u40 40),Z7593,(R Z2475 u40 40),(R Z2475 u40 40)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5401 u22 22) u86 86) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1897,(R Z6976 u92 92),Z1897,Z1897⟩,⟨(R u49 Z2705 49),Z7691,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3582⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3814,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1268,(R Z5768 u106 106),Z1268,Z1268⟩,⟨Z2144,(R (R Z7154 u40 40) u104 104),Z2144,Z2144⟩,⟨(R Z2986 u62 62),(R (R Z7823 u40 40) u104 104),(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨Z406,(R (R Z5077 u22 22) u86 86),Z406,Z406⟩,⟨Z1479,(R (R Z6507 u40 40) u104 104),Z1479,Z1479⟩,⟨Z2318,(R (R Z7284 u82 82) u116 116),Z2318,Z2318⟩,(R u126 Z3211 126)⟩,⟨⟨Z669,(R (R Z5342 u22 22) u86 86),Z669,Z669⟩,⟨(R Z1759 u106 106),(R Z6842 u68 68),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2515 49),(R (R Z7616 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3353⟩,⟨⟨(R u79 Z786 79),Z5511,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1929,Z7004,Z1929,Z1929⟩,⟨Z2756,(R (R Z7717 u40 40) u104 104),Z2756,Z2756⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3688,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 (R u83 Z952 83) 84),Z5562,(R u84 (R u83 Z952 83) 84),(R u84 (R u83 Z952 83) 84)⟩,⟨Z1970,(R Z7035 u116 116),Z1970,Z1970⟩,⟨(R u63 Z2826 63),(R (R Z7753 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z258,Z3866,Z258,Z258⟩,⟨Z1299,(R Z5818 u106 106),Z1299,Z1299⟩,⟨Z2211,(R (R (R Z7220 u40 40) u82 82) u104 104),Z2211,Z2211⟩,⟨(R u127 Z3045 127),(R Z7847 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z483 u12 12),Z5152,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u126 Z1530 126),(R Z6713 u68 68),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2357,(R (R Z7470 u40 40) u104 104),Z2357,Z2357⟩,(R u63 Z3235 63)⟩,⟨⟨Z706,(R (R Z5368 u22 22) u86 86),Z706,Z706⟩,⟨Z1813,(R Z6873 u68 68),Z1813,Z1813⟩,⟨(R u49 Z2547 49),(R (R Z7649 u92 92) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1151 u19 19) u24 24),Z5641,(R (R Z1151 u19 19) u24 24),(R (R Z1151 u19 19) u24 24)⟩,⟨(R Z2024 u104 104),(R Z7104 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7769 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4752 u22 22) u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R (R Z1336 u82 82) u92 92),Z5863,(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2242,(R (R (R Z7241 u40 40) u82 82) u104 104),Z2242,Z2242⟩,Z3086⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5179,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z6752 u68 68) u82 82) u92 92),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u126 Z2390 126),(R Z7577 u92 92),(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z727 15),(R (R Z5386 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1844 u40 40),(R Z6909 u82 82),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 (R u83 Z2635 83) 113),(R Z7673 u92 92),(R u113 (R u83 Z2635 83) 113),(R u113 (R u83 Z2635 83) 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3765,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5736 u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2130 u106 106),Z7133,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2943 113),(R (R Z7801 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4849,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1415 u12 12) u20 20),(R Z6159 u116 116),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨(R u76 Z2275 76),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u127 (R u126 Z3151 126) 127)⟩,⟨⟨(R u15 Z621 15),(R (R Z5329 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6821 u68 68) u92 92),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2479 u40 40),(R (R Z7598 u40 40) u104 104),(R Z2479 u40 40),(R Z2479 u40 40)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z751 79),(R (R Z5408 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1905,(R Z6981 u92 92),Z1905,Z1905⟩,⟨(R u49 Z2719 49),Z7695,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3826,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1282 u81 81),(R Z5772 u106 106),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2148,Z7158,Z2148,Z2148⟩,⟨(R Z2990 u62 62),(R (R (R Z7827 u40 40) u104 104) u116 116),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z5081 u22 22) u86 86) u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1490,Z6547,Z1490,Z1490⟩,⟨Z2328,(R (R Z7290 u82 82) u116 116),Z2328,Z2328⟩,(R u126 Z3215 126)⟩,⟨⟨Z679,(R (R Z5349 u22 22) u86 86),Z679,Z679⟩,⟨(R Z1763 u106 106),(R Z6846 u68 68),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2526 113),(R Z7620 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3372⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5533,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1933,Z7012,Z1933,Z1933⟩,⟨(R (R Z2777 u22 22) u62 62),(R Z7724 u116 116),(R (R Z2777 u22 22) u62 62),(R (R Z2777 u22 22) u62 62)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3703,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1045 u22 22),Z5573,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z1974 u104 104),(R Z7043 u82 82),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z2841 127),Z7757,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z270 u22 22),Z3881,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1303,Z5829,Z1303,Z1303⟩,⟨Z2218,(R (R Z7224 u82 82) u116 116),Z2218,Z2218⟩,(R u127 Z3056 127)⟩,⟨⟨(R u76 Z488 76),Z5159,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1538,(R (R Z6731 u68 68) u82 82),Z1538,Z1538⟩,⟨Z2366,Z7475,Z2366,Z2366⟩,(R u63 Z3247 63)⟩,⟨⟨Z712,(R (R Z5373 u22 22) u86 86),Z712,Z712⟩,⟨Z1818,(R Z6880 u68 68),Z1818,Z1818⟩,⟨(R u49 Z2551 49),(R Z7654 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3745,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u83 Z1156 83) 88),Z5702,(R u88 (R u83 Z1156 83) 88),(R u88 (R u83 Z1156 83) 88)⟩,⟨Z2029,(R (R (R Z7111 u40 40) u92 92) u104 104),Z2029,Z2029⟩,⟨(R u88 Z2900 88),(R (R (R Z7779 u40 40) u104 104) u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4785 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1341,(R Z5979 u68 68),Z1341,Z1341⟩,⟨Z2247,(R Z7246 u82 82),Z2247,Z2247⟩,Z3092⟩,⟨⟨(R u79 Z555 79),(R (R Z5313 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1629,(R (R Z6763 u68 68) u82 82),Z1629,Z1629⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7584,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z732 15),(R (R Z5392 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z6916 u82 82),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨Z2658,(R Z7678 u92 92),Z2658,Z2658⟩,Z3542⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z3794,(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨Z1235,Z5748,Z1235,Z1235⟩,⟨Z2135,(R (R Z7138 u40 40) u104 104),Z2135,Z2135⟩,⟨(R u113 Z2953 113),Z7813,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z364,Z4878,Z364,Z364⟩,⟨Z1447,Z6311,Z1447,Z1447⟩,⟨Z2285,(R (R (R Z7273 u40 40) u82 82) u104 104),Z2285,Z2285⟩,(R u127 Z3162 127)⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5333 u22 22) u86 86) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1733,(R Z6829 u68 68),Z1733,Z1733⟩,⟨(R Z2502 u104 104),(R (R Z7605 u40 40) u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3319⟩,⟨⟨Z758,(R (R Z5413 u22 22) u86 86),Z758,Z758⟩,⟨Z1912,Z6995,Z1912,Z1912⟩,⟨(R u113 Z2733 113),Z7704,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3831,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1287 u81 81),Z5783,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2152,Z7163,Z2152,Z2152⟩,⟨(R u126 Z2998 126),(R (R (R Z7831 u40 40) u104 104) u116 116),(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5085 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1495,(R (R Z6576 u40 40) u104 104),Z1495,Z1495⟩,⟨Z2339,Z7412,Z2339,Z2339⟩,(R u126 Z3219 126)⟩,⟨⟨Z689,(R (R Z5354 u22 22) u86 86),Z689,Z689⟩,⟨Z1787,(R (R Z6853 u68 68) u116 116),Z1787,Z1787⟩,⟨(R u113 Z2531 113),(R Z7635 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3392⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5539,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1943,(R (R Z7017 u40 40) u104 104),Z1943,Z1943⟩,⟨Z2782,Z7736,Z2782,Z2782⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1064,(R Z5601 u106 106),Z1064,Z1064⟩,⟨Z1989,(R (R Z7050 u82 82) u116 116),Z1989,Z1989⟩,⟨(R u127 Z2850 127),Z7761,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z282,(R (R Z4125 u22 22) u86 86),Z282,Z282⟩,⟨Z1307,(R Z5839 u106 106),Z1307,Z1307⟩,⟨Z2225,(R (R Z7229 u82 82) u92 92),Z2225,Z2225⟩,(R u127 Z3063 127)⟩,⟨⟨(R u76 Z499 76),Z5166,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1547 u86 86),(R Z6739 u68 68),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R Z2372 u62 62),(R Z7568 u92 92),(R Z2372 u62 62),(R Z2372 u62 62)⟩,(R u127 Z3252 127)⟩,⟨⟨Z717,(R (R Z5377 u22 22) u86 86),Z717,Z717⟩,⟨Z1826,Z6891,Z1826,Z1826⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z7665 u92 92),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u83 Z1162 83) 88),Z5713,(R u88 (R u83 Z1162 83) 88),(R u88 (R u83 Z1162 83) 88)⟩,⟨Z2104,(R Z7117 u92 92),Z2104,Z2104⟩,⟨(R u49 Z2920 49),Z7787,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4789 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u83 Z1381 83),(R (R (R Z6004 u40 40) u68 68) u104 104),(R u83 Z1381 83),(R u83 Z1381 83)⟩,⟨Z2254,(R Z7251 u82 82),Z2254,Z2254⟩,Z3109⟩,⟨⟨(R u76 Z604 76),(R (R Z5317 u22 22) u86 86),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u88 Z1647 88),(R Z6788 u68 68),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7588,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5397 u22 22) u86 86) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1892,(R Z6971 u92 92),Z1892,Z1892⟩,⟨(R Z2671 u20 20),(R (R Z7686 u92 92) u116 116),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3560⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3800,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1260,Z5756,Z1260,Z1260⟩,⟨Z2140,(R (R Z7145 u40 40) u104 104),Z2140,Z2140⟩,⟨Z2961,(R (R Z7819 u40 40) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z5073 u22 22) u86 86),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1465,(R (R Z6423 u40 40) u104 104),Z1465,Z1465⟩,⟨(R Z2289 u106 106),(R (R (R Z7277 u40 40) u82 82) u104 104),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z657 79),(R (R Z5337 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1750,(R (R Z6836 u68 68) u116 116),Z1750,Z1750⟩,⟨(R u49 Z2509 49),(R (R Z7612 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3326⟩,⟨⟨(R u15 Z766 15),Z5460,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1920,Z6999,Z1920,Z1920⟩,⟨(R u113 Z2744 113),(R (R Z7713 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3843,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1291,(R Z5797 u106 106),Z1291,Z1291⟩,⟨Z2156,(R Z7170 u116 116),Z2156,Z2156⟩,⟨(R u126 Z3009 126),(R Z7837 u116 116),(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨(R u65 Z449 65),Z5107,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1500,(R (R Z6639 u40 40) u104 104),Z1500,Z1500⟩,⟨Z2345,Z7449,Z2345,Z2345⟩,(R u126 Z3223 126)⟩,⟨⟨Z694,(R (R Z5359 u22 22) u86 86),Z694,Z694⟩,⟨Z1796,(R Z6859 u68 68),Z1796,Z1796⟩,⟨(R u113 Z2537 113),(R Z7639 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3397⟩,⟨⟨(R (R Z886 u20 20) u22 22),Z5545,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1956,(R (R Z7021 u40 40) u104 104),Z1956,Z1956⟩,⟨(R u126 Z2793 126),Z7744,(R u126 Z2793 126),(R u126 Z2793 126)⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3682,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 (R u83 Z949 83) 84),Z5554,(R u84 (R u83 Z949 83) 84),(R u84 (R u83 Z949 83) 84)⟩,⟨Z1967,(R Z7028 u116 116),Z1967,Z1967⟩,⟨(R u63 Z2811 63),(R (R Z7750 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z247,Z3860,Z247,Z247⟩,⟨Z1296,Z5807,Z1296,Z1296⟩,⟨Z2203,(R Z7216 u82 82),Z2203,Z2203⟩,⟨(R u63 Z3024 63),Z7844,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z480 u12 12),Z5148,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R (R Z1522 u22 22) u62 62),(R (R Z6645 u40 40) u104 104),(R (R Z1522 u22 22) u62 62),(R (R Z1522 u22 22) u62 62)⟩,⟨Z2352,Z7467,Z2352,Z2352⟩,(R u126 Z3228 126)⟩,⟨⟨Z703,(R (R Z5365 u22 22) u86 86),Z703,Z703⟩,⟨Z1808,(R (R (R Z6867 u40 40) u68 68) u104 104),Z1808,Z1808⟩,⟨(R u49 Z2544 49),(R Z7646 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3726,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5633 u106 106),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2016,Z7097,Z2016,Z2016⟩,⟨Z2870,(R Z7766 u116 116),Z2870,Z2870⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4275 u22 22) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1324,Z5853,Z1324,Z1324⟩,⟨Z2238,(R (R (R Z7235 u82 82) u92 92) u116 116),Z2238,Z2238⟩,Z3080⟩,⟨⟨(R u15 Z531 15),(R Z5174 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6746 u68 68),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u126 Z2382 126),(R Z7574 u92 92),(R u126 Z2382 126),(R u126 Z2382 126)⟩,(R u127 Z3259 127)⟩,⟨⟨Z722,(R (R (R Z5383 u22 22) u86 86) u106 106),Z722,Z722⟩,⟨Z1834,(R Z6904 u82 82),Z1834,Z1834⟩,⟨(R u113 Z2632 113),(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3496⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3762,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5721,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2121,(R (R Z7130 u40 40) u104 104),Z2121,Z2121⟩,⟨(R u49 Z2932 49),(R (R Z7798 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4797 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1398,(R (R Z6142 u40 40) u104 104),Z1398,Z1398⟩,⟨(R Z2267 u12 12),(R Z7257 u82 82),(R Z2267 u12 12),(R Z2267 u12 12)⟩,(R (R Z3122 u92 92) u116 116)⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),(R (R Z5325 u22 22) u86 86),(R (R u76 (R Z616 u68 68) 76) u92 92),(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6815 u68 68) u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2476 u40 40),(R Z7594 u116 116),(R Z2476 u40 40),(R Z2476 u40 40)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z748 79),(R (R Z5404 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1899,(R Z6977 u92 92),Z1899,Z1899⟩,⟨(R u49 Z2706 49),Z7692,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3585⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3816,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1274,(R Z5769 u106 106),Z1274,Z1274⟩,⟨Z2145,(R (R (R Z7155 u40 40) u104 104) u116 116),Z2145,Z2145⟩,⟨(R Z2987 u62 62),(R (R (R Z7824 u40 40) u104 104) u116 116),(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5078 u22 22) u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1480,Z6539,Z1480,Z1480⟩,⟨Z2319,(R Z7285 u82 82),Z2319,Z2319⟩,(R u126 Z3212 126)⟩,⟨⟨Z671,(R (R Z5344 u22 22) u86 86),Z671,Z671⟩,⟨(R Z1760 u106 106),(R Z6843 u68 68),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2518 49),(R (R Z7617 u40 40) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3355⟩,⟨⟨(R u79 Z787 79),(R Z5514 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1930,Z7007,Z1930,Z1930⟩,⟨(R Z2774 u62 62),Z7718,(R Z2774 u62 62),(R Z2774 u62 62)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3697,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 (R u83 Z953 83) 84),(R Z5567 u106 106),(R u84 (R u83 Z953 83) 84),(R u84 (R u83 Z953 83) 84)⟩,⟨(R Z1971 u104 104),Z7036,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z2834 127),Z7754,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z262,Z3868,Z262,Z262⟩,⟨Z1300,(R Z5819 u106 106),Z1300,Z1300⟩,⟨Z2212,(R Z7221 u82 82),Z2212,Z2212⟩,⟨(R u127 Z3049 127),Z7848,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z484,Z5153,Z484,Z484⟩,⟨Z1532,(R (R Z6714 u68 68) u82 82),Z1532,Z1532⟩,⟨Z2359,(R (R (R Z7471 u40 40) u104 104) u116 116),Z2359,Z2359⟩,(R u63 Z3237 63)⟩,⟨⟨Z708,(R (R Z5369 u22 22) u86 86),Z708,Z708⟩,⟨Z1814,(R (R Z6875 u68 68) u116 116),Z1814,Z1814⟩,⟨(R u49 Z2548 49),(R Z7650 u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1153 u24 24),Z5648,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2025 u104 104),Z7106,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7776 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z298 u86 86),Z4757,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R Z1337 u92 92),Z5864,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2243,(R Z7243 u82 82),Z2243,Z2243⟩,Z3087⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5181,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1606,(R (R Z6754 u68 68) u82 82),Z1606,Z1606⟩,⟨(R u126 Z2394 126),Z7579,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3264⟩,⟨⟨(R u15 Z728 15),(R (R Z5387 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1846,(R (R (R Z6910 u40 40) u82 82) u104 104),Z1846,Z1846⟩,⟨(R u113 (R u83 Z2636 83) 113),(R Z7674 u92 92),(R u113 (R u83 Z2636 83) 113),(R u113 (R u83 Z2636 83) 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3767,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5741,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2131 u106 106),(R Z7134 u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2946 113),(R (R Z7802 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z349,Z4855,Z349,Z349⟩,⟨(R (R Z1418 u12 12) u20 20),(R (R (R Z6206 u40 40) u82 82) u104 104),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2276,(R Z7268 u82 82),Z2276,Z2276⟩,(R u127 (R u126 Z3152 126) 127)⟩,⟨⟨(R u15 Z622 15),(R (R Z5330 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R (R Z6822 u40 40) u68 68) u92 92) u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2492,Z7601,Z2492,Z2492⟩,(R u127 Z3300 127)⟩,⟨⟨(R u79 Z752 79),(R (R Z5409 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1906,(R (R Z6985 u40 40) u104 104),Z1906,Z1906⟩,⟨(R u113 Z2727 113),Z7696,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3828,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1283 u81 81),Z5775,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2149,Z7159,Z2149,Z2149⟩,⟨(R Z2991 u62 62),(R (R Z7828 u40 40) u104 104),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5082 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1491,Z6555,Z1491,Z1491⟩,⟨Z2329,(R (R Z7291 u82 82) u116 116),Z2329,Z2329⟩,(R u126 Z3216 126)⟩,⟨⟨Z683,(R (R Z5350 u22 22) u86 86),Z683,Z683⟩,⟨Z1765,(R Z6847 u68 68),Z1765,Z1765⟩,⟨(R u113 Z2527 113),Z7623,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3375⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5535 u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1934,Z7014,Z1934,Z1934⟩,⟨(R (R Z2778 u22 22) u62 62),Z7726,(R (R Z2778 u22 22) u62 62),(R (R Z2778 u22 22) u62 62)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3704,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1046 u22 22),Z5577,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1975,(R (R (R Z7046 u40 40) u82 82) u104 104),Z1975,Z1975⟩,⟨(R u127 Z2846 127),Z7758,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z272 u22 22),Z3883,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1304,Z5832,Z1304,Z1304⟩,⟨Z2219,(R Z7226 u82 82),Z2219,Z2219⟩,(R u127 Z3057 127)⟩,⟨⟨Z491,Z5160,Z491,Z491⟩,⟨(R u126 Z1539 126),(R Z6735 u68 68),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2369 u62 62),Z7479,(R Z2369 u62 62),(R Z2369 u62 62)⟩,(R u127 Z3248 127)⟩,⟨⟨Z714,(R (R Z5374 u22 22) u86 86),Z714,Z714⟩,⟨Z1820,(R (R Z6881 u68 68) u116 116),Z1820,Z1820⟩,⟨(R u113 Z2572 113),(R Z7658 u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3746,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1158 88),Z5703,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2083,(R Z7112 u92 92),Z2083,Z2083⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7780 u40 40) u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4786 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1345,(R (R Z5983 u68 68) u92 92),Z1345,Z1345⟩,⟨Z2248,(R Z7247 u82 82),Z2248,Z2248⟩,Z3094⟩,⟨⟨(R u79 Z556 79),(R (R Z5314 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1630 u24 24),(R (R Z6781 u68 68) u92 92),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7585 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z735 15),(R (R Z5393 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R Z6939 u40 40) u104 104),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨Z2664,(R Z7681 u92 92),Z2664,Z2664⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3795,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1236,Z5753,Z1236,Z1236⟩,⟨Z2137,Z7139,Z2137,Z2137⟩,⟨(R u113 Z2955 113),(R Z7816 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4879,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1452,(R (R Z6323 u40 40) u104 104),Z1452,Z1452⟩,⟨(R u76 Z2286 76),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u79 Z647 79),(R (R Z5334 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1735,(R Z6830 u68 68),Z1735,Z1735⟩,⟨Z2503,Z7607,Z2503,Z2503⟩,Z3320⟩,⟨⟨(R u15 Z760 15),(R (R Z5415 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1913,Z6996,Z1913,Z1913⟩,⟨(R u113 Z2738 113),(R (R Z7705 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3832,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1288,Z5784,Z1288,Z1288⟩,⟨Z2153,(R Z7164 u116 116),Z2153,Z2153⟩,⟨(R u126 Z3002 126),(R (R Z7832 u40 40) u104 104),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5086 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1496,(R (R Z6603 u40 40) u104 104),Z1496,Z1496⟩,⟨Z2342,(R Z7423 u92 92),Z2342,Z2342⟩,(R u126 Z3220 126)⟩,⟨⟨Z690,(R (R (R Z5356 u22 22) u86 86) u106 106),Z690,Z690⟩,⟨Z1788,(R (R (R Z6856 u40 40) u68 68) u104 104),Z1788,Z1788⟩,⟨(R u113 Z2532 113),(R (R (R Z7636 u40 40) u92 92) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3393⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5542,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1944,(R (R Z7018 u40 40) u104 104),Z1944,Z1944⟩,⟨(R u126 Z2787 126),Z7739,(R u126 Z2787 126),(R u126 Z2787 126)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1065,Z5604,Z1065,Z1065⟩,⟨Z1990,(R Z7051 u82 82),Z1990,Z1990⟩,⟨(R u127 Z2852 127),Z7762,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z284,(R (R Z4127 u22 22) u86 86),Z284,Z284⟩,⟨Z1308,(R Z5843 u106 106),Z1308,Z1308⟩,⟨Z2229,(R (R Z7230 u82 82) u92 92),Z2229,Z2229⟩,Z3068⟩,⟨⟨Z502,Z5167,Z502,Z502⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6740 u68 68),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2373 u62 62),(R Z7569 u92 92),(R Z2373 u62 62),(R Z2373 u62 62)⟩,(R u127 Z3253 127)⟩,⟨⟨Z718,(R (R Z5378 u22 22) u86 86),Z718,Z718⟩,⟨Z1827,(R (R Z6894 u40 40) u104 104),Z1827,Z1827⟩,⟨Z2594,(R Z7666 u92 92),Z2594,Z2594⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1165 88),Z5714,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2105,(R (R Z7121 u40 40) u104 104),Z2105,Z2105⟩,⟨(R u49 Z2921 49),(R Z7788 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4790 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u83 Z1382 83),(R (R Z6019 u68 68) u116 116),(R u83 Z1382 83),(R u83 Z1382 83)⟩,⟨Z2256,(R Z7253 u82 82),Z2256,Z2256⟩,(R Z3118 u116 116)⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u92 92),(R (R Z5318 u22 22) u86 86),(R (R u76 (R Z612 u68 68) 76) u92 92),(R (R u76 (R Z612 u68 68) 76) u92 92)⟩,⟨(R Z1655 u92 92),(R (R Z6806 u68 68) u92 92),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7590 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5398 u22 22) u86 86) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1893,(R Z6972 u92 92),Z1893,Z1893⟩,⟨(R Z2672 u20 20),(R Z7687 u92 92),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3561⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3810,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1262,Z5757,Z1262,Z1262⟩,⟨Z2141,(R Z7149 u116 116),Z2141,Z2141⟩,⟨Z2965,(R (R (R Z7820 u40 40) u104 104) u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z5074 u22 22) u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1467,(R Z6439 u116 116),Z1467,Z1467⟩,⟨Z2295,(R Z7279 u82 82),Z2295,Z2295⟩,(R u126 Z3208 126)⟩,⟨⟨(R u79 Z658 79),(R (R Z5338 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1751,(R Z6837 u68 68),Z1751,Z1751⟩,⟨(R u49 Z2510 49),(R (R Z7613 u40 40) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3328⟩,⟨⟨(R u15 Z767 15),Z5464,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1922,Z7000,Z1922,Z1922⟩,⟨(R u113 Z2745 113),(R (R Z7714 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3847,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1292,(R Z5798 u106 106),Z1292,Z1292⟩,⟨Z2159,(R (R Z7190 u82 82) u92 92),Z2159,Z2159⟩,⟨(R Z3015 u106 106),Z7839,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z450 65),Z5111,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1501,(R (R (R Z6641 u40 40) u104 104) u116 116),Z1501,Z1501⟩,⟨Z2347,Z7451,Z2347,Z2347⟩,(R u126 Z3224 126)⟩,⟨⟨Z695,(R (R Z5360 u22 22) u86 86),Z695,Z695⟩,⟨Z1797,(R (R (R Z6863 u40 40) u68 68) u104 104),Z1797,Z1797⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z7641 u92 92),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3399⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z5546,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1957,Z7023,Z1957,Z1957⟩,⟨(R u126 Z2796 126),Z7746,(R u126 Z2796 126),(R u126 Z2796 126)⟩,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3684,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 (R u83 Z950 83) 84),Z5555,(R u84 (R u83 Z950 83) 84),(R u84 (R u83 Z950 83) 84)⟩,⟨Z1968,Z7029,Z1968,Z1968⟩,⟨(R u63 Z2814 63),(R (R (R Z7751 u40 40) u104 104) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z249,Z3861,Z249,Z249⟩,⟨Z1297,Z5812,Z1297,Z1297⟩,⟨Z2204,(R Z7217 u82 82),Z2204,Z2204⟩,⟨(R u63 Z3025 63),Z7845,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z481 u12 12),Z5149,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R (R Z1525 u22 22) u62 62),(R (R Z6647 u40 40) u104 104),(R (R Z1525 u22 22) u62 62),(R (R Z1525 u22 22) u62 62)⟩,⟨Z2353,(R (R Z7468 u40 40) u104 104),Z2353,Z2353⟩,(R u126 Z3229 126)⟩,⟨⟨Z704,(R (R (R Z5366 u22 22) u86 86) u106 106),Z704,Z704⟩,⟨Z1809,(R (R (R Z6868 u40 40) u68 68) u104 104),Z1809,Z1809⟩,⟨(R u49 Z2545 49),(R Z7647 u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3420⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3729,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5634 u106 106),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2019,Z7098,Z2019,Z2019⟩,⟨(R Z2880 u40 40),(R Z7767 u116 116),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z295,(R (R Z4276 u22 22) u86 86),Z295,Z295⟩,⟨Z1333,Z5855,Z1333,Z1333⟩,⟨Z2240,(R (R Z7236 u82 82) u92 92),Z2240,Z2240⟩,Z3084⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5176 u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6747 u68 68),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u126 Z2384 126),(R (R Z7575 u92 92) u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,(R u127 Z3260 127)⟩,⟨⟨Z723,(R (R Z5384 u22 22) u86 86),Z723,Z723⟩,⟨Z1838,(R (R Z6905 u82 82) u92 92),Z1838,Z1838⟩,⟨(R u113 (R u83 Z2633 83) 113),(R (R (R Z7671 u40 40) u92 92) u104 104),(R u113 (R u83 Z2633 83) 113),(R u113 (R u83 Z2633 83) 113)⟩,Z3517⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5733 u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2122,Z7131,Z2122,Z2122⟩,⟨Z2935,(R (R Z7799 u40 40) u104 104),Z2935,Z2935⟩⟩,⟨⟨(R u79 Z343 79),Z4816,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1401,(R (R Z6143 u40 40) u104 104),Z1401,Z1401⟩,⟨Z2273,(R (R (R Z7258 u40 40) u82 82) u104 104),Z2273,Z2273⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u92 92),(R (R Z5327 u22 22) u86 86),(R (R u76 (R Z617 u68 68) 76) u92 92),(R (R u76 (R Z617 u68 68) 76) u92 92)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6817 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2477,Z7595,Z2477,Z2477⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z749 79),(R (R Z5405 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1900,(R (R Z6979 u92 92) u116 116),Z1900,Z1900⟩,⟨(R u49 Z2707 49),Z7693,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3587⟩⟩,⟨⟨⟨Z194,Z3817,Z194,Z194⟩,⟨Z1277,(R Z5770 u106 106),Z1277,Z1277⟩,⟨Z2146,(R (R Z7156 u40 40) u104 104),Z2146,Z2146⟩,⟨(R Z2988 u62 62),(R (R Z7825 u40 40) u104 104),(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5079 u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1481,(R (R Z6541 u40 40) u104 104),Z1481,Z1481⟩,⟨Z2326,(R Z7286 u82 82),Z2326,Z2326⟩,(R u126 Z3213 126)⟩,⟨⟨Z676,(R (R (R Z5345 u22 22) u86 86) u106 106),Z676,Z676⟩,⟨Z1761,(R Z6844 u68 68),Z1761,Z1761⟩,⟨(R u49 Z2524 49),Z7618,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3357⟩,⟨⟨(R u79 Z788 79),Z5517,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1931,(R (R Z7009 u40 40) u104 104),Z1931,Z1931⟩,⟨(R (R Z2775 u22 22) u62 62),Z7719,(R (R Z2775 u22 22) u62 62),(R (R Z2775 u22 22) u62 62)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3699,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u83 (R Z969 u81 81) 83),(R Z5568 u106 106),(R u83 (R Z969 u81 81) 83),(R u83 (R Z969 u81 81) 83)⟩,⟨(R Z1972 u104 104),(R Z7040 u82 82),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2837 127),Z7755,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z268 u22 22),Z3875,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1301,(R Z5821 u106 106),Z1301,Z1301⟩,⟨Z2214,(R Z7222 u82 82),Z2214,Z2214⟩,⟨(R u127 Z3050 127),(R Z7850 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z485 u12 12),Z5155,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u126 Z1533 126),(R Z6721 u68 68),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2361,(R (R Z7472 u40 40) u104 104),Z2361,Z2361⟩,(R u63 Z3241 63)⟩,⟨⟨Z709,(R (R Z5370 u22 22) u86 86),Z709,Z709⟩,⟨Z1815,(R Z6876 u68 68),Z1815,Z1815⟩,⟨(R u49 Z2549 49),(R Z7651 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1154 u19 19) u24 24),Z5670,(R (R Z1154 u19 19) u24 24),(R (R Z1154 u19 19) u24 24)⟩,⟨(R Z2027 u104 104),(R Z7107 u92 92),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7777 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z299 u86 86),Z4764,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R (R Z1338 u82 82) u92 92),Z5869,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2244,(R Z7244 u82 82),Z2244,Z2244⟩,Z3089⟩,⟨⟨(R u79 Z550 79),Z5183,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1627 u24 24),(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2396 u106 106),(R (R Z7581 u40 40) u104 104),(R Z2396 u106 106),(R Z2396 u106 106)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z730 15),(R (R Z5388 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z6913 u82 82),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2652,(R Z7676 u92 92),Z2652,Z2652⟩,Z3538⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3774,(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5743,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2133 u106 106),Z7135,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2947 113),(R Z7805 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z353,Z4859,Z353,Z353⟩,⟨(R (R Z1419 u12 12) u20 20),(R (R (R Z6207 u40 40) u82 82) u104 104),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨(R u76 Z2277 76),(R Z7270 u82 82),(R u76 Z2277 76),(R u76 Z2277 76)⟩,(R u127 (R u126 Z3153 126) 127)⟩,⟨⟨(R u15 Z634 15),(R (R Z5331 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1712,(R (R Z6827 u68 68) u92 92),Z1712,Z1712⟩,⟨Z2493,(R Z7602 u116 116),Z2493,Z2493⟩,Z3317⟩,⟨⟨(R u79 Z754 79),(R (R Z5410 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1907,Z6993,Z1907,Z1907⟩,⟨(R u113 Z2731 113),(R (R Z7698 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3829,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1285 u81 81),Z5777,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2150,(R Z7160 u116 116),Z2150,Z2150⟩,⟨(R u126 Z2992 126),(R (R Z7829 u40 40) u104 104),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5083 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1492,(R (R Z6574 u40 40) u104 104),Z1492,Z1492⟩,⟨Z2330,(R Z7292 u82 82),Z2330,Z2330⟩,(R u126 Z3217 126)⟩,⟨⟨Z686,(R (R Z5352 u22 22) u86 86),Z686,Z686⟩,⟨Z1770,(R (R (R Z6849 u40 40) u68 68) u104 104),Z1770,Z1770⟩,⟨(R u113 Z2528 113),(R Z7633 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3378⟩,⟨⟨(R u79 Z793 79),Z5537,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1941,Z7015,Z1941,Z1941⟩,⟨(R (R Z2779 u22 22) u62 62),(R Z7730 u116 116),(R (R Z2779 u22 22) u62 62),(R (R Z2779 u22 22) u62 62)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3706,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1048 u22 22),Z5581,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z1976 u104 104),(R Z7047 u82 82),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z2847 127),Z7759,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z275,Z3885,Z275,Z275⟩,⟨Z1305,Z5833,Z1305,Z1305⟩,⟨Z2223,(R (R Z7227 u82 82) u92 92),Z2223,Z2223⟩,(R u127 Z3061 127)⟩,⟨⟨(R u76 Z496 76),Z5161,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u126 Z1542 126),(R (R Z6736 u68 68) u92 92),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2370,(R Z7487 u116 116),Z2370,Z2370⟩,(R u127 Z3249 127)⟩,⟨⟨Z715,(R (R (R Z5375 u22 22) u86 86) u106 106),Z715,Z715⟩,⟨Z1821,(R (R Z6882 u68 68) u116 116),Z1821,Z1821⟩,⟨(R u113 Z2573 113),(R Z7659 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3747,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1159 88),Z5708,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2084,(R Z7114 u92 92),Z2084,Z2084⟩,⟨Z2912,(R (R Z7781 u40 40) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4787 u22 22) u86 86),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1363 u19 19),(R (R (R Z6002 u40 40) u68 68) u104 104),(R Z1363 u19 19),(R Z1363 u19 19)⟩,⟨Z2250,(R Z7249 u82 82),Z2250,Z2250⟩,Z3096⟩,⟨⟨(R u79 Z557 79),(R (R Z5315 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1631 u24 24),(R Z6783 u68 68),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7586,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z739 15),(R (R Z5394 u22 22) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1871,(R Z6959 u92 92),Z1871,Z1871⟩,⟨(R Z2669 u20 20),(R Z7684 u92 92),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3553⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z3797,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨Z1256,(R Z5754 u106 106),Z1256,Z1256⟩,⟨Z2138,Z7140,Z2138,Z2138⟩,⟨(R u113 Z2956 113),Z7817,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4884 u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1456,Z6406,Z1456,Z1456⟩,⟨(R u76 Z2287 76),(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u79 Z648 79),(R (R Z5335 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1736,(R (R (R Z6832 u40 40) u68 68) u104 104),Z1736,Z1736⟩,⟨(R Z2504 u104 104),(R Z7609 u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3324⟩,⟨⟨(R u15 Z761 15),Z5421,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1918,Z6997,Z1918,Z1918⟩,⟨(R u113 Z2739 113),Z7707,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3837,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1289,(R Z5789 u106 106),Z1289,Z1289⟩,⟨Z2154,(R Z7167 u116 116),Z2154,Z2154⟩,⟨(R u126 Z3004 126),Z7833,(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R u65 Z446 65),Z5104,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1497,(R (R Z6631 u40 40) u104 104),Z1497,Z1497⟩,⟨Z2343,(R (R (R Z7427 u40 40) u92 92) u104 104),Z2343,Z2343⟩,(R u126 Z3221 126)⟩,⟨⟨Z691,(R (R Z5357 u22 22) u86 86),Z691,Z691⟩,⟨Z1789,(R Z6857 u68 68),Z1789,Z1789⟩,⟨(R u113 Z2534 113),(R Z7637 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3394⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5543,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1945 u40 40),(R (R (R Z7019 u40 40) u104 104) u116 116),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u126 Z2790 126),(R (R Z7741 u40 40) u104 104),(R u126 Z2790 126),(R u126 Z2790 126)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3718,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1069,(R Z5610 u106 106),Z1069,Z1069⟩,⟨(R Z2001 u40 40),(R Z7052 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2855,(R Z7763 u116 116),Z2855,Z2855⟩⟩,⟨⟨Z286,(R (R Z4259 u22 22) u86 86),Z286,Z286⟩,⟨Z1313,(R Z5844 u106 106),Z1313,Z1313⟩,⟨Z2235,(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),Z2235,Z2235⟩,Z3071⟩,⟨⟨(R Z510 u106 106),Z5168,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z6741 u40 40) u68 68) u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2376,(R (R (R Z7571 u40 40) u92 92) u104 104),Z2376,Z2376⟩,(R u127 Z3254 127)⟩,⟨⟨Z719,(R (R Z5379 u22 22) u86 86),Z719,Z719⟩,⟨Z1828,Z6895,Z1828,Z1828⟩,⟨(R u49 Z2595 49),(R (R (R Z7667 u40 40) u92 92) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u83 Z1167 83),Z5715,(R u83 Z1167 83),(R u83 Z1167 83)⟩,⟨Z2107,(R Z7125 u116 116),Z2107,Z2107⟩,⟨(R u49 Z2926 49),Z7789,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u83 Z1387 83),(R (R Z6073 u40 40) u104 104),(R u83 Z1387 83),(R u83 Z1387 83)⟩,⟨Z2259,(R (R Z7254 u82 82) u116 116),Z2259,Z2259⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨(R u76 (R Z613 u68 68) 76),(R (R (R Z5320 u22 22) u86 86) u106 106),(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6808 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7591,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5399 u22 22) u86 86) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1894,(R Z6974 u92 92),Z1894,Z1894⟩,⟨(R Z2673 u20 20),Z7688,(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3566⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3811,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1264,Z5758,Z1264,Z1264⟩,⟨Z2142,(R (R Z7152 u40 40) u104 104),Z2142,Z2142⟩,⟨Z2968,(R (R Z7821 u40 40) u104 104),Z2968,Z2968⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z5075 u22 22) u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1470,(R (R (R Z6467 u40 40) u92 92) u104 104),Z1470,Z1470⟩,⟨Z2300,(R Z7282 u82 82),Z2300,Z2300⟩,(R u126 Z3209 126)⟩,⟨⟨(R u79 Z659 79),(R (R Z5340 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1754,(R Z6839 u68 68),Z1754,Z1754⟩,⟨(R u49 Z2511 49),(R (R Z7614 u40 40) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3351⟩,⟨⟨(R u15 Z768 15),(R Z5466 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1923,(R (R Z7002 u40 40) u104 104),Z1923,Z1923⟩,⟨Z2750,(R (R (R Z7715 u40 40) u104 104) u116 116),Z2750,Z2750⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3848,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1293,(R Z5799 u106 106),Z1293,Z1293⟩,⟨Z2162,(R (R (R Z7195 u40 40) u82 82) u104 104),Z2162,Z2162⟩,⟨Z3018,(R Z7840 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z452 65),Z5138,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1503,(R (R (R Z6642 u40 40) u104 104) u116 116),Z1503,Z1503⟩,⟨Z2348,Z7460,Z2348,Z2348⟩,(R u126 Z3225 126)⟩,⟨⟨Z696,(R (R Z5361 u22 22) u86 86),Z696,Z696⟩,⟨Z1798,(R (R (R Z6864 u40 40) u68 68) u104 104),Z1798,Z1798⟩,⟨Z2541,(R Z7642 u92 92),Z2541,Z2541⟩,Z3412⟩,⟨⟨(R Z888 u20 20),Z5547,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1958,(R Z7024 u116 116),Z1958,Z1958⟩,⟨(R Z2802 u86 86),Z7747,(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3670⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31402 ok31402)
