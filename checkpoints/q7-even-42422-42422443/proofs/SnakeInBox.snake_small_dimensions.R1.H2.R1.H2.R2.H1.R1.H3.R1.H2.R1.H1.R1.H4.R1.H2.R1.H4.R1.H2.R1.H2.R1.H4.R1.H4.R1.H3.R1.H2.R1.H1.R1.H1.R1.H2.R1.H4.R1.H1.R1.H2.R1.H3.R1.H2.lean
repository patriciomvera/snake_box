import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s28198 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457359) (lf 57349) (lf 57349)) (node (lf 1400995) (lf 1135007169977434136) (lf 1400995) (lf 1400995)) (node (lf 47834057990151) (lf 860280997248581652) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577896691) (lf 882796790993518630) (lf 16577896691) (lf 16577896691))) (node (node (lf 9740061028098481635332) (lf 92369915805712) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15839232140) (lf 9298113862040845713436) (lf 15839232140) (lf 15839232140)) (node (lf 5704818709) (lf 1098983324385181746) (lf 5704818709) (lf 5704818709)) (node (lf 2056315) (lf 108858631045168) (lf 2056315) (lf 2056315))) (node (node (lf 14161436819) (lf 13087752250) (lf 14161436819) (lf 14161436819)) (node (lf 65424633159703) (lf 963865985285799982) (lf 65424633159703) (lf 65424633159703)) (node (lf 12839492372788973043740) (lf 6936642379230459625480) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 2023615)) (node (node (lf 15944730714125) (lf 95665028186128) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150620029098) (lf 136353804124246) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16040911047) (lf 7453313345080875483148) (lf 16040911047) (lf 16040911047)) (lf 3178789))) (node (node (node (lf 1204363) (lf 3473755) (lf 1204363) (lf 1204363)) (node (lf 6715398561535624495238) (lf 7516831768) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 50033081278475) (lf 990873288258060308) (lf 50033081278475) (lf 50033081278475)) (node (lf 8121131093) (lf 9003074048749571244070) (lf 8121131093) (lf 8121131093))) (node (node (lf 13624254603) (lf 138549404860432) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 9150449844055423057960) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269653364932) (lf 990895278490615868) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16846119099) (lf 7231970451485188653106) (lf 16846119099) (lf 16846119099))) (node (node (lf 116558702747794) (lf 1597552) (lf 116558702747794) (lf 116558702747794)) (node (lf 9076653868811560468630) (lf 138550679928886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810593) (lf 7453250292487068925960) (lf 1810593) (lf 1810593)) (lf 3162371)) (node (node (lf 121508719730843) (lf 12885426192) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472891) (lf 1117009263874408532) (lf 139101174472891) (lf 139101174472891)) (node (lf 7449976939) (lf 801722100888240148) (lf 7449976939) (lf 7449976939)) (lf 3457327))) (node (node (node (lf 565253) (lf 3342701) (lf 565253) (lf 565253)) (node (lf 3825541129) (lf 7822203199355556839452) (lf 3825541129) (lf 3825541129)) (node (lf 102158438020456222141603906) (lf 882798991828877354) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147507) (lf 846774590507466800) (lf 8121147507) (lf 8121147507))) (node (node (lf 1171471) (lf 138549404860440) (lf 1171471) (lf 1171471)) (node (lf 7717969971) (lf 7084369475098456277038) (lf 7717969971) (lf 7717969971)) (node (lf 1108003719927611542) (lf 990900776048754758) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304224719085) (lf 882806689014251576) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429905047) (lf 196624) (lf 14429905047) (lf 14429905047)) (node (lf 8120639513) (lf 9298113878533520130106) (lf 8120639513) (lf 8120639513)) (node (lf 1990887) (lf 828737105206640648) (lf 1990887) (lf 1990887)) (lf 3326217)) (node (node (lf 8117414157133615890572) (lf 1135023662652096528) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1581121) (lf 882810539452432392) (lf 1581121) (lf 1581121)) (node (lf 68727060930667) (lf 8707664924895688933396) (lf 68727060930667) (lf 68727060930667)) (lf 3391803))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (node (lf 11745452171) (lf 864776897878818844) (lf 11745452171) (lf 11745452171)) (node (lf 8929206034056095482002) (lf 129755190755376) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 1062950674377408560) (lf 2039929) (lf 2039929))) (node (node (lf 10035244958226898321416) (lf 1134999476013858856) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 7852204083) (lf 864786791201767470) (lf 7852204083) (lf 7852204083)) (node (lf 138003542139083) (lf 1062970465587028060) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056879) (lf 9002956971651933814852) (lf 1056879) (lf 1056879))) (node (node (lf 3959644179) (lf 783718697226534928) (lf 3959644179) (lf 3959644179)) (node (lf 32439015923739) (lf 9150548936441364922432) (lf 32439015923739) (lf 32439015923739)) (node (lf 893029) (lf 7305577262904345001996) (lf 893029) (lf 893029)) (lf 3408153)) (node (node (lf 1269903) (lf 783718697226534936) (lf 1269903) (lf 1269903)) (node (lf 680003) (lf 860278797688422412) (lf 680003) (lf 680003)) (node (lf 16040911023) (lf 882786897804951572) (lf 16040911023) (lf 16040911023)) (lf 3260741)))) (node (node (node (node (lf 155655) (lf 3195219) (lf 155655) (lf 155655)) (node (lf 30239724216359) (lf 954868679756480536) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736550504384708614) (lf 801722103908155412) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577880275) (lf 1062940778772693030) (lf 16577880275) (lf 16577880275))) (node (node (lf 92368171745412) (lf 102265520603152) (lf 92368171745412) (lf 92368171745412)) (node (lf 91276186993368266130636814) (lf 7084333443002902364200) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 64327672045589) (lf 882806688410271800) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615675) (lf 1098989367538040880) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946329107) (lf 12885450816) (lf 1946329107) (lf 1946329107)) (node (lf 93696104730989123407757334) (lf 1135002771931398190) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832853149) (lf 7748299118475156291592) (lf 14832853149) (lf 14832853149)) (lf 8658067577)) (node (node (lf 51131384569877) (lf 12214255632) (lf 51131384569877) (lf 51131384569877)) (node (lf 1548349) (lf 138553095848026) (lf 1548349) (lf 1548349)) (node (lf 15503777959) (lf 891789699013197836) (lf 15503777959) (lf 15503777959)) (lf 3326245))) (node (node (node (lf 1597587) (lf 3277149) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 138546787516440) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175328519691862294538) (lf 1098983322371915796) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 139104664576213) (lf 909820588183650346) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13624369291) (lf 102265520603160) (lf 13624369291) (lf 13624369291)) (node (lf 35737416622097) (lf 117659019165736) (lf 35737416622097) (lf 35737416622097)) (node (lf 1098999269653250196) (lf 909834889686761540) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 68727329235005) (lf 882803390479368242) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1237015) (lf 138551552344142) (lf 1237015) (lf 1237015)) (node (lf 3825655833) (lf 7822284280641524072506) (lf 3825655833) (lf 3825655833)) (node (lf 876645) (lf 882780298319101960) (lf 876645) (lf 876645)) (lf 3227907)) (node (node (lf 103914654638221) (lf 1116998268757737488) (lf 103914654638221) (lf 103914654638221)) (node (lf 16980123837) (lf 630578720997998600) (lf 16980123837) (lf 16980123837)) (node (lf 7181262891) (lf 891794094777827348) (lf 7181262891) (lf 7181262891)) (lf 3244337))) (node (node (node (lf 10000375941) (lf 3457393) (lf 10000375941) (lf 10000375941)) (node (lf 101716168335497) (lf 9297942725255005323292) (lf 101716168335497) (lf 101716168335497)) (node (lf 102158438020456222074355730) (lf 105015306240048) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986798647) (lf 945853783786012720) (lf 7986798647) (lf 7986798647))) (node (node (lf 5301739535) (lf 878304192388087836) (lf 5301739535) (lf 5301739535)) (node (lf 63225878437907) (lf 8043600166933097791534) (lf 63225878437907) (lf 63225878437907)) (node (lf 8120868889) (lf 1062958370959122502) (lf 8120868889) (lf 8120868889)) (node (lf 139104664527069) (lf 9003074058645175894072) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 18143619751945) (lf 136347495104528) (lf 18143619751945) (lf 18143619751945)) (node (lf 66524279021593) (lf 116561118134336) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925315) (lf 9002893888271801679880) (lf 1925315) (lf 1925315)) (lf 3293453)) (node (node (lf 778273) (lf 1135026961187029008) (lf 778273) (lf 778273)) (node (lf 96718788228421268288176160) (lf 909832137216704520) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1639378441600868458) (lf 7748461254658811691028) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3522875))) (node (node (node (lf 13355835527) (lf 3441021) (lf 13355835527) (lf 13355835527)) (node (lf 102816082649227) (lf 116558702215196) (lf 102816082649227) (lf 102816082649227)) (node (lf 7852433491) (lf 828760194346844210) (lf 7852433491) (lf 7852433491)) (node (lf 8121131065) (lf 945859281344233520) (lf 8121131065) (lf 8121131065))) (node (node (lf 1204243) (lf 11678277678) (lf 1204243) (lf 1204243)) (node (lf 7852154901) (lf 864786793483468846) (lf 7852154901) (lf 7852154901)) (node (lf 1126020867820241098) (lf 5460866824533992112136) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1007711) (lf 9003074065242245660740) (lf 1007711) (lf 1007711))) (node (node (lf 6107389979) (lf 954855485616750608) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 9298276011418640646208) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443613413) (lf 7305658327697637818380) (lf 16443613413) (lf 16443613413)) (lf 3375389)) (node (node (lf 855771900466610318) (lf 1116985074618007576) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1728707) (lf 801717705861644300) (lf 1728707) (lf 1728707)) (node (lf 62129722695729) (lf 8707754996888236507156) (lf 62129722695729) (lf 62129722695729)) (lf 3211591)))) (node (node (node (node (lf 1138821) (lf 3342675) (lf 1138821) (lf 1138821)) (node (lf 10847144912192706764806) (lf 1135012667535654936) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1035945575395639430) (lf 882810540257738772) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16309182643) (lf 7231970444888118886438) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033271307) (lf 1597456) (lf 5033271307) (lf 5033271307)) (node (lf 96218744414351) (lf 7084369471799921393704) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510330785941) (lf 101162049855544) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980599027) (lf 120953259130928) (lf 16980599027) (lf 16980599027))) (node (node (lf 1677893637) (lf 107215269527616) (lf 1677893637) (lf 1677893637)) (node (lf 101717107859607) (lf 864791191529979958) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353237) (lf 747672308155727880) (lf 16980353237) (lf 16980353237)) (lf 8658034753)) (node (node (lf 85837127663781805736280076) (lf 1116992771199516688) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094124061) (lf 981901273039798350) (lf 4094124061) (lf 4094124061)) (node (lf 66528037642281) (lf 7231871355800711905300) (lf 66528037642281) (lf 66528037642281)) (lf 3326247))) (node (node (node (lf 1409359877) (lf 3195235) (lf 1409359877) (lf 1409359877)) (node (lf 2751782921) (lf 7822176177757792567324) (lf 2751782921) (lf 2751782921)) (node (lf 119860392116362) (lf 860290894061338662) (lf 119860392116362) (lf 119860392116362)) (node (lf 139104664461525) (lf 7231952432688632627242) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 15944059559947) (lf 548888) (lf 15944059559947) (lf 15944059559947)) (node (lf 62126769446953) (lf 138549740404776) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804116164807) (lf 990899676537126980) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672121417788) (lf 9002902918560800620594) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5838675991) (lf 1135024766928781398) (lf 5838675991) (lf 5838675991)) (node (lf 66524816023607) (lf 12482887738) (lf 66524816023607) (lf 66524816023607)) (node (lf 942187) (lf 1098953083654111240) (lf 942187) (lf 942187)) (lf 3326211)) (node (node (lf 121506572181645) (lf 14362001424) (lf 121506572181645) (lf 121506572181645)) (node (lf 532543) (lf 74771018940424) (lf 532543) (lf 532543)) (node (lf 15906726059) (lf 81370840170516) (lf 15906726059) (lf 15906726059)) (lf 3424565))) (node (node (node (lf 1105927) (lf 3424627) (lf 1105927) (lf 1105927)) (node (lf 101166412513416) (lf 7084387479601361141788) (lf 101166412513416) (lf 101166412513416)) (node (lf 133604958691475) (lf 107756703440944) (lf 133604958691475) (lf 133604958691475)) (node (lf 16712130775) (lf 1098976173398310960) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745222791) (lf 954870333855924252) (lf 11745222791) (lf 11745222791)) (node (lf 133602945163411) (lf 7084387489496965791790) (lf 133602945163411) (lf 133602945163411)) (node (lf 189124053745688) (lf 1062960569982378058) (lf 189124053745688) (lf 189124053745688)) (node (lf 9445872513900345131228) (lf 8707746011679214305340) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 2214797321) (lf 837755296490422288) (lf 2214797321) (lf 2214797321)) (node (lf 136902151184553) (lf 136352327729216) (lf 136902151184553) (lf 136902151184553)) (node (lf 8929278100447367282850) (lf 990866691792273416) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440913)) (node (node (lf 188431) (lf 756690501989793816) (lf 188431) (lf 188431)) (node (lf 869299194305118368) (lf 990866691188293640) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16980484325) (lf 7231970434992514236436) (lf 16980484325) (lf 16980484325)) (lf 3440961))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12684976269) (lf 136349911810076) (lf 12684976269) (lf 12684976269)) (node (lf 51132995624981) (lf 882803389875388466) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905775554745) (lf 1098981670956531760) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10134659219) (lf 107214061568046) (lf 10134659219) (lf 10134659219)) (node (lf 499733) (lf 116559910174766) (lf 499733) (lf 499733)) (node (lf 1126020317460381850) (lf 7231754255613330292744) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2105595) (lf 1098993765584797778) (lf 2105595) (lf 2105595))) (node (node (lf 14698127515) (lf 1134999473395925008) (lf 14698127515) (lf 14698127515)) (node (lf 138001394393267) (lf 16643981390) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892455) (lf 828739301008605196) (lf 1892455) (lf 1892455)) (lf 3490077)) (node (node (lf 4362346525) (lf 11677319192) (lf 4362346525) (lf 4362346525)) (node (lf 1459221259480481796) (lf 909804096918732812) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13577380161132188991536) (lf 8707809040083765051412) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3342663)))) (node (node (node (node (lf 1138823) (lf 3277145) (lf 1138823) (lf 1138823)) (node (lf 100616656707719) (lf 14630469656) (lf 100616656707719) (lf 100616656707719)) (node (lf 1613961) (lf 909808494965243924) (lf 1613961) (lf 1613961)) (node (lf 7852679253) (lf 9002893904764476096550) (lf 7852679253) (lf 7852679253))) (node (node (lf 5033517067) (lf 10939662352) (lf 5033517067) (lf 5033517067)) (node (lf 855780147877691534) (lf 9150422822457658785832) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134705007206597) (lf 882808887433527356) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846315739) (lf 134148204068912) (lf 16846315739) (lf 16846315739))) (node (node (lf 117108525670547) (lf 14362894422) (lf 117108525670547) (lf 117108525670547)) (node (lf 7010591510958326464662) (lf 117659958689846) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778331) (lf 8117315064743311228936) (lf 778331) (lf 778331)) (lf 17249050817)) (node (node (lf 103914386186389) (lf 981886979388424208) (lf 103914386186389) (lf 103914386186389)) (node (lf 8389140541) (lf 981902372551442510) (lf 8389140541) (lf 8389140541)) (node (lf 13282196222757368004648) (lf 6567806583544469602324) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3309867))) (node (node (node (lf 106501) (lf 3211625) (lf 106501) (lf 106501)) (node (lf 57727112241161) (lf 6862972507520915324956) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322920488879339913230) (lf 91266445205542) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1117027414004498644) (lf 7453367404769078444074) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1206980094170578948) (lf 117658683621400) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11216124835161333678120) (lf 9298113868637915480104) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 135254360342726) (lf 1062957271447494724) (lf 135254360342726) (lf 135254360342726)) (node (lf 139105067245789) (lf 9003074055346641010738) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12282159251) (lf 95660598820880) (lf 12282159251) (lf 12282159251)) (node (lf 4362543129) (lf 12483166266) (lf 4362543129) (lf 4362543129)) (node (lf 1990885) (lf 801715507442368520) (lf 1990885) (lf 1990885)) (lf 3211529)) (node (node (lf 8117288054694580748428) (lf 16912449552) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1581247) (lf 801715506838388744) (lf 1581247) (lf 1581247)) (node (lf 16846250155) (lf 6936777493816350752788) (lf 16846250155) (lf 16846250155)) (lf 3473719))) (node (node (node (lf 4764852231) (lf 3424633) (lf 4764852231) (lf 4764852231)) (node (lf 1342130966965370923) (lf 9150422815860589019164) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 8929206034056162730178) (lf 108858027065392) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577781975) (lf 909828284765110320) (lf 16577781975) (lf 16577781975))) (node (node (lf 26939175854089) (lf 11275624488) (lf 26939175854089) (lf 26939175854089)) (node (lf 1089971177395601554) (lf 837765195719196718) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 104576584825608357357895706) (lf 115461539561554) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9335178535360133824700) (lf 9003002003250161090620) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1946378259) (lf 981870486713761808) (lf 1946378259) (lf 1946378259)) (node (lf 136351858475176) (lf 954868681635692608) (lf 136351858475176) (lf 136351858475176)) (node (lf 7047258181) (lf 6124985642184786214924) (lf 7047258181) (lf 7047258181)) (lf 3195157)) (node (node (lf 1319063) (lf 85767141687320) (lf 1319063) (lf 1319063)) (node (lf 1153027620231119008) (lf 1062924286098661384) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7584210991) (lf 9002857866071852417044) (lf 7584210991) (lf 7584210991)) (lf 3547567))) (node (node (node (lf 22541129293829) (lf 3506559) (lf 22541129293829) (lf 22541129293829)) (node (lf 12617859212) (lf 1116978477548552220) (lf 12617859212) (lf 12617859212)) (node (lf 6241820741) (lf 990896933328093234) (lf 6241820741) (lf 6241820741)) (node (lf 1153058410315284664) (lf 990899676335603760) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013723795) (lf 107214598160438) (lf 12013723795) (lf 12013723795)) (node (lf 11363716799950966112276) (lf 136351119769646) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 68725718605853) (lf 6124985639985762959368) (lf 68725718605853) (lf 68725718605853)) (lf 2056439)) (node (node (lf 14698111115) (lf 11677319184) (lf 14698111115) (lf 14698111115)) (node (lf 102816351084699) (lf 14227996756) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047274535) (lf 1062926485121531916) (lf 7047274535) (lf 7047274535)) (lf 3440927)) (node (node (lf 12953329821) (lf 864791188308672536) (lf 12953329821) (lf 12953329821)) (node (lf 14295801989) (lf 1062926485121916940) (lf 14295801989) (lf 14295801989)) (node (lf 7986896979) (lf 9003074038853966594068) (lf 7986896979) (lf 7986896979)) (lf 3293515))))) (node (node (node (node (node (lf 90117) (lf 3490127) (lf 90117) (lf 90117)) (node (lf 1466531) (lf 12482723864) (lf 1466531) (lf 1466531)) (node (lf 12027736550504854511682) (lf 105013292957716) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846332147) (lf 945847186716229670) (lf 16846332147) (lf 16846332147))) (node (node (lf 9740061028098951421956) (lf 95668450738192) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1433647) (lf 981870488190664732) (lf 1433647) (lf 1433647)) (node (lf 7852433429) (lf 860290895269298232) (lf 7852433429) (lf 7852433429)) (node (lf 8389615731) (lf 1062958370958917680) (lf 8389615731) (lf 8389615731))) (node (node (lf 7748434236364146507923) (lf 1116994973108994106) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 9298122879135705120814) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1567320846287667228) (lf 7231790284410349322248) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 1958079)) (node (node (lf 33537051025429) (lf 1116988373152940048) (lf 33537051025429) (lf 33537051025429)) (node (lf 9224227824150620029082) (lf 138552827412566) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040911015) (lf 9002839847275296391180) (lf 16040911015) (lf 16040911015)) (lf 3195173))) (node (node (node (lf 1335435) (lf 3490139) (lf 1335435) (lf 1335435)) (node (lf 8486322024707362447522) (lf 138546787237912) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12175328519692063694914) (lf 105013293416468) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8389566549) (lf 828755793683021866) (lf 8389566549) (lf 8389566549))) (node (node (lf 11476787339) (lf 107212852920344) (lf 11476787339) (lf 11476787339)) (node (lf 35737416622121) (lf 9298023796645367906344) (lf 35737416622121) (lf 35737416622121)) (node (lf 990909030104334484) (lf 1062952873400983612) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298289549712696230074) (lf 8117414167024857743410) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 116558232961156) (lf 16644595832) (lf 116558232961156) (lf 116558232961156)) (node (lf 1515577) (lf 1116992771199991862) (lf 1515577) (lf 1515577)) (node (lf 2105505) (lf 801715503818473480) (lf 2105505) (lf 2105505)) (lf 3187075)) (node (node (lf 88521223348365) (lf 954868679756480528) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685107357) (lf 1135023662652325972) (lf 12685107357) (lf 12685107357)) (node (lf 8255283307) (lf 828743699055116308) (lf 8255283307) (lf 8255283307)) (lf 3506479))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (node (lf 7046897705) (lf 8043564128240474112028) (lf 7046897705) (lf 7046897705)) (node (lf 102157552558725185994768402) (lf 891806191083634730) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147447) (lf 882803388063301680) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140973579) (lf 138551552344088) (lf 1140973579) (lf 1140973579)) (node (lf 3959840787) (lf 100067235512366) (lf 3959840787) (lf 3959840787)) (node (lf 8120885333) (lf 108864469794886) (lf 8120885333) (lf 8120885333)) (node (lf 141304224719037) (lf 9002893914660080746552) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 963870385950048390) (lf 5234688016) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953443865) (lf 981886980865081402) (lf 35737953443865) (lf 35737953443865)) (node (lf 1892547) (lf 9002839845076273135624) (lf 1892547) (lf 1892547)) (lf 3178765)) (node (node (lf 270363) (lf 117655261069328) (lf 270363) (lf 270363)) (node (lf 96716463925156082222497824) (lf 882780300131205128) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 68727060930661) (lf 9002812830075578630164) (lf 68727060930661) (lf 68727060930661)) (lf 3440955))) (node (node (node (lf 10134560903) (lf 3375485) (lf 10134560903) (lf 10134560903)) (node (lf 15772016811) (lf 9150449837458353291292) (lf 15772016811) (lf 15772016811)) (node (lf 1744981) (lf 134153237332016) (lf 1744981) (lf 1744981)) (node (lf 66528440393833) (lf 1098979471933243440) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10035244966473436872716) (lf 1135014319756378152) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 499763) (lf 7822284274044454305838) (lf 499763) (lf 499763)) (node (lf 121510733373595) (lf 129749620686943) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056863) (lf 9003002007648207601732) (lf 1056863) (lf 1056863))) (node (node (lf 6107127827) (lf 837761893560287248) (lf 6107127827) (lf 6107127827)) (node (lf 67623924949035) (lf 981890279399964736) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852564549) (lf 7748299120674179547148) (lf 7852564549) (lf 7852564549)) (lf 3424537)) (node (node (lf 1237135) (lf 864783491727163416) (lf 1237135) (lf 1237135)) (node (lf 1614019) (lf 765688908842614796) (lf 1614019) (lf 1614019)) (node (lf 131407344877742) (lf 8707745989688981749780) (lf 131407344877742) (lf 131407344877742)) (lf 3293509)))) (node (node (node (node (lf 155659) (lf 3227987) (lf 155659) (lf 155659)) (node (lf 30239724199943) (lf 963875879145439256) (lf 30239724199943) (lf 30239724199943)) (node (lf 98531217821735768159698950) (lf 860288693830090772) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577880243) (lf 1098969576328527910) (lf 16577880243) (lf 16577880243))) (node (node (lf 1138699) (lf 105564055535632) (lf 1138699) (lf 1138699)) (node (lf 91277957943850287122169870) (lf 95668786282536) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327135043605) (lf 891817741928415288) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255332443) (lf 990907372917112880) (lf 8255332443) (lf 8255332443))) (node (node (lf 46731190509587) (lf 13087801408) (lf 46731190509587) (lf 46731190509587)) (node (lf 101717107957927) (lf 9298276001523035996206) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053766869) (lf 666607518621007880) (lf 139103053766869) (lf 139103053766869)) (lf 8658067569)) (node (node (lf 51131384569869) (lf 954863182198259728) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362575931) (lf 16643981424) (lf 4362575931) (lf 4362575931)) (node (lf 1108016365720617126) (lf 9002920912068589207564) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3162407))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 1135043453861691416) (lf 1384489) (lf 1384489)) (node (lf 99740291233317385788735498) (lf 860280998456541222) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104933028069) (lf 93465468076074) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13624500363) (lf 107214866432024) (lf 13624500363) (lf 13624500363)) (node (lf 62126769446959) (lf 119858042454056) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 909834883244310596) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658419804) (lf 8707746006181656166450) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1677910035) (lf 963886881576763476) (lf 1677910035) (lf 1677910035)) (node (lf 8120639543) (lf 864793390553235514) (lf 8120639543) (lf 8120639543)) (node (lf 942181) (lf 990866690986606600) (lf 942181) (lf 942181)) (lf 3285391)) (node (node (lf 121506840682637) (lf 1135012667535654928) (lf 121506840682637) (lf 121506840682637)) (node (lf 139101174472861) (lf 860268901815189512) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040960235) (lf 909808493555744788) (lf 16040960235) (lf 16040960235)) (lf 3162419))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (node (lf 101166412513416) (lf 100066027552796) (lf 101166412513416) (lf 101166412513416)) (node (lf 120410953392339) (lf 101159298072624) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986667575) (lf 990889780730806320) (lf 7986667575) (lf 7986667575))) (node (node (lf 3154239499) (lf 10940022812) (lf 3154239499) (lf 3154239499)) (node (lf 11289920815357227327506) (lf 819750797209681966) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 189124053745748) (lf 1098987173548294214) (lf 189124053745748) (lf 189124053745748)) (node (lf 139104664527037) (lf 7305793462074738245692) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 31337759285257) (lf 138546786795536) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719529) (lf 117660629778496) (lf 106115288719529) (lf 106115288719529)) (node (lf 1925283) (lf 9002902895471056437256) (lf 1925283) (lf 1925283)) (lf 3326221)) (node (node (lf 221207) (lf 136347495825424) (lf 221207) (lf 221207)) (node (lf 96718788228421268019740704) (lf 909801897895477256) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1639378441399517284) (lf 828743702276407316) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3350935))) (node (node (node (lf 11208417415) (lf 3506557) (lf 11208417415) (lf 11208417415)) (node (lf 129204361715851) (lf 117658213859356) (lf 129204361715851) (lf 129204361715851)) (node (lf 5704933397) (lf 860290894866645042) (lf 5704933397) (lf 5704933397)) (node (lf 8658034793) (lf 990895278289027120) (lf 8658034793) (lf 8658034793))) (node (node (lf 5570207763) (lf 11677491246) (lf 5570207763) (lf 5570207763)) (node (lf 499769) (lf 9150449847353957941294) (lf 499769) (lf 499769)) (node (lf 990912328639266970) (lf 6124949611188743929864) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 974959) (lf 9002956972751445442630) (lf 974959) (lf 974959))) (node (node (lf 10537361555) (lf 963862685005709328) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550600218) (lf 14227767374) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15906676933) (lf 7748380185467472363532) (lf 15906676933) (lf 15906676933)) (lf 3391773)) (node (node (lf 1318945) (lf 819750793317302296) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 882810539720867852) (lf 1613893) (lf 1613893)) (node (lf 13577312605488510992432) (lf 9002902902068126203924) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3227975)))) (node (node (node (node (lf 1204357) (lf 3178841) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 639000) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630405) (lf 882786897200971796) (lf 1630405) (lf 1630405)) (node (lf 9224480056519836713138) (lf 846767996390572070) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2885804043) (lf 10939383824) (lf 2885804043) (lf 2885804043)) (node (lf 131403384971431) (lf 100066832859176) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470319301) (lf 1062954527768805432) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980599019) (lf 1062970465587003440) (lf 16980599019) (lf 16980599019))) (node (node (lf 5704458261) (lf 1597518) (lf 5704458261) (lf 5704458261)) (node (lf 135802102669479) (lf 9150449851752004452406) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832803997) (lf 6789149491433807593480) (lf 14832803997) (lf 14832803997)) (lf 8657969217)) (node (node (lf 85837127663780156267462668) (lf 1135007169977434128) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107771) (lf 116555749425230) (lf 8389107771) (lf 8389107771)) (node (lf 13282196226605860044900) (lf 747678908983590932) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3162411))) (node (node (node (lf 73733) (lf 3309923) (lf 73733) (lf 73733)) (node (lf 7046766631) (lf 9150341751067296202780) (lf 7046766631) (lf 7046766631)) (node (lf 128656485138570) (lf 882796792805621798) (lf 128656485138570) (lf 128656485138570)) (node (lf 9298276040563618513108) (lf 7305739408983605051434) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 15944059559941) (lf 1597464) (lf 15944059559941) (lf 15944059559941)) (node (lf 62125695639569) (lf 954855485617061928) (lf 62125695639569) (lf 62125695639569)) (node (lf 118211661586583) (lf 107764958167108) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852565098911132447113276) (lf 9002956961756329164850) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3691175955) (lf 1135043458626453624) (lf 3691175955) (lf 3691175955)) (node (lf 31339772715033) (lf 116560715481146) (lf 31339772715033) (lf 31339772715033)) (node (lf 13060808272824844976194) (lf 6936777487219280986120) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3350935)) (node (node (lf 121508719730837) (lf 14630469648) (lf 121508719730837) (lf 121508719730837)) (node (lf 516155) (lf 105012487651336) (lf 516155) (lf 516155)) (node (lf 16040943819) (lf 1062930883168043028) (lf 16040943819) (lf 16040943819)) (lf 3359031))) (node (node (node (lf 1543577607) (lf 3539315) (lf 1543577607) (lf 1543577607)) (node (lf 101166412513416) (lf 102265050841116) (lf 101166412513416) (lf 101166412513416)) (node (lf 120410953375891) (lf 107764957872176) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130743) (lf 846777889042399280) (lf 16712130743) (lf 16712130743))) (node (node (lf 95667109314694) (lf 963877533110681628) (lf 95667109314694) (lf 95667109314694)) (node (lf 133603213598867) (lf 102266258800686) (lf 133603213598867) (lf 133603213598867)) (node (lf 1794139) (lf 1098989372571549770) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345131196) (lf 9002893916859104002108) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3825410057) (lf 864776894657298448) (lf 3825410057) (lf 3825410057)) (node (lf 105565532897448) (lf 138551351017536) (lf 105565532897448) (lf 105565532897448)) (node (lf 1876069) (lf 1062924286098735112) (lf 1876069) (lf 1876069)) (lf 3457297)) (node (node (lf 778263) (lf 783712100156669976) (lf 778263) (lf 778263)) (node (lf 1153027620231151800) (lf 105012488110088) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 138554371817700) (lf 7305757411287486660628) (lf 138554371817700) (lf 138554371817700)) (lf 3473729))) (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (node (lf 15906349227) (lf 138548935098396) (lf 15906349227) (lf 15906349227)) (node (lf 64327135158341) (lf 891817741525762098) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303956283577) (lf 891820483057057840) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10403094675) (lf 1135002771931029550) (lf 10403094675) (lf 10403094675)) (node (lf 958525) (lf 117659421818926) (lf 958525) (lf 958525)) (node (lf 1810525) (lf 7305541231908302716936) (lf 1810525) (lf 1810525)) (node (lf 2105591) (lf 9003074072938827055186) (lf 2105591) (lf 2105591))) (node (node (lf 12550627475) (lf 819750793317302288) (lf 12550627475) (lf 12550627475)) (node (lf 103916399583387) (lf 16912449614) (lf 103916399583387) (lf 103916399583387)) (node (lf 7449944167) (lf 846753699786522636) (lf 7449944167) (lf 7449944167)) (lf 3522845)) (node (node (lf 2214797329) (lf 95665028186136) (lf 2214797329) (lf 2214797329)) (node (lf 11953940565910645915652) (lf 945832893937762316) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990771) (lf 9002956945263654748180) (lf 1990771) (lf 1990771)) (lf 3162443)))) (node (node (node (node (lf 1204359) (lf 3293529) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 917528) (lf 127005875314855) (lf 127005875314855)) (node (lf 13289160840) (lf 945860935041040404) (lf 13289160840) (lf 13289160840)) (node (lf 68727597867109) (lf 990883184466690086) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9597722763) (lf 13087146000) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260774) (lf 105564391079976) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510330671253) (lf 891816086688284732) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315707) (lf 1099008059235991600) (lf 16846315707) (lf 16846315707))) (node (node (lf 117108525670533) (lf 14631067738) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 119858981978166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 747672311913824264) (lf 778327) (lf 778327)) (lf 2105593)) (node (node (lf 121506572230805) (lf 102262098051088) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311901) (lf 138546787516494) (lf 68723839311901) (lf 68723839311901)) (node (lf 13282196226605860044840) (lf 6789167512429386874900) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3326251))) (node (node (node (lf 4630618117) (lf 3309929) (lf 4630618117) (lf 4630618117)) (node (lf 3825606697) (lf 7084333436405832597532) (lf 3825606697) (lf 3825606697)) (node (lf 1728595) (lf 1098983323579875366) (lf 1728595) (lf 1728595)) (node (lf 1135041812513980628) (lf 7453376411968333201450) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10537246859) (lf 117660831105048) (lf 10537246859) (lf 10537246859)) (node (lf 1466419) (lf 1116985074618597416) (lf 1466419) (lf 1466419)) (node (lf 118211594469526) (lf 1098986074036666436) (lf 118211594469526) (lf 118211594469526)) (node (lf 139105067245757) (lf 846777891995222072) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14429642899) (lf 100059182202896) (lf 14429642899) (lf 14429642899)) (node (lf 8120705081) (lf 136351925076026) (lf 8120705081) (lf 8120705081)) (node (lf 1876163) (lf 8707664918298619166728) (lf 1876163) (lf 1876163)) (lf 3227913)) (node (node (lf 8117414157133615939732) (lf 963886874261880848) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564859) (lf 860288693024784392) (lf 1564859) (lf 1564859)) (node (lf 15772246187) (lf 7231925398996240449556) (lf 15772246187) (lf 15772246187)) (lf 3506487))) (node (node (node (lf 4764917767) (lf 3449251) (lf 4764917767) (lf 4764917767)) (node (lf 1342130966160039946) (lf 9297996768450533867548) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 8043744303020015894674) (lf 111063492804656) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781943) (lf 945857082320945200) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143082815497) (lf 11274838056) (lf 18143082815497) (lf 18143082815497)) (node (lf 1089973376418857106) (lf 9150422825756193669166) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510733439179) (lf 115455701016658) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872510601273245884) (lf 1098981670956892220) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1946378251) (lf 85769423388688) (lf 1946378251) (lf 1946378251)) (node (lf 136352328261800) (lf 9150539929242110165056) (lf 136352328261800) (lf 136352328261800)) (node (lf 860261) (lf 666609713886167052) (lf 860261) (lf 860261)) (lf 3227925)) (node (node (lf 1319055) (lf 954848888546885656) (lf 1319055) (lf 1319055)) (node (lf 565315) (lf 1098983321566609416) (lf 565315) (lf 565315)) (node (lf 7449927727) (lf 7305793440084505690132) (lf 7449927727) (lf 7449927727)) (lf 3178821))) (node (node (node (lf 22541666230281) (lf 3539327) (lf 22541666230281) (lf 22541666230281)) (node (lf 15839232170) (lf 7896161312436369653788) (lf 15839232170) (lf 15839232170)) (node (lf 7852499029) (lf 105015306682418) (lf 7852499029) (lf 7852499029)) (node (lf 136905708437688) (lf 107759119401008) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14161207443) (lf 963877534855512118) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 138550143057966) (lf 1499191) (lf 1499191)) (node (lf 68725718556701) (lf 666607514862911496) (lf 68725718556701) (lf 68725718556701)) (lf 2056431)) (node (node (lf 14698373275) (lf 954858784151683088) (lf 14698373275) (lf 14698373275)) (node (lf 138001260109995) (lf 136353669906516) (lf 138001260109995) (lf 138001260109995)) (node (lf 7986798663) (lf 1098955282677366796) (lf 7986798663) (lf 7986798663)) (lf 3473695)) (node (node (lf 1319069) (lf 12214255640) (lf 1319069) (lf 1319069)) (node (lf 1026937276495052932) (lf 1098983321835044876) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8255332403) (lf 7231889380094826070054) (lf 8255332403) (lf 8255332403)) (lf 3342667))))) (node (node (node (node (node (lf 155653) (lf 3539279) (lf 155653) (lf 155653)) (node (lf 160535408869380) (lf 102262098051096) (lf 160535408869380) (lf 160535408869380)) (node (lf 12027664488512300269574) (lf 81370236190740) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16443662547) (lf 990883183661023270) (lf 16443662547) (lf 16443662547))) (node (node (lf 11342520455) (lf 107214061027344) (lf 11342520455) (lf 11342520455)) (node (lf 26941189349415) (lf 1116978477548830748) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327672045637) (lf 846777891391242296) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615723) (lf 1098987168514752560) (lf 8389615723) (lf 8389615723))) (node (node (lf 1220629) (lf 1135014320964337722) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 981880383795314734) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832853205) (lf 7305577260705321746440) (lf 14832853205) (lf 14832853205)) (lf 1153058960071049406)) (node (node (lf 33537050976269) (lf 1135002771930857488) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150619963546) (lf 14630649946) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16577781959) (lf 9002857861673805905932) (lf 16577781959) (lf 16577781959)) (lf 3227941))) (node (node (node (lf 1597579) (lf 3178845) (lf 1597579) (lf 1597579)) (node (lf 8486285992611741450374) (lf 1117009263874179096) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12175256455500754599946) (lf 81370840555540) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104933028083) (lf 882798990016774186) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624270987) (lf 100066497314840) (lf 13624270987) (lf 13624270987)) (node (lf 26941189333009) (lf 11274928168) (lf 26941189333009) (lf 26941189333009)) (node (lf 1098999269653364884) (lf 891820491177246788) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2072701) (lf 8707709977384637136946) (lf 2072701) (lf 2072701))) (node (node (lf 954848892909928580) (lf 16912769148) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362543159) (lf 9298276005921082507318) (lf 4362543159) (lf 4362543159)) (node (lf 17181671584) (lf 828737101985349640) (lf 17181671584) (lf 17181671584)) (lf 3195139)) (node (node (lf 103914654638229) (lf 963875879145439248) (lf 103914654638229) (lf 103914654638229)) (node (lf 16980091067) (lf 1135043453861691504) (lf 16980091067) (lf 16980091067)) (node (lf 7315742795) (lf 846758097833033748) (lf 7315742795) (lf 7315742795)) (lf 3522863))) (node (node (node (lf 10000343173) (lf 3375473) (lf 10000343173) (lf 10000343173)) (node (lf 7046766601) (lf 783712104586002460) (lf 7046766601) (lf 7046766601)) (node (lf 102158438002440724053245970) (lf 1062942977796333610) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896983) (lf 891810587452260400) (lf 7986896983) (lf 7986896983))) (node (node (lf 1140973575) (lf 878294296783290396) (lf 1140973575) (lf 1140973575)) (node (lf 7718002739) (lf 7822239238048180518958) (lf 7718002739) (lf 7718002739)) (node (lf 5839167513) (lf 108858631249990) (lf 5839167513) (lf 5839167513)) (node (lf 141304224653533) (lf 9002956965054864048184) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 13745439023113) (lf 116553869885456) (lf 13745439023113) (lf 13745439023113)) (node (lf 66524816023593) (lf 1135009369001164858) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892515) (lf 846751503716155400) (lf 1892515) (lf 1892515)) (lf 3195149)) (node (node (lf 270359) (lf 1135024762163740688) (lf 270359) (lf 270359)) (node (lf 96718788228421268288241712) (lf 891817738707189768) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13429788193594314408036) (lf 6936804515414115024916) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3473723))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (node (lf 12550758539) (lf 9298023790048298139676) (lf 12550758539) (lf 12550758539)) (node (lf 6241820755) (lf 134148203995184) (lf 6241820755) (lf 6241820755)) (node (lf 8121147497) (lf 882808885621522480) (lf 8121147497) (lf 8121147497))) (node (node (lf 10035244966473436872712) (lf 864786796906020910) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 417813) (lf 7896071250339426730030) (lf 417813) (lf 417813)) (node (lf 138003542139035) (lf 134153237332072) (lf 138003542139035) (lf 138003542139035)) (node (lf 1007735) (lf 1062957271447568452) (lf 1007735) (lf 1007735))) (node (node (lf 3959644171) (lf 864783491727163408) (lf 3959644171) (lf 3959644171)) (node (lf 94902964506261946789871642) (lf 1116998268758130752) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 958565) (lf 8707529812508821061644) (lf 958565) (lf 958565)) (lf 3473689)) (node (node (lf 1564823) (lf 11274616856) (lf 1564823) (lf 1564823)) (node (lf 1630403) (lf 105012756086796) (lf 1630403) (lf 1630403)) (node (lf 62129856946281) (lf 9002893894868871446548) (lf 62129856946281) (lf 62129856946281)) (lf 3342661)))) (node (node (node (node (lf 9518817189505810874372) (lf 3277139) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 56628540203047) (lf 105560632983576) (lf 56628540203047) (lf 56628540203047)) (node (lf 15503909063) (lf 828743701672427540) (lf 15503909063) (lf 15503909063)) (node (lf 16846315731) (lf 7231925408891845099558) (lf 16846315731) (lf 16846315731))) (node (node (lf 1812045835) (lf 107215269134352) (lf 1812045835) (lf 1812045835)) (node (lf 91277957943850287122137102) (lf 783718701655769128) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510330785989) (lf 945860937456959544) (lf 121510330785989) (lf 121510330785989)) (node (lf 8255332411) (lf 1062964968028782640) (lf 8255332411) (lf 8255332411))) (node (node (lf 1946361877) (lf 105564055928896) (lf 1946361877) (lf 1946361877)) (node (lf 101717107957911) (lf 102266795671606) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733455517) (lf 8707529810309797806088) (lf 121510733455517) (lf 121510733455517)) (lf 8658067521)) (node (node (lf 85835946946058649289785356) (lf 981884780365135888) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 35738222026781) (lf 16912449648) (lf 35738222026781) (lf 35738222026781)) (node (lf 66528037642343) (lf 9003074034455920082956) (lf 66528037642343) (lf 66528037642343)) (lf 3211559))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 3288670247) (lf 7084306414808068325404) (lf 3288670247) (lf 3288670247)) (node (lf 129207314768011) (lf 860285396503117862) (lf 129207314768011) (lf 129207314768011)) (node (lf 139104933028053) (lf 1062942977795948586) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7453250302387237781643) (lf 105564055535640) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688721) (lf 11275206696) (lf 62125695688721) (lf 62125695688721)) (node (lf 5839151175) (lf 945863686705791044) (lf 5839151175) (lf 5839151175)) (node (lf 114852675792889672658419772) (lf 9002893911361545863218) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1677910023) (lf 1117009268907638868) (lf 1677910023) (lf 1677910023)) (node (lf 35737953558569) (lf 9150449853951027707962) (lf 35737953558569) (lf 35737953558569)) (node (lf 876647) (lf 74773770403848) (lf 876647) (lf 876647)) (lf 3293443)) (node (node (lf 121508719763613) (lf 638992) (lf 121508719763613) (lf 121508719763613)) (node (lf 16980091037) (lf 666607518017028104) (lf 16980091037) (lf 16980091037)) (node (lf 16846266603) (lf 945837291111579668) (lf 16846266603) (lf 16846266603)) (lf 3375413))) (node (node (node (lf 13221666949) (lf 3506545) (lf 13221666949) (lf 13221666949)) (node (lf 12349415590) (lf 819740901605031964) (lf 12349415590) (lf 12349415590)) (node (lf 133605092925651) (lf 105015708942384) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712130803) (lf 97863514603568) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301985295) (lf 10469531676) (lf 5301985295) (lf 5301985295)) (node (lf 102816619585683) (lf 9150404811357684154414) (lf 102816619585683) (lf 102816619585683)) (node (lf 189121772027928) (lf 990902975072010314) (lf 189121772027928) (lf 189121772027928)) (node (lf 139104664395965) (lf 7748515319844572790844) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1677893641) (lf 783712100156669968) (lf 1677893641) (lf 1677893641)) (node (lf 136902151184567) (lf 119859653066816) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990851) (lf 9002920909869565952008) (lf 1990851) (lf 1990851)) (lf 3375377)) (node (node (lf 221199) (lf 138546787516432) (lf 221199) (lf 221199)) (node (lf 106115557171361) (lf 945860934235734024) (lf 106115557171361) (lf 106115557171361)) (node (lf 1639378441600868452) (lf 8707691946493453205524) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3375425))) (node (node (node (lf 13355901063) (lf 3539325) (lf 13355901063) (lf 13355901063)) (node (lf 129205167022219) (lf 119857237147676) (lf 129205167022219) (lf 129205167022219)) (node (lf 51132995625029) (lf 846774592856358962) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121032761) (lf 103361072824368) (lf 8121032761) (lf 8121032761))) (node (node (lf 5570256915) (lf 13087653934) (lf 5570256915) (lf 5570256915)) (node (lf 466965) (lf 9298023799943902789678) (lf 466965) (lf 466965)) (node (lf 1126020867820241050) (lf 630578717843881992) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 974943) (lf 9003074066341757288518) (lf 974943) (lf 974943))) (node (node (lf 10537361547) (lf 92366493253648) (lf 10537361547) (lf 10537361547)) (node (lf 103916399648939) (lf 14362001486) (lf 103916399648939) (lf 103916399648939)) (node (lf 16443547845) (lf 747674510937079820) (lf 16443547845) (lf 16443547845)) (lf 3440925)) (node (node (lf 2214830105) (lf 837765192095219736) (lf 2214830105) (lf 2214830105)) (node (lf 1459221260487139394) (lf 882782499154460684) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 13577380161132323242032) (lf 8117513229723985657876) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3260743)))) (node (node (node (node (lf 1335429) (lf 3211609) (lf 1335429) (lf 1335429)) (node (lf 96218610196615) (lf 14227767320) (lf 96218610196615) (lf 96218610196615)) (node (lf 13356277897) (lf 891817739512496148) (lf 13356277897) (lf 13356277897)) (node (lf 2007157) (lf 9002857875967457067046) (lf 2007157) (lf 2007157))) (node (node (lf 2885902347) (lf 117658683621392) (lf 2885902347) (lf 2885902347)) (node (lf 131403384971407) (lf 9150404808059149271080) (lf 131403384971407) (lf 131403384971407)) (node (lf 117112149942421) (lf 1098983324787834936) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980599003) (lf 1098999263142838320) (lf 16980599003) (lf 16980599003))) (node (node (lf 5704491029) (lf 14227767363) (lf 5704491029) (lf 5704491029)) (node (lf 100617327796375) (lf 12214452278) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353181) (lf 6936723444023752441864) (lf 16980353181) (lf 16980353181)) (lf 17249050873)) (node (node (lf 85837127663781805736230924) (lf 12482723856) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860061) (lf 1117009263874179150) (lf 68723570860061) (lf 68723570860061)) (node (lf 108807751488355205487820840) (lf 9002758786880050085908) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3195179))) (node (node (node (lf 4630585349) (lf 3342691) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663433) (lf 9297915703657241051164) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053962173196812426) (lf 909832139229970470) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1135043461982863588) (lf 828755796904312874) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9887580933094851559428) (lf 13086867480) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 62126769446929) (lf 954855487496159272) (lf 62126769446929) (lf 62126769446929)) (node (lf 135804116164759) (lf 107759119622212) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852675792886373586534460) (lf 9003001997752602951730) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3691175943) (lf 85763786211344) (lf 3691175943) (lf 3691175943)) (node (lf 66524279136281) (lf 117660227125306) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892581) (lf 7305712368694143107080) (lf 1892581) (lf 1892581)) (lf 3457287)) (node (node (lf 121508719730829) (lf 917520) (lf 121508719730829) (lf 121508719730829)) (node (lf 516151) (lf 74773166424072) (lf 516151) (lf 516151)) (node (lf 16040943787) (lf 1098959680723877908) (lf 16040943787) (lf 16040943787)) (lf 3408183))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (node (lf 12349415560) (lf 7822257242551085383708) (lf 12349415560) (lf 12349415560)) (node (lf 133605092909203) (lf 107758515421232) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880279) (lf 882806686598234160) (lf 16577880279) (lf 16577880279))) (node (node (lf 9346855575561) (lf 1116999920441557020) (lf 9346855575561) (lf 9346855575561)) (node (lf 837769598262853778) (lf 7822257252446690033710) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51133398278219) (lf 990907379560972370) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513900345000124) (lf 9002902924058358759484) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 84626873552489231146975240) (lf 10469212176) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1116998273120780456) (lf 105560633098304) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 7315726437) (lf 1098953083654569992) (lf 7315726437) (lf 7315726437)) (lf 3490065)) (node (node (lf 86441664369572614215221262) (lf 864776894657298456) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 9445602264933595545760) (lf 74773770788872) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1957999) (lf 846758100785922068) (lf 1957999) (lf 1957999)) (lf 3506497))) (node (node (node (lf 13745036271623) (lf 3441023) (lf 13745036271623) (lf 13745036271623)) (node (lf 15906201741) (lf 954848888547295260) (lf 15906201741) (lf 15906201741)) (node (lf 46734814781461) (lf 891810589130145842) (lf 46734814781461) (lf 46734814781461)) (node (lf 140754200477940) (lf 909834881834975280) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 12013707411) (lf 878304194132918326) (lf 12013707411) (lf 12013707411)) (node (lf 7852236821) (lf 119858445107246) (lf 7852236821) (lf 7852236821)) (node (lf 68725718605909) (lf 7748263089678137262088) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105583) (lf 1099008059235991656) (lf 2105583) (lf 2105583))) (node (node (lf 14698111123) (lf 837765192095219728) (lf 14698111123) (lf 14698111123)) (node (lf 138001394393259) (lf 117661971955796) (lf 138001394393259) (lf 138001394393259)) (node (lf 7986815079) (lf 882782497342357516) (lf 7986815079) (lf 7986815079)) (lf 3359007)) (node (node (lf 4362346521) (lf 1116988373152940056) (lf 4362346521) (lf 4362346521)) (node (lf 11953940565910645915652) (lf 990868890211549196) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852679251) (lf 9003001981259928535060) (lf 7852679251) (lf 7852679251)) (lf 3195211)))) (node (node (node (node (lf 1335431) (lf 3359067) (lf 1335431) (lf 1335431)) (node (lf 100617059360903) (lf 16643981336) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 945837291984273428) (lf 1663051) (lf 1663051)) (node (lf 68727597867093) (lf 1062940778773151782) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10403029131) (lf 136350381572112) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176664260750) (lf 7822284270745919422504) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134705007206549) (lf 945860937725395004) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846250203) (lf 6936804531906789441586) (lf 16846250203) (lf 16846250203))) (node (node (lf 85771907383428) (lf 14631329882) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651925142) (lf 12214730806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778319) (lf 9002758780282980319240) (lf 778319) (lf 778319)) (lf 17249018049)) (node (node (lf 103914386186381) (lf 1116994970222805008) (lf 103914386186381) (lf 103914386186381)) (node (lf 8389107741) (lf 1135043453861691470) (lf 8389107741) (lf 8389107741)) (node (lf 13282196226605860028456) (lf 7453250299084138692628) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3359023))) (node (node (node (lf 172037) (lf 3178861) (lf 172037) (lf 172037)) (node (lf 3288670217) (lf 95667980976156) (lf 3288670217) (lf 3288670217)) (node (lf 63228026216531) (lf 860285396771553322) (lf 63228026216531) (lf 63228026216531)) (node (lf 1135043461982748884) (lf 7748542331546732412970) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10537246853) (lf 136350381572120) (lf 10537246853) (lf 10537246853)) (node (lf 3959873587) (lf 9298275998224501112872) (lf 3959873587) (lf 3959873587)) (node (lf 135254360342678) (lf 909835982755938374) (lf 135254360342678) (lf 135254360342678)) (node (lf 139105067180253) (lf 9002857885863061717048) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12282159239) (lf 102258473893904) (lf 12282159239) (lf 12282159239)) (node (lf 3825541145) (lf 138550948364346) (lf 3825541145) (lf 3825541145)) (node (lf 1876131) (lf 9002812823478508863496) (lf 1876131) (lf 1876131)) (lf 3260681)) (node (node (lf 8117414157133615939724) (lf 116555749425168) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564855) (lf 860290892048072712) (lf 1564855) (lf 1564855)) (node (lf 9224444023324234301610) (lf 7305712375291212873748) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3522871))) (node (node (node (lf 4765048839) (lf 3506553) (lf 4765048839) (lf 4765048839)) (node (lf 1342130966965346314) (lf 105563585773596) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 8929188018558074372242) (lf 115461539381296) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577650871) (lf 990893079265738800) (lf 16577650871) (lf 16577650871))) (node (node (lf 26939175837705) (lf 963877533915988008) (lf 26939175837705) (lf 26939175837705)) (node (lf 8929061901273685835922) (lf 9297996778346138517550) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139091) (lf 1098993770618060882) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056891) (lf 8117513256112264724548) (lf 1056891) (lf 1056891))) (node (node (lf 3959660571) (lf 1116978477548142608) (lf 3959660571) (lf 3959660571)) (node (lf 1531963) (lf 9298113881832055013440) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 6567707499954620760076) (lf 7852630117) (lf 7852630117)) (lf 3293461)) (node (node (lf 1564833) (lf 85769423388696) (lf 1564833) (lf 1564833)) (node (lf 581699) (lf 860268902083624972) (lf 581699) (lf 581699)) (node (lf 7449731119) (lf 7748515297854340235284) (lf 7449731119) (lf 7449731119)) (lf 3195205))) (node (node (node (lf 9739988966106397196292) (lf 10939383875) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15839084684) (lf 954848890426392604) (lf 15839084684) (lf 15839084684)) (node (lf 6241820693) (lf 97863514972210) (lf 6241820693) (lf 6241820693)) (node (lf 140754200477880) (lf 1062957271447273520) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12013756563) (lf 1116999922186387510) (lf 12013756563) (lf 12013756563)) (node (lf 30239992635415) (lf 1135002771931119662) (lf 30239992635415) (lf 30239992635415)) (node (lf 1567320846287716436) (lf 6567707497755597504520) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 2056383)) (node (node (lf 8043618171440365453450) (lf 963865983540641808) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001260044443) (lf 138552693194836) (lf 138001260044443) (lf 138001260044443)) (node (lf 7986798631) (lf 7231925394598193938444) (lf 7986798631) (lf 7986798631)) (lf 3490079)) (node (node (lf 1581217) (lf 100063074762776) (lf 1581217) (lf 1581217)) (node (lf 1630279) (lf 860278798225293332) (lf 1630279) (lf 1630279)) (node (lf 7718199347) (lf 801731996492890150) (lf 7718199347) (lf 7718199347)) (lf 3359055))))) (node (node (node (node (node (lf 90119) (lf 3162451) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 12885426200) (lf 1368103) (lf 1368103)) (node (lf 12027736546106338197510) (lf 860285395295158292) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16443662515) (lf 91266444820518) (lf 16443662515) (lf 16443662515))) (node (node (lf 11342520453) (lf 100066497314832) (lf 11342520453) (lf 11342520453)) (node (lf 61026049810471) (lf 1134992876326748188) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132995510293) (lf 882810542673657912) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615707) (lf 1062960569982206000) (lf 8389615707) (lf 8389615707))) (node (node (lf 15944596496403) (lf 12886237248) (lf 15944596496403) (lf 15944596496403)) (node (lf 93696104730989123407855638) (lf 1116988373153480750) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353243) (lf 7453151213295266594824) (lf 16980353243) (lf 16980353243)) (lf 2105473)) (node (node (lf 51129237020685) (lf 864791188308672528) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227823600260169882) (lf 136354072559706) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577781927) (lf 9002893890470824935436) (lf 16577781927) (lf 16577781927)) (lf 3309861))) (node (node (node (lf 1335443) (lf 3244381) (lf 1335443) (lf 1335443)) (node (lf 8486322021408760414342) (lf 136347495825432) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12175328513094792527882) (lf 1062930883168428052) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136905641320661) (lf 891806189405732906) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11476885643) (lf 107214597963800) (lf 11476885643) (lf 11476885643)) (node (lf 62125695688745) (lf 116559507521576) (lf 62125695688745) (lf 62125695688745)) (node (lf 1098995421161226388) (lf 891820484734795844) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329366109) (lf 9002857882564526833714) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 116558702747780) (lf 16913031292) (lf 116558702747780) (lf 116558702747780)) (node (lf 3825655849) (lf 105565599039546) (lf 3825655849) (lf 3825655849)) (node (lf 843877) (lf 846751500763267080) (lf 843877) (lf 843877)) (lf 3219847)) (node (node (lf 121506840682645) (lf 105560632983568) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953559197) (lf 860264503768612872) (lf 12953559197) (lf 12953559197)) (node (lf 7315742763) (lf 882786895388868628) (lf 7315742763) (lf 7315742763)) (lf 3211569))) (node (node (node (lf 13221568645) (lf 3408241) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128457) (lf 9150368772665060474908) (lf 57727649128457) (lf 57727649128457)) (node (lf 102158438020455122562727954) (lf 1098983323848310826) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986896951) (lf 909824986230177840) (lf 7986896951) (lf 7986896951))) (node (node (lf 3154255887) (lf 878301993364799516) (lf 3154255887) (lf 3154255887)) (node (lf 63225878470707) (lf 7896026214343152943150) (lf 63225878470707) (lf 63225878470707)) (node (lf 8120885273) (lf 1062958376529264710) (lf 8120885273) (lf 8120885273)) (node (lf 141304224653501) (lf 1098979471933636664) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1677910025) (lf 7516389392) (lf 1677910025) (lf 1677910025)) (node (lf 66524816023577) (lf 12885540928) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990891) (lf 9002857859474782650376) (lf 1990891) (lf 1990891)) (lf 3244301)) (node (node (lf 270351) (lf 119854284357648) (lf 270351) (lf 270351)) (node (lf 96718788228421268288241696) (lf 891787499385962504) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1639371844329750628) (lf 7231952420594004721684) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3506491))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (node (lf 15772115115) (lf 10469621788) (lf 15772115115) (lf 15772115115)) (node (lf 5704933445) (lf 860288695843356722) (lf 5704933445) (lf 5704933445)) (node (lf 8121131113) (lf 891816085010481200) (lf 8121131113) (lf 8121131113))) (node (node (lf 10035244966473436856328) (lf 878307492130979886) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 958515) (lf 8043645202929371578414) (lf 958515) (lf 958515)) (node (lf 138003407855771) (lf 1099008064269221996) (lf 138003407855771) (lf 138003407855771)) (node (lf 1007727) (lf 1098986069003403332) (lf 1007727) (lf 1007727))) (node (node (lf 6107127819) (lf 11274616848) (lf 6107127819) (lf 6107127819)) (node (lf 94905178124558541550665770) (lf 1135012667536048192) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 827461) (lf 9002677717688710758412) (lf 827461) (lf 827461)) (lf 3490073)) (node (node (lf 1564815) (lf 92366493253656) (lf 1564815) (lf 1564815)) (node (lf 1663171) (lf 860285394758287372) (lf 1663171) (lf 1663171)) (node (lf 70926084186217) (lf 7748524305053594992660) (lf 70926084186217) (lf 70926084186217)) (lf 3162439)))) (node (node (node (node (lf 1106053) (lf 3293523) (lf 1106053) (lf 1106053)) (node (lf 10847144907794660253702) (lf 1116998268757737496) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14430036103) (lf 860290892853379092) (lf 14430036103) (lf 14430036103)) (node (lf 16846315699) (lf 828753597881057318) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885787659) (lf 1335312) (lf 2885787659) (lf 2885787659)) (node (lf 91277957943849737030778894) (lf 9150368779262130241576) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134705007206611) (lf 105015709335608) (lf 134705007206611) (lf 134705007206611)) (node (lf 8255135803) (lf 1098993765584617520) (lf 8255135803) (lf 8255135803))) (node (node (lf 46731190542357) (lf 105560633008192) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669491) (lf 105565330604086) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103053766813) (lf 9002677715489687502856) (lf 139103053766813) (lf 139103053766813)) (lf 8658034801)) (node (node (lf 85837127663781805736280084) (lf 100063074762768) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723839311931) (lf 138555109113976) (lf 68723839311931) (lf 68723839311931)) (node (lf 66528037642341) (lf 747678905225494548) (lf 66528037642341) (lf 66528037642341)) (lf 3309863))) (node (node (node (lf 872488965) (lf 3162467) (lf 872488965) (lf 872488965)) (node (lf 3825541159) (lf 92369446043676) (lf 3825541159) (lf 3825541159)) (node (lf 128657491845314) (lf 860288695038050342) (lf 128657491845314) (lf 128657491845314)) (node (lf 136905641205973) (lf 9002812842170206535722) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1155085) (lf 1335320) (lf 1155085) (lf 1155085)) (node (lf 35737416572945) (lf 136350717116456) (lf 35737416572945) (lf 35737416572945)) (node (lf 7986667603) (lf 945863680263340100) (lf 7986667603) (lf 7986667603)) (node (lf 114852675792889672658288700) (lf 8707755013380910923826) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3691192343) (lf 1117010368419266646) (lf 3691192343) (lf 3691192343)) (node (lf 35737953558553) (lf 9298023806540972556346) (lf 35737953558553) (lf 35737953558553)) (node (lf 942183) (lf 1062924286098276360) (lf 942183) (lf 942183)) (lf 3318163)) (node (node (lf 103914386137229) (lf 14227767312) (lf 103914386137229) (lf 103914386137229)) (node (lf 1135012671898730652) (lf 860280996443275272) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15906726091) (lf 990873288056373268) (lf 15906726091) (lf 15906726091)) (lf 3391797))) (node (node (node (lf 882786900221427845) (lf 3539313) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 11342758024) (lf 9150404801462079504412) (lf 11342758024) (lf 11342758024)) (node (lf 118211795902611) (lf 101161445556272) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712130791) (lf 1062947375842476080) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745222795) (lf 13087506460) (lf 11745222795) (lf 11745222795)) (node (lf 133603213631667) (lf 9297978763947629002798) (lf 133603213631667) (lf 133603213631667)) (node (lf 1549304248285167640) (lf 111057654505546) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 139104127525053) (lf 8117450201319434911804) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3825410069) (lf 819740897712504848) (lf 3825410069) (lf 3825410069)) (node (lf 136901614297257) (lf 12885819456) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990819) (lf 9002956938666584981512) (lf 1990819) (lf 1990819)) (lf 3408145)) (node (node (lf 778267) (lf 1135043453861691408) (lf 778267) (lf 778267)) (node (lf 141300197728441) (lf 945830694914506760) (lf 141300197728441) (lf 141300197728441)) (node (lf 16980484331) (lf 9002839851673342902292) (lf 16980484331) (lf 16980484331)) (lf 3408193))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (node (lf 8633913991695749628042) (lf 10469900316) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045651) (lf 882810542271004722) (lf 64327672045651) (lf 64327672045651)) (node (lf 113643749955258445950943288) (lf 1062952873400696880) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5570453523) (lf 95668451278894) (lf 5570453523) (lf 5570453523)) (node (lf 958521) (lf 11677581358) (lf 958521) (lf 958521)) (node (lf 1126020867820175514) (lf 6567671468958578475016) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 115457138689183988937637950) (lf 9003002015344788996178) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550643867) (lf 1116985074618007568) (lf 12550643867) (lf 12550643867)) (node (lf 103916399648923) (lf 14630469710) (lf 103916399648923) (lf 103916399648923)) (node (lf 134156258156740) (lf 801717702841729036) (lf 134156258156740) (lf 134156258156740)) (lf 3473693)) (node (node (lf 2214830097) (lf 864786790262095896) (lf 2214830097) (lf 2214830097)) (node (lf 1459212463387459588) (lf 891789698409218060) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 13577380161132323209264) (lf 945837292588253204) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3293511)))) (node (node (node (node (lf 1597573) (lf 3227993) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 14362001432) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630345) (lf 891794096455729172) (lf 1630345) (lf 1630345)) (node (lf 68727597867123) (lf 882796793409601574) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5033385995) (lf 119857706909712) (lf 5033385995) (lf 5033385995)) (node (lf 131403384938639) (lf 102265856147496) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470319253) (lf 882810542942093372) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980598971) (lf 129749620686896) (lf 16980598971) (lf 16980598971))) (node (node (lf 83418980732527781374738436) (lf 14228676692) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135801968418983) (lf 116560447045686) (lf 135801968418983) (lf 135801968418983)) (node (lf 1135028616763703452) (lf 7231871349203642138632) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 2105597)) (node (node (lf 86322065875085) (lf 954865381221548048) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362575901) (lf 1135023662652096590) (lf 4362575901) (lf 4362575901)) (node (lf 13282160193960349040680) (lf 765693303735009300) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3244331))) (node (node (node (lf 1409392645) (lf 3178857) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128487) (lf 6715398554930970476572) (lf 57727649128487) (lf 57727649128487)) (node (lf 12322920488879339945998) (lf 105014501376038) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1135043461982863572) (lf 7305793452179133595690) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1206973497100812292) (lf 116561319460888) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11215908654132681310224) (lf 9150539916047970631720) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 135804116066455) (lf 1062957277017636932) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067245805) (lf 1098976173398753330) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5838921751) (lf 92361661284368) (lf 5838921751) (lf 5838921751)) (node (lf 4362543145) (lf 119859250413626) (lf 4362543145) (lf 4362543145)) (node (lf 1925349) (lf 7748434226463977652232) (lf 1925349) (lf 1925349)) (lf 3178761)) (node (node (lf 6936696433977169445004) (lf 16643981328) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 516143) (lf 860285394489851912) (lf 516143) (lf 516143)) (node (lf 16846250187) (lf 6789203541226405904404) (lf 16846250187) (lf 16846250187)) (lf 3424567))) (node (node (node (lf 4764803079) (lf 3375481) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 837755300114546716) (lf 1400875) (lf 1400875)) (node (lf 133605361344659) (lf 108864469516336) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880247) (lf 891813885987192880) (lf 16577880247) (lf 16577880247))) (node (node (lf 26939175854093) (lf 1135014318951071772) (lf 26939175854093) (lf 26939175854093)) (node (lf 1089973376620322978) (lf 8043618181331607306286) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 104576584825608357357961242) (lf 990907373118521426) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513899808129212) (lf 9002956967253887303740) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1269787) (lf 954848888546885648) (lf 1269787) (lf 1269787)) (node (lf 136352328261814) (lf 7896161332227578953792) (lf 136352328261814) (lf 136352328261814)) (node (lf 7852597349) (lf 9003074032256896827400) (lf 7852597349) (lf 7852597349)) (lf 3522833)) (node (node (lf 1319067) (lf 10469212184) (lf 1319067) (lf 1319067)) (node (lf 1153027620231151776) (lf 1062954524547579912) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7584211023) (lf 8707709960891962720276) (lf 7584211023) (lf 7584211023)) (lf 3522881))) (node (node (node (lf 13745036271621) (lf 3473791) (lf 13745036271621) (lf 13745036271621)) (node (lf 15906349197) (lf 85769423798300) (lf 15906349197) (lf 15906349197)) (node (lf 64327135158293) (lf 945860937054306354) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153058410315284664) (lf 945863679390810160) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161191059) (lf 13087719478) (lf 14161191059) (lf 14161191059)) (node (lf 958485) (lf 11677859886) (lf 958485) (lf 958485)) (node (lf 51133398294557) (lf 9002641686692668473352) (lf 51133398294557) (lf 51133398294557)) (lf 2105535)) (node (node (lf 12550627467) (lf 864786790262095888) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393243) (lf 119860995244116) (lf 138001394393243) (lf 138001394393243)) (node (lf 7047274567) (lf 990868890009862156) (lf 7047274567) (lf 7047274567)) (lf 3408159)) (node (node (lf 4362346513) (lf 1135002771930857496) (lf 4362346513) (lf 4362346513)) (node (lf 15369674949) (lf 76972794044428) (lf 15369674949) (lf 15369674949)) (node (lf 7852679219) (lf 1098959680724336660) (lf 7852679219) (lf 7852679219)) (lf 3244363)))) (node (node (node (node (lf 1597575) (lf 3391835) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 16912449560) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979639883) (lf 990896931314827284) (lf 58829979639883) (lf 58829979639883)) (node (lf 8389599349) (lf 1098969576328986662) (lf 8389599349) (lf 8389599349))) (node (node (lf 11476770955) (lf 136352529055760) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664227982) (lf 864783494948585512) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470204565) (lf 990896933999181884) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846250171) (lf 9002839868166017318962) (lf 16846250171) (lf 16846250171))) (node (node (lf 954848892909928580) (lf 1335408) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 136351656640566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2105565) (lf 765686706665242632) (lf 2105565) (lf 2105565)) (lf 2105537)) (node (node (lf 121506572230797) (lf 1135009369000722448) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953559227) (lf 963886876006727764) (lf 12953559227) (lf 12953559227)) (node (lf 1925227) (lf 9002776801278559600660) (lf 1925227) (lf 1925227)) (lf 3440943))) (node (node (node (lf 4630683653) (lf 3244397) (lf 4630683653) (lf 4630683653)) (node (lf 7046832169) (lf 783712102304301084) (lf 7046832169) (lf 7046832169)) (node (lf 50033618214931) (lf 882810541734133802) (lf 50033618214931) (lf 50033618214931)) (node (lf 2023543) (lf 828760191729549360) (lf 2023543) (lf 2023543))) (node (node (lf 85771370446980) (lf 136352529055768) (lf 85771370446980) (lf 85771370446980)) (node (lf 3691405331) (lf 6863008546213539004462) (lf 3691405331) (lf 3691405331)) (node (lf 135254360244374) (lf 945864779774967878) (lf 135254360244374) (lf 135254360244374)) (node (lf 139105067180221) (lf 7748515317645549535288) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14429642887) (lf 105557411430416) (lf 14429642887) (lf 14429642887)) (node (lf 8120639529) (lf 954865383100809274) (lf 8120639529) (lf 8120639529)) (node (lf 1925351) (lf 6936804508817045258248) (lf 1925351) (lf 1925351)) (lf 3293449)) (node (node (lf 8117414155484147122316) (lf 1117009263874179088) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564847) (lf 846751503112175624) (lf 1564847) (lf 1564847)) (node (lf 1941613) (lf 801722104512135188) (lf 1941613) (lf 1941613)) (lf 3359035))) (node (node (node (lf 79187223900077411688054791) (lf 3187075) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 12550791339) (lf 7822284264148849655836) (lf 12550791339) (lf 12550791339)) (node (lf 8929206032956583854226) (lf 12818645040) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9150697582724241866934) (lf 101162049536048) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 82208726765350394861289480) (lf 1116999921246863400) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 466995) (lf 105564793733166) (lf 466995) (lf 466995)) (node (lf 121510733439131) (lf 120953259155548) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056887) (lf 8707809066472044118084) (lf 1056887) (lf 1056887))) (node (node (lf 6107144219) (lf 1134992876326060048) (lf 6107144219) (lf 6107144219)) (node (lf 33539064487979) (lf 963875880890449984) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693637) (lf 7231790286609372577804) (lf 7315693637) (lf 7315693637)) (lf 3375385)) (node (node (lf 1269911) (lf 1116978477548142616) (lf 1269911) (lf 1269911)) (node (lf 614467) (lf 666609717040283660) (lf 614467) (lf 614467)) (node (lf 16040943791) (lf 8117450179329202356244) (lf 16040943791) (lf 16040943791)) (lf 3227973))) (node (node (node (lf 9740061023700435124228) (lf 10938941456) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129754989936780) (lf 9150539909450900865052) (lf 129754989936780) (lf 129754989936780)) (node (lf 7852433477) (lf 1062954527366152242) (lf 7852433477) (lf 7852433477)) (node (lf 140754200461496) (lf 1098986069003108400) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 14161240211) (lf 1135014320695902262) (lf 14161240211) (lf 14161240211)) (node (lf 65424633258023) (lf 954858786031042606) (lf 65424633258023) (lf 65424633258023)) (node (lf 1567303803656110108) (lf 6789068426640514777096) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 2023663)) (node (node (lf 1286173) (lf 981880382318559248) (lf 1286173) (lf 1286173)) (node (lf 7010609527555859234970) (lf 14362214486) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6912794663) (lf 8707664920497642422284) (lf 6912794663) (lf 6912794663)) (lf 3522847)) (node (node (lf 1368227) (lf 1116992771199516696) (lf 1368227) (lf 1368227)) (node (lf 56630687948871) (lf 747678908379611156) (lf 56630687948871) (lf 56630687948871)) (node (lf 111830139851395719213236274) (lf 828753594659766310) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3408207))))))
set_option maxRecDepth 524288 in
private def p28198 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x108e1ef8422888f0f842234ef989023be27f5c3e31fd53f6e1dd8fda87ab0ee41ea43d983fa0f627e0c1ff1f813bf61f18efc9f730eec7dc4fcb87d23f2a7b3c5891ecd3e5e2d48f969edf18447b74f4f87ce3d3a7a5c1fb1e953cae1018f2a9e9b0ecc7a64f5987ce3d627a3c3dd1e8d0a6e1df829a85430efc15043fb87c60fea218c3e7086110be1f3842e8c7b080c31e431b877a0c6a18fc3bd063d0c861de832088b30fa422c438787760e1a1c0c3bb07010dfe1dd837e844f07fc113422383fe088a114c1ff04510b5610182d485b3080c16c446187d2118222dc3e908b508860ff822086330ef418c431d877a0c7216ec20305b90b5e10182d685b7080c16d426f840209ba208c3e5082110ce1f38432886b0f9c21a445f87d2117a1e9c3b907a53f8e1f28fe29f0707e47c141c184060702796c3bd1e591fe602687f89feb01147e1811c8ec7216c3b14ff39626106a7f8c0f702491dde3bb81d49fdf00fc1f94fed8a8218d23dbc85b0f6d3fae2b583fa9fd305e40934fe780ca01bc20d4fe58e0a0a5c0f44fe380de16242084fe181a2033c01543f387b60fca735c5110a4935de6d78e6b030a35da7efc469090611fc6ee445d87d211727eec4771db91dce3ec87729fb71a5c1c0485990b621627ecc065008a02227ebcde508d63b827eacdf51dc611d47774fd38de61be4368445d8c2211727e8c16d017606da7e7c659081a12fa76bcdd91dae11d476948df9cfe36d423a8e8e88bb040422e489f91be22fc03d889e87070eec1c14fcd8b4e023c299825b106a1e6e3e5879a9f9703dc22f4fc9802e007c0444fc79f7e3f027e2c045023e3f0e00d80889f8301941134fbf8b0e160c3824fbd84be0e027ddc3e901ee11727dcc69707050f5638c83d49f6f0fa422e4f1f8aee015c2cc808110761cfe415873e8f3b3c7c3ce4fb5818e0a321c2c3bb07093ece1dd869707093ec60b781bc9f5f1c2430f86ae853f0efc14f43d1877207e41e84fad8ab216627d5c29b1f5317842ef8550899f12b426743ef87b60fba7d3c08f04b93e96208841a87b31c7c1ec4fa38ab20fca7d0c7930e853e7e6d1814d1a493e7637c86f10cf93e6e38586ae9e2f0f7c2d48f171f2d3e6601d83f49f2f026412e4f958c6e181425143f58abe0fd23f1c82b0fc51d76415875c9f2715a436586349f2314fc2a086a2962716245894f8f822a063a37ec6fd0df61be410f832103c60a827c6c3b90e3e07f41ea4f8b8e321b5a7c4c71f1f0f07f41eb4f858bb20edc15680c705153e0e1d5871907ad3e0638683c68db702ec36d806700553dfe3c987809efb3d6c38a87049ef70a8405284329ef3026412d47ab90be1eaa7bbc14d1b4d25de15382b112ed3dd62b285611dd13dce1188e009ee3154431285d29edf04042304307876a0c1a7b6c7390fb93dae01a83f09ed30f9403484109ecf0c2c5894f65827e00ac0b581e89ec71f347b0c8710f393d7e1188d8e8ed7219c3b54f5d8bde3c7c3fe4f5b8d261a442a8422583fe08927acc0a108652c4e0ff8b129eaf0ee438e834d07b13d561dc83d89ea7057c26c4f518bb208241464f4f814210d27a6c68f02d20da27a5c5130a493d261dd86a10e090706308810105b106fe0df81d7038120f6299883d0b950cce1a18333161d3d1e2bf805d0811151605385450a8614fc137817300553d1611882051e8701fc3c1873990c21ce27a0c049023919fe02481af023919ee33f86f30cf53cfe41f87849e7b09141024f3b8d4e172a79cc7230fb53cde11f82049e6b14cc41ec83d10be20ba799c5a50b8d3cc62d385c69e5f1f7c41fc855107d3cb632e814106391fce3f9885f0fb53cae30786a105b53ca632e814109793c9e3f9885f0e853c6e0ed81d9053e1bfc18f41278d2a13b2090c127002604822e6c3e71e3517262e685290b913c96488811c9e4716942e54f1b8b7602ac2194eff8a5a165a488c0f301e207a23c5cf1b0f150a761df829c8db7065c0d180bb03d203c448846d98db21bc436d491183fe02fc015819703463bfa3c8c20312211cce39987908fdf20ac3f74f218dde17bc4378f1f90e221123f3c85f0fe51c8e39187e69e3b1f9c78dc85f106d1fe61f187f88f27217c3c94f198fd21fd271cc5a704b520362d385a51c711cae395880c907315dc20347278e4e20e23f4c7270fd1389e2098e269e2f109c78ac72f0f313c4e2e58f118fe6217c41e4f0f8e1617ba3c6c8610f191fe62b6849f07f50a661df82988e5f1cbc3fc4f0d8f1a21843ca4f0b90be1e2a3cbc8550f2d1d4e4258752827f04ec09f802a9e0f04f409c802a87af0ee41eb4f05818e0aa40724b1380de089a1e4c3b1079118f607a82d88c6f18f429c863695232a4419d8325066e2a52548ca9116260c9c5504a9186560cfc5484e9f9d3e27e67828341065627e2782ce9f16260ca45074e9f86760c9419c89fe922303d430382d891e307640ef81bc91cf0c2c1ab42cf83fe150416782289137226c78282ef05be3a9a44dc2eb1d3d22361758f06910b2214488888d055a239a442c88511e20aa444d4f0985ce3902782cf051d3f0bcc1718e9e92eb0aac15a89749e0f0bcc7314f059d3a0b9c75e488585560ad44424f038dee3c060338eff80d607a277ec04b07f53bee02481249df3119c23c8dec9def0f6c24083ee99d300cc01e803919d1) (ReplayFast.packedGroup 6 0x5bc0f450c982de0e1282dc2cf20b5431e20a824ea12704dc84950c5834a2442861d0a1113543063038638a17f07dc7c287131ec21f341e550bd82be13dc7c748459062211285dc1370c9607543dd8306a173416407140d9889612f206bc15d076607bc06c818d01ae037485bc7350ec6055206cc76d0ed21d8c39880d902a94296852817505a90f661ec90ad16a142d62b48634a167015410850b19efe0812852c1c1214a0b5a857c71f0a4942b61d38f8887b32d441ec89b6a15704340f6818e87b3429c1ec46b18d0e1ac27d1c2ad0bd90f6638f83d91f4629c40f78a1d163e2cec08682bd0d1205741b490a9a116063a1eccb8b0e3e3e8c1ec509585ce34c21ecc3b907b20d2c5578b3b14e20acc1dc83d90646057450e81ef021a01ec0c7876d0ede1d8c3a9909502a9429e1cf8f88a14b183c276416b82d604640dc50a3857a3d326c2ce711b0a03746a3509d826e4272850c0f505a9427e0a084bea13b146c1d9864b057a426e18390998f7a214a84bcfe1053d42560e880e4a127192c183509180360472847c07301c93f967f280e4a11b0d2c7aa86f30dea42020c8c7730321422e3b887c6a1131764103886ea10f098414e5085840e095c14d50838e4e14ca83fc21305360a6437f907e8e5f10e421b85770e5e10a2840c213053e41fe0f1831ea0fb112c794507b82c20da281cc39f207141e605b90778e961f9280fc72d0f310426084901ea0eb1c9c3ee507380963faa838c0451ee600aa837cf73011141b60668257051541ae07a8122a0d314dc2a38638a0bf099482f506787920644832c7710fa9418e81583f2a07340e412f83d703ae076c81a50618df6405a10ec21d20bf0b3401550038e2e400a819c15d206505b60b5816d005541761038252a0670e54819505b862a0b6282cc7530ef11ffe40f87fe908b21142f6505782d604640dd50558de61be436b50538b9621063a58840a0a31c5c34b86d6a09f1954382504d8bba10da305c60b0e090a2e2ee828aa0971664824c7270f0540de0b790368e5f1cbc3bd5047807602e2822c69f0709410e34a85070dad410612f901703c23eca81fc39b0e1a0f2281ec0c70552038a81dc3f70add40e612f86f10dea0e140f09016a06f097c81ad0170df60e12819c68906d540c61e4902f8d6240b642187ce8e8b1c9c3a2502b8f121f92814c5070a49409e13185bca04b3c1c18f5023819a10e2810c6a109e1407e0ac818ea003175c800501d809202fa80dc3c9200a038a80cc69b02e60b4c1c350158bb20aac80a501784be0a7280ad0092027213c2f6481d903a1da2436c76b0eed1dce3b9886ca02305a4347836aa01f05c4277500d8bae10da26cc15f09f21a1c26c500b9e7e172a370c17b0d4213ba2f8c6ff097d17ae2f886e10bd540260f890078e260f22802c7550fa9400e28a8ffaa003032421b4fff909217ba427c7d7109d3ff63b387d49ff707ec2924ff98bae17ba7f2c7fd0e993f5e2ee828c9f8f1ff421c48df9fbe237a3abc0e50eae17ba7dec72b0fc13ed634384d69f570ee41ec4fa389e614927c0c3f11ef71f8c3bd4f798f361df27b9c06100c607a27b8c72d0ef53dae0ea88348eaf1d5c4274f53803202227a8c0c901c93d1606782989e77040430882da8db7012436d4f37877e3f9278dc5691ee13c5e1df8faa9e0b07fc7e34ef787ce3dea4bbc0331e8921ee7ef8fd690f308f47b948778aba3cea43ac2a71ea121ce01a8fa290e3026478b486f876e3ed2433c3bf1f792196159897690c30ec47c043f587b60fd242fc3db1ed5216e2d48f7890ab14647a9484b83ba3c6a41cc3dd107120b632786749057156c79b43cb87620f2a145c3b7051510ae1ef842a904707dc782440387ba100a204c3dd08110c261da8308851b0edc1464289876e0a22213c3df084d0c161da830486070ed4181436787660d9a147c3b7051d0f1e1d883c6878b0ec41e243c387620f0a1f8c3db07e11f6601f8ef687db0f6c1f6444587c21112202c3dd0809101e1ee840688170f74205444187c21102224c3e10891110e1f0844289b3146426c44378a3a10da3bac7d90ee91f5e3ec87d68f931f643e447bd8fb21ef23d2c7d90f491d5e3ec875683ab20b40ea4771905a1dc2401c82d10051f2e41688228eab20b43aa4767905a1d9a006c7cb00191e263e587888e971f2c3a547418f961d02396c82b0e59206e415881a8e9320ac3a4480f9056203a02fc84b00bd212642588489003212c40047a190961e82417c85b105d1ec642d87b09087219c432481f90ce207a3e0c8670f811ebe43387ae906321c4418473190e21cc240ec87110391ff643887fc8f7f21c43df47b390e21eca414c843105120664218818904f215441347f790aa1fda3d4c8550f511d1e42a8746902b218440a47a790c21e9a3bfc85f0efd1c8642f8720900f217c40346ef90ee1bba429c87b0ddd214643986ee906b21e4377483390ea1bba418c86f0ddd17fe42985fe905f21442ff4533906214ca3bfc82f0a651df641a85328ef720cc29941d58efa07523bcc77b03a91dd63bf81d48e6b1de40ea47318eea075202fc73500bd0036398800c8e5b1cb400647298e520032392c72500191c86390800c9fef013424d83fa86cb0ecc1b2436987660da21b5c3b306d5135e28c84d68873147421c442587be1092214c3df0851)) (q (ReplayFast.packedGroup 6 0x331a815d02b07e1453e0209149040a1e1c3c1873f0fc61c9c1f9914f0bd2315a8a7c3bd077e165c2ce8571045201442648080a29b14fc11450838f0e1f8c42f4baf8aee015c0198bae99b300cc8154cc387760efc646c5bb015609ba61ec5e90b2d30561de83b90fca1f743a08727010216641a0866106ae32525d7c2050f021e1c3c187230e7e1c9c2048081098e1662174cbe122920eec1de83bf05d214d42a985370a7215b42b58223045208ac02880190036019413782dd175e0fdc60a8ccb19ca32046738c4707ba15dc01985a7040a1e04391877f081217f42558fb719b930561dd83bd05ba0efc13782e718e631ec61e8c7f07ba15dc01985a7040a1e04391877f081217d48a64baf97b62f5c5e28bd3175e2edc2d383dd0aee199c2fb8bcda1061662267d0490b2d0ba65f082e9099e1c048a481e5097e0ef41df83fb001e004c026804704522eac5e285411f6e2f34256846b16e9133e5f083bd077e133c114854105d2305420c8c8c982b106438083bb0dee0ef45d98c150cea1fe416b8bab05ca2eda267c2e917c2014403284cf191a446c8a48bc517a615dc38086f704562ecc2ad8599182a20dc33a87230926330c2044c8d85d22f84267832317a645245e2870103ca12fc3338bdb191a124c50b8cc3895a2f32646c70117c245240f284bf0772131c5a581f522d530561df83b918172d4457c82a9136d133e5e986f7077a1c0433e8bbb0cda133a174cbe105d245b22abc2b5055a2b7a267ca1d06522c7a174c6f703ba0ba47fb852485d3452401982e91876133c0a68c0b095a155c1228cd89817053437b87011986453c30386751996199c50e455798760eec1de84ad19b230c42ab44cf983612b460a42e98066133c8a483bd077e0ee41159163044205340078a0713f60fec196911b191a0ba463344cfa29245c402b83bd077e0ee48b98c230aee156c8b084c702a613142cc8c0b10761cfc03f835306ae133c601917795e20aa45a45161a2c23c7c2618a14a2e70eec1de83b9029a281c50189fb22e60b9463d517580260fea8b9c3bd0772156c78f833b057a19841ab8c66a2e330541728c72a2df26844bc82ab136945b63808be12292079425f8a1707760ef41df916d02a2054c8b783fb001e004c114854105b945be3808be12292079425f8a1707761bdc1de916b170219d431382d6a2db0ef43808be12292079425f8b1907762cd450b8151029a054c8b783fb009a45b28b7c70117c245240f284bf142e0ef458c83bb166a1bdc8b58b810cea1fe48b6c2bd180d45ae1de870117c245240f284bf16320ee45a586f703ba1c4486d87b30f9a39ac7a583c717060e6c53542e9892a124c60582e9192945a622285990e4e20228b3c3bb077a30c28b2c4090a5e1112267c0570456118c1dd86f7077a1c0433086750c4e124c16b84cf1846306c6038577095a03bc2fe8409088a1cf639587ec899f00c402b814d01021cf440c84cf05ca31da2abc05701021cdc39185770aae10242568cdc991b322c2568c8ca2c70914611516180ae15dc04087370e4610242568c1b092630a42abc5570cce3c7a8afc67d1d3d457628e80cd03a9456e3f48724a2b302048abc73922ab1e0c102515386a6323a8a8c14d0101453e1dd83bd05ca0b5c639514b811e03bc8a58204901f203c3c3514d89563edc63b514b8e5a1e1a8a4c3bd077e451e2c4806f045145162d78f4ea287006405f5141a0ca063a89fc0910f0e1d2405c513d8aee100a89dc4db1e9d449604c85a90851445604880b898770eec1de81010c220b7261bc5af0ba5171641f85c48ef31e843bc4c358aaa17a42e34c318c0e0b5a617c08f017130b624e81b1024130ae010812297fb169c7d34be1985e08ac88a8c2d05ca0b8c1738bfd186230ec8928c370ab630d40d78be10072081461591178e8e1e1261ac3bb0772445c0904c2b87760efc0bf81af17c202e4045808f012230ac61a85bb04dd449689283bd07720d5a89cc6050d9218ea88fc56b223d44de3c187270f0a20fc2ad85e90b8e14b42ca51358aee44ce02b8408a2631bdc380867ca25f15dc7d6512d8bfa03bc222512b808a44a624b912781ee048a892c24d185d448e352817f075d448688c8354a23f011c1fd511d8c0a3f2a88dc3bd07720d4a88cc6f70e0219d2617d115185a0ef41dc82df185d445e31683ae985f0d4c617511587760ef416b90a10c0e2ff417b8c3aa2270ef41df911180ca08827d1c5d91f45443e1cc8860a21b0ecc3448830a2171ecc3e651098e2607dc15a901a8faf1f5c429510780820fb4815d02b0409441610081ff0535115622a84c08c17183c305508780563f8484351038c5218c47d45101853a0a7c13182170aa1423e2f4908f083543fe2d885d2a09b033482650fd87fa106a87dc17b0d4213b287cc71b0cf143de28990f58e363fea802d005079543ce0ae90f18d120da2877c3a51f6543b632d8320a1d70e9c1eb50e98c9604dc18450e386a2438a873c7b70f8543963e088509aa73a5c11e8d52a1c71c747aa50e1a1c2091411e8e5ea1c3349411f8d40a1bf04fc25f50dd8c860cd433750db866a04bc86cc6430611435e24784f09ff316447fc50d58282130207dc0ff01f607a2869c44b0971434609781311631433e3448687168513d634384f51f3543360fa83990e1a0ce41e350cb8776) (ReplayFast.packedGroup 6 0x1c5433a51cd8c0a11828e5c2b301c947263038ce6a38f181c31a51c580020fca8e1cf7f10b547063f78786a37f15b477e482b8fca1e2441551bd861618f23acc7390eb146ee78587369df706bc77d51b98e821fc2890c46d224141d618582d69f5b0b641c34f99a0ea3eb2797c3db090a21dc7978f98a36f18845d14125804204928dac02102390886185822092ef01544bb51b38fca1d2c5e251b1899e08128d7c0af04f946b6048817f017146ae07a811ca35300e4415504ba09608128d3d07507e5469683b80b8a34701147e18122a34315e402a8239041d3cf62ad8f3ca33f156c1025059a0b203928cec6cd0c75466e2ac82450b3146667f1841a9fd701347f544d589aa111a8cbc607232b03d416d519386161e427c0c6071f01464602e857f080d463e3fb8426a2eb14e48ba4ff78ad63fda8c6c6a50c69419e0559066a317181c16d517f856a45fa8c4d02d0d59461e1908356a28b181c07a9144851703341455185899a460e40a87dca3031d1c39d517f8e26175c0fb917d9ffe0f2a8bdc7470e51439634790e5214545e638983c49fff3ffc3e95157a05a1aba041c02f01ba455c041517385f60d627b7c3e91edd45c6350817b070940c63868687206130f61238c3c859f0c2c16782d8a2db0174107516b8f820da28b1c2e705ee33f28a9c36d06160b528a5c73d088145161d182daa273199c265512189aa2dda86ac541044d16be2d78432a0cf16ec21a5063a09208127d1c091016d3e061b682da9ef33ca416c4427812216942134f3f8616089a789c579216533c62bb859899cf0c2c16c4ce58cba435266ec0910b4a3c4c2134cd9807200cc6784c6b84ca05dc1bf4c298ace01041024c1f9f7a0fca608c22d0409301e26d8fca97cf01041f74bdd97ba2fec63782e518212f766038bfb183e2f745fd82e517cd308e81f87310f99307e61184791846120460f8c6b08fe30a263dc1f120cd308e2b3804118f6418c611444781de111a611c567008202d41028233184531ee1728567008202d41f987e50f1208141198c7a98d70eec1dc81b5181f1b341d744478bfa111a603cbfb180e31ac1728c0e99a7457441a4ccb8d92331e2b4863a980f2fec6034cc397f632ee1718c6e995b17a46594c0785e20b8c6034c9f8ad244e241dcfad10761f8c1f64c9d8e220f2a64ac6f7077a1c041dc867506ad322e785820e97f70aec5fd85670aca3e02643c013004202fa5fdcc3b17f6308c8b382f719c9320e01082d498770eec1de90a0983708b41178c4c97f70eec1de90a1190630ec5fd8c1b08ce01041f987e50f1220ac6014c478a8e0b5a5fdcc83008202d42bc8c3b07760ef41df82f705aa0b5c07480210be6151c303826f17f6311c66e8475190e20ac6314c8787b61e04403877f088e169c2d484d319ce45146694c8385760eec1de90a11f020bdc60848778b4e21da640cf3f0b8d2e9e5d38035005e2faa5d3cbc100762e9a63fc5770b2d31e615682b513dd31ce302855098cf023c0488c3f198632a260ac28104f216c4137477b8fde1dea5f0c5a91ef23e5a174c79304b902d617480b50ab6159c65940b585d202d45f047358f6e1cd2600c53f0ba51656393859497b70eec1de80f505b91e761568fa30f3a21ba586c2b5055a2b8a319c5690d9218ca05ac0b516192f5e02b808080ff037403f4bbd8a82088a5dbc5470c6902d68a483bb0772458405a8ca518de458c1ee82e305ca0b7c65d8c9717ae304464385690d96305463c83af1782125c0d782730066015c6568beb229630fa5d5c60501ee125c7db40b5a2920ef41df804118ce2edc17182e505be2f5c5ed856918e62ef41398277040a1e1c3c187490fc61c9c05a8bab00ca30541148c8f1916150489786611f252eae63f8baa816b0eec1dc83af02fe31fc5ee8c011806037404780b498ff31e423183f298f30ef41df863b0a8208a463bc00f0036048a5dec041190630545de8cd907e6118c233863b0c0a3272639c0410d961b246418c9f08f20fcc66c8bbd182b09248894bdb97ae01048a48ccb19ca32542bb8c7f04922f6c02b8c1507e12f5e115911304560ef41dc9153047e09145d94bb7a2c245246408bd718f631cc115824522262eda639c041040a15a43c387830fc61c9c1f9912f08c6198431c86370c0a1b2463b846d18f1319e02091612292185417382ef18ce31cc63d8c7f045608143c387830fc61c9c1f98621225d31fe1de83b922412c36586916122c631fc1738c7a98ff45848a483bd077e0b9c0208c73198e31fa8b1c2e718dd2f4e3c18727225d2c365868bd322920ef41df8bd71f02458463f8041198f331c110822b040a08ac2bb87830e4e165c2f48c48998f01040328bb7048a331a8b0c3bb077a0efc8a7c2d705aa1504841c01b04512f5e1dd83bd17ad3e061dd83bd197630c46374bd798e630c46654bd387760ef46728c3118f52c365868cb317ae3e045e9502b813e09ba7c0c04118be08f4663d0830409324e0da827a97af0104889822b20552f1604780b6961b331c5868bc12226092416f8c86961b2c345eb911304920b7c6494b0d961a2f241158bc4979301048154bc5877a0efc11082232226006429f843317912c3602083db178a16945868f80978b45241de83bf0ae215dc114806517892c361dd83bd058a0b045864cc7848a45245d78ca5229e))) (q (q (ReplayFast.packedGroup 6 0x3dc2505301a32e128a97fc015004602fa8a1c00f22854bf664382daa5f70af49464b2d87222cb297cc2771f12492a92ec10d0d12497297bc5690ba54bd6381924181f249025cdca8716122e6c5a283b302ba07b4086851d019a42da979c6fb0dea1b4c36b85110c714bc638983c6a5df0c741248320a5db1c441e352eb825e0c0a974c12102054b9e31c86d0a5cb160420852e18c0e0b6296bd2d325c121c696b8b2b072229821afc35f10e14b061738dc088a31bec37f845125814b8e2bb8c3ca5c32d9c1ce8a60a5bf16d413752db8a6a4b6a038c01d0032003c10c8f0700e1437e94390de94b70e2c1cb839914b54236303908ca5bb080413e50658bc616d413e4fa59f4a160420d4195872e4a9c8328194a5b714dc2f152d983e20e5c953906503191dbe400876ea5af0e5c1c58a56a5a74b4c15592d5872e0e6452452d3872e0e6454352cd8e061bec37a92cca59716cc219529da5964a72968c7030137027404d81e8a59f0af484952cd9f7e08a2965c58304a54b26321928ea11b423425352c78896131c58052c589922bfa961cacf0ee62b22960c6290c254afe0af81d48ee71a1c27c815f0ee54af626489bca57713245ac52b98dea3d2a95bc4c916914ad627c8b4ca567018c0a14b93937a2cfc5c9851d25414ac628890aea55f13244c552ad872e42f2955c6cb0c754aa640187d4a54f07c41cb83c6a4bb04bc28782bd24ba1eb2952c5410a8e178a3b9c18f0ee63eba951c51d025e035a09ec31d063604f41125299a5320c82950c39101ad4a7e22684bc9c2b13ec70a529d8452094a94dc4b90926106a94cc1df070d4a5e0ff820306354a460a09290a52b0c84949cf3b1e514a467e785e2a51f4434344839510c61aba946d0f3072a05748544f4380663d0c79e528b8c42373a6e5cdcd0bd2372a944c1fd21c54a1e1f483e509714a160a083211e52423610183e90c221542425c34b211a084c4254d93845a364a941c6050c714a063668636a4ff113425c527d8aa249ee2268f28a4f3003c114527781a607a293ac6210c3e2ae2939c8631f5d492625f9249097149c63108b8ea4df044c518526d8d0e057c70ac6af0ee6063a3c5ced51db63b4c70a916d0f1644ba935c68906cd49a63db8306a4cf08fc1168d1aa2ab0ff48aa52658992268a8bdd17b0171498e32192618a32439292ec7b324b9497e010801b01a549763df8303050a0d9a92dc14106414966086811314f9495e09880d692d7131c4b550e5876a439292ac2130499494e1a68676a4a348448b65099876a192c84c90e89a730b9c69c524f83ae13b2926c5110951492e1ab824ca49304ec22f5247825e479a392c7390e4913a627784e902ea3eda922c50709dd490e3db8308a48303f40f4523f84260d5a91ec57f081548ee0bd817308bd470e8e18204a473050418f4c8b99161e022e2c5c50f0945b62bf916ca2ab200c21c47a78f4e455291bc1f10736218288bc81f0f9d2f1601c8bc5222e0812686cd0d05ca34ea91ac10d02a9458e8b18d0f05ca34f2917d22f1a15064e0c981c3032948ae30f870b0eda1dc442c886b1f5e1ad4372922aa46700f4102523189e642ba917c2e51a7135fe1738d7ea45b1b34857522b8bd219ba914cfe31ed20a62000c00107e1489e9138341065624ea913c99106522522912c341021a373a035c06b044d488e9118d41046e344a911c247046a383a910c505215d487e0bd838680df01bc112520f80d6483a885c71103ea442a8dbc61f236d0f661ec8ba49f8f03247e3521d929613244e0521b857a479a90cc6f50dfe19f290bc417097d4856321812f1ed5484e032806306413c367358120841f3c3410752118f1e1fbc7a3520f8622089a885d0db22160f1a906c7230811482e0d981208b2f15e42cb51ff8b9a47fa345c68b0851359606e8d64a41303ec23052078dea1bfc33a520584260c7a7b6cf6d10bd480e901833b0672289a901cb6506822832900c61f171547fe2f18f45086547f600580b897c30ab42cb46db83fe1b6a1efc3df17c1421e8829086a2033ea488050bb8a3642ea10ec2030439406e0fb901a9ec707dc7b14083847a020a8fdc03b07e130f62aa8c3ca26f08fc89b51078ace441a3cec5d90f39416e035905aa02b1c4c80a4f05a2263c1277bc3bf1ded47e623f91eaa3ef00e41024fef8ab23fba8fac03b07e53c8e2af8f22a2bb0edc8ae50bf856a42fa81bc3a3206d40f60fb903c90eb0edc43a51f38ace47ca64fc48f193d475e09e91d69e7b00cc79e4f1384723c4a66cc04119b1115632a8454a1e70e54879503f83e240fa735c7171cd521ce1ed8872a23b125c88e51f380820fc28f8c23b21c147be0478e38a3db12041f951eb8ac60fca8f4c4db0869427e32e909ea1d707e487551e18a1a47828f3c643060d479612f9170a3c7027c04d829ca3c3112c8ee51df8042004c0d580bea3bb05c427651db83be07640dc51d98b6610d2034c06903d1475e10c831e9ec70aa41e18f6310dd36f66de82e705ca37aa6decdbd05ee3ac26dfd1d71d6e0bdc6df51d785ce0b946fb4c1b983602d25d9c0b5046208b45d951d58c160b6a45dc1ff07ca16247ad48b9917222ec2a851d383e207dc0fa89349413474c08a810d1411474e4ea811314bd143e15e82f8815716ec055850f0869474606485d7087142be0fe90aea39f) (ReplayFast.packedGroup 6 0x254451c84c9148248849308a4292a30ab419a81f312a213240868773215e13cc915818f02ba2b542828ad692a304bc19a8add021a253e15e815d2542491c37486eda2d61ed21ecc9f307b22b3459143d987821bb415681fd07b11bb6097832915b6291c58582bd021a43cc95087c30dda49a2428c5d5244e2b9c4a78947127624d449e894b0e1e0ed432182bd0d12074e87987c30f821edc42881d323cd253e5738951129e264c0f6810d0ee6263491092ae92a32b9c913895112b626044cd8b5f139925462ea8ae70c86489c38784c9215e267c4cc895712a214149308958933313cc0f6810d24561dcc0c7815d132e14144cc499f8c8648744cf850524c22722573c9f3132225744ce89cf130f07b4086932092ff302c49c8b93130e132426389c312fe14448bb498797260d5c49c81f31816261c19a8b550712131c4e1897f09e62b9c5848dcd0e12187c2828b9b16ce2d8c086926c97370aa457b4ae783e60ad4156894316ce2bb4282810d0ee62b9a5c9c93918162d541c4822b09922e4c26389a512fe1444764497f8dea1bfc29281d9097e103c20b897e97271db44c38335261a04bc63c861f12fa4c1c4d3895b13021f44885810d0ec6216410581551e8643725aacf891d8d2c360ec85249583144436a49879582261a532c39107262992580c509201d2b8602180be95070e743b94195821a0652513d2b516a5288612a8311049d25fe1ab929c92fb289c4bc42598dea09648758939181625f42648f4b161a4c6c5ac497d84b21bd43b7d0eb1272302c2648f4b1d91096612c9325264609644be893903e602bc2ea86ff25fe450c6438f410992131c4e18a2107120e945418ec7213e050479483fd1e760c744bf8b6715d22cac5aa810d02ba408c3b7818c950707cc2ea86ff056a0ab45868b6715a239ac086815d03b2063425f8ae10ed20ff47e34a21910a2884541909f0b024a9496d931d25e52a0e49c86f526460d0405786fb258e4b345ac92f914ef144436b4a2192724c8c1a08885056a2c345b3810d1442293637d86f50a221b5c36a8629098e4c7452689c292fb4c8c12c925d261a24e405786ff0992131c4d2897d12b6269c4de810d1cd64b640ec815f01b2271a4bed32324ba4c3449c80af1d8e25f44d04a4d8b02427a510c357259a4be46e5498f96022d623b6c1f503da254a12cc76d04b229347c4839f04ee3eac1a581fd264608ac2ea9143190e4b347a082d5049e010c98284ab215e13cc20b92a525b618d46de8a77140a27745108a2913fa1474384898e94ef36fc1568e20949b4c8c3b68259236e02bc11585d50dfe450c6438f410992131c7d58f8903fa42bc1a5838904ee0e7c966824f05aa01cc0218417260a12fc95292db025218d49488b9b1b7e1c243328b9314ee295c53e8a4d0a3a43942828a82972704345c95291855a36fc6de8e218cce17a49288e20a36f0c8c7d5425992724c8c3b683410456321c7a08ec70aae46dc26389c3252216ac12c8b4ea36f02bc49c855716124b5c0f984c9098e270c4bf8b6716b2043483e877316c525fe154897f14892c2657682a916113b1e1ab91b696030aa457f4943856a0ab4987476d9d8e4c8c7c4839f07123eac1a5832303fa02bc2ea9143259a093c02180bf25a242bc09484f3082e1db44a38943126a24ec4a5893d0e1e14744c7c61f25911db63b68b0112b6266c4c7932b83da4ca608692fa8edb27343b6895e9d934ca44d14ec7a64624e492e9319098e269463c861f265646dc794909f1e5a160430885e325b618d42d58ec91d8e4cb46e7532ba64624e498c84c7134a31e430f8357213e4a9496d863526554cb608685e912b54cae11584170826093c47391631b7e05346f2855b17914ca64de82ab12f54c9e2d585d2a647302c991932587523e22991cc0b078227cc9918f8903fa0e241ec82ad15f14c8e4ae89cf03da04347d58f8906960e7c4c8899d26430af485784f325194c7e6e282e51d3931e663c89aaa63b16ac984c5d10aa146de12a824d00ca4b32560cac1056a4c22858d2f5005537360909259236e18dc6e74acd855a2b326cdc341127109660f980af056a0aa43888a45072e4a9c08692d91b8a1f446e681cb02ba09c43b18d9b02aa169c12c8561006642c298dc2b505524b1298ccc871e814b1e15a82a90e22291408692d90992055c0af8aff160a141496384ec929b0aac4a65317898e2b9298ac10108bd4c4e28386d0a4bb49744d48341127d497619c833b12912b065608b1096cf298451dc2ad14752bb65b382ad15d948f602e923c930f261c92e898e95830ab4560531187320e5c4af530f89922b8a986c7110e1e269a985c8990556222a984c2a9159549761558972a4372bdc1548b4e91cb243415688e498f3261415589cc972713cc0c98b930ee214144358b8d219e3eba5afc61f24b92c0637f89b7098e26c425f812912aa1db608681930eda48ac3db89932436267a4bfc2a90e220c8c26484c7021a0d5c57f89c325b241f40af8b0492fb0aac4a6897b12fa043483e92d902be25fa572c9c3134b26944be4a27855626824e1c9c3055a0aa45af49c395ca0ad458049a5934a0aac4e149eb93fa0ab44f549f3944e27d41568948927327cc63c893f055624e2983c9a7254e256a4f9ca0d128e0aa44f9483d8b4a20f2982cc87228602fc0a192d0a607)) (q (ReplayFast.packedGroup 6 0xfb63f083ec80071fac39187f70fb6109400183f0a307460c26551f98a3a14648fc52578fc220649134c078922301a7dec51924ad11ce23983f31f7a499628c851b0bea1102930c0a10055495e35384fca48f146c0a6846b099a47b4922c807102548e639e91eca45720643f644238a3a14642d28422a44f0534266513d8a3a146c89e521d903213328fcc091084947b628c851b01d6110a8e6c7e7104946de07b802aa3671c8c89a517780ae1012407c80f088545ae38c83d2885316942144c118ace3042890c7891e7943961de86530e094376103829ea1633c0411450a985ee0b9c6dd508b8cb212fa83ec60b05ad41960ae90a9206503460688226a0b701ec8b146098c1a182438250538caa1c1430684c0a09b2df430f8b7a8f4f033c14e42b98f4e0ae2815c2bd12f5408e0f681ef12813d3e30186010e0916ee7a7869f0b760e127ebc0cd1fad404e327864d0aa1403e2e793088bdb175c2f6500983ee40227d1c6510ce93c9e7d18f27084d402680280e49fff0ad44f54ffd8d2a1a4437c91cf0c5a18ac924840d1eb53f7e31691ce953f1c543684a8d8c4a473a4b6c651097d115e22b84f092c32584546896d05522a7a764ce9508f239fa584d1771d9108be5848243045d3e962c28704957b14dc2a38fa4951349d455e496195120ad4155896095132a2415689649f8f1c6c2924fa58d264b9a779d10500563f84032829e957b2adc3118abc95432a844b782b51575383e116823b1c1d3b960fb8b429dbf12a48e684a29d8f0e4c1cc8b289d8b07dc1e44ebfa00a038a710c60508b12c265848e5e8ddb0e643869157219907162db842e838707140e186ec91331f443e687b70f7e22641834e1ba05609ea709c6f10df219d2703c6f90d72473a3d1c28b209a200c3d14dff8e26404c1e2418b830e062c6d24ded8ad6174a5b1c29316c5373601891ec9b97157c8fd4dc981f2416a568c1b115a11db60f9876c9b8f195494f4d838d2a491219ac335248d354632a927e9a8317748114d1b806a47e268cc56123ed345632e923880df16240374bc58b663d6222ac13b08a9271e4e38fa4845f08bc7034b09846637fa1a4cb0906922f145a84349868a0d245034d13a3660fc263cc6690cda3a625e2c34314392e6e26f817c95af2b5c23f84811b692e4e5178a97071a2a6a43dc87b1fbe12042338df296cf3ff41e14b6380ca2bb2571c1df09d92b5641387de94832b54571838d14812cae0f8884e96472cac12282311c352afe5918abe909f213c4f54b5f9a4a397c11c8dfe96ab279454d832f15252d161228d2e9687213c80349cd890a0fca427c84f13992cae68c82331aa12c8e11e926696132794557834715352c166e38dcf08e637222b2c5651d352b9e5828ae7048608bc68d4ae795ce3502582c241048a08c47074aff8ab615842b38ee495db160c1124ae78466344a56ec5650ace39fa56dcadb091611d47624adb9d8611dc75f45f78bea17dc69b4ad79cfe120c6d34ad1809212447f84abf95a22afc6964ad1848a08c47034acd848634b2562cdab1b5e369c8908dac957f09141198d10950f2a1c6a282331a292a1e11882451c25295e52b8ee908d23b7a52bc46708fe3bca526c2032161291e02b80551ad1290e3089314947300f46814a058aca2f124fbc5a7011e414c05b49f38e263ffc804445b8e0603ec22d49ed9bda11cc6ef49eb8e260f2a4e9c5671791273638985ec938f0f941f1841a9387040425349ab84be05bc1d18384934b097c1d2827a933f1a1c0af84f909ad266e1f4801707c600a44ccc11d0945263e3648524931b4b6c993497f8ad2471a4bec5810bc525ee1c88f4d211642f24acc7b10a1d25466a180dd1b05250e2d9842e91df2214969839d16cd1bb637691e68f930ecc321832b057a214c3de87c911cb479c44cc1cb06d1221658482b515d9142e28586d0910714247fd485187262c9a3b9c635094d1dbe100827887b30e744d5425980ba08420e9c2590dea074c875893918160f642648f4b131d0f6637a90eb18164ae44a142598dea1dbc0e9c1d304b20d2c7d54259981624e4441889925760f640e9877311322d9c4418939021a23946058341110a293412c8389074a2b944288b2a9133220c49c8c0b07b2074c3b982a911de131c4e182592589220e49c8c0b07b2074c3b982b5055a2d9c4a18939021a23946058341110a29341c483a504b22b4457288518a36495a3b9c93907b2302c0e9855716124b5c5a781f30552291408684c709921dcc4e18aff20fa2c121ecc9391816074c1ec8851257a302c49c84c7134a226412c48519272302c428926503a624e41ec88511116302c12c931690a3074c1ec893918160aac441931710a209660a0888504b21bfc84f929f0b024c748324851899225ea1ecc9390eda302c0e98c7912fa256c96b84c9021a26f43b984c7138e41f44d241d38baa2d541c4897f073e0ea442883d912a227ac1da8643065625644ee8a0514520af4344870903a5256615689d313da27dc15e868921e642bc3df84f324e525464a88b1d03e60ab451b8abf159e04341a0815d2586488456284fb24563e3a4a8c5d5076a0cd4321895112b22a1c52b8709057a1a2492387b50f6e1f0441981cf06d125660f9810d129e2d142648773167e48845a1494f821a04bc19a894e92a3190c2ea870f055a) (ReplayFast.packedGroup 6 0x103463991b8a50b16ac2d6870493c327841568936980314d460049a78cba4a12157d321134e26d41578aaca643269c15882b512cd278e4f182b3056224fa98ec6050c754c6e38d867492d725ac49b53158562268a987cfa90aa216c414e530da4b204544ee4947928e279a5dbc7150cf92e7e9658b9e934f26844d38a9a948b14dc5db495b92b60aa45225309a36204047944b9f8b9a0a6a550c4c7173d283638d867c93fb27f41948aa0928f251c1578a0c93c724dc4f182b513cd4c1e09d91b8a60b0ebc14052f98c0a117a979c0a3014a16f2973c6250c5615425b2c3a707a122ce38e88b296b3302c98b8938965f302c49c84c916112a861928a0c953b2a8454e82b3056226a254ec9cb055e2d924dec9bd153a2ad2588cb111ba211fc6ec4b118902120c7694a9d855e2d62532c2b3056a2a72528ca6514a20e745974a8f951e0ab44b749fd93fa0ce458852c99bca11ec6ef521b890211fc6fc51f3a43626d2415c041105647ca93ec5850ca210422ffc0f70bfd387611f822d1c3942a63338e1895d3127490549818a8e42a2432c3e5081a49f2151c865054626024d3c2b3169d0a8e15282a3134d26064c082af15d1383e11f8e0e824b02ec09252c58502027c13d52bf8d924bda938c71b24b7194433e524b8e2a1b4c90ec6f9239d47d60908daea373194425e51b7a5a63e8a8d8c65d24b545ce72882e51b69452e13390e78d3e0e1a854c2631e2d41e61c982bd2146439c8494237846e3f8a826d14b22693a9e2478ea69fcb48743f64fcd814a10c27cac509024113868dc8bd6838b13840e24f8b883234f2408c3e100ae12b4006881108893c462b6863a9d4f18146e1c4db08bd36e617382f305ee36e26b9cd7305ca0bc47534d739bb20b8c6e145cb819207c41d8851d1ffe45fc3ea92bf0fa621243ea88030eaa0ad438981f70bda175c0648555086e038c2d280b10b963c442144735825e1cd419a4cc3873a187c35a42ab865e0aac4274cbb8a6e4b2265bcf950c6932ce24c928094a3296c5328a50995b1fe403f4ca9890a47d2652c4db2239325e1d483d699170af474e4c7b8a72174a5a1c2b5168531be32386491f99319e0a0865d1e5a0c84629c21306b530fe24c81c78ada0fea073c045236d038607081c701cd2fee1da812f0ee91aae23e847b1b69186e30d85c30d552fae386815f09f231ea5e0c0c922112e9e0fb82b5160b03247f291d095b71b941b44ad98d2e3e2a565c3a922d5243e38e90ea920f14d42a0863a91cb19848b9405f8726017a459c34d0ca619f2431cadb1609215e826862324e11f26485890700551f0e45988af00551ef619d833914391ee65038329161d1eb62a592dc8f3706cc1404795a1523ab41728de48f1b159c2ad8ec08efb157c2ac85631de91d6e3ad877d1702131450e477d89864b123adca1516ea131c5bd454b8a9614f42e942379e522c4a11ac33b0732187c17c420f8ca60c7203fc07f17f631bc62982350eb6083c65b83bb077a0efc65985e915b20af4565407f98a602d411b8235187e083c65b8c530eb647bc3cc873f015e02d43be8bc1174e015403f477d846a30fc1078cb718a61d6c8f787950f1a02d48b6877c846b314c11a8beb0f360efc1dd8c8d1952083c65b85a5195a13923cdcc53016a08de11b8cb289cb15846408d18846b09c411a8c96841f083c1dd83bf09ca30fc2d8826f004232ec1dd83bd05a913961c4825704f208d60578cc2841f314c05a8c9704e630fc3ad820f1782015411a827717d62e9c272420f98a6325c13980b504ee2fac6338039041e01743bec4171949083e61f80b50eb608b4107475b816a0a1461f45ff808a048a0c5c5a70b9506260c58d5b031235ca2e3c08f0e4115ce83c885e8a5315ac61b44e7809602fa272c08f041f13942948527041e096a272c20503861e04296832b8f26096a0e5c55b048a3cf48248cf08387322c102416589ce1394251405f86560af432186890e12187c44c88e503861eb442b886310c2143c33786af0d5a00f423e855509e6492c3e190f31e9a0da41b381cd0396073c0b081650b4e479c3e487b90f7a17942b991b1048a08cc02f81170eb620fc2e3405f898e1df402f87ed0fd21cac2ff85328efb42bc487405f80be20443be85ff888617fa02fc79b001a096c02f85dd080546c601e91b0a497187c3448709057a0cac47288630d5e13cc32188570cde22640e1886105f619843db8305066a08cc9738207215e492a973d0af13c5070e19582bd038523963d987bf11c94b6615e90f3022a25664ac87c2a5af194425c52d38c5e189c2a852d1877e17843824cf799de0b9c67b52738a0e049a0bcc17924e549860219260a593151c31d419183221aba963d02d07914b162648a16a58705ec3508382832b0ce40ca52bd89063092939c175005546d623d9272a1a711fc23d84691962136c6574d51802246d2216c44b1aa2434c25d86f90cb2077c09f8551085a13c2817d02f078d4aee28e851916dd4ad623f8cb4a04305ec81052af8d321a742a844738ac611ca092c01102494a7e02580a1017d4a7629685c68007147428c8002a45711ec6585139a27a48ac89c5291a48a499293fc483175949ce2418c208133147428c80990b5210aa8e6c423239a3ef2934c71b1f45499e5688c26a273146c89c518385e63262212d18307e5)))) (q (q (q (ReplayFast.packedGroup 6 0x236646c81ff122f245c55f491b89f2246a468c20303fe234247fc20111fd24b61a888b49257057499c48d1869a234248bc01d002a02221b1c0af122d0bfe2c885ee85fb0d8c17e82ff1ed524a60649008924f175c427492388c21292490c0c911f50d161a285910f85247687b835a918b153c29e88c492332c0428488e98de23fea014c1f70051145610081ff11d20a6488281db0dea145497f8525123214443d6491991d207fc10091050dea0a640ed85150a4a4bfc48c85070f59246647481ff0402441437a829903b6145429292ff0a2e4b7410086cf04f1145637a8ffb0a2a152c3d682011925245e2df92dc92271dac3e783c292173b641738ea2920b080c10083a51fb5240627c85a891ff152c13d48fd83e601ec0aa48b795b60c1a0bdc17b116d23ee38890088d6b07ec28981b88d671ad436e86b2859b0b341c348f98c5a487247bc5d70f8523d6050901c91db15e42ad82330b3123763558dae91a7193c2c543c58e1a455c1e248cf873229ca2fbc5f71a7a17f46a748bf88fe11a476e48b988f611e42328ee0831306246bb48b7840608043508386914f07c40f7888a8edf4bfc3b742a385462582451c399072e2a02448c9bd14ca4c544b447c38e2645f23b4c9e3128d1c962e9827a8e331bec36a46858762057c611454d806a1da22a4c6850d0614ca2a1c6f90da9007e28e801e8a771c94040443f868e07d47ff43ff87fe10fc7b843e98ab23fbc2bb8f7a87cb36641738d9e87c7081c7eb401f8bba334a00bc3e507d2005c25d81d9003e4a1c1eac6f30a49047e38c8c96821f3be46ef846b1db900a62eb8b42802f007c2a6853b0a92150c3e188b9002e400c87a83d5125e13244954017803e00a41f1801707d226643e188d30a92150c29d854d1172007c01483e3002e0fa4495811f021e3be46ef881f88ca37723e1c01f0f86266c47c47c3803e1f0c80183d5103e22dc26188be903f131446e47c3803e43d21f3c9d31ca90b76922844483231c348044025850209f41cf826e803f007c27988a70262207c28985110a0a249c46789211122408c48e89130e161a1c0af88a301920b741d883b70321007e48c9333003e23dc491401f91da00a400f8025002e1f0c47a81ed07ca4a1c1f383e90976077c37c84f1076a4ccc491891d1226249c28c815f0e121a1c49088911146032490a48ed8052007c01280170a221f0c476891691f3229c40fc4c5122d1dde8a08ec485bb14640ea8777106a207c16e48f7914e23dc28988ce91ef132448b48f587ca0fa447b48eda6661324491418f83e2057c0c745a98d0e1c3435742e9812200e42b385a907e60ba43ed48e38ca6283246ec4c712591356020856709a923568d3912e89ab307c26a48d18ca60c6a464c16f06fd231e0da80be8893146c28c8448918b18d487b863a918700cc2b08c81040922d638e83d29157129c36684a290bf157c42f4191832223b2453c029003e009400b87c29147175c489489f9e720fca3b4cf6d010112be37c86f10cf109662bf8258845f383c11742dd895e135a0c8c90b2542064416e90ad0ed121565b290eb0e3a0d623b9cdb91ae51da617d801f0a861dcc113876911891dce2a680290a760f8c00b83e91f560d4446a88a3023a132446885110ee51da67e48abe8eaf07cc03d91ca89831c3c26042dd8322242c16e92a0898303242eb82b30b221d5a16ec2dd215a228a1d5c313044d0b7644882dd0ed213047e4889f07560d3442a43ab802e00a41d5811d118a01ec19e8cff05e20bdc69f86cd1a85227e7c188d48ed30b741f283e910aa33947c1876890ab3e0c46344c19096231c47e81f921c50b7681c82dd215a232216ec54d0a7600a481c82db05ba4cbc31a884b1f92130446a8933113e0e9c1c98d4705ce34ca260c54d0a7600a481c82db11220b74997863510963f241f283e919ca1304263893089830e4c30f84c10ed3131c46944c1874e36140d88d7285bb42b4463419192164a8444884f30a9a00a400b83e507d205fc0f7933b2072064416e82db023a215445388f911ea14740648393021a0ecc0ae8689031e1da43b8873110d604a40988faf11f623f432884c0914f153401482db0a760f941f48ce510964cbc7e48635114e01ec44f84c711b9229e00b817f005204742a682db22c521562a6853b11fe212c9978fc911c618d482d42dd832240e444880290a9a0bec16e817f114e24a4482851d10a9229e453890090db04bc1da886d2155229e0f784f3265106464488191019222d20c8d039112213cc99f88a710963f24455815d11860e5434481ef02fe1534014853b002e0b6c08e932f117e18d4384861f22c6064406e9172a67f4d0481c933f02ba22aa9a0c51d11694cfe81c83b503de230c455933f03aa1f1c15e90f2a67f153429d85490a860f941f48129026e12ec45c533d8dfe0a6a99dd325121523de67288f687ab153429d83e307d218d425043ab83f20eac1ea52a1a15e242a46bce4b05ce3a5242ac2bd11ae00a400b88c3023a04bc0868329254236823ffd00d0ffe215299cc1150c46385299bc25f04f14cd60ef81d903754cce3289286824f462c79d80fd024d4cc61a683d2a65f0d34329831d03b23d5a306c60d08b11b1676182ed1bc91af636286bd0e094cb6304845ea64716e41ba826e9adb08b411f8d6ca6430e0c60a4c7387ca) (ReplayFast.packedGroup 6 0x3da61df8f711ed141c6240848308fa3b8a82fc65b0cae15420bccf1702f213ba28ac2830a2a17842ef8f43240d416e38a82830a2a19c49688f6c8b6f16dc38250438ce219cc38250358b6215424cdc15f133540c692c930d14293b6e05180d28cd340c433686691db540c675e86671d7540a62c58d328757161c1d5502580363bca0ddc1e103b606ea7f5c1ab033e07a27dac7e31b99314e62983569f4f3af417b8dc485a70b4c2a84f53847e08f46a24d739dba35ca7a3cf4f0aa13ace18591469be703d40154c8b8ada124c98e4acd959a044c08a8934959b2514086895693ef34cc36845bd84ce16f24f6c2f722e5266672e81871ae1258609f84ba928f2064265460b8c160b62497c2f305c63aca492cf3b0dc23dba48fc2f105e636d2081c1390205246e1948c8a84d309a40bb9034922f15ac00b4913852207a2454c8a9047a08fc6aa490586da3cea481c479099923fe28283d501b1238638b902891b304043088ce691a343b409c84609187065c0f4446d918611b46f984851bb911b6236846f1bc9230e4f68df49183029c0f448bd8ca6494a456c1f1067248d2454ce99048a34c2453c1e902da3c92452c323048247c456648a183e20e5c4898998913b182490446799dba19e22bfc57f0efd225e3c1872718fd22562339106912700cc02a82310101223e49c81131611222e0079090911301148d5473d895a21f439e912c910f0a0413e8267075d220611e88c290ff011408e475981021d6408b487d895a3d1a3dec7bd16a20d04503479980ae1e62411c8030f751abe31184fb0d5d1f2617b92c08f8b00447a947ad808641ba3d0c06f213d1e66256814d01d613344098723100e45923bdc4951fd5195632a813b09751cb60e090208a9f1d0c61743c58d0e13e41e243df82be24ba1b1cd6f05ce35ea180c4131c890aa673182e71c7d05ee27c877a821342546914023a362104200ec91f004604244478027003a00540bd87c8821304243b783a725fe1eb2084c10911fe232a084c515123e176408483631126222406683df11421c2c2a782a90601153e28a81fd0a9e221c15e805f21e622743e290e30f4221d4440454f840607fc8d888d1112a21fc263889c8603057428a80cd0a3a1dbc1c4820303fe229c44583c90faa1f348ae8f61221a04a4146863f06020c8444343df82ba14542ec876f07121a941d482a9114e222c4f98713202a0f244a385550faa1f343b88f61031a0a2c01c89f686c71dbc1b183a90a2a247c156817f0406008c00a817b12c20f7c6d082e722e61b2c81243df821a22b20bdc515018e0ab42ec876f071205ea1b1c91f02120d8c28a82ad07be153c48b88e08a9f05fc2a780270a7a0054944811d118218d439643df8a2a0ab446c83df02fe153c013853d002a3eac944834b023a18d439688a500be22f2396c203021a17e66da82e71b410f7e0bf854f004e14f400a9289023a22a431a8903021a187c6da4363804e007401180150f921dbc48f83890a2a0ab406385d902f73b941b191088213042448289248213247c385817b06ba14542ec876f07120edc1cf82a9114e0424449889711161474066815f0d0e13e481883c90ffe170c3ea87cd0f96200c7b088311f6a3504145857b07bd04260bd891b06ba009c00e8023002a04243e443df8bf20f7a084c515018e1c2c2ec876f07123b948848ec50b8202c405987d50f9a1dc43aa88031ec204244118f85051a01547d387990e5a0f748e8887ca083131c5eb5025817e4b72036c569255501a60368068a0271c2c30f833b0d5a40b48bc47c3867607dc15a87c2a01f05b40dc495992b2428a495c68912553ffe05e80bb027d3ff6366860524763ee23bdc15f1f6a445c91b46558972427c32a82d8880f1dec203437786ee0eba7f0c0f3032e047233bc6ff0dea19da7ebc5050a4a076406c4fc981ca038c02b802f012202048c080b89f5f0eb40df4fa9809a03dc24a81229f4b484412c4f7d8c0a124c7db459d806a44d402b87f10e461d0441b8081099244ba2cdc59d0a4e166a7bdc03122a13dc62c08fa4802f005c9874f6d802e4b9a7b5c017201d3d9600b90969303005c4c04f5b802e46da073c01701cd3d0e00b92d29e37005c9304f17802e4aba216c017085905e600b81789de7005c779416d802e05b2783c0171ff93b7600b90129d47005c8124a4d802e2932707c01720bd01c600b80709bbf005c8814db9802e421a6cfc0172201366600b8fa8843b005c10e4d85802e41c26bbc0171e2d1b6e00b86da9ae7005c7be4d47802e3c6a69ec0171ec934ce00b8f5a99a7005c783413f802e04fa015c0170055154600b855099530e4c85148b78fa21f343db87bf116d1e9e2e6843112861e9a48bc1ff0456245a1f7c03b07dd2b6e29c8ada92030e6c48048bf88f622fa26ac46d09a9231e02188c6992f0e948204beb87362faa285c6950a1530460208c10859b05cc1664c938e3a4cc2640c5631951115e0fb8ffe82eb05d422b4a8d8c9a2a32611c017050614547f04b43876a48524a7c391129d2b6e2a0908c94cb13e4936419583ea06524f1c2451e8526f628d909893370ed485d499983e24ab2486c32f221523fe1d6876e8553145447f82a9055a243247fd30b0a291dbe3b7900311fd258601380150239251e086887e92671c5c821493183b20c82497c4f92155)) (q (ReplayFast.packedGroup 6 0x397c889935b0e36351c29f90531f81351e2b485d31a8e160e2c18a80a6bb1c6c84f835324b5397e1ad8e5f26b9419623c84811b5d3f7e7ef84a9180227b2818c10d20c9279e56682b3206108ee11d89d293c327844f353858d9645aa9c1c6070c754e06305832d26fd0cde19e8337140d4dfe6d182e51c7d4df631692f6a6f716dc31d5379a40e182c2fc45b7a54a3d3a2d9c5b30b6d4d8e1dc860b05aa4d8c16c53778e1624aa9a5d34b25b14dd69af91249ccf0b4419042f59b523a1417a8e66a6a74d4c01f803b1ab54dce52292f6a6e30bb41778db4a0c723b42ad9062a6db32ec97b4b6380ca2d8c9b6536f8d76384a9b6d0e521754dae12f83aea6d32a346cc8a809d13391c1738e88a6cf03dc43f49c381ea270a9b2c15f10d94d8e81c92a4a6c34c7416d45b58b7216d4821535fa63a462a72fc3491cbe39546d182f109020b94729934b1c7e2b6c7c9535da6b60d6c1a49330a6b7481c38d867b1c264d668728352a6af08cc6fecd8f05ca37f29a6d11b20854d060868a64a5b336c417b8e98a0a70ef4329928493db19cc96c45f993da17e22f8c5f120a5357e0208d5ea55b4a142e95109a2f2413a764c3bd22113b0676086671d8523ee37f8c7890732a347b5469d8ba22a022f3d2cb086610c434e9042871f2a5c54d838f1561164e7308d711caa397c72b803b0abe0fc42bb87db0fba1c8c3938839081212ac9a280c90b26131c47d8a068b27164c2f38b509abf00e401e8d5e8bcf179c4944e03a68229ba5aac4bf097204ec75344759b1e380423a8e02865b0cb45aa4a5594aa3b2263cc7c51f863bcc1514a818e2a4ab252ac47f08f639e246eca5515020e3c52f46ab8d5623742418e9485572bc45bc8b49162e0aac50a4a8fa69a39ea4c1c983151d272e63c8e5f0cce398a4c1c9cb054e0acc4c149cb960e0a944e54a8f951e2aea9aacd99053d4d4e6ba80371b4d4d4615282b315ed4d3e537859114e14d361198e00a6972dec553859116f1344e01d8d12a6934bdc9a3c5b104f131ee2a38c7aa68b25044db84c713613f0e0098fc2a68712a4253850508c14d065c68b4f02f62e1299fc06f0b1248a2930c46324c144966d882e51c993c5642d8f1522494b6633892851e8538a661780b9012238a2882c1d9036d245e00e891692570e4c49546af873a1aba342c1f10d09005e00e8016855707d41554ffd8c464b627b2c48f1ff93aee8828f64930314dc4c04adb8a8e2b6a6cfc01d1b3d35de00e8d768d33183c75d4269819e09a20bac69902e910d626d848d0a6e10d4010853908bd4cee0438085267300740154fbf840e3efa3bbc1ef0eed21b60f6886c98e731cc4b64573806a15ca00fc3b7003d1a1628c8684a6670e7499c4735876a1cd2155c5d905554b661ca92d89ff31c3c7fc4ee5856a3b9230dc70f0c35330e3848cc2a0cb0e548324e0f8406383a998cda305ee398a3d6ca9b067227920cfc1ab033e1eb2964c2f105e6373a169c17305a5296e23c8a5aa0e341c4964532d9b220b947064df59b4e0b947214a5b88fe37d2528ca5b14a1143625384a90a1a1182199ce7f05ee369a196c33306592a0e0f68a82a653484c92c51bba37607fc18c509984fa4c741374ee188e24264770531d84fa0db41405315a20e1b1294bcb5d073a297a751d2971d454c3e16683ae91570e9479d88aaa61b0d045ad4a2586760ce4512530b857a057445b52ffa42a287297ac3a504dd0b4e3b782d307093eb65a8861f16a50cb6503832d13f505de01081771f59488e1cc8ab096bf488c5af52e786a20eba817c70d205d4626386918910c14b76384861f0cdd0b4e13382d30705425e8a3824e9fbb04fc25e40a783d2029c1374fd59faa425c7ee846c9dbf128c07d8edea5a703ec996504fa09e1c124f6c10513d94b0697a82d4a55f3b747ef51cf9dba473a956cedd22e61adc3824ebb86e20b5a054c0a9086135164468e5305da369269fc1f107952b9e0378ae6879346241e442419a7e090c1208d449a7f3aec1228d3ea557122c23b8ecca05b081c1118fbf816a3efa3d0c7a123611ab638686ad205a4332950c76f037a06fc022816ca50f077c0568cd2a4db4654252526188ba21ea1c0c38502e6182c1c05259877a334c01581e901fa0c82870c02b0b5e05d2845c0210b5d229645290e0a0a7414c8458550a34f04ec8d35253955e27942638aa889ab395472c8e5d1c7e135472d52459cfe0b9c721523b90f234a291ac91101f6129a1bec3bd028219740f4837d0e09487e73682451a4d48766d282f71ce1050e3288142a42b287c501805f13f548462ac85551cf948265038b51098e2d2a8f8ca2106ad15962b08564a397053c0a98cfaa377417c18e51b7a0be0c828d3c44f097537d68388df4a3033d3c30484a6a2fb0a4c12551798e02079425f469b8d360e1a8b9cedd0ce94596350921ea2af162c2a84a83821a2a0a8a8cfe7045122f638e88bca2830d2c12a4d3d81a634f288bcfbf2107420c16c510b89d21162884d05f0e09440e1df829b053a019c85d502580324092880c9e5021a28ba879ca65155542ee7df82268cab070432a5099890e11b284bc46d09163f5284ac5ad0d361542812c00f2049413e82786590aa1424675582e51bc542368dd8080a10f26dc4a089a1121a26224c5c9c1137e262c02f8996a03340641c3869f0aa1) (ReplayFast.packedGroup 6 0xa84131905f22ad069e8bf8a12833701140d3819b20dd2d5e1738eaa941f35fc6c64a0b9416283c26184c71429283e50784c516b5282e5b08a0b09922d5a64fcb7116da131c5094a3f8bb2175c51f4c7996920e645be4bd3822a044c4eb46a38d46410a540c7631159160641c858115012d961798b6385c63ab234ec5cf0d392a5676988fb88fe11a476648cf919e2d4c1ce8a5c919f0e5c46747c59b321af2276c6c10d6e3b221bcc1df220908be0d681a103d1067e37a902480b33c5c2764025804a010c044819f00b21c748759142833f01641179131004a010c3e2819f017d08be3e28025008602fc1178379090f0ef41a9422f804a1f1402180bf00b210640578bdd033f067c87a4059883201620fcc5351fd9016602c8359004a010c3e281f916ca02fa0fcc1f90f8a009402180bf18f21bd4381819f1ff507e61a4802500860224032805906b2395411789d280b3121c0128043003a1f147e1808919a601640fc848711f601624f3c2db254a475202cc35b00b1121e24380250086022400e87c519a63f0c4f381f983f2450a392d1071b4d07e6030804303f23e0c87590cb0de61bd49098ef305b6151c29c826f0e49279e24388fb804a010c04483a72285121e012804301120ef41ad83491caa450c0128043011201941bc819f1b463974243822f220d0de60218197034641ba02cc02500860224032806311f60c7a012c37900b21c7402c80251f8643ac43f437980b20ee40128045003a1f147e18fd9011221fc031806103f22d9487583a703d20d6437986f5265240941bc402588320092236cfd508da122477049278e361c5c31b491386b60d4c38d864d8ca619d21bccc1506f209e21b7c36f03420eba2dcc5b51e85087e87b83ae80b30abc02c416583ae360a012c02500b201b67d582ae804b01b402c8a95004a0abc7c490af09e63f0c38d88b326c60c8c10f81650cea19347db887b07d31e544ff8dbe843f016454a8025055e3f0c38d88b326c63e2485786cf26da19d43268fb70f2a087c43d910680db2a5438d80250646007402c8417213e19449ae8675215e3e2403684f302cb0fa41d3839f075205945538a93156228bc7fe8a9682cb059458e8a6f16722e349958a1a843f1c7445983b90cc2105c9038e130c163c143ca8dbd1b7e35b48d4823f17a505964f38e1d0bd2364a012ca951f861f1400e8059082e446c5b186710ce6087c45990af124e123c96b92b30c5a189c339867104fa0a042da83cd073e3d0c01292d10a2a1a8c46981651225087e88d801d05460d4c28a934d043e3d0c4f685b8843f087c4694c1b8ab6412a5b1d11b152a3f0c90384a9094e1c6c2828fa32302118256dc27d26d60a0254ac059082e0d6484f934524a60acc6a349ff847e441a4f4ce011c861cf473b40598f8a0162493d28526f923b62a3842e8fbb47a42a38dc288eb446c60d43f1869231321edcf8906b5016600e8fc3083201641dc83db008a3f648d1887f011207e403180611b0a432c0cc819b07a20f5c379871d06b20c848c58f3b09410f6e02c8adb124e2d8c47683db13d10fa67e08f050a6a1504703863a87b71c74330841915fe3f0c9709353082e01cc6fa912507e21f843ee88190e4e0fa450a8aa707b60cf49bf43e99bea11e4240846708ea36a46d78dad225e4d5c22f84dd1e090f6e19183db0cc2185450a8aa7135e2de458b81f3076a04bc7c490af09962dac1c484f30d9a146c32580c90bae3d445be87510e9a1d3c3a9870b0ec61ff442186ef11fa10e435985a30d060fa24f4c359159618da476cfc315b62d8c9709125083237d449389e90c5a016438e866115fe4d4c857850507e21f7439388ed1bfa44447e08f0520723e422dcc5b904f927a61ac937f224a19b454a89e9064e27fa54ac33d06522a525b1c05915b63f0c1dc8b63193d11d62a086051f8223b423a460385e2180a64fc359189f4dc4998492795b6016420c8927189e327c65b92bf215d32de1dc85ad0b5632ec8219384993f0ee400e937d0a7e27b47d5406d8e3a0ee44b6925b25ae19440ec8c9f0c0a3f7c03683d6989f15a41ac8c4f270a32da493cadb00b20ee420b84191f86249c5b1c71d26f1249e49386550bf12b6e56d805911662d8c31b922d1f112d8e56d8b63082e427c02c88b31f863e2485785110a2613cc9a293751a8e494c13e839f04ae4d3c0f78591143a2e3c8188b3a9a8f286c5bf84c717152b6e20b909f00b222cc3ad8417213e10647e1934315b617e25b1c05911662d8c8578c4fa57e1b245224b63882e427c02c88b308323f0c493cad726960dd6254851118f64d0a02cc92700b20dd48d18fc321ee21fa1bac92700b20dd490c8f9d1f861c6c33e90e50e024e02301c2e51c810dd6191807306ea2a6c55689670e2624a45524375924e0d4c1de80591f8609f4140935b26be19cc2da837516c6313a1bac60306ea4dbc1d786a30a1243d2627d3572249312e5b585938e2624a202dc76d2681016620b841900e60d6c1a48c4f189639546b88e571cc2164c6e5803b000e014402c805b0fca02243a580451b4602e405b81ef03024162547d1071cc9249e2df8a8f15362ab44b389e5154a07dc19c8926951f105c20c8fc31a8e08bc547835b06a64d6c38d935d20a615a49be85d3257e468c7d78a8d0d963edc0c48ef914d1351e20c801d1fb2))) (q (q (ReplayFast.packedGroup 6 0x277c5278a59057a4baa5d0c98b099224ea5b4cd7708aa2d96611829896bb0a4c6dc43939f820e4a4a4c34b212d24ee49d8949127a017c4a5450da46a143235ec6bd16b907fe6058ae509862c22053c2a31d9e2ab42ec8a8a814b07fc2a580a7043e02924bac24519f61e761728d22843f31ec75a936d1f260eec10f40a5814a093c48940a5814a244a112c51f0a420892052c97518a608ac10380a704e609dc0ff8323083646648a38eb3220a3ca40a0879d03f617e40bf8add040e02d40d9819914aa41c40f4906f014a49140208e288f3b10ec1c485bf075e45947018b6516d217643ce8fa50e1e2d425b4caef00522b7a4bacc531272029c139827703fe152c2df841b1fce46648a38eb3220a3ca46058b69074625d402784c902da1ad4584497583f624e410380b507120c8c0d981991ff641c43788c2b23c2221430f897515be26841568b4e92eb07d48c490cf0d1225d25b4c43b071216fc19183af22ca380c2ab8b659f5e2552442c88513712d6e5a48a15121a2c5a4dfcba516d20ad44e748f1937e2d6c15a8ba0890f0ad45a440a791e2029c0ff854b049e121c75a48f19226029c12748ef83f643dc7a5851311e10f6647783d8814f413c0ff8f45014e09e410380b50a96106c8cc8fe71d662d940fd80bb017a34f25b2c27926321dca053c0a71225242e38d9172814f3d14053437d9cca39c423f8a8e814f08ac2d88207016a106c8cc8fe7228e25f47598edb014e242c5b240a78282147c290837d014d3d167a2904f840e02d40ff854b1d693d167a289129edf147c9564f45840e02d40ff854b1d6a314e10983570e3619d4328919891bb237454745818b9a3d120ffc1ff083600742e785d10b0123462a08f6f11a107fe2e785d118a6093c0ff841b12fa106c38b91992292413a629c5cf0ba20074629824ea09f22ec8274d738402085c1498d72a20b093c1a791469c5f046c71750cb817642c605e802aa1530c2c8a74eb598f6300475a936c8b07081c05a85cf0ba2160a629c207016a314a2c0c35b06a60ef42c045838b0620e2629d36918a52ca6240910694bf2ca41c88a5ea117274c739507793a639fa838cf01062249da309cf6b1a66184a837d1071ae93f66109824e9d233a447ec4b6384f21afc2e785d106b60d5c127905f04360c2c5b1505983c206de0ed81b69ccf4cf4733504b849e0d3c85850319446252c5088029145138a61f990771c5140a6127835a9ffb145414d497f92fe07042534fed8a2a3f7e611829c9fb3274c73c4e919d2209146954b2d965a298a669cc2b0246334c07a83209ccf35dc14c81e31cce308a7d8cfb108353ad64f690b49c3f3f6470f48f191e23ad437991869c3f0bcc6aa82311c3d3f661798245046634727eac7910382128a1c9ca730726294a7e1c39d1545184630884a0906b176441a4fc1873a0e4459e49a393461c127d8d28512fa1c125d1ca5d07222c9a0b9cfdb21de05cc9704b65a20e2d945d147198dea1c625b2d10716c93ebe4da89a1202a25e22a1c6f30a853e968e9884e89d311647db908b09d13e767df8f6a9e6f3e7425e4a4182ea0b524cbca4110e217644cb4a9596ca2a524cbc957132e0e5c1c88b289e570bc41798de49857004461549a39f7e178a4cbca7d14be07dc42749579346255c1c689969ddf441c03f40ad815a04fa112cc010a2e089426f8ee389ba3cda767ca2f15362cac5564e17a152385a5b1c6131ed5242e7678b6312153b3e7718ece97473a841738ed28c1f428431e860f21912d763b785d116b92e564e0861f16b62e844df8029172929d653e8a5f12ae00a453a4b5d8daa1bec814460d8d2a18324e0cb5d17462e5c01489c0947f29f44ed8a5f147e1db442748bf80363cfa45cc8b9117d3b1e79591dc96833b1c5ae838b16812d8e23c847b16c53b8e23c847b1da53b663798fa4917f22fc77184671ddd3b3e76c847f1d9d3e9637c86ff209d3ad60df8fb12329242e75a890a9f470ee433890af250a4afa53fca4323ca3cea53dca7b14fd3b362b485cf1bbe13b239ece111d963a8439e8ecc9f3f129c0e087729d6b0bcc1718eb49f3b1be437f8701209d2bae903860b0ee527be4ce838d12b90d06575834113dd230670082591ce5028e05188c09f0703d48ea4f4f85b2006c06992409e2f2d4c590832f143d0f2638683c887e30ee41f84f0585e63b0a1ecd31107b2254a77cd22315353bce0f192869de304640cb806900553b8631486310aa1397e05e80bb1d45350e04d80be99ff350c17b8cfe9c83182422c496b92d625ba717c1191b7117162e282049c3b006c0be4d8da3963e7a44ec4a72686497c44e496992de25a4264893694f7131c53d488d911a36341778e70899f15e42674b9b8032006c5cd806882fb00640be8f009bfb417c18d4def88fe12046e74dc380f607cc26049478fc2199c4a34d9383ea27aa2c3c6cd191501ae7948b13097212ec2c3806a9b1b22347294d8585b207049834d7f8c16070407a84a490a321445a94a5b87160e6459e48a391464a5a2c9cc9f2412351c2c99344903f0b9475043e587ca0b9417b8e2e821f3be4087847d103d1a8e3398f4f0d4526ee52d907091bb26ec46e8b5d072a2ca26b6c4ad1f4926ee46e839b071a2d024a2c9bb128a131c4df4aa195422e8265bccb71de211ac6fb4cb788d2120c6f74b619b32) (ReplayFast.packedGroup 6 0x742df824906a20d3c973829b07763ad470982ab02ee070499d80ff070d0b4e011802502e627bc01180a506220bd40b6822b04920d3c16942f598f643dc66342d386ea243c3308c7b1802384c3b981c105b20b5c253887b05a64324584855304ea0ccc17a92d926a623521bac29b053e09d482c4311804600940b68023014a05cc63d8c01003a27bc1158249010e0d441a78311198e27b42318eee862331ec18882790536321c05f899d05b231ac528837506f90c4663d85bf0ee6070416b825f055505b601180a502e631ec600801d004a0d441a7863d02da09cc18881b321e90c4643f83af01e640641c385691c2505b60b98c7b014a008c012834f0c7a0d440428249045600744f7845d02da09e414d88c9036202ec99d80e702324db445c891082db008c00e8045004a02140b989ef014a09241a88c7b069e18f422e816d0456198413a85b114664bdc70983830a2630ac89388d105060c445a0873c86232a541888467125e1e2a22ec22b26324d9c090887f04f2118c07985b125ee384c1c18a510e79034e6e882f71da502964f7817318f6008c012822b0492034c85a8a4d04ee09cc14d80a507720d2c1e7839f20fa117241cd1070f2911762fc83e51b7a36fc3ca85770ace441c0e1c48108fe359c6ca803b00ba070a052c357077a427c41c889d08ba029241cc4a7107129367c4817318f642d40698023004a021c12489ef06ae0ef484f875b149a2276254851f0a42141444e4a4d98f642d475d89c30ee50aae253887b0555034e0b98c7b216a008c0128087010a08ac4f7817318f6007406980e726ce03dc89380bb1c5e118c2488a33074e0e8c52682db220e4912527d1071cf528ce04281fb2541034e0118025049208ac0b980d304ea09dc98c829b017606c499d8237117203d44648f8912232c24477cb4106f9034e5198023004a0214124822b13de05cc63d85bf11de09cc14d838920ee215c25081b310fe00848d38d47268a14840698c9f122200a41dc920891df3e241be8357213e1d6c47788ce9467008c0b98c7b1466009404382490c7a222407a91950696048c1d188ee9467008c0128087010a09244f78a3304e60a6c52683b9079a0e9c792887f0042034a526c357181624e484f93169467008c0128249045627bc0b98c7b1f120d5c84f875b08c623bc467873da20e1cf24f3c3bb05a9265e043933b11a709845b245818b024b2a41cc87b1071234690581b1264121a600e93190176152a41ccb090d7b441c19945f193a639ea22ac86914150dde1d783bb06ed0a166f082e51d5106261ab91ab25dd05ce011801d08aa1c544f785cf0ba216fc1918a8d255e45cc2c188390d961b2435b905b11a61c0c9929003050a04840ec80250be208ac1a784e90a8a062413a810f02e6265c54741898242043c0c4454592722b942628b0888b749641ab445593de008c80193250d7a1c0c37a86ff0b9e17440128249010e115413a8bc5017e321c519809d254a178c8778d8308b639ac0ec835713ce43b222ac023004a09244f793250d7a1bd437f85cf08aa4a942f185450d961b3c1d283570a4a075c0ec90ed1e7649cc250845a8a8b173c35e89ef004611542f192a5004a02140438249264a007438186fb0dea1bfc2e882790b9a15146c1845b0a2239ac56081d906ae17c48768e0f11a24c0222dd2490eb51156012808704924c9400e85d11b32115422d82731465116e0428087003a1bec37a8279052a098499d845b1bbe2b0222dc5d11b321bec87085e120061bd422d85250daa075c0ec86071c424ba222dc6ff0ba21b24290845b149a184a519ce6706ad11560438b6908aa098499d42258b9e174435f82248d7b27bc011801d14664c9438b802504921af41ab4a3f803a321c78d4a338b9e17441d486bf0d8e0892518c249004927be20b802293bf412c489498fa32a46c2142c715131e45ca0e1c2850385276e1cb8fc2910b302c30f888486ef07a41bb8704831304840c48a3e9353128411b84608d7b173c2e883bd20be13b435e48bb92fa451c45d8ec886eb2c241ba909f1f3d267658883d915ad25a67bb8d28927b382c1188d30927713145a548fb83ba1492434c945142a0ad4550438d856a29f41c68b3e9047208c49f84c91351208e4f784c9126a0e3449e46b394f6276a2a5c1a31de10fa639682d686230bcc47d4237a60612a2112cec906ad07fe03f8bb3220d02960ff85f8804702948568f8907520e7c2a586b303fa0ee44118225215e300463d8eb5083608dc18884a71e762e6c01143119116465401142378836118c185823709220fa42fc4225869a16fc11290af157e13cc20d83fd12d20c440f78ab110d22aec54c9377156d21a6661886b100621a455a91d1156521a626489e4862328cc51884c913a108961898311215e46647f3822500d5208e7c4839f03fa1c7c85683b906b242bc7d1841b0cea2c4c328927d157e006c4458b9b06ea21ec5534297a29e41f414b92c08d67093c103834b25123e241c485bf064642bc279841b07fa24ec3598823163e2e3c50e932b16751ace90a89910c3e1acc434886b0f6e200c86d8b1523a22c724c8ca73167a2dcc590815d0a3a0324436493b9276277c4ae89cf133a4cac4c849df9312265402f89b882a324ec5668ba102a225744e7899d25f62642411ca79150a277c41191d093bf)) (q (ReplayFast.packedGroup 6 0x5c4528349002e28bc4ed8fa687b3005c12082d107b213a218cc31b0632150e3798b0c87b349543de8d45110a0f6475e44e985a213a4042801718f6300412682290a860b6416b8c87266d090600b82d10b62150c07a887f119e09043348aae8d67104420d469d84be0a8a2d8c4e91112150e00b889a89d3005c12a42d18e2e3e1c168438d8546272a168c0170ba21c5c00e87bd05a213a456085110a821a5c44d8f3b24d90b4600b889b111a17442e7801d02423e9c2a18a7f05a2097c7d9827903be41cc79b88630b610b461c682d10d3a2cb21c6c957071a297a34ec1210c420b445048dce8b63282c1cb86b28b17366c605454398162c24447928a8a47005c0118ff7215d13c620684b886df1b9c6ff4215944e29720d6c9b912aa13e44d941a191f64a120c4c2d7077a0c3c94240178a4609cc0bc80230ad6150c38d81890a4a43d420c8ded03ae076c0ee83af180231ec709891320a6439c00b9117049d06260bc85430a46008c6008215031206b428981a1223e44644ef418982f2008c2a1836f042a1c6c6f690530a4609cc0c483af18f637b42d68177077614847a785f886df150c291802302f20854151858b22323004330818908321484825836f0e3108560bc871b0046150c6f690530b5a15ac99384f30a52148c1398661031200742df8323077e260414e9103250a081c12482150182078431f865124fa1b5427883a320fa17e2278c389075e439c15d81c109e216c434e8a07168e29745878b4d0a3a4d922d8d0310eda16c45a98b7300522e3236ac4f30daa0e8c83e87199b7e458c0e58dbc8dab0e241d790e705760704278869b0d3a281c52e8b0f16962d343b6899a8d3b474c430902f0fa21a1c3db830516351a6e4dc8b53056a2e322d8c95f132627244cd89c48b171054882452382f21c6c29180230b1615ac87a8ded264e300448985b120a609e40259143190e0c441554613a3c60a740dd80be8b17148c0bc87151c261b522a1c0230ad605e400e85cf239d148e0118179031200742b5852320e6481c88c869d0ba61c6c2899053190e2baa291c02302f200742b5920722321a749a385d288ef0ad451d40d18ba6300463d898101a2005a168c871056a208a10cd3451a8e48240148c9e82f30d6c0bc82ab004505e610380b505a211dc0c4801d004615ac1ab821906160c4c10d85430ba631ec2d685b1250a05e413b877282f309e429483f90ad611747b78523094a05e4807930f08c1150e10380b50b9e1c5c69989a285a311dc0c4801d004615ac1df83570426093c4c089970ba6417c09c832102020b443e284a489d31c5c6998ac088ef0d6c011856b07f6011c127818906ae0c2c1098b2f0bf11176209909e88b73a2c6d784771d290e0e1c184c913aa24d44ec802913b911564df84c920610e0e4ae8a63150a00a453c437d856a29720c4c18912250dd68d5837485a708545ae41bd842a36e20c4c1bd04e60b4c011877b009a15ac1fd801d0b7e06242e98c0118f60aac8de8207016a09241c48463003a0dd408c8199034a0df4780835700563ca40458411070639447478e851a6217f4077803310210e0e1c1845185ce39321c1c667136e08965a88b8b00522dc20c4c27304ee173c36383ad255e089408e8b630dfe0622188cdb904510b4e0de827300461dec026856b07f6007416985d3180231ec1558207049202d4188834f06fa18f41ba437d823206640d28fed20950dd608e83af01e6439a188c3571e52084c5ac42d38b9e1b1c1d692af044a04748d581d308a236620dec0230ad606f42e9804d07f616c413a82ab8832093a13ac207016a09e498c81190db506f600e8023009a15ac1fd85cf255e3fdc3bd8357055606f480191aa837b0ef42a1801d064209d40ef81d903c621a40de8f2485570d5c473821b0a86184a13ac7190a86162c30941c3816a315c43e8c5c82e7339c2a08f3e814b35dc14c81e10d35008e0b980a50b564bdc01180a502e62632011c0230386009211bcab115562aa45499079152d070e011832302e627bc05281c30456092404383510696265c01086ff003a437c81c86f521d631ec16b8f89215e0e243ad84630a0a20e42798105268a08dc5c08b87171e2c7c83c8b3a846f4854263899103e629ac58c92fb1669070e0b981c3131a02920e1c0a5038605cc01189ef004a08ac1248087046e265a0c4c0f10232062211bc0210b564bdc63d86fb0dea1bfc00e9207046e437c27485251ff622e40ed829904e6097c22a88dc838705cc05285ab25ee481c0118025049205cc05285ab180247fc0e18275131a265c2898c8684eb02942d581731802008c012824913de47fc0e1827704ea4bdc37d86ff06ae427c4c68087003a334c1158997059a04e4977926108aa23ba0e1c5bf004605cc4f780a50b56300497b81c304e60aac012808704921bfc00e83571de64bbc4e1899713190aae1c48025010e092437f801d00e60c8c90585e30532033c06081e321be0d5c97792611382282c22a819112890a563c98f0b10b638dc8b68dfa8387008c0b980a50b56300413c8025010e021412486ff003a14842f18261052a116a0b6c559107503fe9b384a0814b008c052817318f627bc0b682d304ee09cc07f890f07460bd4012822b04920d3c14d82d721ee0f942fc8dbd1b7e1e5458485770ace070a07fc02518f6) (ReplayFast.packedGroup 6 0x2d6436a82ef20ed0346053815102d60f640a88d510b5e222c023816b1f560ebc1ae8c0108c6029c12682070ce208ac13b8273071216fc0bc92550e7a03443c5869b210e187c112417984523cb410c416b8342008a0a8c0a70456011c1c485bf02a219c49b9816b02f231ec0c4887b043a26ec284817c843b290c22c8f2d0f2a3a7c6f74189972a4c520bec047189e029c13983890b7e0ebc28b916502fa0e0c43d8455022a070431192550b16373a0bec8f1142a2e549128a7482f305447d5416b808e029c0a8867126e60934115846309523eac289851f075e20e410380b506e225fc92a8317250a268a0a8c0a7008e09dc139801d004615ac20c84130a5237b4155853f0a8e16ac5228207002e02d41d3839f06960f341e78189250a197c0bc816b050642bc279851709a6215c8b185f907ca054406e8f151b1505e610380b507f210b48d3817d062105ae1f09150814f009405340d19ae2388c72c82e91ca9029e0b5804701a20eb405382f50cf505ae2df80a7008e229406883a7075a0e8c10f834904ee4dcc0fd821d0a4a1bd40bc804704ee029c45280d1074e0eb41d1834926e631ec139816b05b609041fc8fdf071a2aba120c8a504ea0aa210ec51302f32abc4e5927512a103460538047114a007406883a90d96173c2e886c70cf20abc0bc40d181a2029c02388a5071216fc7d5867b0ad222745458a2f1536405455640d1a6e6029c02388a504820d241d78273003a31ec600817905462a743b48275122e13242b58ded03c2033c44880d11aee452c1fc821c84eb2a743b484c9220e3b02120c0a71f55087e4b88963126e25bc4b2861f0d121ab20bcc9cb155d029e02380a7027b0ea43658016814f008c0d0802318f637b409e86610826011c012871b014e414c7d1839f05ae1c6209ec023008e05e409e81a18ff2148a0bcc3a90d9605e209ec023008e0d6422e83bd004a09dc6f68c7b014e0e7c1e7937303124a14189883b157e17e46df916312d6260c4f0866701ba05346b340a7803a087c00b4047803a0684120813d008e029c25b84ed003a06841208569027a173c35b86c1008e09d48b580a70e7a12dc31c8607263e0bc42c144eda006048225bc5cf11de3b82053c01d048215a409e85cf0d6e1b0402380a704eb3db476e92d0814f009409e81a1008e09042e78569003a09d405384ed0c72181c6fe8f2d05263f8c46e841a87af012409140a7804a090409e86b7008e09d40d0916b0d9215a42df86390c0e219c05387f920e6229425b40a7848204f43648569004a1adc3608047077e09d40d0916b15220f5c85d8b5f055e029a2c1d31f05c636da25bc1bf096d0f5e31c860715220094007801b0246229405388910ed24c7c17181131b6d09d6023813d048215a400e888d0c5219640ed8e6a834304f412080230d6e011c2e7905b003a06847c4835704260aaa0d0c6b70b9e416c01186c10ad20684276905f1d9a430446e835b052624c41eb41a18d6e173c82d8358808f090409e85cf0ad2007402381a104e90fc60ef8fb887c349e41fd4275803a090409e804704ea0f842b485cf0d821b24126888d0c72181c58691ba87c3090409e804704ea1b0435b8255049a021413ccfbf045109d609e804722d6090400e82a304ea1fe41a48e5305e2368a13ac6b70d820fc40128569114a45ac2e786c9014e417c7d840a79522397472a8479220d011e120813d0d821b242b485bf003a0c8c01187f904ea18b47d1858320e60fec0df8047049e2afc0534275827a090401186c10d9215a41ed827520e60fec8608011182a3ee40eb852484eb04f400e8241111a0aaa0d0cedd176d04f609e81a104aa021c126888f11de0efc120856918f64c9c9b682751b3e0f840ed81e304f2350c289861284eb15a463d936d07c209d2447c1a1027a19c409e81a1048230049b98869849a1b6e471915083ff194c36d413d922200741208569027a174c068871b20a504f60d0824103fe18dc66388b50c0e04f4151832d1ca60b8c71f41ff804a0904231888f093e23ec02481ff10d2106a447c1a104824dcc45a888e92234dcc12048fba6920902477c21704992376839827891ab281c50d88d1856a2502447c025114a223a44ec01d11c60342447c025054636344f24671883209520d0c24100464db42b484990ba64dcc33886730341037e0fb900501bd1a7642b8ebc8483090434e867a8cd319a48fd40ad815a12ea446c6290d6e1b047ce488585d63c123ccc46b0f3121fe86182d090e3450c51f48638e2e2b0232cc01d26a913c632c84f090c31274940483b803a26021ffc2031be50f86100903487670f841ff42fd87660bf2203c3dd080d208e1cc90128d5b0e643564811a42e0952056c1df03c602b23e2c08f185e3e8412d477b8236046401546db9de60c7225bcb9315362a94556802912cd0b6625b81e881fb0b6416b80fd1f65195e1098d14827b150432b813c8483090434ecf89002d0f4610380b50db50906168877b18f6090444d919501ea18f45ed83d1111a1f14132869d267609523e2c27921921b6c37c8e5e8f17274c76142d185a24b247d3477ba006090239ec34924aa3a7a36ace5d1c4635c47318e551902023c334c03b234916c6573841a89d3009445243d9911209521c2d09507090b4617682eb05de3762120cf8907b200941ec82d10482))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d66018814d0eb1045e8fe8116835701ac99f413f8356028426d913b10fe3f342a3813e928b4aac76b487583e232722bfc3dd0afd101e2d284068ef30edc3bc88748f3f490c3cf428d8bb20a3217fc70f05fd24de49b86150ade0bbc2868da2927f009467d49378ada1da43338413083236a40e58cfa8fbb154469992850dad1236303919c886b10d424683fb0022004c3ee4935a58a02fa498d3071ef1126e24d81208db7080436d42b183ea0ac20ffc01303fd1a5638b8694918b0d3c01248c387422b62200d00311890ece0d181dd11850d8620083b280b70e7402d42fd86c20bf22d8c22b0b6124be1de9070923f00745b04917929209522a5c0490a9524461df8d72804f009c66948fba20a09521c0c3bb07010a5e8b082968c070e2430148f19ffe476a477c62d153d23762828fc68d2b1a5498948bf8c9e19f245dc41d1b0522e61da87090c861bba45ac1ed116707bc0f8893e913b0d5c7ec835a8f2b1e5455183971469174e28685d2912f35441ff489183ea0e5c5b388ac911f223c389870d1719223e5a7870b16a5223614092f504f91da66fb8db50ed220ac6f2487fa276136c2a38fcd08be477c07d47698ed2106468747699b6a37dc0238df90bd21d1c2098dea8e0709145d747018456009211cc0330472467c3c187270ab615e4883919b09921b5237bc2df0f590fa60e083e9204229022e8c05722b644d21bbc0bb1aa1079e2ef876883cb298423b895283bb07742e88c9483bb17441dd83bd10fe077437b81af03ca1c0c0f38701077214941bb8e6b241511d611584748f931bdc1de87010772457a2e8c88f0ba2223488d8c8f016a2eec62687c919591746446911b22621742447c025111b1fe4115888d00fe3bbc23c8467009230b48938cd4911b118c24f8eee84df453413742c98d1a0b2483d460f89323c4216cc16f0c1e0dfa079c2d90e09034607980d090f3169c79a8f3090d300e4433c23320c50b468c582d090b704349374851a0c2219a3ebc71307620cc432187d708ad0e2e5d183970716294a420ced9097120e68d48667226d2046678904122691f262bc8c110f061c9c3c08f0b0ace08b48d08be112ed1eb67288eb70f5a17a40238eb88f5b1eb475b87c91d621d1c7c547c988261eb67288eb7047e156c5e48eac8e8f156c12288971e7916562ad824500ae160a272cd1909ca1e0c29685948173023c3cb8747107e2ff405c839503151e561ce839914591e3648f921c8f17169c2d28e3c8efb02447918841208d1da6349902686830d0419d833913e91cf650a8a2526191c66962933a8db7366496f40d39e56034a36ac0550462160a2e2c5610b891b4e29f853720d227da367cb4907162cca038c35700e20d6a363cad507e512be25786d08d8300e489f91f689d308ac27446bf985e21040c546b78a7214d445f8ce68d5b070487d90a48cf34a4c8d84671a4f6263a0a1d0e50285197e25c91790e0a137496946598ca64202158c2b106860f2a32ac1b1263118e69058f888c27400c786460b808a013420d4027802a009c09145d187720ef45484337866e1eb212ec5a704b9173e13e92c504ca0eba2d7c0fb1d4d16ae282844b1fae149437c924e8b171c14187907c8b0700cc8ac45578aae34b22b5ce4d048a348a2abc14d1b6115167098a9e8a530e9c140445388a6145a291c5350a72420a286c56b0045138e6df85e907b104fe2548feb027e143225bc55d0aaa3a62108c579042111662b7917288ab1a5c38b86d2885b15b433985b51e8d0f96048842887c30c2c5de8ce687b31f2475c82e51bf10e163b78384871b1df47ba4383963a017c59c417b96de2d1c0bd8b728153138c05443759a760b9c6ab43119a72355217acd3505ce352a174d31d188e4262155d31d075d0a76133827a84ef011c1404275a6320a02139c19b1fe909060d79318844b296c428421fa47621e41168d16843b449c45c42198ace156c73d41ff8042113c7ee41a1a13e19520c4c2e31b4105e667d82f71a6105ae3018da4827b279c30540d183320472053cf69053d011e00e804701a21b2c2e785d10d8e04f433c804701a204f4053867102d505460a8916e82d7011c068813d0d7e1b1c2e886cf0b9e1b2c1d480a704e60e242df801d049a3efc7b5816b0a4a07640ed829d0dfe204410c416b803a093445d8207016a08ac95291091d92182474f84a10a8a0f9a068c0d102d6029c33883510556081c05a801d1d6a005a0b5c16b01a24bdc2b49327014e011c011824d04aa021c0428c37180209dc139801d26da05e40c482291c5e3eac1ba4189916607fc8a2837482f305ac02380a701a2008c12a841725ee15a4126859f186e3004115827704e60e242df8179034249547d587b9067206220d0c0a701a2008c600886882f3198436d828302f2357c3c682048313284c50d8a07005225020bed1d313a905e63c087830f261c9c0bc885b04b6023c6c041799c6638c48978e3482d70344011867a82a3155c8f940d1a6e6011c053815102d609340688179040e02d433883890b7e30ac090920b074606940cc8f011ff631ec60085af0de246542778fcb117205f492a898b16b608920bec2291e5a1d6a0bcc3a70241034602380a702a205ac1268671045609dc1398c7b18023eac068817f07463d2c28981a50332046408d91950dea3c0c7ef83111e5a) (ReplayFast.packedGroup 6 0xed4097851d019201cc0aa90b70ebe055c0af87fd070e2d3480081c112bd0d5612680f1037e0e8c1be817d010e121c09c86f50dfe0e2446a806d056a4bc448787d10ec622b4039867d20ba421a126c0f1037e0e9444783a306fa021c24388d5169e2c741c192a7025e01cc54087d0837f021c09c86f50dfe03c41c488d5049a081c0df8b4f163a243433e8b8a837f23540df81f302a204e41268293040e021c24380f107120a0c15a8b0f164e2d1c1da812f11a20af428e80c906fa4bac80187bb0f6a1a6c40181d50f8240040b48f1524d506fe1268207010e04e437a86ff01e20e2433e9086833f351c15a9344810f054409c86ff00da41fc4b5808722f904e6036815124aa03c41c488d502a2121c09c819f20061a6c1aa89b5134226244ca81f5037e4bc21aac19f20061a6c09c848701e20e2446a8151050607cc15982b5161e2c9c15e824d040e4bac3dd87b510061f0493590a306373c54168d001168d0936126806c856705445a78b1d1672443c0dfc2bd0fa21f343db87bf25d64214935419f8272121c078838911aa0df41d7810d033e06fc15a8b1d167204bc0ae82bd01ae22dc37192a6837f01fc0868b0f164e04bc15e894f01ae2d446068c690e2a3e0a0cfc37d02fa121c078838911aa26d44d0890f1312265498592f0827303c40a8825f0746405c067838315c2234a078c8d502a203c41be810d0272067c4678c970715067e3a3931904ed04e61c1806d02a21bfc0cf821320fe0c6c902896b04be04e402282d0833f054446a80f106fa04340cf838300e607cc24381bf168e2c3c28e80c9076a04bc85b815d02be2c9c8f28b4c837f121c46a80f106fa04340cf8151056a0e5c58e8355190a04bc98c80d7266e2ce2078c19f070601b40a890030d3603c415a81bf0dfe1bec4d58b3905662c7402f921917150ace10992051cbe25ac0228378837f2354078833920061a6c0cf81f3221e1f443b182b50df20e0c0a8801d204a0acc3a38113037e0ab2159c151204a400c0398105008a38bc0aa906b056604a4097896481e31be4801838311aa01b40a88963008a246c8128659037a38bc07880f505660dfc74e820f164e0af4587491b80da054437f86fb13562c9c4b58b0f2142246a4b5c21320fe098475149638df20e0c46a874702260ab495c8151003a40940df465980da05443de86590f711be6801869b111e01b40a8801d073208945a7825f206e0dfc13489ab20fe0b6482c81c10df21a0437d8b47090e2c3c05e829b0bae3f7410389bd1695067e4d0819f07320e5c4dc88ffa00625520cfc8d5121e0e0c03989a1067207d44da871302a20f1c3e8876311fe25540aa810502260ab400e81bf033e3d2a487c06d02a204bc09889890cae26c247fc07302fe0d544569367025e04c44c48f291361234e023827c91a32354086806d02a241fc5a3848725462c3a1beca6f06fa255234ec3f9009d06fe0fd85131fa2415c85881be85671ef4159448793fa1ee419c88d08707095403642b38c6e1a72157c02111a50ab65bc8487135d06f60de8eba854f29ac26389d680db01b4157866106b60abc33082a7056625049928383215a0ab2159c2a7055e19841ac82b311fe4c945c648ff94360abc33086a5098e2dfc0a090ad03fa29bc54185c711fe2e121c1c9b905662e32153c2af0cc20d6c4f282af0cc24c948568ab1054e28ba157c38312c625ac5588151055e243c81c89e5145e2a5c7d5834d215e2a4c279932a92d70544157890f207225bc1598b8d143629bc59c81f32462286c08692fb251a25ac58e496f937225044aa89952046043491892fb251a26244b5c2bb265d258e99282ae87072e2c55782b3136d0ab64aa85c7150648844d942a78b8e2a0c4b1415182a20a9c4da9351155a0ab45c692891f563e245c5834b073e0e0a4b2c20f16390ab69928150854f054415382ad264a2bea156c2a712f20acc5458151055a429c56942ada5123eac57c834b00be2b0a153c151055a0a9c4b38965073e0ea44ca89b91f560d441a589b700be26224b2cf8902a1258e9108aaa92bf107481045c782fe04844ae88570b8d25760bf810d17a628522e3c6370ed1114e0ff84530979153e2e3854e92af4adc5a8495382be2d3249bc07f26f5216e11e8d0a90a3097c60748359b6224dc3b4482b88fe12043b447c98456009455f47479baa011c6eb882b106a34043e48dd108261d1c6e948358f9210646e8482b8bd236923e4cdd5105636923b6c02508eb08ac4e94355821a0d5222ac3a508a90efe1db883486ff097c1bf81e110a10ef69628ae105010ee69b9801686ab0ce46e242318ac2156c74b41dd9262271a0e1c85b142a04544e840b5806608c4831407f80fe02d410381c30832093c88d41c3838602d410383bf07720934151417d916a1db40be41c38386300c0ee8c6322ce0b9462441dd83860bdc60141c38386255c63141c388ea07744a98be50072317c8cf87810e461f24626807f016a081c1de83b90ada25241aa90c70385255e61d82e71891254e05a8c5f03ba2f9433088688f930c8c3e443bb8cce21a203fc953008e2574630807f17ca257c2ac80b507760efc1dc827d050208cc6148c8d0f0a316c41f895692a702bc4a9495f98be25761df83b902a1255e36091231e45254e0ee8bdc92a31c4c69f460f8c0e183a4a4c4932505)) (q (ReplayFast.packedGroup 6 0x1fc85d429b80fe410a14cc07f1e0109d603f88a680d301fc034426980fe3dc204dc07f0135098603f90c481f701fc07d422580fe3dca0f8c07f1e4907a603f870483cf01fc0f440d981b2112c57141d19f6e067e03f92a50c11054616f82ed1b7503f6177876881af36a46d88cfb04621c0a067c0fd1fb50306503807b1535021e0f981ed11fd01b606b83551342035c1aa806d16a2021c19d8b0f02a203040e8813d164e0af40678225169e281c191819f16a6079c96792eb1696081c14f829b168e078c12b926b0f8e200c8e883fd12d9079e06b835500da2d4419d8b0f02a203040e8813d164e0af40678b530d1208945a782830f761ed440187c119520c6c1b341d186aa021c06785d30b5a09a2036c08706aa035c0678b53018201b40a881d10a7e14dc2a382631076367c10981e1161e017c59383a3070a0a720e8c35501ae033c5a980c102a22d3c2e989a103ce2c3c09e81d083cf19840cf835501ae033c5a9806d02a2084c5a3829b140e175c064825704be089459384c71696319c15d8f3b24d633948aa87c683a3017c593419f819e035c1aa81510bbe021c2e981d1033e2d420e8c35501ae033c5a9815101821bec4d58b270d12021c191888f0bbe178437a85d5003a0cec5878a07044a42745a58f5b1692188c089895911062d320cfc35501ae054406080cf16a61bec4d58b27033e017c587419f819e035c1aa815100da030433085df0bc21bd410988d5098e2d2c7a5845d0c6e15bc4d340d781ae05440368355010e0d5c1098151032a035c036819f26124cec7ec419580220aba09ec3a301e3097c13d40d7810e0c8c06b80c106aa235486690030d35035e1c183050fa21ec406b813d06aa0ab41cc81130c4603c417c413da1ee0302078c0c102a20aec15e81e707460dfa06bc1f1019f400c060c35506fa030435281d0818301fc0ca8355019e098407888cf010e0c8c1be88d506ae0434097813d0de21bec06083af164e41f415e8c6d01ad030637d835502a21a8480b8215169a030428c9364832b0d54067826106fa07bc467888f0d36021c191806d02a2007491b82b50f9e210c13a813d11aa1a0437d86af05660ab40ca869f042e3d0c709427586aa0df404383230d3648dc3e7884304c20ad406780f1064a2e2c480805f170a09d459c426186aa098446a42758d420b32130c35506fa021c191869b134248dc3e887b1019e2624467888f021a0d5c09e8e130c2a016c28789b30d4226520cac35506fa054412f829b0df604f416640cf86aa021c0368151069e0ee41098fd9032a0a6413e80cf15c10656130825f15c24c1209ec1d1073a1a941aa808711aa09a40868195027a0ebc13a8746827b1a94903813c832b01fc1aa88d5021a0744352808704d2223c19d839d02a21854821805b0a2a0ab409084fb0e8e0ebc12f827d015e321c0ca92e122ca2d32166c15103a21a9409e8355010e09a4036832906ae1bfc12f8213059a4a645b2935f0086093a194c35503a20544352825f010e09a41b28299019e0ca480e827c86cb0d540a8806d247e021a194c355064a0d543b4810d11a90c963528fad0c3e0c94900413d86aa021c134815104be01b480b829b03c2084c1c3827d190e04f438d835684d301fc1dc850d002e4c9c82141d182a207c40e883a504d24cdc05f80870096008c4d241d186aa074459381e783ce26520f8c3550d35079e15a8b3883a307c40e881e7060b0cec1aa80f11311079e1aa838303ce0d5c04341e786ba01b40a8821303ce19e41828b8b064b0ad44db4305898e2dfc15a89b083cf0d543de89a100da05445a3851d042604341c8835d01ae04a40988b4b0cba4a520e8c35505f6079c19488b303a20c944fc41d186aa0ca415e839102ba054414183c7060a281c4db864323ce4bb444c81d10faa1f34373868f10061efc1b289ad1e2a10da182c15d07220d5419483c7057a054414184870faa1f3440187bf06ca428c1b482571e2a1b94182820705360a642c081e109360ad4168449b9b062e12243c39106aa0ca424392ed1439121e1aa8a06878f0af41aa87b50f661f043e683690dba0f1c5034329857a0e440ae806d045607b4086812f065222dc24d87b5090e1f0406b86e906d1126e8f3830716a21b7c95341e783ce021a243c2bd072205743dd87b50ee21ebc3e0818d0a1e28141b241e783ce0e0e1aa88d483cf0c8c15e839102ba0d54086812f116e079c02381ed06460e0c06b86e3184e30941e385e9169d0e0e4d092f11369079e090862d1aa21c540a8801d008e23e42858a9f0862126c0f3856f255d07c61c8815d06aa2d4c0f88b8f06762c8419282bd143e04bc45b888f254d0cee036834f010d07c65a981f106ba0ebc1c8806d02a21984388833b078e1f443db83831642084c50f85c7021a131c3a3867117050e0e330835d05f60af419a92fe86f3292c5388a5300be29ca1aac06d02a2212c81c8f89074e0ea41aa8fab06a20de44dc8b3d171e2c844a78a7286f301b40a8884b06f22c7c52585c71506488458d437986f22cec4c38a7086f3017c52985c71506488459b43559f120ea40a8806d2072212c97f8351010d093619289fa837f0ce43dc40879f56021a09cc04704f503c658782b51639021e46a815101e204e437d8087090e06fc12f83a302fa0df4086824d06aa26845878b470706) (ReplayFast.packedGroup 6 0x11e42338bf517e618146038bf10846066a242c4490e461f6c5f34449a27a2fda04cc13f17be018c3028c0717e2108c04c8bf917c615a436490fe880f17f40778448827f2fdc09f846309fa1f8440c848b17ea101c5f6851b07da240c2428bee89fb101c5f6803f027e118c27e448b880e2fb401f813f08c6122c03144fd97ee13862ac83f28917123c5fb8bf30767156460f91ec827f0ecc5fa851b08fa04fc5f6803f17ee15641f983ed0fc22fbc40c84cd090b053420b8ba8827f0ecc5fa847d027d0ece1d98bed080f10642098ba9007a2fdc5f78245227a053427043b3890204fc5f683b31752105c5f78bf707db174c7f743b3827e2fb4031851b248e05345f984cd0c0a20643f08dcd0abe066e6658bf8827f10642098ba9044a2fba031c063033604fc1d9841917510ece0cd813f17ee09140cd813f00c62fdc2da804717f21574209866717de33c478e8232827f018c02385b50a3a012c09f83ed08c610641fd84130aa646d493f92bd0766120c6138c1d182e01fc2bb80571832186420343ed80c60fb409f85b522721a3c1fac413182d0fb609f8063184a104c662822508322f52112c51b029a3f94119413f80c6106409f85b5044a0ece21d84690ce108962098062827f018c1128723027e018c20c851b179e336c89a8413197d089603184190f0208945e78f3d19b50896031813f809616d424a80f707f614e47dd845d05e63bec31e82e718d9018e2da813f00c648ac34d806380c604fc2da8225006a1b1c1d983f50d5e0fb402385b511ea06bc1798ca287eb04fc1128063006a1b1c1d980470b6a0fd467043ed8b6a158c1f987e110521f6c3f380470a321abc27e8cd10d520264651827118890ece09f822500c600d42da848b008e16d461086af184d08962da8047197204fc65891cd1956066c5f6822511ea06bc8c142258b6a011c65c813f19621a9c28e851909522e4434a8b9680c7007409f819b008e16d40318bed197232c45e186a70766473465588710cb214640bf81970346140411288250fce201c268926501ce32ba1d9c063027e1b72031c5b508fe0fb2030c06300c20eca1f6c485027e011c2da83ed19c22f442dc8c2100820fd61fa8ccd11ea06bc1798ca08b7304fc2da803f082e33042f08cde87db011c2da83ed008216e21f6c5b50ac60fb2242c5b50ac604fc0cd804717f22fd424283ed9f7a20a41f646dda45616d2357c5630d5d16e62dc8ce28d8f16d42b1819b008e2fe45fa86af8d8e3ef232cc2f718251346050809f0cb104fe268813f0d1e1954609468f85ee16d22f3cbad1832000c119413f827e134432a85e70cfb00d401f8bac8bcf16d423f85b923d61f8440c86dd175a16d423f803f0b722f52239c51d0a36133440988190e461f842f3413f89a2195409f85b508fe105c60b9139184904fe2da847f09a200740218047020a00fc23985b919c6336c1fa8ccf027e21c2268c19b09a22fb2245c48b0a36495c68d43f588461fcc1fa44d1833616d4020847f0b722fda21ac51d0a3648f20cdc047033610d465c803b008e16d433e8ce2886b011c2da84130832332467184d117b1066e2da851d0a36066c2098419086a19c434786670996204c40b87230fce209c89e84271f7a1b9a347c51d0a3633145ea8057080a1fc43f687eb0f1220a43fb84271f7a1a3a338c51d0a361abc3f686f90ce2331237cc51b0cce44f42659291197d1abe28d872b10324994265866719b510d62348435197e2f3c66d84d18cce072a21ac51d08f610d437c84d1084e1fdc40b44358a3a2f1c5ea8bd1227a10d43f5918f1795134623d84830aba147428d802f0df2109c66e8f270fea18743f484d100ea101460b804d0d5d1be628e851b0d1e1e0439191770dcf32f421a8cc08d5f118c28e84270fce1d0c8d68ff08d1f1a3c79e8cde8d1f10d479e8cce833716d40cd8cb50d1e4ad4351419b8b6a066c01d867c833716d42ae851b0d5e2f0c20b8ca7227a199c3f68723103220dc2658cf108c6120c23d822b03351abe2da8f3d0a3a146c3c087870fce206c2138cab0cce132c241846908f6304c65786af19611b7e1238c548dbb146c61292bd244d1abe86988ed180d066e6098cb103363f12351c51d0a32146c5b68b6f08962daa34dc47f0b691a3e2da803b08e6336c33ec47f0b7119c6202805717a919666208099195518260368c548bcf471420245b98a3616e22f0d1eb0ba73ce489e45b9928e47aa2dbc8d90f9108ce28e851b22ed01762bb851d0a3608cc02e82052382102a2dac06d18c916ce3cf886e8b5b16b429945af85821a0c84d45ad8bb21fa439391330b323d746a0458b85aa45d416b458188ae4aa48e8454b83ee3afa287c3fd025225b2286c0230501126e30a8fd289132b14243c95d14d111be2b0900b0409116e2d285a70f16367469087991c7510b622d842d1b5a11bc3b4447185ca1eb21b4c15d06d110de1858698885b116c23884891d1d01fe03f887e878f01fc3ee413f80fe04fa079c07f01e5028e03f80a2877301fc420438580fe162a1c1c07f0b5d0dfe03f842c86fb01fc2dc427380fe09ca1b2c07f0a950d5603f89a2867701fc7c1432980fe3902192c07f0d450c6e03f8d7e833701fc0cd430580fe3872117c07f045d0b3603f85b4856701fc2d942af80fe16da156c07f0bcd0a7e03f8ede853b))) (q (q (ReplayFast.packedGroup 6 0x146428d8003179e119c5f387db100e110c20380e9006a2ee2001c003000900d61eb919702e24b82002c559006a0fcc89087e480070034031846700c1000628d80050006000405587230fb600ec5e78cdb10e609142ce403b80ca00ec02e80510002000c6128559010501960008003090208941f68bd480a30004001867d01561c8c3ed80510ab2073c1f940518002014202ec001000619f405587230fb6018c231848f07e61564028cc2517aa042c66f403b80c601740064001800a0034031851d0a36010c01d800119b6309424b80f7003a01942028051024a00aa032c00d000200ec612800519b6000c39187db17ce2b4423c8cde8003000c89e87230fb600ec002800d00c6000460e8be700c311e46168cd68003000c89e87230fb600042318be68003018c3028003227a1c8c3ed803b17ce11e42ff8c2100fe332c000800d24ce338201dc00309020fb42b38be708e61f6c0a78723192210d45188c38800700ec002800d195e32d489e87eb0fee13440018ad1182601845e188c705e23262030c03b001a32d489e8005195e000c5688c130fe21d0402b86df1ef5000e01d8063000a32bc0068cb100062f0c0858c1300bb01248944003807632d489e87eb0fee00342688005195e00745708003182601840734003807600146578cb5227a1fb440c800d0fd61fdc26880031866156c01e805c80070034021851b00060194609847d099a053c0448249191101fe0068c1900fe3082041c00d00fe2b442f3400381ee0f4480e40018a3a146c2af842300061f9c20287db000100ee20c80630ada001400687f91dfa118c2498c1d044a2f3a002c005001a018c041846308ca11ac01d87f90caa32c2041c005010620243f48099010620243f484190155026689e8cb48107001428e85190a3647b4203844308820024074852f0be6102c3f887ed0e662064031851b0996020c04c8c131812309420c866d175a30349708ce705f603667898bfe8133018c24f8c710f2205c48cb4083801a0f5c01dc00d00c646fc60940058a3a146428d84670106110c22080050075020e28e851b10121cac3f487e10806101429391c4801b0264006403b801214ac44f8404801b08cc01d806301b204fc29081c90106003460e848107da336a119c06301b204fc29081c90106147420b8099183a2f3c0a68a12813304fc006851d08ce4aec2828b6a8077018c06c813f0a4207240418099001a00ec60b8cbf09020ecc66241c989b63f341c1413f8392147428d813f16d5072604181cf00190366041800d039203640e7c48108f2308206cc09901b247e43f387db07de003206cc1c90106003404c8519199a306406c818709fe20a43f087d883934aec2828083001a01b40e484811809072628e8b6a81b3020c00684811831020e03180d9093a020a09fd2bb00fa2db206cc0d90a3a14645b7813f0a3a14647ca8b6e827f04844748b0081b304fc06c80630373249c7fd8120827f0364041c0830a3a14645b7807d8b561bcc03e40f38972150c25d40d9820a0364031849d194a03cc04185cd16aa4b5c300863310c209fa079c083038a02a4290851f027e3f344a180f2827f018c05485cd038a0e1c30a86e90a3a073c0e486e30a12141c5b58a6716622dcc1ca8e1481b3018c3c8919702e203648358011015210cc2e68537091a411206cc0630f22465c0b8906b0022181c09f8fbb0cba036209fd0fb027d05c6031851d0a32146c24e8497091504fe28e85190a36121206cc433124e0aca03ec6f101b1003604c813f001a05c428e851900fa2dba0b8cc130a3a14645338b6f030e32c4282811516d5020e28e851b16d901f6284817103f606e2006c13f00c61064209800d00fa118c24c849301062eb45e38bcf247202aa041c083044a06169238cbe8107018c2b685190a36305c6128c21183a08cc82687ed0be6206441484cb0a0219848c6407d882610641f5809900fa104c0c287f1046633140a6855b010631620c2c063038e004c00784130e82448466282250f32015c0a6847d19b63dec4498cdf25f23df426e822b1872147c22e829c821711f4112407d882610645ea8bc7227a1fc43c491a91769003604c841300c615b420c8447093233a41f58185001a2efc24682e5177100360c28063248e003465f8587193500360a683dd044a08cc02b810b0fe21d0403e80b10019111e209841901320fac0c38bd11982045411243eb975a305c612855b0e0504fe04c813f0487104c304413f80c604fc0cdc7f9194d04fe09f819b0486011c65c4243996a44f43f887890aaa00e402e91f71866090c5188c888337106c09fc7f900c502ae89e823317a90266031813f17be02643fc8bec8133066c055809917e611241f5813f17be018c28e85190a362f9c3ed8807088e2fa48cb8fd5091743ec242cf291731066e0cd8bef089204fc5ef80630a36105c5fb8ba910e61f8440c84cb0cc213b431b40ab827e2f7c0318ae9093a02645f984490a3a146428d856700820fcc3ed87e10fce201c40c84470882110c2658be90a62002c3309197085618dc0908697219202ac5f8409980c604fc5ef84970892146428d9129024200b40bf856707e61f6c3f087e7103220a404c84cb17ea198428086a50c6d112609f8bdf00c6118c23c846717ea2fcc7ca911c833704fc5ef806308921fac3fb848508c6) (ReplayFast.packedGroup 6 0xd5a05fc04b017e011c96241178e921d740c38116844f0c14113429d8ac21b0213fc7a500c906560ca8b9e841301b46d1416b841221bc3758308822303f467f40df847a08b467c4097847e216a043c087054e275c04b8a6f12aa021c0fe8661023e0bf204bc06d14ba474c043871113ae0d1c1e587d310921f54401895514ce032425588cd14de037c2eb85ed201a45fc8e8854b0b4a16342c783fd226a024484f87eb0fd2292c3fb85330d1605aa043ca7113ae29bc0438a5d012e0d0c4aa807b01bf2554537871300da24a45334097945e29bc538808714ba1c4c4eb88cd00da25541508323069e364c52587d10faa1f4c09787b71006212404b9093060e0c0c2be864714ce45fc80091d10bda24a42d292510aaa16b204bca7113ae29bc0438a5d00da0a841918d930faa200c3e88763145e0d3c525812f12aa07d41d888cd057a0afc52980df022229a408984c502aa01dc53380c922fe40048e88099012e1742088c6970c5a0a7206fca7114de021c4aa88cf01be021c52e802914cd037e5178a71054229bc04388cf14e60d3c52589d714ba01b41918d930fa621243ea88030fa21d8c097895503ea170c2e080df02aa01dc4aa8a6f00da09fa06fc2bd14a60b0415f8a7113ae021c52e806d1b261f443db812f119a0534088811314d2037c87483090996192440a853281bf2334036820701be28f412f8ffc81bf1c4c06390bf0416153c06f42a194e229bc4aa89d7010e29740fa83b10e36232c0368a0d0cf6496c47192190c9e29ac8688a4b065e364c3e887cd0f6e424c87482bb040e13145348f43259e294c8a5826702ae07841508089018e28f2043c1fd010e438c517408793ae07f416d8a731cd629a4089806d067a0c3c5358955010e01ec5338f510ea21d343b187fd11fa143c8e8430f93ae07f416d8a731cd6131453442fd85fa28bc7d58f8906960e7c1bc42fd94e2370c53342db9f120e249448a2f073e294c857868909e60b6c7cd86150c4622f45348a4b0a0a0c9c536907924d229aa16dc86b0eaa4a245178a6712aa03243ab89d6856718fc2f5866f0b7e126a151c3f713ed0a761d2886284ff299c389917f0bda40048e88bc10aaa44543a28cf084df03d48a94269a5ae181492442598e22152a129d06508fa369a121cd0b13fe340a05ec0331471013e05e804e81fb0bb407e42338ac62732112ca431ec9000e1a98025157e000c3d0421188ee2532101c10d072e1d1a0eac8e72051074e38b8a76839f18b41ad4127824e074c10841b9861e0c5c12541278c0e0e9416d8013038e181c1d282db00421b3409382d7232e0ea41d686c30d961aec10181d521ca0e1436981b90d4a22343d381ce83ab181c1d282db00423cec3668127232e0eb48ec806d03a908461d29197115507560878488839f01b40e787bd1b4639546b88e611cb204343be41d38c0e0e9416b8f3b1e520b6c00d81d300c2196c20883170ada1b0c35d90e504063b241c2919710760c5c79d83a90832094c1a482a303a9074e30383a505b6004c0e386cd037215b430383a505b6080c093802123b218b46cc82d71e763ca400d92e50db6175417d80f9232e0e2480186a5083242bc112832320ea0d6c11581d30422164c01793452412351c772845b08dd0846119821119e635b467a4211948e08443c787ef0e7e3dec6b0887d1ac5084610882591b1108ce6ac8ceb1ad61e646b442258dfe0c7c57681d31b1a073a0eacd251cb6368c3cc8e56839f1ef44eb89991b4506e61d281b88393274c73e803308dd06e6303900325f9066e72782e51b65000600085ae831300041df4185800222e20b8c0010ef105ae00087d682a7000417e414f8002211209fc00110d9049600087348217000479040f780022fea074c0011685039e000928e81b3000488640ab800242e2053c0011065026600081d481130004398408380021dd203fc0010ddd0196000885280c7000441840618d861aec0f4405d808200f46d3405182d6180c0c4403f84d2106a01dc715095d00d67f180a6801b0a44137400b8bf20c2c627400586a20952001c30b20590006002800117aa000c0058481029a00ea002c0010006002c2408005029a27fc5da40058006002c240803f0a3646142704001882e0004001800b09020014662400b8006000400680630486329c0258419038e2f1c249818480070004001800b07ea304a005c003001a0ddc00593190019002e005800d00c606bc0d8876f06ca06e2005c0010336018a001c001001a018c00186050016012424b8fbb006a017404d80510966326c0d78ff080bb00340248063092e007407b8c77005501460068063092e18147dd804900021474050809f20d6026c2598c7518860d7c65e403583f63fc2005c00300c6002c5d68047184e0144279848f006a01fa028c003039e1a8a01ac85f0fe6108a005c001082e305a001c0010006305c20b8003184a000c5d6867d183a119c01a800b02a63032005c0630a32146c43987db1e16201c221840701d2302497082fb06160362001c003001a0124031851d0a32146c66d8467185a2f9c7f087db0fce201c2218441080e002c074853118fa19fc7a0842b232e3b1c2dd8cce8077146c8c28be6806b146c23384cd0a32146c4098819100e1f84220852b07e5000e0018001082e32fc233800593fe3162001c00d00c6)) (q (ReplayFast.packedGroup 6 0x2aba01fc419007d027e20c809e81ab2574104409f8cf61fe401fc06d1b1a095427489e4805b42bc1ad402390e200940118419045601b42f8402380da1064012822b004609241f34023804a10640368ae1008e105c04f855b045604e4120805d040a1e043c987231e16274c73a8e011cfa31447128e73101a369c46082951f2e418c2bf887d05ee190c143866b058e1a3441780a6802b1ee40df824c8027012413b802300260e9c026806d008a0954452833707cd004e0238323009209dc01181a503660e8c1d39003002a0044007877b0712004c13e803f005a3f1c31b403f920a0b5479490f50eb500b6026806d14aa012400a8011001e1dec022817f15ba2d2450a89af076207d41e1924502120d8c06a87d50cd2051c0468098804701240118121008e127413b806d005a00fc0d682a90cee4c74155833b214106b601f802d009a01240118121008e021c13e849d09e609dc0228015057e0cf497381ad1fe61f2219ec2670e36116215fc34d069e244a01fc2bf004500b601181210a2201b402480230242011c24e8277008a003c01682ab0a420aa419e91f106b500b6036804d0242008c24e8add0922118c0248277008a00b4007839f1f560f3c282803f0d6612ac79490a106b208ac83b8a4f0cce1094922403f9f2200fa011c60b02420124023802300264d7c13e8277092e01b4022804d0b9a0d7c26a82551f560cda1afc06d009a011424b8463005a0054007835f138e1acc2b885850b1201843e481f9149e198460d435f881a3ca4857837d06ad008e011804904fa09dc34a90af075e17343704023824201340118045001e26a42a086b280470484024804d00261284225844d008e09f49b090670046000c036804d008a0aa4191808715ba01241b18109248a235c74484f9012242bc50f8b73171a15cc5a980ad828e172a011c12100da000c1548121009a1284226844b095601b456e8463009200b4009802326c2021c50c8b89248a109485780ad16990cf613e833d075d0aa616082a8867b2b6c1b98edb03cd0cee38e8c93265e43941b8833a864f486c6f184831dd10c7e8018cba861f1814885430592ba1d1a181c06d1a49067e0cf845e81f7497c07d42a388c6071c355426da006021a135c70d258e16a20ffc2e519f507b60a68db283bf407408c933a83a701b473641998ac213920bdc4e10cce3e62083ca090e8d03ce27185f881cf18dc3118768809f06640d281e68057013c01580f31f8d00ae0278417020e013c20b80e7093a00aa073cf29215e0d5c027841301ce3ca4857817b1d3e01b43c884d481cf000c03e80e68393281c50d89411782284a083c497005503ce24e84170055039e522842e809f072496b800301e6013c25c863f093a144c279909f0c2a01f40238087020e408c1de8389073e4bfc08681d303be175c073870f0e162e3a0efcb8b171a2a0c5c241d396e22dbc5418b7281cf039c5c48b21167a498c5c740e794ca039c59b41c983a6007484f8497091e12d48578fc703da4a6c03981c911e2021a0e9c4bb097e123c1ea404f8932106a015c02b215e123c2788f290e3e3d2c043801d093213cc0fe800308c6013c31390e3237224c47a1806b03be452c3e481ad93ca2a5c558932b1525013e7d5806d06b208ac7c4839f25fe441c4b4402b800600ac0fd85131e96100437981ff035a322c20d840f2196013c80741ad8a2605ee0798413094500ae0158107820e0c8c93887bc820f123c2788f290006233c043861500fa063c083810d03da18bc31391b9126200742a881df2295041e4678087075e04343a3402b8006223c46780870c2a01b403e802b1f8e19440ec84bf097a0ff421d92710646063c701817b020e1f544a88b5300b62d32083c5d7010e1dc4401843923a207340d690aa8057000c46780870c2a01f402387bd031e04340f6927b213e3ca431a840f0876322c227853d1c0605ec083869d0b9e00aa0c7c06d140e287c1e28a18820f01b40578e91042a2f040d64003a00639ac95881d91f9e09ac083818f0c5a09b40438003039201cc20d41c98f7a01b40868a07143a25044908a12800701b4135851104da128c73581d91f9e041c023801d0c6234cc0e981271dc2167c0c792b10e2e1a9420b84b103d2177c3ce81c90456000c2d8426d9cd607647e7826b020e1444209849301e509ae0368e6b03b2371c28892b1200601f46a8843104d618f413684970ff218b43de835709a909b673581d91f9e00742888717008e40ec4fb426b9cd607647e7801d0a221c5c0238f2908ba125c2b789f6831f39ac0ec8fcf003a4ac43528047020e18b43188ee11a66167c0e9812700da063a0f6ce9f06ae08220c7c0470f7a08241ab835b0cba1174977822b039233ea083c01d0a221c5c02382a3249902b61a388750f9e210c3ea87cb0ee21c440f684ab08c60e6c181815f09f2267c480818f09b22fac358843b0c2a185c0828107083a02bc253844510161fdc21387cd0f7e1f5400e841307ee0fe425d83b9015a2584094825704da09ac8ae903315a50c0e1cd834710ea1f4c42487d510061d5438881ed00fa12ac5c28b6f0bae213c2f789b30b1a2f047a8900123a202c48998f19085101f6282807c85fb0bdc68e42dd8e221c345d241038616040a16dc2f105e61da2160c2ef0ded0afe2888120854f0b7426542a1a15e) (ReplayFast.packedGroup 6 0x1b45bd88570c6e017c1e487ad162e0b1400a84c716ea46c4103828d1ec60a2425b85db10f103364d780c7019a033e03c8323013e2d2403689af03ee021c1cb83c30faa1dc41d8804703ca08ac48a8015090e04840a385c71b660e94599815d01320634096812b016202cc39087811a31033603c8323013e2d2403689af03ee021c1cb83c30faa031c1d8804703ca08ac48a8661069e00542438121162e36cc6d8812f0132033c0ae815b02b201dc03a87210e5220dc3cb859b04ba42fa04fd0ad00f207941a88087264a171a03ccfab002a2d240fa83b103ca01b45bc871300f22c5c19783cb0fa21f543e687b7019a027c11583e6819b3d84401812f03ca2de41158b7b098e190c19a90db16d6175c0318681019a49448e889ae819b0aec03680cd0516457412b815302ae0e1c599407983ea079403688e316f61d6c1a38c9d0cae34543e68b6b00f22bc2129c1fd1ea90846263801483cb094c1088aa7004a00540f28b49135e0d0c0368c4b16f1094e553801500f626ba108caa716f600545bc8b6b1b8626ba0f2c71d00da43ac243812119f5077e3e48aae836341941298e7883470794108895a833f106477a8ee903460c9c0cf41a39dd23bd40cf84630bfe295a0cfc9ff1d35013e027888a832f07e435940fb869e238a05dc0fb033d012603e8aa8805b08fc5a240278346065c0168027049201245108213013624ba024c1b121ea09341ab4027849a06c40d185250de643d405d802d00920d5c01381df049d09360d890ae805b09340d8802c849b06c487a422590aa0d4a100d0af123907368018636839309ec0d7827c837f0bcc78441ad8d3e16f20d3c39d07bd064e247822483231c4c16e418f824e471a05ec041017905c62b6894882871c4c158405b82fe016a09cc3dd0ba103560a181e8819f0ce444840c584020dfa061c23d1ebd00a64458013112d005e80d80e1039a0314061803306d643c412d82c3203d005600b83231f56005c191802911c6005203ccf6107c500a63de801780da005c50f80d5010e033c503903f0f9a3d843ea87710fa21ec41cd80792046011c3308139075e00a450a812112ba13ec85e8f8f0c46064c17c8a19039a02bc15d91651b622b6c12b8869051227c2014c0d5002e033c09c83af00da287c0438a07207e1f544018755073601e481189410cc2286c3858a13039224a4064802922fe474480080b30b860ff478f841d211e08ac04f89130c2a1264370818e828f06440434139802e287c06a8087019e281c1cd81c9015e09da067cf8900f2005c50f8a1b01aa021c85781fd20461c2c1cf8a03125628542828a191eae27ec83c8a17005649a203cc0d5010e005c03c84630b8d01e650e8a1501aa021c00b8a1f143622c403689412046284c2eb80c90272281c85784f30a0a2864343815f0ffe108420f80cf13ca13047fc8079109a211c42487cb1006210c0c284d70872186c4fd83fd213e285c21e8360819f07f47d58f89073e033a09cc0c90bae1c2c1d8903f125245fc59583450a961f543e6858f0b1a1704059880308722f5c39b87390efe1524320806281ab286c06a85d71425035650d90ad140e04a44f2806d128207dc1a280d5143904a609490ad140d04a64a0822b03ee05fc50d8017143e1c2c03683991d8a1f543aa88031426474480080c91f91035600b8a1f073201b438d90f721ea220c50a84f31432188c13540cf802e438c1a592fe802f4c9400b80cf0692286c4f28a1d0b22281c0d3894080a7021c09080d4802f4c9406787bd002e400c043822b008e25040368e61264a281c3528a1b00da00fc72a8a130abe051c2e580530a99005e067932506ae25040678a1d264a281c50d832300da400c04389510f9a3d843e887b1072e005c09c8a1512ba188426182f9142e0aec63391b1211227c200bd003010e4c9450383971282011c50d832300da25443e689331432228450a8511002e18a431887bf264a400c04388b30e2e281c1d888af20aa24cc36b9051078e2864501821b02be40447a6825705761bf419089f10252031c0444139802e18c431480cf264a14441ab82fb2006021c5038941143a286c191806d12a21f4c42487d110b21c5c11587130d7605c4030865d05660c4c09c852513e2076c01a891e82e325049928a07143622bc03685d51bbe1f0c09c89f0802f400c0439325140e14441cb80cf06ae286c191806d12a21f343df8717002e3f4c34a86d10db2115450c86811406057c1b5836904ae0aec0b8832103b239aa0b8c00b048209f2067d003035a280c067804708a9033e0439023128206b4501862d024225740df8747072e281c81c89f1018e06b450180870c5a04844ae8747072e281c81c89f1125a27943158625143622bc02389331432057c7c6834d13f6033c0b882cd025204dc6398a16837f06b41d28a02835b1c5402381ad037e144447c86d0837f011c0d686951432021c8118a15010e01b45e9897b205604843b489fb05c222f44508a06835b2504043815d0e2a286c036862d142a04844ae83910e8e1b348578525140e284c0eb87131d8a1ddc3ea84f71006286445d9000832304841824147819207dc0368f5103221d4c50f87d320060f0c1cb80868273176406387110cda163422b90090a961f340178f6110de015484690b2807f106404f806d007e1fe44e58255114a)))) (q (q (q (ReplayFast.packedGroup 6 0x4b7202cc2451e7a41240e1402385c636ea003c06d0016001c801819d036a009c0d480230952016420d8069005643d40cb4059800e400c005802300b2009c0da84a9094606740d490af1e9600ac87a802506ae1bcc378892525de0b1c0f1829e80b3001c01381b5095202841568a451eb1008e0058007036a009c0d880168017106400381b5004e06740d48023049e0a641d3833b001646fc249810300b1002e00383a7036a002c02cd0f506ad002e00380270046002c12740238046001c0da82008047001c0da802700960a8c00b4007800e450c643827126320164036929f09ce022c037809d049e073c11580470046024c1189232812708ac11884130f3a00f43c3873f029a024c5eb8e80812700f43c187270f0e1cfc3c0872310220b947224023808e0c8c6d8802319f608c43c087870f0600cc391873f0e4e104c4088da8804736c40118f3d19f501be1158047050601bc049809519f6365c6d881951e790256118803d040a1e043c387830f261c8c39f87271c72347c71588111c4d024e7168db31d0e08c401e91c2800f01b402c9319190e011c0b9806f049e06ac0cd8283015e09c498c8059045601b44e9821900ba31447128d291b4e39ec10285a70f021e4c12d8007012a024c4f185830292051405541aba63201b402c822b190e23648e488df0d7905ce02c8c8722860c8c0b981ab039f0b3c85441ab8046093a0b9c06d2632016411580f393a637d206ac9d31cf90276191802280df09244cb405980da009402c841b01e6011c118931900b2017410287870fc602740128271190e450c0b983ab0b1201bc90780d50356123c97c84df0a3e14847714173808e08c40b98b2919f6363c11c8db082e734a470089690da9035656b8be706650166273809d009630fc0799319190e450c02385210a3e026c06a835b073e016418682d481ab481c70980d481e7321c98c802502e603cc0bc41738f9247242b580f303fd0276012931904e2321c023806d013a05cc0e791bf09261f240d591c901ae0b942b541cf82f2091496c417381e633ec14a82e50b6e348a079c24525b21f248e49124813b01b498c809d03624404392409d80da009498c8271008e4a7c273804b013a0a8c0798087154e05cc24984eb155613e455890af039d05ce0bc8565006608143c2883f04d636cc3b488771b2d03ce98c806d004a321c8a180471b5e3a4c695856105ca053472581730daa381202cc0f31559007600e8058867700748654335803a114a195c01d236d0c9e00e877a860f00744854305803a45ca13ac01d04e90be600e886485e700747a142e9803a3c1a16ec01d1db90b6600e8d32848f0afc12381d28467010411941f183e2005a166c4c900290b1e86b84ee83bf272c33d81de858b0afc3a381d30832011c768848113fe39ba161c2e50e8d0afe0368d26856704bc32380630bf60c1a123c247243d0ac623d8016855305343a3429589460562146c82b220d09962b6818e836f0ba413e8265190505be12f83a302de40dc16c81b685130a246f384831dd50a2623584690ed10a1e4a2874684d7053400a42698c3a13d211ac3af14a21d1a106c82307320dba0f8c1130029079e2eb85d915f9071600a810d010d02a63288268805b00b46a94019838a02a421889431f9a079c00c802101a907b6216801683cb07b469741c38aaa3bfc2e241958f02169c195418d811e407c8f7417580260ffa0b2c0470e310566087801682af097c8b2415390f6129c00b412d804e3d02076c0bf0501033e09080ce80cf004c0f8404f80ce013a073c16511c1033e54481c30ed103367f48432813f1a94073407982422b341044017813e011c0668af1002e31e44d286ce802f033404f8b49135e07dc03c832300da0f0c3ea8803002e2dec06788570c6e0d5c0368af1135e07941158213002a382c5b584c724a247445bc40cf802e26bc80180cf01922daa00bc01700f20c8c04f8b4900da26bc0fb83c303ca0d3c00a8b17025e03b480183a5010e4c2c59940ed819a2bc45bc89af013e2d240238b7d01da04f456d8b6b015e2f02076c07903ca0d3c58b80150646027c5a4806d135e07dc1e187cd0f7e1f443db80cd15e22ccc15e90a324d64bac5bb8f15040e054c0ca8e46802f01e4191809f169201b44d781f707861f343df87d50eaa0334578804703ca245473780ed162e39b45bc81470aaa1c4c2f29003027a2df459986890b820af406c836718de005a076c34f02ae400c0a340cd935e027c5a480790646033409683a301da232412b90bf16f103b604f80cd200631e40368047025a0e8c73781e502ae39b42aa8079069e2c5c3308b49135e07dc1918b7d221e1f543e887b7018e0ec411582bb002a0704097909325d60c1c7348099041a191c076916882af01b442b86371ce104b604f8b49135e07dc03c8323019a400c5be910f0f9a1efc3e887b118f20794115806d16661a2409682bb1e763d34878801516ee05840a98b7b10ae18dc11a83c9098e3a3c2b0880f2465054e03c81e5069e0b5416b80210a8e10cc0ba412d813e2d244d781f700f20c8c066900316fa443c3e687bf0fa21edc63c804703ca08ac48a806d025a19841a78015162e04bc15e83071c9e49ac72685750c8e169c2aa8bcc825b03348018b7d0d12027c5a489af03ee01e4191910f0f9a3d8463c80c7122a) (ReplayFast.packedGroup 6 0xd65a7802b169603ec587864b076a1c6c4d0806507fa48a412f8b27168e00d42eb91d1002220045a9888f00fd019607d8b0f00562d2c041803f0646005403480ab002e0fdc04587bb00ca2d1a045c02b169643a484992cf040e0aec0458b2680cb2684064802b16960054034808703e62d3c07d8b0f026e0ed44018099200210740324083969e00ac5a580fb161e04dc1da89a100da106c0398b47002a03240f980e50e9a1ff40449001083a01940438069a1ee131400b406581f605740af8b27169a1cb40ab402b802a00ac00b8069020900ae0328f290876427c1fe8b470056021c4d0807d00062d345a9899f104220048e88b4e80d30194794843b0056021c00a8069002e01f40018b4d16a6069c40e899e80d302ac015c06502822684036801503e600ac38d90f7213e46e444183fd1486083c1a780a5168e2c145a7402b802a2d440508065213e3d2c37a86f10a2607ec0a080470056117420784a902360c9c13a92f30ade0be2032c909134201b45878069011e2b7c063806502fe400c0948b5303e604bc5a3888f0bba020c5a88e9f0c8616cc105895700fa03045a6874d0d0e038c07280e9011a00bc05c917a8143132400b4083811e2b7c5a3806503f6400c036871b21ee1944506888324d202ec05482af126e0c7c49883fd25b6350419283a3100a23243d2906c80cb2d3c0328003002e02ac1668b5080cb021c0328083010e2d340af82151342023c56f80c701d9020e03e80ab002d01965a880af161e190c4478b53011e2b7c2ec806904560ed4343818500ca1d4c0418b46811f2c3c047871b16a21c5c5a9870700d202845a7828309562d1c05380af969a01f41668016814f175c321822b076a26843438185014e019440087b701064744043925121b604a2047c06901422d3c1158b0f1212268403680af01ce2d345a380c9200220140418087025207cc07b8f5101c6059c0b1802f00ea45ea041c9a101920ed4484806d116a057c7a880e3010603dc01780b1026a023a073c0e71106021a073c01500fa005c0bf84c9026502be20e8145015e2d34073807d002e021c05585c6815f051404389a1168e0324269815f015e000c10a808701db2c3c467813f002902be0368145010e268405088b5168e032407180af161e005c08380ed0291041e043801702be22d45a9888f020d05268158b26828b2684034812903e63d2c0bf80a1169e2c3c484806d168e03247a880e300ee01d40488883169a255c93480a907fa47448bd880502c603da082c4c916a102863a68069161e0ed44d08105025207cc0978145168e0324044816901422c9a0a2c105169e1d343fe89a1169a246420e82d0820b041400b8283002a2d3c3a687fd0ea21edc034822b161e12ac4d08b4723a2494486d813381562d42082c74d0182021c00a807d169a057c45a874d161e0ed44d0812f0291030603e8b4d169e2c3c1da90f720062d445a9888f0c861a1c03185d7168d01a658789a1153604cc03e8015014a0cb40f9812f028a041403480c115be05ac3a8874d0f6e05b45a68161010d05b687b8f4b0d6a2d4437a81e121ba43620b5c0151342038605281f300da3d445a340c180da031c07287510e9a1edc7b080c080d302bc0a28b53002a0294099807d169a2a6c03680e10ea21d3c3aa88590ed6213403440e1934201b4070416182be2c3c1da89a1029302240648b46820b04bc0824145800604ca082c9a103e604140aa8b530ece21743b288490ec21dac03e8b4d00da01a60d3808721ee2d3c0348b508267005c00a84c916a20d4c93840b982c2058c5938b4d0d424782047c1330a7502062d3808f005e020429d87370e761e4c3bf80b905920972083c687266503fe07f871b240e193409e80ab028a041c18d8772820f228c083414581fe04f433d8007008e0aac03685f881ff1c6c33a864f24d204f40238121263203fc1fb8887060d03fe445812101fe1aca09ec0470a8904ee04a801126de2a7a055c0151276118c09e8087022a148432881210e3602ac4b681a103c6197c33a80111976241c05482350bc6459442892c281572d3c5a386510242268404381ef00da1c6c1fe8b050cea02940088cbb01f608d428b80ab02763d2209ec047010e04f408a806d08c647d209ec4f709f62d345a980110d2904ee4be92e102ad043e47c88ee81db0e9499b403b802200ea04ac011008e492a008c13b027a02540a2813b008e1c5407686d70c4a18ac3168efd038e004408783a50db609f2087c29b007d03b6023813d0276025431690030d760ba430680ed021d051603681b0827704ec31690030d9a051a09dc095028a09b41cb8507002a131409d86ff0d9a1894801838b1696064c25e893107e105163668f8882771b3435c829b02761c541e9413b8d721c5436681450c5604ea0a2d003071504f631684ec827743940f4838104ce0b7204fc463013d048e0238528822f009c98c4103833e355a000c647000100de01b811681830a940b540ab82760cd2052c0c113410286023813c80f3497403c40138026048a04ec9690f92155c0b685791a2205346c740399af63a6c68c803913a61e043c387831cfe1c8c39f87270826106474288111a6101fe344807e812b18b400b40358cea384c90386510069024e16a82d700364352045c25f014901be07a812c80d30cfc2c882ff0dd6)) (q (ReplayFast.packedGroup 6 0x3e3401f90030692014a030c03b007e02541ed403f807602548018f89007e011c1de889c807f00ec8018047077a095201dc047011242bc030803b00061c5c01f82a106b62af410d821306260d5416c86bb0add0186801803b00061c5c090803f083242bc09d82a1113a0d6c55e821b0626117403685e306aa183403081ec807f0224857803b0e2e000c27683570a4a076401f86d10d2e19e43ad403f957a1aec09391b106420cac37f856d007e10bc2e6843301163bdc01081d0807f0c3c0ac403b807e02a4050841904a200ec8578348814300ec05080a900061c5c05580a7014a42bc39e40a78e2e02a401f8d15014d02ae054803f024e1c5c12983191d3d02a6001900300a500fe01d8717007e000c8018053014f094c74f403f8e2e2c34001803f063a049c34a8a4321f23ca403cc0030eb500fe329803f0006400c029871704a60d2201fc653040e0e240019003042600fc565807902fa0d04901806d0bb221bc7b087cd200e00aa01fc71704a6084c00190030142082401f8b09022a068a050c00309d900fe18b937e800700fc00892b10f7a39ac0f592b1000600fc00890030d4a021c01580a10faa1d5400a806d193e4d146a380ad1ea100fe02385110e2e1b4434886d90752142c801800311f226a420c83f9014e02a4010827d2646227401f40a988c2047425240a7990e4c6449140a58da2183423640a180da32744f58b8a813718841708b8712f62cea03bc76d00fd01c628881f0803f01c48018b8f002a007c80184c71705007e03b8071215a01b4801801f145228444a58a2b14461c4c5d3892907fa0cc484f8a00803f01b4801807700e2007c0c8809b139e2e945ce8ba712520ff4197909f1649007e856801e8137400c03b89b9200601c40c8806d068e24a45b9407780e242b4036900302fe026c0238009171e00ac00a89b9171a07d41a3807b087e01dc5b987d10f9a03242c088f70f6e3d8412c858f0d7e0a2c2638b8324a2117486d8b20813701cc03890ad20062e3c015801513722e341a38b7321fa1602038d0ad00da400c87b8071013601cc015801513722e345b9807b156203ec20d8f1707fa160204dc047001219840158015002e26e401f8b8d16e607d403d83230b0223dc2bb85550b3220dc26291b280e342b40369003005626e44478b7312520c8c4718f1680d7106423187c9004e07143924027822e009c090849f013628c466c80712326011c57f849708c601b4050822b00d64662050d107040a1e044038e771c8644b42558fe2813701c424f8463082e33640368055808e2bfc3e482050f023c2c883824f149e34a4700805510cd01c624b849f08c6009c0388a3111121f24036908b220e27a2038c49f0835009e038811b0232127424f802702fe011c87b8ffb215e1bd41ad822b05020e8c0de81c900da323404d800880e3009c023879b00e1026e4e98d75053a39d2038d00321ea18da025c03f000e02fc08b84130832012c7c481fb014243dc28981bb266a415c04d80712671028601f804b022e104c20c83fb106a005c05084831d3102862418d311d0a05342ca409985ee002a049cdcb0fbe20fc3f2874b0fb61e4c2ae8f2f1a262ff4617818b01b64a32005c00b1cfe2b5c04988a9220d024e012800b08ea39fa005c78d189e011c2b2800b1d3200e420c88a8811f4c740164031a006139a016c30b012500260168d2f013239f400484151d05002604c8e7d1d2e023c74d8667006215dc0508463092a3a342fa84ad054e132c004920d102502860478e9b01420ac474940a1805a34bc0478e9b00620114905906b037d023e04c808f1cf9026604c8e9b005a34bc0188025225608ac44a8e8c813301040168d2f08fe0264704802504563a5c2bc817a813300b46978a3105de3982016ce97005a026474d86670396104c7414099805a023e3fc8030805b01cc01680d4806300c474b405591ca3c4a018c031013234bc6d9808f1e7900c66d980991a5e00c474b8231005a029417b82f103363a6c7378607024e09942b6863b191619842318e8d12623c7c0758e8301421d6402a8fe31c1102866d982f71d360bc4737819b024e183c74980a1030e002c6bc40a581320792050c0991b6634bc730814b0029026620c8db31cfa1204012822b220d023e3c387e31cfa48446e6408da6b20d6a045d28120d20332044c0110279020e008920680ff00fc0368e5480d30bdc104406580da048449f405b85ce3aba01ac0110cf500ae00a801f8056007c904802b00d22d2a00fc08713422d1c064802b169604c400e8a9b00f607cc03680251762007c692805b0ea21d3401a8763011233b447e800703060afa02dc9a1003a038201ac1f30ea21d343b18089030223f200fc337003b00045a8802b04222d2a000c71b003a14d429f8305002222fc4838f4b010e268400a81f316a61854191864f0a8200ac5a580fb161e192c09b83b5121201b45a7888f00b62d3446e81d703b62d1c6cf80c90bae2b7c000801f0d021a240f482c7164e17340bb92ca803f175c0c4801f0216053c401815b0aaa1704397401d80562d2c00a8069134200d400a8adf018e03ec0438b0f0156005c03f888f119e00742798064803b02ac00b807f16a6021c086802b01fe3f1c30a82f30c5e075c02d8b4d0d5a00748a58bab046901fe0238511021d019609f850512a5) (ReplayFast.packedGroup 6 0x11402980270056441c231920b043900ae023802b0092014c02e8027071a28c402f80070e0200ec70b806305ce361c77391f70bd2133a031c7ad0cce3aa202fcb57033d00ee01d82e71b0e3b9c4348e1880bb009c380805793a64912029c70113a60124120802b00e6009416f8049058244ac029804700ad014e3808e43112a3922024c049000e011c024802b15fe014c3808d5f040a1e0c39389d315fe1c0484882850bd22ab42cb82492659014e015870101e501260158073004a012411d8052805701b43808073005601148358463220e017473f82ef004a28c408b8e01149e0eec6ba405d8e0200ac022906b08c6441c07a80470012465c7c0835d1c4a017433f8d7480bb158438091f71efe2ff2015c70113a60124003804700121584380805d040a1e1c3f1805f009239ec09387830e4e35d420b8e7319e2198431b8047001215843808205082e39cc3c387490f023c2c3918a3100d63804015817f23220a7461787a280931c044e9804880bf01741998ad707e5015e380807f05be3aac6be8ea90cda17a40cc405382a201fa024c07f05da369a01fc085111203d419d403b9d5235f44348e0c806b01fc17582df1d4100be1758064805739cc8b68e008047011c047401f803e0bc440f401f80461d1a00cc7c90029005e15482be802b00540008019155e005c00f85130a0a021c4b380571561007e00a90ad00a5005e8578015802a2ab401581f5002e01b44b3801f005e401c3e9884900da198455688db01162a92017c02b0732007e00f8001156200ac00a801700da259c01d80870cc22ab401a802e807700043ca402f955a236c0fa900700762a9200bc967007e00bc289805f0a122ab400a802b155e10fc3e788430002005c5558ef904d100be556801500562abc01f843f0f9a3d843ea875500023fec3788049050626ac558802b155a10fc3e988490faa200c3aa87cd068e07d43df8aad00560ad438988db154a0e3c54b80c90bae40047a880830bda2f0406c80910b4a163c017864120221cba024c047005600747c2903d04ae46ba01fc001156200540158aaf010e2ab421f87d310920ad438984c9002e2a942eb8083007e2aac263804880bf2abc00a800109922ae201fc7cf10861f341d88687007e240200ec01d214e017a00ec06300f60074545406380da018c57c897900ea01c400a833915ee364c3ea880300f601f410685c315de2f04360900080fb000457d407580020e6457d407180c62be40008015072e0ce457b8d930faa200c3aa81f5098e01d44c28afd1782172c8e88f5122fe02c4059807080eb00542638a8309922bc4579807d15e900ee01d89f280c7018c87b8af712f20ad40fb8089012a4b548038089012a01d2031c01512f22bdc19c84570fa21edc3b18af1098a044c0fb8089012a01ec545866101f6018c5818ac70732188c046812f03a61b940aa80b50611018e03d8a8b01f61c6c4bc8af70672115c3e988490faa200c3e887b70f9a2bc408982b50112025438983b124e249a449b86150aa64b6c14d8681011a23cc5678afd03ce17b48e890010566018c2bd883c811b0e64376874709e643d4090408b8076020a044c38900022bdc389897900da3b1403ac07b151603ec56188eb12f22bec3308af7002a0cbc03a8aee80bf0054569805f00320004585898503e601ec54590ad14923eac0ae834b159e0af409280c915f9017e569808900322c1c384805e8113006457c870b15a6017e03d8a8b215a3eac1a5805f12e628dc0f98a831256131c5648af100fa2b1a03dc22b00f62a2c00c8af9002a2bdc4bc8dc315dd01ee57b802b12f207dc545806d002a050c03d87d50eaa3d4457740838bae3c3a040c047232a01bc98e407985de3b4a03bcef50e063bb203ac03b22fd01c6095813880cb0bb43a3406185b60a1a02bcaad0e1e07bc30f839d038a43ca029c019000218dc067403f8cc6018a01dc0c90bae1c4c15a81f707621f543e687d30eaa200c4248f51087217b403a85770b8617045e685990d0620dc03187230c8a1022017c4570faa200c80085a5005e45fc2c0857700ae155406487cd0f7e06343e28f15010204ac34285ca804b01dc181401983fa1c7c7aa90af003218e400c834d000242b428b8025028e0e4c96191710b9a0fa2012c51709a607c41a8806d069a011c003803b1ab6002413e85cd1b560f943fd91211b6100660fe88dd1f8e1c7c1a8801921ee0d3402383230002009424c83f724d2481c4168307035a089c3e48236804b07f47e3871f06a243dc231802504e61274445882d24d21aca012c351004a00541a8806d069a198420d8b13013900ee11281f100c900d62eb8aa4800300ec29086130001000e6f188951be10006000803500063e3401f87bd041100fe038803a8007000401d86cd006a141c001900300e2021c00b805320461da43de83a10135000601d80030002005c036803f0d9a2b5a01fc03b002a400c0438521023e080c015400180760004290807908ba047c1ab4001864600ec28380030e2e400c330801126360254703808324d2194c1c48329007e104c0388087002e01b4811801505124344030835100020f0c3e8876302aa072c65b40618752023201fc0030076141c38b8083002249a4194887b002d00ee023803b20a200fc38b86d70d26386c01d8276807f00ec001809500c2))) (q (q (ReplayFast.packedGroup 6 0x3ea402680270006093c2ad80470456002400782e7002234c467b85f70206353c8d485e901de1e043c2878304fa00043d5883f0e4e3ccc6a68c8d06ba0b2c17d914718fe0bd2008c00b001e0b9c7d4804d004e000c127804704560004008801b0006093c2ad804700ee451c47d8f2916b1006e79e87830e4e1e1441f855b0bd24a7461e40118ab600e2007c0470016009c008804d0006093c000800e802300243d68003021233dc41c8d3a8003011c13e829105a609840008ada801f08ac023800b004e003c79e87830e4e1e1c39f87810e4600cc00487ad0006156c33388111816166c47d85e900b5003e79e87830e4e1e1c39f87810e4600cc004855b10220c02005c00704560084001824f008e09f40058fd9042e0a4c0628356801708ac0018ce9233e1e0c3938785107e1e043d5825700420044127855b008e002c172801d003233ec00d85e91e6617f40778d07191a0d7416582fb228e31fc007401d8456000c674919f0f061c9c00e84130ab61c0c02380291bd1007602380030826035a005c01d076e08ac0018ce9233e1e1441f87870e92093c1038009004600646918cef186a002c89b85a10b460a3c335866504fd008e115800319d2467c3c187270012008c659866111f6072c2cd8e450bd23aba011c22b000633a48cf87830e4e1e1c0048023005a053449c402d80123704014c5e9187a14b444040239ade3684725814d08fa00da010c047000e000c674919f0f0a20fc004803b07b217e43b485e905ce35740cc861f0b91006e00480031a120b9469b40198012000c68640178012000c91740138012000c15f82f105c633f2007c009000634141728d348013003c001802d001e0024009806d0032012a009c021001f004c004800304aa093c8a0800f0046006c0378016801f00d4007402384ee004c00182552282093c00dc3cf079a0e7c14b4019805e001c00d80188027004c017803d06a5008601180188027004c0018255049e00a403780170037472400d802100120c2c618804704f603c41bd92cd04520a6c01881f8802f002400182db057e074c3a3801705ee16542098ed4805309dc009c009000609541278029006a001c0094035886e0c2c303856d024e09948e4863b0ce60a6c00d851504f100a6004800304aa093c185804d01ea09bc83580351fda0752009c0090006095412788d90616011c0db827d263a098c148907505aa14e407c88e712224b9c11784a50b15003e023856d06a20d2c00991c718621264461400b818e032c05b4009800600240158047001e009c005822b0f92091c7b382f1012e035a005c015001e011c005800900063f640788c30801f00ac004800f0052000c16d8f530f19003e00a802b008e0024115800f005303d4096850c801f0e3400180bd05b6034c10282bf0e8e3ed43c3400b801600ac0048029001e0062014c00b0056002402080f5004e0f8401f80288083002c036802b0012000c05e878d00aa088400d91c8807f000c70f80148053000c5438014801700ac004800b001e000c127400f88c6236418585230026018407a906b001e073a009d0c1012a4e0a005c02b008e002400580f5025a0a02005c003017a08ac01580470012093c57f8eb3040a1e0c883872700160bc46d382431bb6378c9718de08017000c15f81d3151e3b449718eca8013004c0058009214200a40d7816e806b18f42a090a1045237240274013802600240238007036d004e00580090c7a1e4400182550a82088c03681de8013002c0238035004e0c2c009800300da0024014817f0366005452a8b23043e24f411986a70fc220a42814035805e004e0058029036600d401380f5010218440094035801600a40d280030372011c12591d7062a05d405181c8805300a4005c00b005600d401f818f0d6e006201fc035001600ac3038003007a4b8434c8d850036271c14d403d8616006201ac00b0056181c001824f086e41d401a839f03a900d6001824f2392006c46c860703ba0a6a015c02b005f000c016c8a5002900ae00182548017002c003802a8017000c05e802b005e0a34115800b047a008c01a400b8456011c15d80030012026400581791ab6024c0618d9706da00b201ac00302f208b417e80de805f00ac01788d902a500be0178333047a000c1278014805f000c68182f71a9100ae0158003051a044411e8c4e805703f403486c4800700ac001802f007a009c3b68419006900f6017805d000600ac08b889a805f000c015802580da0142001c02b0e0201cc0298003008a41ac013804708c6127c012910705d63994768828103a617a401f8aac8007106401587010006074c17889d31bc1000e02f802b005e01cc01280470e0200f400185e90086010461491070f061c9c2cd81c30cc2027a021c05f008e00ac0178073004a00f400187010bd22ab40b2810104922bfc6c88ddd0b2e20dc391887d082e376a001c05300ba010c015802f00e6009402387011bc6000c88381c108c623140e68934807b2bfc015870100e600f417892330f0e1e0c3f18727058a17a455685970492384424084e080bf1c044e9802b1b4e0bc473240538e02014c02280f520d6118c883841900a60174096802b00fe221403c405d808e00ac140405380561c0416d841901a62c44883404988a23a62008c1710022322a01dc2f708e100ae20c87010092) (ReplayFast.packedGroup 3 0x3364008919f08361e1448b87a905060ae415b85e9141e03741ba400b800e08ac0018005017a467c3c287a90f0e1f8c00083c10ab6011c004800b0836245c14182b9056e17a484880191b9a3592002c001000645041278005000e0f3402680d10532011c091839f04fa019c6a8800c800b000400180050456008465990af0001003e28681170012000c0288773003e004c05e8023185200743c191070bd21c9c23180590b361a9433086368003003c08b80010035008e17182c2803b002475282f11b81006e0048024801f09dc000c00f04560004013806d0023002402b400f800208ac036800b801203ca000c0070016)) (q (ReplayFast.packedGroup 2 0x2c0048003000a009c0848245000d002e0008014800b001411e823f002d0016004800312ea0012000c00300020952002c009224900060028027000201b4003c00900910016000800900da4492000c04704560004002800f008e006c140824d017d00160008047000a002c01380070782156c11580090006) (ReplayFast.packedGroup 0 0xac0008015000e0024001823d047e00140138310800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28198 : (runProg 6 (evenMask 217) (s28198,get4 s28198 0) p28198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h38 h44 h76 h82 h86 h88 h90 h100 h102 h104 h108 h112 h116
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u100 Z2061 100) 104) 112)
  have u120 := (R u112 (R u104 (R u100 Z2073 100) 104) 112)
  have u72 := (R u112 (R u104 (R u100 Z2074 100) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s28198 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3684,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4990 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1783,Z6110,Z1783,Z1783⟩,⟨(R u113 Z2940 113),(R Z7310 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z165 u36 36),(R Z3982 u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z5177,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨(R u44 Z2151 44),Z6446,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3124,(R (R Z7536 u88 88) u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4480 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1361,(R Z5496 u120 120),Z1361,Z1361⟩,⟨(R Z2371 u48 48),Z6737,(R Z2371 u48 48),(R Z2371 u48 48)⟩,(R u127 Z3259 127)⟩,⟨⟨Z676,(R (R Z4810 u72 72) u120 120),Z676,Z676⟩,⟨Z1495,(R (R Z5805 u38 38) u102 102),Z1495,Z1495⟩,⟨(R u113 Z2632 113),Z6974,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3738,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z964,(R (R (R Z5033 u76 76) u103 103) u120 120),Z964,Z964⟩,⟨Z1886,Z6155,Z1886,Z1886⟩,⟨(R u26 Z2981 26),Z7397,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4046 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1181,Z5266,Z1181,Z1181⟩,⟨(R Z2183 u108 108),Z6519,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3166 127),Z7578,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R (R Z4612 u38 38) u102 102) u120 120),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1393,(R (R Z5624 u38 38) u102 102),Z1393,Z1393⟩,⟨(R u112 (R u104 Z2495 104) 112),Z6785,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,Z3317⟩,⟨⟨Z707,(R (R (R Z4850 u38 38) u72 72) u102 102),Z707,Z707⟩,⟨Z1530,(R Z5850 u120 120),Z1530,Z1530⟩,⟨(R u49 Z2701 49),(R Z7082 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3817,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z984 18),Z5095,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2104,Z6311,Z2104,Z2104⟩,⟨(R u63 Z3019 63),(R Z7490 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z300,(R Z4118 u76 76),Z300,Z300⟩,⟨(R u26 Z1239 26),Z5432,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R Z2241 u111 111),Z6587,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3214,(R Z7649 u116 116),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R (R Z4742 u38 38) u72 72) u76 76) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1410 26),Z5692,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2531 113),(R Z6826 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3359⟩,⟨⟨Z723,(R Z4888 u72 72),Z723,Z723⟩,⟨Z1606,Z5990,Z1606,Z1606⟩,⟨Z2755,Z7105,Z2755,Z2755⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1052 86),(R Z5145 u120 120),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2135,(R Z6394 u88 88),Z2135,Z2135⟩,⟨Z3071,(R Z7510 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R Z376 u40 40),Z4250,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R u26 Z1292 26),(R Z5456 u103 103),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2329,Z6695,Z2329,Z2329⟩,⟨(R u63 Z3234 63),Z7758,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4769 u72 72),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1464,Z5741,Z1464,Z1464⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6892,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3433⟩,⟨⟨(R u79 Z748 79),(R Z4922 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6038,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2850 127),(R Z7134 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3699,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z922,(R Z5005 u76 76),Z922,Z922⟩,⟨(R Z1789 u36 36),Z6119,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2952 113),(R Z7318 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R Z4002 u72 72),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1150,Z5211,Z1150,Z1150⟩,⟨Z2155,Z6455,Z2155,Z2155⟩,⟨(R u63 Z3128 63),(R Z7545 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u26 Z465 26),(R (R Z4519 u38 38) u102 102),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1366,(R Z5507 u120 120),Z1366,Z1366⟩,⟨(R u112 Z2378 112),Z6742,(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u63 Z3265 63)⟩,⟨⟨Z690,(R (R (R Z4829 u38 38) u72 72) u102 102),Z690,Z690⟩,⟨Z1500,(R (R Z5810 u38 38) u102 102),Z1500,Z1500⟩,⟨(R u113 Z2636 113),(R Z7006 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3746,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,(R (R Z5055 u76 76) u120 120),Z969,Z969⟩,⟨(R Z1896 u38 38),Z6166,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2997,(R Z7403 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z238 65),(R Z4074 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1190,(R (R Z5279 u38 38) u102 102),Z1190,Z1190⟩,⟨(R Z2188 u108 108),Z6538,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3196,(R Z7594 u116 116),Z3196,Z3196⟩⟩,⟨⟨Z512,(R Z4648 u103 103),Z512,Z512⟩,⟨(R u26 Z1397 26),Z5656,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2510 49),(R Z6796 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3321⟩,⟨⟨Z711,(R Z4857 u72 72),Z711,Z711⟩,⟨(R u86 Z1541 86),Z5955,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2719 49),(R Z7086 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3829,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1004,Z5101,Z1004,Z1004⟩,⟨Z2109,(R Z6350 u88 88),Z2109,Z2109⟩,⟨(R u63 Z3036 63),(R Z7495 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4144,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1254,Z5438,Z1254,Z1254⟩,⟨(R u44 Z2258 44),Z6595,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3220,Z7687,Z3220,Z3220⟩⟩,⟨⟨Z576,(R (R Z4749 u72 72) u76 76),Z576,Z576⟩,⟨Z1414,(R (R Z5718 u38 38) u102 102),Z1414,Z1414⟩,⟨(R u113 Z2535 113),Z6847,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3378⟩,⟨⟨(R u15 Z730 15),(R Z4897 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1630,Z5998,Z1630,Z1630⟩,⟨(R (R Z2777 u22 22) u38 38),Z7112,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1063,(R (R Z5158 u38 38) u102 102),Z1063,Z1063⟩,⟨(R u44 Z2139 44),Z6403,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u44 Z3087 44),(R Z7516 u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z406,(R (R Z4334 u38 38) u102 102),Z406,Z406⟩,⟨(R u26 Z1298 26),(R Z5461 u120 120),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2342 u111 111),Z6713,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3239 63),Z7768,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4777 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1470,Z5752,Z1470,Z1470⟩,⟨(R u113 Z2572 113),Z6923,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3451⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4935 u76 76),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6051,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2872,Z7143,Z2872,Z2872⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3706,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z941 u17 17),(R Z5011 u76 76),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R Z1817 u103 103),Z6130,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2958 113),Z7343,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4016 u38 38) u72 72) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1167,Z5236,Z1167,Z1167⟩,⟨Z2169,(R Z6483 u116 116),Z2169,Z2169⟩,⟨(R u127 Z3151 127),(R (R Z7561 u88 88) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4544 u120 120),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1375,(R Z5605 u120 120),Z1375,Z1375⟩,⟨(R u112 Z2386 112),(R Z6765 u88 88),(R u112 Z2386 112),(R u112 Z2386 112)⟩,(R u63 Z3271 63)⟩,⟨⟨Z695,(R Z4836 u72 72),Z695,Z695⟩,⟨(R u26 Z1506 26),(R Z5818 u103 103),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2665,Z7058,Z2665,Z2665⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3767,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u18 Z973 18),Z5066,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R (R Z1919 u102 102) u103 103),Z6250,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z3008,Z7424,Z3008,Z3008⟩⟩,⟨⟨Z249,(R (R (R Z4087 u38 38) u76 76) u102 102),Z249,Z249⟩,⟨Z1200,(R (R Z5284 u38 38) u102 102),Z1200,Z1200⟩,⟨Z2229,Z6555,Z2229,Z2229⟩,⟨Z3201,Z7604,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z519 15),Z4692,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1401,(R (R (R Z5672 u38 38) u102 102) u103 103),Z1401,Z1401⟩,⟨(R u49 Z2518 49),(R Z6805 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3327⟩,⟨⟨Z715,(R (R (R Z4870 u38 38) u72 72) u102 102),Z715,Z715⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5973 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2733 113),(R (R Z7092 u88 88) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3566⟩⟩,⟨⟨⟨Z88,Z3837,Z88,Z88⟩,⟨(R (R Z1020 u82 82) u116 116),Z5127,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2119,(R Z6361 u88 88),Z2119,Z2119⟩,⟨(R u127 Z3050 127),(R Z7500 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4164,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1277,Z5443,Z1277,Z1277⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u48 48),Z6623,(R (R u44 (R Z2267 u36 36) 44) u48 48),(R (R u44 (R Z2267 u36 36) 44) u48 48)⟩,⟨Z3224,Z7695,Z3224,Z3224⟩⟩,⟨⟨(R u44 Z583 44),(R Z4756 u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1438,(R (R Z5723 u38 38) u102 102),Z1438,Z1438⟩,⟨(R u113 Z2540 113),(R Z6878 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3394⟩,⟨⟨(R u15 Z735 15),(R Z4904 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1653 u88 88),Z6015,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u86 Z2797 86),Z7118,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3616⟩⟩,⟨⟨⟨Z139,Z3881,Z139,Z139⟩,⟨(R u86 Z1110 86),(R (R Z5163 u38 38) u102 102),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2143,Z6411,Z2143,Z2143⟩,⟨Z3101,(R Z7521 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z434 65),(R Z4360 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 (R u18 Z1305 18) 26),(R (R Z5474 u38 38) u102 102),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨(R Z2347 u111 111),Z6721,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3248 127),(R Z7841 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4783 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1480,(R (R (R Z5794 u38 38) u102 102) u103 103),Z1480,Z1480⟩,⟨Z2594,(R Z6947 u88 88),Z2594,Z2594⟩,Z3456⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6071,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2885 u40 40),Z7161,(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3729,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z951,(R (R (R Z5024 u38 38) u76 76) u102 102),Z951,Z951⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6139,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u26 Z2975 26),Z7361,(R u26 Z2975 26),(R u26 Z2975 26)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4038 u72 72) u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1176 u88 88),Z5256,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2179,Z6495,Z2179,Z2179⟩,⟨(R u127 Z3162 127),(R (R Z7565 u88 88) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z492,(R (R Z4600 u38 38) u102 102),Z492,Z492⟩,⟨Z1388,(R (R Z5619 u38 38) u102 102),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6775,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3294 127)⟩,⟨⟨Z703,(R Z4844 u72 72),Z703,Z703⟩,⟨(R u26 Z1513 26),(R Z5823 u103 103),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R Z2671 u36 36),Z7069,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3524⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3794,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z980,Z5090,Z980,Z980⟩,⟨(R Z2002 u40 40),(R Z6283 u116 116),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z3015 u90 90),Z7445,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4098 u76 76),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1204 u22 22),Z5297,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R (R Z2236 u108 108) u111 111),Z6563,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3209,Z7632,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4736 u72 72) u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1406 26),(R (R (R Z5677 u38 38) u102 102) u120 120),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2527 113),(R Z6815 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3352⟩,⟨⟨Z719,(R (R (R Z4875 u38 38) u72 72) u102 102),Z719,Z719⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5979,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2744 113),Z7096,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3860,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1045 u17 17) u22 22),Z5136,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2130,(R Z6367 u88 88),Z2130,Z2130⟩,⟨(R u127 Z3061 127),(R Z7504 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z359,(R (R Z4218 u38 38) u102 102),Z359,Z359⟩,⟨(R Z1285 u90 90),(R Z5451 u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2319,(R Z6662 u116 116),Z2319,Z2319⟩,⟨Z3228,Z7729,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z619 15),(R Z4763 u72 72),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5735 u120 120),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2544 49),Z6885,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3413⟩,⟨⟨(R u79 Z743 79),(R (R Z4913 u76 76) u103 103),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1657 u88 88),Z6023,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u63 Z2815 63),Z7127,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3620⟩⟩,⟨⟨⟨Z153,Z3885,Z153,Z153⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5170 u103 103),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u44 Z2147 44),Z6434,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z3120 u108 108),(R Z7527 u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4440 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1311 26),(R (R Z5479 u38 38) u102 102),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2358,Z6732,Z2358,Z2358⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4804 u38 38) u72 72) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1490,(R (R (R Z5799 u38 38) u102 102) u120 120),Z1490,Z1490⟩,⟨(R u49 Z2598 49),(R Z6957 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3463⟩,⟨⟨(R u79 Z787 79),(R Z4980 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1753 100),Z6095,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2926 49),Z7172,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3686,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1786 u36 36),(R Z6114 u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2943 113),(R Z7314 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z167 u36 36),(R Z3990 u72 72),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1129,(R Z5184 u120 120),Z1129,Z1129⟩,⟨(R u44 Z2152 44),Z6450,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u63 Z3125 63),(R Z7537 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z455,Z4506,Z455,Z455⟩,⟨Z1362,Z5498,Z1362,Z1362⟩,⟨(R (R Z2374 u38 38) u48 48),Z6738,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,(R u127 Z3261 127)⟩,⟨⟨Z677,(R Z4811 u72 72),Z677,Z677⟩,⟨Z1496,(R (R Z5806 u38 38) u102 102),Z1496,Z1496⟩,⟨(R u113 Z2633 113),Z6981,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3739,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z965,(R (R Z5035 u76 76) u103 103),Z965,Z965⟩,⟨(R Z1892 u38 38),(R Z6158 u116 116),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u26 Z2984 26),(R Z7399 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4052 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1187,Z5267,Z1187,Z1187⟩,⟨(R Z2184 u108 108),Z6527,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3175,Z7584,Z3175,Z3175⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4616 u38 38) u102 102),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1394,(R Z5650 u120 120),Z1394,Z1394⟩,⟨(R u112 (R u104 Z2500 104) 112),(R Z6793 u88 88),(R u112 (R u104 Z2500 104) 112),(R u112 (R u104 Z2500 104) 112)⟩,Z3318⟩,⟨⟨Z708,(R Z4852 u72 72),Z708,Z708⟩,⟨(R u86 Z1534 86),(R Z5851 u120 120),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2705 49),(R Z7083 u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u18 Z985 18),Z5097,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2105,Z6315,Z2105,Z2105⟩,⟨(R u63 Z3025 63),(R Z7491 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4120 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u26 Z1241 26),(R (R Z5434 u38 38) u102 102),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u44 Z2245 44),(R Z6590 u116 116),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3216,Z7651,Z3216,Z3216⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4743 u72 72) u76 76) u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1411,(R Z5699 u120 120),Z1411,Z1411⟩,⟨(R u113 Z2532 113),Z6828,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3372⟩,⟨⟨(R u15 Z726 15),(R (R Z4891 u72 72) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1627,Z5991,Z1627,Z1627⟩,⟨Z2764,Z7106,Z2764,Z2764⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1053 86),Z5146,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2136,(R Z6398 u88 88),Z2136,Z2136⟩,⟨Z3073,(R Z7511 u88 88),Z3073,Z3073⟩⟩,⟨⟨(R Z377 u40 40),Z4252,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u26 (R u18 Z1293 18) 26),Z5457,(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2330,(R Z6703 u116 116),Z2330,Z2330⟩,⟨(R u63 Z3235 63),Z7765,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4772 u72 72),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1465,(R Z5744 u120 120),Z1465,Z1465⟩,⟨(R u49 Z2549 49),Z6895,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3434⟩,⟨⟨(R u79 Z751 79),(R Z4926 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6043,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2855 u103 103) u120 120),Z7135,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3701,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z934,(R Z5006 u76 76),Z934,Z934⟩,⟨Z1791,Z6122,Z1791,Z1791⟩,⟨(R u113 Z2953 113),(R Z7319 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z194,(R Z4006 u72 72),Z194,Z194⟩,⟨Z1153,(R (R Z5213 u38 38) u102 102),Z1153,Z1153⟩,⟨Z2156,Z6458,Z2156,Z2156⟩,⟨(R u63 Z3136 63),(R Z7553 u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z466,(R (R Z4520 u38 38) u102 102),Z466,Z466⟩,⟨Z1369,Z5508,Z1369,Z1369⟩,⟨Z2380,(R Z6745 u116 116),Z2380,Z2380⟩,(R u63 Z3266 63)⟩,⟨⟨Z691,(R Z4831 u72 72),Z691,Z691⟩,⟨(R u26 Z1501 26),(R (R (R Z5814 u38 38) u102 102) u120 120),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2645 u116 116),Z7015,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z970,(R Z5056 u76 76),Z970,Z970⟩,⟨Z1897,Z6234,Z1897,Z1897⟩,⟨Z3002,(R (R Z7408 u88 88) u116 116),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z239 65),(R Z4076 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1191,(R (R Z5280 u38 38) u102 102),Z1191,Z1191⟩,⟨Z2189,Z6539,Z2189,Z2189⟩,⟨Z3198,Z7595,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z513 15),Z4652,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u26 Z1398 26),(R Z5660 u120 120),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2511 49),(R Z6802 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3324⟩,⟨⟨Z712,(R Z4858 u72 72),Z712,Z712⟩,⟨Z1542,Z5958,Z1542,Z1542⟩,⟨(R u113 Z2727 113),(R Z7087 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5118 u38 38) u102 102),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2110,(R Z6353 u88 88),Z2110,Z2110⟩,⟨(R u63 Z3037 63),(R Z7497 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4154 u38 38) u102 102),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1261 u17 17),(R Z5440 u120 120),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),Z6598,(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨Z3221,Z7688,Z3221,Z3221⟩⟩,⟨⟨Z579,(R (R Z4750 u72 72) u76 76),Z579,Z579⟩,⟨Z1425,(R (R Z5719 u38 38) u102 102),Z1425,Z1425⟩,⟨(R u113 Z2536 113),Z6855,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3380⟩,⟨⟨(R u15 Z731 15),(R (R Z4901 u72 72) u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1631,Z5999,Z1631,Z1631⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7115 u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1065,(R (R Z5159 u38 38) u102 102),Z1065,Z1065⟩,⟨(R u44 Z2140 44),Z6406,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u44 Z3088 44),(R Z7518 u88 88),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4335 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 (R u18 Z1299 18) 26),Z5462,(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨(R Z2343 u111 111),Z6715,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3241 63),Z7786,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4778 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1471,(R (R (R Z5789 u38 38) u102 102) u103 103),Z1471,Z1471⟩,⟨(R u113 Z2573 113),Z6926,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3452⟩,⟨⟨Z758,(R Z4953 u76 76),Z758,Z758⟩,⟨Z1712,Z6062,Z1712,Z1712⟩,⟨(R Z2882 u40 40),Z7144,(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3725,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z948,(R (R (R (R Z5021 u38 38) u76 76) u102 102) u103 103),Z948,Z948⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6131,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2961,(R Z7350 u116 116),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4018 u72 72) u103 103),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1168,(R (R Z5238 u38 38) u102 102),Z1168,Z1168⟩,⟨Z2170,Z6486,Z2170,Z2170⟩,⟨(R u127 Z3152 127),(R Z7562 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u26 Z475 26),(R (R (R Z4592 u38 38) u102 102) u103 103),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1376,Z5606,Z1376,Z1376⟩,⟨(R u112 Z2387 112),Z6767,(R u112 Z2387 112),(R u112 Z2387 112)⟩,(R u63 Z3273 63)⟩,⟨⟨Z696,(R Z4837 u72 72),Z696,Z696⟩,⟨(R u26 Z1507 26),(R (R Z5820 u103 103) u120 120),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2668 u36 36),(R Z7065 u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3517⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3773,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z974 18),Z5071,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R (R Z1920 u102 102) u103 103),Z6255,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z3012,Z7425,Z3012,Z3012⟩⟩,⟨⟨Z258,(R (R (R Z4088 u38 38) u76 76) u102 102),Z258,Z258⟩,⟨Z1201,(R Z5285 u103 103),Z1201,Z1201⟩,⟨Z2230,(R Z6558 u116 116),Z2230,Z2230⟩,⟨Z3202,Z7622,Z3202,Z3202⟩⟩,⟨⟨(R u15 Z524 15),Z4732,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1402,(R (R Z5673 u38 38) u102 102),Z1402,Z1402⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6807,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3328⟩,⟨⟨Z716,(R (R (R Z4871 u38 38) u72 72) u102 102),Z716,Z716⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5974 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2738 113),(R Z7093 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3841,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z5129 u38 38) u102 102),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2122,(R Z6362 u88 88),Z2122,Z2122⟩,⟨(R u127 Z3051 127),(R Z7501 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4168,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1280,(R (R Z5445 u38 38) u102 102),Z1280,Z1280⟩,⟨Z2295,Z6626,Z2295,Z2295⟩,⟨Z3225,Z7696,Z3225,Z3225⟩⟩,⟨⟨(R u44 Z585 44),(R Z4757 u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5724 u38 38) u102 102),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2541,(R Z6881 u116 116),Z2541,Z2541⟩,Z3395⟩,⟨⟨(R u15 Z737 15),(R Z4906 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1654 u88 88),(R Z6018 u116 116),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7119,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3617⟩⟩,⟨⟨⟨Z141,Z3882,Z141,Z141⟩,⟨(R u86 Z1111 86),(R (R Z5164 u38 38) u102 102),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2144,Z6414,Z2144,Z2144⟩,⟨Z3110,(R Z7522 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z437 65),Z4367,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 (R u18 Z1306 18) 26),(R (R Z5475 u38 38) u102 102),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2348,Z6722,Z2348,Z2348⟩,⟨(R u127 Z3249 127),Z7842,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4800 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1481,(R (R (R Z5795 u38 38) u102 102) u103 103),Z1481,Z1481⟩,⟨(R u49 Z2595 49),(R Z6948 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3458⟩,⟨⟨(R u15 Z763 15),(R (R Z4963 u76 76) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1736 u36 36),Z6079,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2912,Z7162,Z2912,Z2912⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3730,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z952,(R (R (R (R Z5026 u38 38) u76 76) u102 102) u120 120),Z952,Z952⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z6146,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨Z2976,(R Z7392 u116 116),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4040 u72 72) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1177 u88 88),(R (R Z5259 u38 38) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2180,Z6499,Z2180,Z2180⟩,⟨(R u127 Z3163 127),(R Z7566 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z503,(R (R Z4602 u38 38) u102 102),Z503,Z503⟩,⟨Z1389,(R (R Z5620 u38 38) u102 102),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6776 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 (R u112 Z3296 112) 127)⟩,⟨⟨Z704,(R (R Z4846 u72 72) u120 120),Z704,Z704⟩,⟨Z1516,(R (R Z5836 u103 103) u120 120),Z1516,Z1516⟩,⟨(R Z2672 u36 36),Z7070,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3799,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u18 Z981 18),Z5091,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z2083,Z6290,Z2083,Z2083⟩,⟨(R Z3016 u90 90),Z7453,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4100 u76 76),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1235,(R Z5310 u120 120),Z1235,Z1235⟩,⟨(R (R Z2237 u108 108) u111 111),Z6566,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3210,(R Z7640 u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4738 u72 72) u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1407 26),(R (R Z5678 u38 38) u102 102),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2528 113),Z6816,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3353⟩,⟨⟨Z720,(R Z4883 u72 72),Z720,Z720⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5982,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2745 113),Z7097,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3861,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1046 u17 17) u22 22),Z5137,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2131,(R Z6370 u88 88),Z2131,Z2131⟩,⟨(R u127 Z3062 127),(R Z7506 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z364,(R (R Z4219 u38 38) u102 102),Z364,Z364⟩,⟨(R Z1286 u90 90),Z5452,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2326,(R Z6663 u116 116),Z2326,Z2326⟩,⟨Z3229,(R Z7731 u116 116),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4765 u72 72) u120 120),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1446 u76 76) u90 90),Z5736,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6887 u88 88),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3415⟩,⟨⟨(R u79 Z744 79),(R Z4914 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6026,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2824 63),Z7128,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3632⟩⟩,⟨⟨⟨Z158,Z3886,Z158,Z158⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z5172,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R u44 Z2148 44),(R Z6438 u116 116),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z7528 u88 88) u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z447 65),Z4448,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1341,(R (R Z5480 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2367,(R Z6734 u88 88),Z2367,Z2367⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z660 79),(R Z4806 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1491,(R (R Z5800 u38 38) u102 102),Z1491,Z1491⟩,⟨(R u49 Z2608 49),(R Z6958 u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3464⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1763 u102 102),Z6098,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2930 49),Z7297,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3688,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R Z4999 u76 76) u120 120),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R Z1787 u36 36),(R Z6115 u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2946 113),(R Z7316 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u100 Z177 100),(R Z3992 u72 72),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1130,(R Z5190 u120 120),Z1130,Z1130⟩,⟨Z2153,Z6451,Z2153,Z2153⟩,⟨(R u63 Z3126 63),(R Z7538 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z459,Z4512,Z459,Z459⟩,⟨Z1363,(R Z5500 u120 120),Z1363,Z1363⟩,⟨(R u112 Z2375 112),Z6739,(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨Z688,(R Z4812 u72 72),Z688,Z688⟩,⟨Z1497,(R (R (R Z5808 u38 38) u102 102) u120 120),Z1497,Z1497⟩,⟨(R u113 Z2634 113),Z6991,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3742,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z966,(R Z5040 u76 76),Z966,Z966⟩,⟨(R Z1893 u38 38),(R Z6159 u116 116),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2992,(R Z7401 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z233 65),(R Z4070 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1188,(R (R (R Z5277 u38 38) u102 102) u103 103),Z1188,Z1188⟩,⟨(R Z2185 u108 108),Z6534,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3177,Z7586,Z3177,Z3177⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4618 u38 38) u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u26 Z1395 26),Z5652,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),(R Z6794 u88 88),(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,Z3319⟩,⟨⟨Z709,(R Z4853 u72 72),Z709,Z709⟩,⟨(R u86 Z1535 86),(R Z5872 u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2706 49),(R Z7084 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3826,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u18 Z986 18),(R Z5099 u120 120),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2107,Z6343,Z2107,Z2107⟩,⟨(R u63 Z3030 63),(R Z7492 u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4124,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u26 Z1242 26),Z5436,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u44 Z2246 44),(R Z6591 u116 116),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3217,Z7677,Z3217,Z3217⟩⟩,⟨⟨Z567,(R (R Z4744 u72 72) u76 76),Z567,Z567⟩,⟨Z1412,(R Z5706 u120 120),Z1412,Z1412⟩,⟨(R u113 Z2533 113),(R Z6836 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3373⟩,⟨⟨(R u15 Z727 15),(R Z4893 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1628,Z5994,Z1628,Z1628⟩,⟨(R Z2775 u22 22),Z7107,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1057 86),Z5147,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u44 Z2137 44),(R Z6399 u88 88),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u44 Z3079 44),(R Z7512 u88 88),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R Z378 u40 40),Z4326,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u26 (R u18 Z1296 18) 26),Z5458,(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2331,(R Z6706 u116 116),Z2331,Z2331⟩,⟨(R u63 Z3237 63),(R Z7766 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4773 u72 72),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1468,(R Z5750 u120 120),Z1468,Z1468⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6899,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3436⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6046 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2860,Z7136,Z2860,Z2860⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3703,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z935,(R (R Z5009 u76 76) u120 120),Z935,Z935⟩,⟨(R u100 Z1799 100),Z6123,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2955 113),Z7322,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4008 u72 72),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1154,(R Z5219 u120 120),Z1154,Z1154⟩,⟨Z2167,Z6470,Z2167,Z2167⟩,⟨(R u63 Z3137 63),(R Z7555 u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4542 u120 120),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1370,(R (R Z5589 u38 38) u102 102),Z1370,Z1370⟩,⟨Z2381,Z6746,Z2381,Z2381⟩,(R u63 Z3268 63)⟩,⟨⟨Z692,(R Z4833 u72 72),Z692,Z692⟩,⟨Z1503,(R (R (R Z5815 u38 38) u102 102) u120 120),Z1503,Z1503⟩,⟨Z2652,Z7036,Z2652,Z2652⟩,Z3500⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨(R u18 Z971 18),Z5062,(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z1917,Z6242,Z1917,Z1917⟩,⟨Z3003,(R Z7409 u88 88),Z3003,Z3003⟩⟩,⟨⟨Z244,(R Z4078 u76 76),Z244,Z244⟩,⟨Z1192,(R (R (R Z5282 u38 38) u102 102) u120 120),Z1192,Z1192⟩,⟨(R u44 Z2191 44),Z6546,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3199,Z7596,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z517 15),Z4668,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1399,Z5661,Z1399,Z1399⟩,⟨(R u49 Z2514 49),(R (R Z6803 u88 88) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3325⟩,⟨⟨Z713,(R (R (R (R Z4868 u38 38) u72 72) u102 102) u103 103),Z713,Z713⟩,⟨(R u86 Z1546 86),Z5959,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2731 113),(R Z7089 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3831,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5124 u120 120),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2112,(R Z6354 u88 88),Z2112,Z2112⟩,⟨(R u127 Z3045 127),(R (R Z7498 u88 88) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4155 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1273,Z5441,Z1273,Z1273⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),Z6615,(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨Z3222,Z7691,Z3222,Z3222⟩⟩,⟨⟨(R u44 Z580 44),(R Z4753 u72 72),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1427,(R (R Z5720 u38 38) u102 102),Z1427,Z1427⟩,⟨(R u113 Z2537 113),Z6862,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3392⟩,⟨⟨(R u15 Z732 15),(R (R Z4902 u72 72) u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1644,Z6006,Z1644,Z1644⟩,⟨(R (R Z2779 u22 22) u38 38),Z7116,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1069,(R (R Z5160 u38 38) u102 102),Z1069,Z1069⟩,⟨Z2141,Z6407,Z2141,Z2141⟩,⟨(R u44 Z3091 44),(R (R Z7519 u88 88) u116 116),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4336 u38 38) u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 (R u18 Z1302 18) 26),Z5463,(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨(R Z2344 u111 111),(R Z6717 u88 88),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3242 63),Z7796,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4781 u72 72) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1478,(R (R (R Z5790 u38 38) u102 102) u103 103),Z1478,Z1478⟩,⟨(R u113 Z2575 113),(R Z6929 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3454⟩,⟨⟨(R u15 Z759 15),(R Z4954 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6063,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2883 u40 40),Z7159,(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3726,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z949,(R (R (R Z5022 u38 38) u76 76) u102 102),Z949,Z949⟩,⟨(R u100 Z1848 100),Z6134,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2965,Z7352,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z211 1),(R Z4026 u72 72),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1171,Z5245,Z1171,Z1171⟩,⟨Z2171,Z6490,Z2171,Z2171⟩,⟨(R u127 Z3153 127),(R Z7563 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4595 u38 38) u102 102),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1381,(R (R (R Z5617 u38 38) u102 102) u103 103),Z1381,Z1381⟩,⟨(R u112 Z2390 112),Z6768,(R u112 Z2390 112),(R u112 Z2390 112)⟩,(R u127 Z3291 127)⟩,⟨⟨Z697,(R (R (R Z4840 u38 38) u72 72) u102 102),Z697,Z697⟩,⟨Z1510,(R Z5821 u103 103),Z1510,Z1510⟩,⟨Z2669,Z7067,Z2669,Z2669⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z976,Z5072,Z976,Z976⟩,⟨(R Z1922 u102 102),Z6262,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z3013 u90 90),(R Z7431 u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4092 u76 76) u103 103),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1202,(R Z5295 u120 120),Z1202,Z1202⟩,⟨Z2231,(R Z6559 u116 116),Z2231,Z2231⟩,⟨Z3203,Z7629,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4733 u72 72) u76 76),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1404,(R (R Z5674 u38 38) u102 102),Z1404,Z1404⟩,⟨(R u113 Z2525 113),Z6809,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3345⟩,⟨⟨Z717,(R (R (R (R Z4873 u38 38) u72 72) u102 102) u120 120),Z717,Z717⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5975 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2739 113),(R Z7094 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z5131,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2125,(R Z6363 u88 88),Z2125,Z2125⟩,⟨(R u127 Z3056 127),(R Z7502 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z354,Z4184,Z354,Z354⟩,⟨(R Z1282 u90 90),Z5447,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2300,Z6658,Z2300,Z2300⟩,⟨Z3226,Z7704,Z3226,Z3226⟩⟩,⟨⟨Z586,(R (R (R Z4759 u38 38) u72 72) u102 102),Z586,Z586⟩,⟨(R Z1442 u90 90),(R (R Z5729 u103 103) u120 120),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2542 49),(R Z6882 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3397⟩,⟨⟨(R u15 Z741 15),(R Z4910 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1655,(R Z6019 u116 116),Z1655,Z1655⟩,⟨Z2806,(R Z7125 u116 116),Z2806,Z2806⟩,Z3618⟩⟩,⟨⟨⟨Z146,Z3883,Z146,Z146⟩,⟨(R u86 Z1112 86),(R Z5165 u103 103),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2145,Z6415,Z2145,Z2145⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7523 u88 88),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z440 65),Z4424,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1307 26),(R (R Z5476 u38 38) u102 102),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2354,Z6725,Z2354,Z2354⟩,⟨(R u127 Z3250 127),(R Z7852 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4801 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1482,(R (R Z5796 u38 38) u102 102),Z1482,Z1482⟩,⟨(R u49 Z2596 49),(R Z6949 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3460⟩,⟨⟨(R u15 Z764 15),(R Z4964 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1737 u38 38),Z6087,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2920 49),Z7169,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3733,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z960,(R (R (R Z5027 u38 38) u76 76) u102 102),Z960,Z960⟩,⟨Z1871,Z6147,Z1871,Z1871⟩,⟨Z2977,(R Z7395 u116 116),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z225 65),(R Z4042 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1179 u88 88),Z5261,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2181,Z6510,Z2181,Z2181⟩,⟨(R u127 Z3164 127),Z7567,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4604 u38 38) u102 102),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1390,(R (R (R Z5622 u38 38) u102 102) u120 120),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6778,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3297 127)⟩,⟨⟨Z705,(R Z4847 u72 72),Z705,Z705⟩,⟨(R u26 Z1519 26),(R Z5837 u103 103),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R Z2673 u36 36),Z7074,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3536⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3810,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z982 18),(R (R Z5093 u38 38) u102 102),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨Z2095,Z6298,Z2095,Z2095⟩,⟨(R Z3017 u90 90),Z7462,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4114 u76 76),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u26 Z1236 26),Z5312,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R (R Z2238 u108 108) u111 111),Z6571,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3211,Z7642,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4739 u72 72) u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1408 26),(R (R Z5679 u38 38) u102 102),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u113 Z2529 113),Z6817,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3355⟩,⟨⟨Z721,(R (R Z4886 u72 72) u120 120),Z721,Z721⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5986,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2750,Z7098,Z2750,Z2750⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3863,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z5139 u38 38) u102 102),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2133,(R Z6378 u88 88),Z2133,Z2133⟩,⟨(R u127 Z3063 127),(R Z7508 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z365,Z4232,Z365,Z365⟩,⟨Z1287,Z5453,Z1287,Z1287⟩,⟨Z2327,Z6670,Z2327,Z2327⟩,⟨(R u63 Z3232 63),Z7755,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4766 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1447,Z5737,Z1447,Z1447⟩,⟨(R u49 Z2546 49),Z6888,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3418⟩,⟨⟨(R u79 Z745 79),(R (R Z4918 u76 76) u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6030,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2826 63),Z7131,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3633⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z3943 u103 103),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5175 u120 120),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R u44 Z2149 44),(R Z6439 u116 116),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7529 u88 88),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z449 65),Z4464,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1355,(R Z5487 u103 103),Z1355,Z1355⟩,⟨(R (R Z2369 u38 38) u48 48),Z6735,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,(R u127 Z3256 127)⟩,⟨⟨Z669,(R Z4807 u72 72),Z669,Z669⟩,⟨Z1493,(R (R Z5801 u38 38) u102 102),Z1493,Z1493⟩,⟨(R u49 Z2609 49),Z6961,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3465⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R (R Z4988 u76 76) u120 120),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1765,Z6106,Z1765,Z1765⟩,⟨(R u49 Z2932 49),(R Z7307 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3697,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z917,(R (R (R Z5003 u38 38) u76 76) u102 102),Z917,Z917⟩,⟨(R Z1788 u36 36),Z6118,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2947 113),(R (R Z7317 u88 88) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u100 Z183 100),(R Z3998 u72 72),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1142,(R Z5191 u120 120),Z1142,Z1142⟩,⟨Z2154,Z6454,Z2154,Z2154⟩,⟨(R u63 Z3127 63),(R Z7544 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z460,(R (R Z4518 u38 38) u102 102),Z460,Z460⟩,⟨Z1364,(R Z5506 u120 120),Z1364,Z1364⟩,⟨(R u112 Z2377 112),Z6740,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3264⟩,⟨⟨Z689,(R Z4827 u72 72),Z689,Z689⟩,⟨Z1499,(R (R Z5809 u38 38) u102 102),Z1499,Z1499⟩,⟨(R u113 Z2635 113),Z7000,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3745,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z967,(R (R Z5054 u76 76) u120 120),Z967,Z967⟩,⟨(R Z1894 u38 38),Z6163,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2994,(R Z7402 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z237 65),(R Z4072 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1189,(R (R Z5278 u38 38) u102 102),Z1189,Z1189⟩,⟨(R Z2186 u108 108),Z6535,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3194,Z7587,Z3194,Z3194⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4620 u38 38) u102 102),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u26 Z1396 26),(R (R Z5654 u38 38) u102 102),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u49 Z2509 49),(R Z6795 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3320⟩,⟨⟨Z710,(R (R Z4856 u72 72) u120 120),Z710,Z710⟩,⟨(R u86 Z1540 86),Z5954,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2707 49),(R Z7085 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z989,Z5100,Z989,Z989⟩,⟨Z2108,Z6346,Z2108,Z2108⟩,⟨(R u63 Z3031 63),(R Z7493 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4140,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1248,Z5437,Z1248,Z1248⟩,⟨(R u44 Z2252 44),Z6594,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3218,(R Z7686 u116 116),Z3218,Z3218⟩⟩,⟨⟨(R u44 Z574 44),(R (R (R Z4748 u72 72) u76 76) u120 120),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1413,(R (R (R Z5717 u38 38) u102 102) u103 103),Z1413,Z1413⟩,⟨(R u113 Z2534 113),Z6838,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3375⟩,⟨⟨(R u15 Z728 15),(R (R Z4895 u72 72) u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1629,Z5995,Z1629,Z1629⟩,⟨(R (R Z2776 u22 22) u38 38),Z7108,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1058 86),(R (R (R Z5157 u38 38) u102 102) u103 103),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u44 Z2138 44),Z6402,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u44 Z3085 44),(R Z7513 u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R Z379 u40 40),Z4328,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u26 (R u18 Z1297 18) 26),Z5459,(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2340,Z6710,Z2340,Z2340⟩,⟨(R u63 Z3238 63),(R Z7767 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z633 15),(R (R (R Z4775 u38 38) u72 72) u102 102),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1469,(R Z5751 u120 120),Z1469,Z1469⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6900,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3437⟩,⟨⟨(R u79 Z754 79),(R (R Z4934 u76 76) u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6050,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2870,Z7139,Z2870,Z2870⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3704,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z940 u17 17),(R Z5010 u76 76),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u100 Z1800 100),Z6126,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2956 113),(R Z7340 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4014 u38 38) u72 72) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1155,Z5220,Z1155,Z1155⟩,⟨Z2168,(R Z6482 u116 116),Z2168,Z2168⟩,⟨(R u63 Z3140 63),(R Z7556 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z472,(R Z4543 u120 120),Z472,Z472⟩,⟨Z1371,(R (R Z5599 u38 38) u102 102),Z1371,Z1371⟩,⟨Z2384,Z6747,Z2384,Z2384⟩,(R u63 Z3269 63)⟩,⟨⟨Z694,(R (R Z4835 u72 72) u120 120),Z694,Z694⟩,⟨Z1504,(R (R Z5816 u38 38) u102 102),Z1504,Z1504⟩,⟨Z2658,(R Z7054 u88 88),Z2658,Z2658⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u18 Z972 18),(R (R Z5064 u38 38) u102 102),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R (R Z1918 u102 102) u103 103),Z6246,(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨Z3005,Z7422,Z3005,Z3005⟩⟩,⟨⟨Z247,(R (R (R Z4086 u38 38) u76 76) u102 102),Z247,Z247⟩,⟨Z1199,(R (R Z5283 u38 38) u102 102),Z1199,Z1199⟩,⟨(R u44 Z2192 44),Z6547,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3200,Z7603,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z518 15),Z4688,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1400,Z5662,Z1400,Z1400⟩,⟨(R u49 Z2515 49),(R Z6804 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3326⟩,⟨⟨Z714,(R (R (R Z4869 u38 38) u72 72) u102 102),Z714,Z714⟩,⟨(R Z1549 u90 90),Z5970,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2732 113),(R Z7091 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3564⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3832,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z5125,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2113,(R Z6355 u88 88),Z2113,Z2113⟩,⟨(R u127 Z3049 127),(R Z7499 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4156 u38 38) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1274,Z5442,Z1274,Z1274⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z6619 u116 116),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3223,Z7693,Z3223,Z3223⟩⟩,⟨⟨(R u44 Z581 44),(R Z4755 u72 72),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1429,(R (R (R Z5722 u38 38) u102 102) u120 120),Z1429,Z1429⟩,⟨(R u113 Z2538 113),Z6873,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3393⟩,⟨⟨(R u15 Z734 15),(R Z4903 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1645,Z6007,Z1645,Z1645⟩,⟨(R u86 Z2788 86),Z7117,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1075,(R (R (R Z5162 u38 38) u102 102) u120 120),Z1075,Z1075⟩,⟨Z2142,Z6410,Z2142,Z2142⟩,⟨Z3093,(R Z7520 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z426 1),(R Z4358 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 (R u18 Z1303 18) 26),(R (R (R Z5473 u38 38) u102 102) u103 103),(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨(R Z2345 u111 111),Z6718,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3247 63),Z7839,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4782 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1479,(R (R (R Z5791 u38 38) u102 102) u103 103),Z1479,Z1479⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6946 u88 88),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3455⟩,⟨⟨(R u15 Z760 15),(R Z4955 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6067,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2884 u40 40),(R Z7160 u116 116),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3727,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z950,(R (R (R Z5023 u38 38) u76 76) u102 102),Z950,Z950⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6135,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2966,(R Z7359 u116 116),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z212 1),(R Z4030 u72 72),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1174,(R (R Z5249 u38 38) u102 102),Z1174,Z1174⟩,⟨Z2172,Z6494,Z2172,Z2172⟩,⟨(R u127 Z3154 127),(R (R Z7564 u88 88) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z481,(R (R Z4596 u38 38) u102 102),Z481,Z481⟩,⟨Z1382,(R (R Z5618 u38 38) u102 102),Z1382,Z1382⟩,⟨(R Z2399 u102 102),Z6769,(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨Z702,(R Z4842 u72 72),Z702,Z702⟩,⟨(R u26 Z1512 26),(R Z5822 u103 103),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R Z2670 u36 36),(R Z7068 u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3793,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z977,Z5089,Z977,Z977⟩,⟨(R Z2001 u40 40),(R Z6282 u116 116),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3014 u90 90),Z7444,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4096 u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1203 u22 22),Z5296,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2235,Z6562,Z2235,Z2235⟩,⟨Z3208,(R Z7631 u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4734 u72 72) u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1405 26),(R (R Z5675 u38 38) u102 102),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u113 Z2526 113),Z6812,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3351⟩,⟨⟨Z718,(R (R (R Z4874 u38 38) u72 72) u102 102),Z718,Z718⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5978,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2743 113),Z7095,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3858,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1023,(R Z5135 u120 120),Z1023,Z1023⟩,⟨Z2128,(R Z6366 u88 88),Z2128,Z2128⟩,⟨(R u127 Z3057 127),(R Z7503 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z356,Z4188,Z356,Z356⟩,⟨(R Z1283 u90 90),Z5449,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2318,Z6659,Z2318,Z2318⟩,⟨Z3227,Z7722,Z3227,Z3227⟩⟩,⟨⟨Z618,(R Z4761 u72 72),Z618,Z618⟩,⟨(R (R Z1443 u76 76) u90 90),Z5732,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2543 49),Z6883,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3399⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1656 u88 88),Z6022,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u63 Z2814 63),Z7126,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3619⟩⟩,⟨⟨⟨Z152,Z3884,Z152,Z152⟩,⟨(R u86 Z1122 86),(R (R Z5169 u103 103) u120 120),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2146,Z6426,Z2146,Z2146⟩,⟨(R Z3119 u116 116),(R Z7525 u88 88),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4436 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 (R u18 Z1308 18) 26),(R (R (R Z5478 u38 38) u102 102) u120 120),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2355,Z6730,Z2355,Z2355⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z658 79),(R Z4802 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1483,(R (R Z5797 u38 38) u102 102),Z1483,Z1483⟩,⟨(R u49 Z2597 49),(R Z6955 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3462⟩,⟨⟨(R u15 Z766 15),(R Z4965 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1752 100),(R Z6091 u116 116),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2921 49),(R Z7171 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3735,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z961,(R (R (R Z5028 u38 38) u76 76) u102 102),Z961,Z961⟩,⟨Z1885,Z6154,Z1885,Z1885⟩,⟨(R u26 Z2978 26),(R Z7396 u116 116),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4044 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1180 u88 88),(R Z5265 u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2182,Z6518,Z2182,Z2182⟩,⟨(R u127 Z3165 127),Z7577,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z507 u76 76),(R (R (R Z4610 u38 38) u102 102) u120 120),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1392,(R (R Z5623 u38 38) u102 102),Z1392,Z1392⟩,⟨(R u112 (R u104 Z2494 104) 112),(R Z6779 u88 88),(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,(R u127 (R u112 Z3300 112) 127)⟩,⟨⟨Z706,(R Z4848 u72 72),Z706,Z706⟩,⟨(R u86 Z1528 86),(R Z5840 u120 120),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2700,Z7081,Z2700,Z2700⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3813,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u18 Z983 18),(R Z5094 u103 103),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z2096,Z6310,Z2096,Z2096⟩,⟨Z3018,(R Z7489 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4116 u76 76),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u26 Z1238 26),Z5431,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R (R Z2240 u108 108) u111 111),Z6579,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3212,Z7646,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4740 u72 72) u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1409 26),(R Z5690 u120 120),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u113 Z2530 113),Z6818,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3357⟩,⟨⟨Z722,(R Z4887 u72 72),Z722,Z722⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5987,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2753,(R Z7104 u116 116),Z2753,Z2753⟩,Z3589⟩⟩,⟨⟨⟨Z113,Z3866,Z113,Z113⟩,⟨(R u86 Z1051 86),Z5141,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2134,(R (R Z6390 u88 88) u116 116),Z2134,Z2134⟩,⟨Z3068,(R (R Z7509 u88 88) u116 116),Z3068,Z3068⟩⟩,⟨⟨Z374,Z4248,Z374,Z374⟩,⟨(R u26 (R u18 Z1290 18) 26),(R (R Z5455 u38 38) u102 102),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2328,(R Z6691 u116 116),Z2328,Z2328⟩,⟨(R u63 Z3233 63),Z7757,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4767 u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1452,(R Z5740 u120 120),Z1452,Z1452⟩,⟨(R u49 Z2547 49),Z6891,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3432⟩,⟨⟨(R u79 Z747 79),(R Z4919 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6031,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2847 127),Z7133,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3635⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z3974 u72 72) u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z5176,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u44 Z2150 44),Z6442,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7530 u88 88),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4468,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1356,(R Z5491 u120 120),Z1356,Z1356⟩,⟨(R (R Z2370 u38 38) u48 48),Z6736,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,(R u127 Z3257 127)⟩,⟨⟨Z671,(R Z4808 u72 72),Z671,Z671⟩,⟨Z1494,(R (R (R Z5804 u38 38) u102 102) u120 120),Z1494,Z1494⟩,⟨(R u49 Z2610 49),Z6969,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3467⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4989 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1782,Z6107,Z1782,Z1782⟩,⟨Z2935,(R Z7308 u88 88),Z2935,Z2935⟩,Z3682⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28198 ok28198)
