import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s32815 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981897981551394894) (lf 90117) (lf 90117)) (node (lf 127005338427527) (lf 1004418175020449804) (lf 127005338427527) (lf 127005338427527)) (node (lf 1744981) (lf 120959433146416) (lf 1744981) (lf 1744981)) (lf 2039929)) (node (node (lf 1946296333) (lf 702645107438092312) (lf 1946296333) (lf 1946296333)) (node (lf 11289920815357025861650) (lf 1062960575552520266) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9224371956933029675162) (lf 7748542341442337062972) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 974959)) (node (node (lf 10182728842672787832836) (lf 837755297430192156) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 549472143847866410) (lf 8559955859918876213260) (lf 549472143847866410) (lf 549472143847866410)) (lf 1908841) (lf 3178813)) (node (node (lf 12550627467) (lf 6863008546213539004462) (lf 12550627467) (lf 12550627467)) (node (lf 6107553867) (lf 8117396146029278461990) (lf 6107553867) (lf 6107553867)) (lf 62129789829168) (lf 963877532842246168))) (node (node (node (lf 1105927) (lf 1117024662070427760) (lf 1105927) (lf 1105927)) (node (lf 57728185999369) (lf 990896932791222314) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832803989) (lf 1099008059235991600) (lf 14832803989) (lf 14832803989)) (lf 17249018089)) (node (node (lf 13892722831) (lf 1116976278524985368) (lf 13892722831) (lf 13892722831)) (node (lf 1548473) (lf 882796795556839432) (lf 1548473) (lf 1548473)) (node (lf 1024093) (lf 114362766884938) (lf 1024093) (lf 1024093)) (lf 9445859000902036996286)) (node (node (lf 1237015) (lf 95662343831592) (lf 1237015) (lf 1237015)) (node (lf 1423205656064114716) (lf 114362363772940) (lf 1423205656064114716) (lf 1423205656064114716)) (lf 136355549880550) (lf 3195235)) (node (node (lf 103914386186381) (lf 1116988373153153070) (lf 103914386186381) (lf 103914386186381)) (node (lf 7315628045) (lf 8560280133385698639910) (lf 7315628045) (lf 7315628045)) (lf 7852679251) (lf 1135014318951071772))) (node (node (node (lf 40133315338247) (lf 837748699420753936) (lf 40133315338247) (lf 40133315338247)) (node (lf 1548429) (lf 107764958773298) (lf 1548429) (lf 1548429)) (node (lf 14430134423) (lf 8117414170323392626744) (lf 14430134423) (lf 14430134423)) (lf 16846315707)) (node (node (lf 114908697059465) (lf 9297996766251510611992) (lf 114908697059465) (lf 114908697059465)) (node (lf 101717107859607) (lf 882803392626704392) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827035) (lf 1098999268511744092) (lf 1827035) (lf 1827035)) (lf 3178761)) (node (node (lf 7896026202252887867526) (lf 102259413696552) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 491568) (lf 8117369114535909539860) (lf 491568) (lf 491568)) (lf 16846250187) (lf 3252619)) (node (node (lf 221207) (lf 7822347328837284118582) (lf 221207) (lf 221207)) (node (lf 8191291231262545068174) (lf 945863685296504874) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2007157) (lf 954870335063883822))) (node (node (node (lf 1138699) (lf 7896026197850478526480) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260750) (lf 108864806051910) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 67626072694859) (lf 8560280143281303289912) (lf 67626072694859) (lf 67626072694859)) (lf 139105067180253)) (node (node (lf 5570256915) (lf 85766739132444) (lf 5570256915) (lf 5570256915)) (node (lf 3825541145) (lf 9002857859474782650376) (lf 3825541145) (lf 3825541145)) (lf 7449944167) (lf 3309863)) (node (node (lf 10805780617) (lf 1135020364117164072) (lf 10805780617) (lf 10805780617)) (node (lf 98531217821735768159698950) (lf 1098986071150985236) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7449960495) (lf 107212047974416)) (node (node (lf 1564815) (lf 9298239993616737894484) (lf 1564815) (lf 1564815)) (node (lf 102158438002440724053245970) (lf 945857082320945200) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 2023543) (lf 927848738104918074)))) (node (node (node (node (lf 548875) (lf 963886881576763476) (lf 548875) (lf 548875)) (node (lf 126455515504774) (lf 107764958527508) (lf 126455515504774) (lf 126455515504774)) (node (lf 64327672045589) (lf 114362765885488) (lf 64327672045589) (lf 64327672045589)) (lf 66528373178424)) (node (node (lf 9731940491) (lf 7822122132363240767512) (lf 9731940491) (lf 9731940491)) (node (lf 12550824083) (lf 1099000919389798492) (lf 12550824083) (lf 12550824083)) (node (lf 6241869909) (lf 1062963873886076988) (lf 6241869909) (lf 6241869909)) (lf 2105583)) (node (node (lf 10182981046451145187332) (lf 1116978477548503068) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 138001260109995) (lf 107761535156236) (lf 138001260109995) (lf 138001260109995)) (lf 66528037642341) (lf 3162439)) (node (node (lf 1286173) (lf 9150404811357684154414) (lf 1286173) (lf 1286173)) (node (lf 58829174300683) (lf 936852087726637094) (lf 58829174300683) (lf 58829174300683)) (lf 132507192107217) (lf 1135014318682636312))) (node (node (node (lf 4765048839) (lf 6420151563962208682000) (lf 4765048839) (lf 4765048839)) (node (lf 10994736881380117200906) (lf 105015977410608) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 134705007206597) (lf 909834888814346290) (lf 134705007206597) (lf 134705007206597)) (lf 9445854497302812360888)) (node (node (lf 13892706439) (lf 8043564126041450856472) (lf 13892706439) (lf 13892706439)) (node (lf 1548437) (lf 9002758780282980319240) (lf 1548437) (lf 1548437)) (node (lf 6241820701) (lf 1062960575888064586) (lf 6241820701) (lf 6241820701)) (lf 141304157634800)) (node (node (lf 3691175955) (lf 981880382318559272) (lf 3691175955) (lf 3691175955)) (node (lf 12685107357) (lf 1062957273595084812) (lf 12685107357) (lf 12685107357)) (lf 1925227) (lf 3342691)) (node (node (lf 103914654638221) (lf 9150539919346505515054) (lf 103914654638221) (lf 103914654638221)) (node (lf 1695823) (lf 114360618188842) (lf 1695823) (lf 1695823)) (lf 8255332403) (lf 13086818344))) (node (node (node (lf 40133852274697) (lf 963849490866176016) (lf 40133852274697) (lf 40133852274697)) (node (lf 1433647) (lf 122608701341752) (lf 1433647) (lf 1433647)) (node (lf 16711868629) (lf 891820490707484728) (lf 16711868629) (lf 16711868629)) (lf 9298289549712696230074)) (node (node (lf 114909770817673) (lf 9150512885654113337368) (lf 114909770817673) (lf 114909770817673)) (node (lf 7010591510958326464662) (lf 7305739390291907379208) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 106994141370981130044981282) (lf 1044949476047650886) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326217)) (node (node (lf 13745371906056) (lf 1116994970222805032) (lf 13745371906056) (lf 13745371906056)) (node (lf 614467) (lf 7305757411287486660628) (lf 614467) (lf 614467)) (lf 1941613) (lf 107212852977692)) (node (node (lf 1319067) (lf 9298239977124063477814) (lf 1319067) (lf 1319067)) (node (lf 132505178595473) (lf 1098986072627380266) (lf 132505178595473) (lf 132505178595473)) (lf 13724936103172250681444) (lf 1116999921649516590))) (node (node (node (lf 5033517067) (lf 9297996761853464100880) (lf 5033517067) (lf 5033517067)) (node (lf 26941189333009) (lf 13960249535) (lf 26941189333009) (lf 26941189333009)) (node (lf 121510733439179) (lf 9003056044246666379320) (lf 121510733439179) (lf 121510733439179)) (lf 141304224522429)) (node (node (lf 12013707411) (lf 981870486713860124) (lf 12013707411) (lf 12013707411)) (node (lf 12416639129) (lf 945863683014803464) (lf 12416639129) (lf 12416639129)) (lf 7986798663) (lf 3244331)) (node (node (lf 1269787) (lf 1117009263874179112) (lf 1269787) (lf 1269787)) (node (lf 127008023044231) (lf 8117513229723985657876) (lf 127008023044231) (lf 127008023044231)) (lf 16175194319) (lf 981891930814890000)) (node (node (lf 10805813393) (lf 9298276037806919712880) (lf 10805813393) (lf 10805813393)) (node (lf 118211795902611) (lf 1098979471933243440) (lf 118211795902611) (lf 118211795902611)) (lf 7986896951) (lf 1080971125435793466)))) (node (node (node (node (lf 1597575) (lf 1135023667417153620) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 1062972117538930708) (lf 26940786663433) (lf 26940786663433)) (node (lf 14295916741) (lf 127557308317744) (lf 14295916741) (lf 14295916741)) (lf 16712130793)) (node (node (lf 1171471) (lf 783709901133512728) (lf 1171471) (lf 1171471)) (node (lf 1515699) (lf 882782501905465352) (lf 1515699) (lf 1515699)) (node (lf 6241869909) (lf 8707854098070271393852) (lf 6241869909) (lf 6241869909)) (lf 2056431)) (node (node (lf 10537312403) (lf 9150539909450900865052) (lf 10537312403) (lf 10537312403)) (node (lf 9224227824150620029098) (lf 882806691430072332) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 66528037642281) (lf 3342663)) (node (node (lf 51131384569877) (lf 7896044228741662457902) (lf 51131384569877) (lf 51131384569877)) (node (lf 1053962173398212802) (lf 114362363985958) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 141303419347153) (lf 878304192388087836))) (node (node (node (lf 13355786375) (lf 702640709391581200) (lf 13355786375) (lf 13355786375)) (node (lf 12550758539) (lf 120959097602096) (lf 12550758539) (lf 12550758539)) (node (lf 1761367) (lf 1044942877635706930) (lf 1761367) (lf 1761367)) (lf 8255332411)) (node (node (lf 26939175854089) (lf 819738699897421848) (lf 26939175854089) (lf 26939175854089)) (node (lf 1499191) (lf 828737101985349640) (lf 1499191) (lf 1499191)) (node (lf 121510733455517) (lf 129756332327020) (lf 121510733455517) (lf 121510733455517)) (lf 3219847)) (node (node (lf 10268893319) (lf 837769590141796392) (lf 10268893319) (lf 10268893319)) (node (lf 2072765) (lf 882798995385434132) (lf 2072765) (lf 2072765)) (lf 8255266891) (lf 3178861)) (node (node (lf 121508719730837) (lf 9298140893534214635566) (lf 121508719730837) (lf 121508719730837)) (node (lf 60478441701390) (lf 882806693443338282) (lf 60478441701390) (lf 60478441701390)) (lf 16443662547) (lf 119859854393384))) (node (node (node (lf 79791760605864921497911300) (lf 6862972500923845558288) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 61026184060967) (lf 1098983324787834936) (lf 61026184060967) (lf 61026184060967)) (node (lf 16644751572) (lf 990899682509815864) (lf 16644751572) (lf 16644751572)) (lf 68727329366077)) (node (node (lf 936836693155233928) (lf 9298113859841822457880) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 9076653868811560468630) (lf 8707691939896383438856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990891) (lf 1098992671844630602) (lf 1990891) (lf 1990891)) (lf 3178773)) (node (node (lf 84122774184073) (lf 119852807815208) (lf 84122774184073) (lf 84122774184073)) (node (lf 1663171) (lf 8560136008302017871892) (lf 1663171) (lf 1663171)) (lf 139104396091627) (lf 119859854393379)) (node (node (lf 1826977) (lf 9298276008120105762874) (lf 1826977) (lf 1826977)) (node (lf 131955422773392) (lf 107764085309488) (lf 131955422773392) (lf 131955422773392)) (lf 16712114419) (lf 927848737836482614))) (node (node (node (lf 13624254603) (lf 1080943082922901520) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688721) (lf 127556503724136) (lf 62125695688721) (lf 62125695688721)) (node (lf 121510733373595) (lf 114362364166204) (lf 121510733373595) (lf 121510733373595)) (lf 9445872513900345131228)) (node (node (lf 12013756563) (lf 6862972507520915324956) (lf 12013756563) (lf 12013756563)) (node (lf 136351858475160) (lf 990906276358357000) (lf 136351858475160) (lf 136351858475160)) (lf 15638257863) (lf 3211569)) (node (node (lf 6107127819) (lf 1117010363385823272) (lf 6107127819) (lf 6107127819)) (node (lf 1035945575395639430) (lf 107763279986726) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040911055) (lf 878287699444989976)) (node (node (lf 352291) (lf 122608700948488) (lf 352291) (lf 352291)) (node (lf 120410953375891) (lf 990895278289027120) (lf 120410953375891) (lf 120410953375891)) (lf 16712130775) (lf 116561319460936)))) (node (node (node (node (lf 106662426919046) (lf 1135024766928781398) (lf 106662426919046) (lf 106662426919046)) (node (lf 57727112241161) (lf 860288695306485802) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510330785941) (lf 1098993765584617520) (lf 121510330785941) (lf 121510330785941)) (lf 17249018101)) (node (node (lf 5301985295) (lf 927825091356852248) (lf 5301985295) (lf 5301985295)) (node (lf 16443220147) (lf 8117233999950018412552) (lf 16443220147) (lf 16443220147)) (node (lf 68725718605853) (lf 990900782826750022) (lf 68725718605853) (lf 68725718605853)) (lf 2023647)) (node (node (lf 117108525703317) (lf 9298239962830412316700) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094124061) (lf 8117414146134136815628) (lf 4094124061) (lf 4094124061)) (lf 108807456308923179341512744) (lf 3293523)) (node (node (lf 414364153013288972) (lf 927837185985019950) (lf 414364153013288972) (lf 414364153013288972)) (node (lf 8634058124478159274122) (lf 1062957275339915302) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1153054011731837136) (lf 963877533110681628))) (node (node (node (lf 13355901063) (lf 7822122127965194256400) (lf 13355901063) (lf 13355901063)) (node (lf 1400973) (lf 134153237332016) (lf 1400973) (lf 1400973)) (node (lf 64877025181718) (lf 8560280139982768406578) (lf 64877025181718) (lf 64877025181718)) (lf 16980599019)) (node (node (lf 26389420032008) (lf 9297978751853001097240) (lf 26389420032008) (lf 26389420032008)) (node (lf 531455546046693398) (lf 990866690986606600) (lf 531455546046693398) (lf 531455546046693398)) (node (lf 121510666338460) (lf 1062964973934575698) (lf 121510666338460) (lf 121510666338460)) (lf 3293443)) (node (node (lf 14429642899) (lf 963870381587218472) (lf 14429642899) (lf 14429642899)) (node (lf 1564855) (lf 909808493555744788) (lf 1564855) (lf 1564855)) (lf 15906726091) (lf 3285391)) (node (node (lf 8117414157133615939732) (lf 954863182198407222) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 131405666967751) (lf 8117414162626811232298) (lf 131405666967751) (lf 131405666967751)) (lf 16846315731) (lf 878301994572759086))) (node (node (node (lf 83572548509830) (lf 8855220860888101011472) (lf 83572548509830) (lf 83572548509830)) (node (lf 96218744414351) (lf 990896933999181884) (lf 96218744414351) (lf 96218744414351)) (node (lf 16644751512) (lf 8117459206319666413624) (lf 16644751512) (lf 16644751512)) (lf 563017031415988284)) (node (node (lf 1812111379) (lf 9298275989428408090648) (lf 1812111379) (lf 1812111379)) (node (lf 8120639543) (lf 7453331357280361742344) (lf 8120639543) (lf 8120639543)) (node (lf 7315726437) (lf 1098999269317050460) (lf 7315726437) (lf 7315726437)) (lf 3293463)) (node (node (lf 88520954912905) (lf 954876376337989672) (lf 88520954912905) (lf 88520954912905)) (node (lf 1630279) (lf 945863683820109844) (lf 1630279) (lf 1630279)) (lf 138554573168874) (lf 107212047712272)) (node (node (lf 1826971) (lf 1117012562409111624) (lf 1826971) (lf 1826971)) (node (lf 50033618231379) (lf 846777889042399280) (lf 50033618231379) (lf 50033618231379)) (lf 16980582645) (lf 1080971125167358006))) (node (node (node (lf 13624369291) (lf 9298113855443775946768) (lf 13624369291) (lf 13624369291)) (node (lf 7583703057) (lf 134153573490804) (lf 7583703057) (lf 7583703057)) (node (lf 138003407855771) (lf 1062957276816310332) (lf 138003407855771) (lf 138003407855771)) (lf 9335178535360133824700)) (node (node (lf 1220629) (lf 9297942725255005323292) (lf 1220629) (lf 1220629)) (node (lf 67624059232307) (lf 9003001974662858768392) (lf 67624059232307) (lf 67624059232307)) (lf 16577781959) (lf 3227955)) (node (node (lf 12550643867) (lf 1135026961187029032) (lf 12550643867) (lf 12550643867)) (node (lf 4899520520) (lf 882803394639970342) (lf 4899520520) (lf 4899520520)) (lf 1974385) (lf 878304192119652376)) (node (node (lf 88859811084653856798556166) (lf 1004403881369075724) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8043744303020015894674) (lf 108864805060656) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16577781975) (lf 136352529055816))))) (node (node (node (node (node (lf 155653) (lf 1080977173353726030) (lf 155653) (lf 155653)) (node (lf 127005875298439) (lf 1004423672578670604) (lf 127005875298439) (lf 127005875298439)) (node (lf 64327672045651) (lf 127556503011376) (lf 64327672045651) (lf 64327672045651)) (lf 66528306077753)) (node (node (lf 1946263557) (lf 6420169582758764707864) (lf 1946263557) (lf 1946263557)) (node (lf 12550856883) (lf 1099000918181838922) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956933029609626) (lf 8117477222917199183932) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8188248174)) (node (node (lf 10182981046451145187346) (lf 8855274910680699322396) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 549472143847866394) (lf 882796795825274892) (lf 549472143847866394) (lf 549472143847866394)) (lf 66528037642343) (lf 3277117)) (node (node (lf 14698111115) (lf 7822239238048180518958) (lf 14698111115) (lf 14698111115)) (node (lf 7181295691) (lf 8560118003799113007142) (lf 7181295691) (lf 7181295691)) (lf 62129789796400) (lf 981891931351760920))) (node (node (node (lf 1006706695) (lf 1135039060579942512) (lf 1006706695) (lf 1006706695)) (node (lf 1400875) (lf 1004423674591936554) (lf 1400875) (lf 1400875)) (node (lf 16443416773) (lf 882806693980209202) (lf 16443416773) (lf 16443416773)) (lf 141303956185273)) (node (node (lf 11745222795) (lf 1134990677302902808) (lf 11745222795) (lf 11745222795)) (node (lf 16443220153) (lf 8117315064743311228936) (lf 16443220153) (lf 16443220153)) (node (lf 761885) (lf 945866985576218698) (lf 761885) (lf 761885)) (lf 17249050873)) (node (node (lf 1677910035) (lf 927837185984806952) (lf 1677910035) (lf 1677910035)) (node (lf 1548475) (lf 945863683283238924) (lf 1548475) (lf 1548475)) (lf 16108036326) (lf 3228003)) (node (node (lf 121506572230797) (lf 7896134300734210031662) (lf 121506572230797) (lf 121506572230797)) (node (lf 7248511050) (lf 9003056034351061729318) (lf 7248511050) (lf 7248511050)) (lf 7852679219) (lf 107214061027368))) (node (node (node (lf 40133852209159) (lf 79169669365776) (lf 40133852209159) (lf 40133852209159)) (node (lf 1941693) (lf 122608701292594) (lf 1941693) (lf 1941693)) (node (lf 16577650887) (lf 8560136028093227171896) (lf 16577650887) (lf 16577650887)) (lf 16846250203)) (node (node (lf 88520417976457) (lf 1080947480969412632) (lf 88520417976457) (lf 88520417976457)) (node (lf 135802102669479) (lf 8560090965708674318344) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827031) (lf 1062977068562481256) (lf 1827031) (lf 1827031)) (lf 3211529)) (node (node (lf 1253401) (lf 954865381221548072) (lf 1253401) (lf 1253401)) (node (lf 458800) (lf 882806691966943252) (lf 458800) (lf 458800)) (lf 16846250155) (lf 3187075)) (node (node (lf 221199) (lf 9150539923744552026166) (lf 221199) (lf 221199)) (node (lf 8781650092566125297806) (lf 990899681570291754) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 68727597867123) (lf 963877534318641198))) (node (node (node (lf 2885787659) (lf 9150404794865009737744) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664227982) (lf 122608835657798) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 67626072629275) (lf 8707854095871248138296) (lf 67626072629275) (lf 67626072629275)) (lf 139105067049149)) (node (node (lf 5570453523) (lf 927827290380107804) (lf 5570453523) (lf 5570453523)) (node (lf 8120639529) (lf 891820487486259208) (lf 8120639529) (lf 8120639529)) (lf 7986815079) (lf 3326247)) (node (node (lf 12416458905) (lf 963886874261880872) (lf 12416458905) (lf 12416458905)) (node (lf 127008023109831) (lf 7748542319452104507412) (lf 127008023109831) (lf 127008023109831)) (lf 7449731119) (lf 927848735286345744)) (node (node (lf 1826959) (lf 9298276022413756923988) (lf 1826959) (lf 1826959)) (node (lf 102158438020455122562727954) (lf 990893079265738800) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 8121147507) (lf 954870335869190202)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981901280086278228) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 126456052375686) (lf 122608701046804) (lf 126456052375686) (lf 126456052375686)) (node (lf 63777849122898) (lf 990902974870536240) (lf 63777849122898) (lf 63777849122898)) (lf 66528238960696)) (node (node (lf 10537246859) (lf 8855139800492854706200) (lf 10537246859) (lf 10537246859)) (node (lf 16308986035) (lf 1099008066416705644) (lf 16308986035) (lf 16308986035)) (node (lf 761947) (lf 8117513251714218213436) (lf 761947) (lf 761947)) (lf 2105567)) (node (node (lf 86321931657363) (lf 1134992876326420508) (lf 86321931657363) (lf 86321931657363)) (node (lf 138001260109979) (lf 990868890009862156) (lf 138001260109979) (lf 138001260109979)) (lf 66527500738633) (lf 3211591)) (node (node (lf 33537051025429) (lf 9297978763947629002798) (lf 33537051025429) (lf 33537051025429)) (node (lf 99740291233317385788735498) (lf 8117414160427787976742) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 132507192074449) (lf 107212853018652))) (node (node (node (lf 9597689991) (lf 684626313029550096) (lf 9597689991) (lf 9597689991)) (node (lf 12550791339) (lf 13154902064) (lf 12550791339) (lf 12550791339)) (node (lf 121510330671253) (lf 114362364084274) (lf 121510330671253) (lf 121510330671253)) (lf 2056315)) (node (node (lf 13892968591) (lf 8855220865286147522584) (lf 13892968591) (lf 13892968591)) (node (lf 2007229) (lf 765686706665242632) (lf 2007229) (lf 2007229)) (node (lf 68725718556701) (lf 1098989372907094090) (lf 68725718556701) (lf 68725718556701)) (lf 3162371)) (node (node (lf 5838921751) (lf 1080959575597105192) (lf 5838921751) (lf 5838921751)) (node (lf 16980091067) (lf 1098986070614114316) (lf 16980091067) (lf 16980091067)) (lf 7449976939) (lf 3178857)) (node (node (lf 121506840682637) (lf 9298113871936450363438) (lf 121506840682637) (lf 121506840682637)) (node (lf 61028197556295) (lf 990885382684278826) (lf 61028197556295) (lf 61028197556295)) (lf 7718199347) (lf 113262784528424))) (node (node (node (lf 40134926016521) (lf 1080943082922639376) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941189349415) (lf 1004413779926663224) (lf 26941189349415) (lf 26941189349415)) (node (lf 14430150809) (lf 909834889216999480) (lf 14430150809) (lf 14430150809)) (lf 2072701)) (node (node (lf 720655664502898824) (lf 9298086838244058185752) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653869361651925158) (lf 936849886690082824) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925351) (lf 945870284513755210) (lf 1925351) (lf 1925351)) (lf 3178765)) (node (node (lf 30788003479572) (lf 1135009369000722472) (lf 30788003479572) (lf 30788003479572)) (node (lf 680003) (lf 7453331363877431509012) (lf 680003) (lf 680003)) (lf 8389501035) (lf 13086556195)) (node (node (lf 1319063) (lf 1116994970222919738) (lf 1319063) (lf 1319063)) (node (lf 16107839694) (lf 9003001993354556440618) (lf 16107839694) (lf 16107839694)) (lf 13724918087124272316500) (lf 1135014320159031342))) (node (node (node (lf 9597722763) (lf 927820693310603280) (lf 9597722763) (lf 9597722763)) (node (lf 62125695688745) (lf 14966980804) (lf 62125695688745) (lf 62125695688745)) (node (lf 138003542139091) (lf 9003074058645175894072) (lf 138003542139091) (lf 138003542139091)) (lf 139104664527069)) (node (node (lf 14161191059) (lf 1080949679992406044) (lf 14161191059) (lf 14161191059)) (node (lf 16711622839) (lf 990899679288590344) (lf 16711622839) (lf 16711622839)) (lf 6912794663) (lf 3260715)) (node (node (lf 3959660571) (lf 1135023662652096552) (lf 3959660571) (lf 3959660571)) (node (lf 1035945575865442498) (lf 8560280123490093989908) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16175194287) (lf 1080971122617221136)) (node (node (lf 10805780625) (lf 105012487651336) (lf 10805780625) (lf 10805780625)) (node (lf 133605361361107) (lf 107764756480048) (lf 133605361361107) (lf 133605361361107)) (lf 7986667575) (lf 1116999922454822970)))) (node (node (node (node (lf 1204363) (lf 981902379597906006) (lf 1204363) (lf 1204363)) (node (lf 57727649128487) (lf 107764958674982) (lf 57727649128487) (lf 57727649128487)) (node (lf 16443416787) (lf 129756331606064) (lf 16443416787) (lf 16443416787)) (lf 136905775456441)) (node (node (lf 1140973579) (lf 819738698689347608) (lf 1140973579) (lf 1140973579)) (node (lf 12416606357) (lf 8117197971152999383048) (lf 12416606357) (lf 12416606357)) (node (lf 51133398294557) (lf 909835989533933638) (lf 51133398294557) (lf 51133398294557)) (lf 2056415)) (node (node (lf 117108525670547) (lf 9298113862040845713436) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224227824150620029082) (lf 936849886958518284) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 62129453998121) (lf 3293515)) (node (node (lf 51131384569869) (lf 8855274920576303972398) (lf 51131384569869) (lf 51131384569869)) (node (lf 981897982089117834) (lf 945863685028069414) (lf 981897982089117834) (lf 981897982089117834)) (lf 141303419314385) (lf 107212853280796))) (node (node (node (lf 11208351879) (lf 6420169578360718196752) (lf 11208351879) (lf 11208351879)) (node (lf 15772115115) (lf 122610311200816) (lf 15772115115) (lf 15772115115)) (node (lf 65426781003847) (lf 1062957276145221682) (lf 65426781003847) (lf 65426781003847)) (lf 8255135803)) (node (node (lf 26939175837705) (lf 7822239225953552613400) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339772796967) (lf 846751500763267080) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103053766813) (lf 134154378838132) (lf 139103053766813) (lf 139103053766813)) (lf 3227907)) (node (node (lf 12282175639) (lf 100060390408232) (lf 12282175639) (lf 12282175639)) (node (lf 16980091037) (lf 8117333085738890510356) (lf 16980091037) (lf 16980091037)) (lf 7181262891) (lf 3195245)) (node (node (lf 121508719730829) (lf 9298239972726016966702) (lf 121508719730829) (lf 121508719730829)) (node (lf 114912858300615) (lf 8117396148228301717546) (lf 114912858300615) (lf 114912858300615)) (lf 16443662515) (lf 131954482479144))) (node (node (node (lf 79791760605869319544422404) (lf 783705504831881232) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 61026049777679) (lf 107764958855228) (lf 61026049777679) (lf 61026049777679)) (node (lf 14363033752) (lf 1044942878038360120) (lf 14363033752) (lf 14363033752)) (lf 68727329235005)) (node (node (lf 936836693155217544) (lf 9298122867041077215256) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1515577) (lf 9002839845076273135624) (lf 1515577) (lf 1515577)) (node (lf 1925315) (lf 990907380701823058) (lf 1925315) (lf 1925315)) (lf 3227925)) (node (node (lf 10268893333) (lf 131948912115752) (lf 10268893333) (lf 10268893333)) (node (lf 1728707) (lf 891820488291565588) (lf 1728707) (lf 1728707)) (lf 16175177963) (lf 136352529055779)) (node (node (lf 1269911) (lf 1117005965339246664) (lf 1269911) (lf 1269911)) (node (lf 131955422773392) (lf 114361155076144) (lf 131955422773392) (lf 131955422773392)) (lf 16980549875) (lf 954870335600754742))) (node (node (node (lf 11476787339) (lf 1116971880478736400) (lf 11476787339) (lf 11476787339)) (node (lf 3288670225) (lf 127558315704424) (lf 3288670225) (lf 3288670225)) (node (lf 138003542139035) (lf 945863686504464444) (lf 138003542139035) (lf 138003542139035)) (lf 9445872513900345131196)) (node (node (lf 14161240211) (lf 7822203199355556839452) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 1044949471886901256) (lf 1531963) (lf 1531963)) (lf 15638257831) (lf 3244337)) (node (node (lf 6107389979) (lf 1135024762163740712) (lf 6107389979) (lf 6107389979)) (node (lf 8486466157489704943750) (lf 891803990382477350) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16040911023) (lf 107212584583192)) (node (node (lf 417827) (lf 990896930509520904) (lf 417827) (lf 417827)) (node (lf 133605092909203) (lf 1044938474622779440) (lf 133605092909203) (lf 133605092909203)) (lf 16712130743) (lf 117660831105096)))) (node (node (node (node (lf 872488965) (lf 1080983770423492698) (lf 872488965) (lf 872488965)) (node (lf 31339370061833) (lf 860290894329774122) (lf 31339370061833) (lf 31339370061833)) (node (lf 117112149942421) (lf 1044956066809086000) (lf 117112149942421) (lf 117112149942421)) (lf 16712114409)) (node (node (lf 9731956875) (lf 954846689523728408) (lf 9731956875) (lf 9731956875)) (node (lf 1466517) (lf 747672308155727880) (lf 1466517) (lf 1466517)) (node (lf 761941) (lf 1044943978355294278) (lf 761941) (lf 761941)) (lf 2023615)) (node (node (lf 14295441557) (lf 9298275991627431346204) (lf 14295441557) (lf 14295441557)) (node (lf 8389107771) (lf 8560136003903971360780) (lf 8389107771) (lf 8389107771)) (lf 108807751456828358694338600) (lf 3342675)) (node (node (lf 414364153013239820) (lf 954858784151896110) (lf 414364153013239820) (lf 414364153013239820)) (node (lf 7315628107) (lf 1098986072358944806) (lf 7315628107) (lf 7315628107)) (lf 1153054011731804368) (lf 981891931620196380))) (node (node (node (lf 13356032135) (lf 9297861653864642740240) (lf 13356032135) (lf 13356032135)) (node (lf 1941675) (lf 860288695843356722) (lf 1941675) (lf 1941675)) (node (lf 64877025083414) (lf 8707854092572713254962) (lf 64877025083414) (lf 64877025083414)) (lf 16980599003)) (node (node (lf 26389420015624) (lf 837753098406936600) (lf 26389420015624) (lf 26389420015624)) (node (lf 531455546046595094) (lf 1044909887320358920) (lf 531455546046595094) (lf 531455546046595094)) (node (lf 1135028616763703452) (lf 1098993770953605202) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3318163)) (node (node (lf 12282159239) (lf 1080963973643681832) (lf 12282159239) (lf 12282159239)) (node (lf 1564847) (lf 990873288056373268) (lf 1564847) (lf 1564847)) (lf 15906726059) (lf 3178869)) (node (node (lf 8117414157133615939724) (lf 963870381587365942) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 114912858267791) (lf 891820489767960618) (lf 114912858267791) (lf 114912858267791)) (lf 16846315699) (lf 878304193596047406))) (node (node (node (lf 9664798854) (lf 9150368766067990708240) (lf 9664798854) (lf 9664798854)) (node (lf 131403384971431) (lf 1004423675799896124) (lf 131403384971431) (lf 131403384971431)) (node (lf 16644735128) (lf 990906279579582520) (lf 16644735128) (lf 16644735128)) (lf 563017030879117372)) (node (node (lf 3422724115) (lf 783712100156768284) (lf 3422724115) (lf 3422724115)) (node (lf 31339772715033) (lf 936852085713371144) (lf 31339772715033) (lf 31339772715033)) (node (lf 7852597349) (lf 8707908158857985982556) (lf 7852597349) (lf 7852597349)) (lf 3162407)) (node (node (lf 10805780629) (lf 963883575726948392) (lf 10805780629) (lf 10805780629)) (node (lf 47834058006599) (lf 990899680093896724) (lf 47834058006599) (lf 47834058006599)) (lf 1957999) (lf 878297594512916496)) (node (node (lf 1237135) (lf 1135039055815114824) (lf 1237135) (lf 1237135)) (node (lf 63227757764691) (lf 107764488011824) (lf 63227757764691) (lf 63227757764691)) (lf 16712114389) (lf 1116999922186387510))) (node (node (node (lf 13624500363) (lf 9150666003643397701648) (lf 13624500363) (lf 13624500363)) (node (lf 11216124826914795094032) (lf 134155385471092) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 138003407790235) (lf 1098986073835339836) (lf 138003407790235) (lf 138003407790235)) (lf 9445872510601273245884)) (node (node (lf 15944596496403) (lf 8855256896282189807644) (lf 15944596496403) (lf 15944596496403)) (node (lf 33539064422427) (lf 9003056017858387312648) (lf 33539064422427) (lf 33539064422427)) (lf 16577781927) (lf 3277107)) (node (node (lf 14698127515) (lf 1117024657037197352) (lf 14698127515) (lf 14698127515)) (node (lf 57179504164872) (lf 6936804525309719674918) (lf 57179504164872) (lf 57179504164872)) (lf 62129856913457) (lf 107212584845336)) (node (node (lf 88859811120682653817520134) (lf 1004406080392364044) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8929188018558074372242) (lf 111063828348976) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16577781943) (lf 138551552344136))))) (node (node (node (node (node (lf 90119) (lf 1117005970372755534) (lf 90119) (lf 90119)) (node (lf 100067236438150) (lf 1062972117002059788) (lf 100067236438150) (lf 100067236438150)) (node (lf 51132995624981) (lf 129755526299696) (lf 51132995624981) (lf 51132995624981)) (lf 66528373276776)) (node (node (lf 9887580933094851559428) (lf 6862891440528599253016) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12282388627) (lf 1044956072647655516) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956382669815962) (lf 9002920938456868274236) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105595)) (node (node (lf 10182981044251920580612) (lf 9150422815860589019164) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 549472143847800858) (lf 882798994848563212) (lf 549472143847800858) (lf 549472143847800858)) (lf 66527500755017) (lf 3309885)) (node (node (lf 14698373275) (lf 7896026214343152943150) (lf 14698373275) (lf 14698373275)) (node (lf 7181393995) (lf 882808892198191142) (lf 7181393995) (lf 7181393995)) (lf 62129655578672) (lf 1080971123154092056))) (node (node (node (lf 2617319431) (lf 1135043458626453624) (lf 2617319431) (lf 2617319431)) (node (lf 10994736881380318601250) (lf 105015306240048) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14295802005) (lf 882808893003497522) (lf 14295802005) (lf 14295802005)) (lf 17249018041)) (node (node (lf 13892706443) (lf 7600842268271616311320) (lf 13892706443) (lf 13892706443)) (node (lf 1515669) (lf 8560036922513145774088) (lf 1515669) (lf 1515669)) (node (lf 8389369885) (lf 990902981850005578) (lf 8389369885) (lf 8389369885)) (lf 17249050865)) (node (node (lf 3691192343) (lf 954858784151683112) (lf 3691192343) (lf 3691192343)) (node (lf 12685107357) (lf 990899679557025804) (lf 12685107357) (lf 12685107357)) (lf 16644907238) (lf 3260771)) (node (node (lf 88521223348365) (lf 9150512897748741242926) (lf 88521223348365) (lf 88521223348365)) (node (lf 6174621708) (lf 828755793683021866) (lf 6174621708) (lf 6174621708)) (lf 7986896979) (lf 107214597963816))) (node (node (node (lf 40133315338245) (lf 927820693310341136) (lf 40133315338245) (lf 40133315338245)) (node (lf 1941645) (lf 860290895269298232) (lf 1941645) (lf 1941645)) (node (lf 14430036119) (lf 8707709980683172020280) (lf 14430036119) (lf 14430036119)) (lf 16846250171)) (node (node (lf 114908697043081) (lf 1116976278525247512) (lf 114908697043081) (lf 114908697043081)) (node (lf 100617327796375) (lf 6936804508817045258248) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827023) (lf 1099005865581510760) (lf 1827023) (lf 1827023)) (lf 3260681)) (node (node (lf 13745439023113) (lf 981886979388424232) (lf 13745439023113) (lf 13745439023113)) (node (lf 1597507) (lf 8560117993903508357140) (lf 1597507) (lf 1597507)) (lf 15772246187) (lf 3219847)) (node (node (lf 188431) (lf 9298122883533751631926) (lf 188431) (lf 188431)) (node (lf 8781650092566125265038) (lf 1044942877098836010) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 68727597867109) (lf 981891932828155950))) (node (node (node (lf 5033271307) (lf 837748700360425488) (lf 5033271307) (lf 5033271307)) (node (lf 8781505959233624260750) (lf 111063829307466) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 549489738181656602) (lf 9003002001051137835064) (lf 549489738181656602) (lf 549489738181656602)) (lf 141304224719069)) (node (node (lf 10134659219) (lf 954848888546983964) (lf 10134659219) (lf 10134659219)) (node (lf 8120639513) (lf 909834885995773960) (lf 8120639513) (lf 8120639513)) (lf 7047274567) (lf 3162411)) (node (node (lf 12416393353) (lf 981901273039798312) (lf 12416393353) (lf 12416393353)) (node (lf 118211393151111) (lf 8117477200926966628372) (lf 118211393151111) (lf 118211393151111)) (lf 16175194347) (lf 954870333050617872)) (node (node (lf 8191210140627507527822) (lf 9298239996915272777818) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410953392339) (lf 1044936275599491120) (lf 120410953392339) (lf 120410953392339)) (lf 8121147479) (lf 963877535123947578)))) (node (node (node (node (lf 1138823) (lf 1080980471888609364) (lf 1138823) (lf 1138823)) (node (lf 1035927981531652230) (lf 1004413777510744084) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 63777849122836) (lf 1098989367538040880) (lf 63777849122836) (lf 63777849122836)) (lf 136905775554793)) (node (node (lf 10537279629) (lf 9150287705672744402968) (lf 10537279629) (lf 10537279629)) (node (lf 133602945163411) (lf 5460866824533992112136) (lf 133602945163411) (lf 133602945163411)) (node (lf 8389369947) (lf 9002956967253887303740) (lf 8389369947) (lf 8389369947)) (lf 2105535)) (node (node (lf 10268876947) (lf 8043735265026314502172) (lf 10268876947) (lf 10268876947)) (node (lf 138001260044443) (lf 882803392895139852) (lf 138001260044443) (lf 138001260044443)) (lf 57731139051561) (lf 3227975)) (node (node (lf 33537050976269) (lf 837765193034842158) (lf 33537050976269) (lf 33537050976269)) (node (lf 129207314800843) (lf 8560136018197622521894) (lf 129207314800843) (lf 129207314800843)) (lf 141303419347177) (lf 878297595318222876))) (node (node (node (lf 10134560903) (lf 8855121781696298680336) (lf 10134560903) (lf 10134560903)) (node (lf 11745452171) (lf 14966882352) (lf 11745452171) (lf 11745452171)) (node (lf 134705007206549) (lf 945863685833375794) (lf 134705007206549) (lf 134705007206549)) (lf 8389615707)) (node (node (lf 7600842263877932630150) (lf 9297942723055982067736) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 2007189) (lf 882798994580127752) (lf 2007189) (lf 2007189)) (node (lf 8389369885) (lf 120960239304796) (lf 8389369885) (lf 8389369885)) (lf 3187075)) (node (node (lf 84023517546404981246148614) (lf 1116988373152940072) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 139100906021021) (lf 8560280119092047478796) (lf 139100906021021) (lf 139100906021021)) (lf 7315742795) (lf 3211625)) (node (node (lf 121508719763613) (lf 8043744282121173909550) (lf 121508719763613) (lf 121508719763613)) (node (lf 43435675926542) (lf 1098971775351783466) (lf 43435675926542) (lf 43435675926542)) (lf 16577896691) (lf 116561319460904))) (node (node (node (lf 40134926082057) (lf 1116971880478474256) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026184060971) (lf 990896933730746424) (lf 61026184060971) (lf 61026184060971)) (node (lf 16711868569) (lf 114362364133432) (lf 16711868569) (lf 16711868569)) (lf 68727732019261)) (node (node (lf 936828446616682632) (lf 8855392002071987912728) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653869361651925142) (lf 8117396129536604045320) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990887) (lf 990906280787542090) (lf 1990887) (lf 1990887)) (lf 3244301)) (node (node (lf 30788003479560) (lf 113254932742184) (lf 30788003479560) (lf 30788003479560)) (node (lf 1614019) (lf 7748479269057321205780) (lf 1614019) (lf 1614019)) (lf 8389533805) (lf 107214597963811)) (node (node (lf 1319055) (lf 1135009369000837178) (lf 1319055) (lf 1319055)) (node (lf 14027440272) (lf 828760191729549360) (lf 14027440272) (lf 14027440272)) (lf 13724936101522781798484) (lf 878304194132918326))) (node (node (node (lf 10403029131) (lf 954842291477479440) (lf 10403029131) (lf 10403029131)) (node (lf 3288719377) (lf 122609640964178) (lf 3288719377) (lf 3288719377)) (node (lf 121510733439131) (lf 891820490975920188) (lf 121510733439131) (lf 121510733439131)) (lf 139104664395965)) (node (node (lf 12013723795) (lf 1116978477548240924) (lf 12013723795) (lf 12013723795)) (node (lf 136901614297241) (lf 1062957273326649352) (lf 136901614297241) (lf 136901614297241)) (lf 16040927463) (lf 3309867)) (node (node (lf 6107144219) (lf 981902372551442472) (lf 6107144219) (lf 6107144219)) (node (lf 963883583311200390) (lf 828753594659766310) (lf 963883583311200390) (lf 963883583311200390)) (lf 16040943823) (lf 1116999919636250640)) (node (node (lf 88521156264080) (lf 860288693024784392) (lf 88521156264080) (lf 88521156264080)) (node (lf 120410819158163) (lf 114361826246704) (lf 120410819158163) (lf 120410819158163)) (lf 16712130803) (lf 1135014320964337722)))) (node (node (node (node (lf 1597579) (lf 1080981571400237142) (lf 1597579) (lf 1597579)) (node (lf 31338833174537) (lf 122608701194278) (lf 31338833174537) (lf 31338833174537)) (node (lf 14295916693) (lf 134154378182704) (lf 14295916693) (lf 14295916693)) (lf 16712130745)) (node (node (lf 3154255887) (lf 837753097467265048) (lf 3154255887) (lf 3154255887)) (node (lf 16443187379) (lf 6936642379230459625480) (lf 16443187379) (lf 16443187379)) (node (lf 8389369947) (lf 114362498449478) (lf 8389369947) (lf 8389369947)) (lf 2056383)) (node (node (lf 14295408787) (lf 9298140883638609985564) (lf 14295408787) (lf 14295408787)) (node (lf 9224227824150619963546) (lf 882808890453360652) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 66527500509225) (lf 3162451)) (node (node (lf 414347110381682700) (lf 9150422825756193669166) (lf 414347110381682700) (lf 414347110381682700)) (node (lf 1053955576127045770) (lf 990899681301856294) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1153054011731837160) (lf 927848736091652124))) (node (node (node (lf 13355835527) (lf 6862891436130552741904) (lf 13355835527) (lf 13355835527)) (node (lf 1053944579064422538) (lf 127556167467056) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 47834326425623) (lf 1098986073164251186) (lf 47834326425623) (lf 47834326425623)) (lf 114248065300118170422165562)) (node (node (lf 9346788458504) (lf 8855256894083166552088) (lf 9346788458504) (lf 9346788458504)) (node (lf 252231819058266134) (lf 107761266720776) (lf 252231819058266134) (lf 252231819058266134)) (node (lf 139103053717661) (lf 990907379896516690) (lf 139103053717661) (lf 139103053717661)) (lf 3260675)) (node (node (lf 14429659287) (lf 927841584031383592) (lf 14429659287) (lf 14429659287)) (node (lf 16980091037) (lf 846758097833033748) (lf 16980091037) (lf 16980091037)) (lf 16040960235) (lf 3244397)) (node (node (lf 6936696433977169445004) (lf 9298276001523035996206) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 131405666967755) (lf 882808892466626602) (lf 131405666967755) (lf 131405666967755)) (lf 16577880275) (lf 136352529055784))) (node (node (node (lf 84122371432583) (lf 7822203192758487072784) (lf 84122371432583) (lf 84122371432583)) (node (lf 495422350444281870) (lf 122608701374524) (lf 495422350444281870) (lf 495422350444281870)) (node (lf 136353804877976) (lf 1062957276547874872) (lf 136353804877976) (lf 136353804877976)) (lf 68726792364093)) (node (node (lf 1204243) (lf 9150666008041444212760) (lf 1204243) (lf 1204243)) (node (lf 3825655849) (lf 882808890184925192) (lf 3825655849) (lf 3825655849)) (node (lf 1990851) (lf 1044950576230367314) (lf 1990851) (lf 1990851)) (lf 3277077)) (node (node (lf 10268893321) (lf 136347495497768) (lf 10268893321) (lf 10268893321)) (node (lf 1614018) (lf 909834886801080340) (lf 1614018) (lf 1614018)) (lf 16980484331) (lf 878285499884830736)) (node (node (lf 1269903) (lf 1080980466318344264) (lf 1269903) (lf 1269903)) (node (lf 16107839632) (lf 990889780730806320) (lf 16107839632) (lf 16107839632)) (lf 16443662549) (lf 963877534855512118))) (node (node (node (lf 13624270987) (lf 1134986279256653840) (lf 13624270987) (lf 13624270987)) (node (lf 7583703081) (lf 129755526979692) (lf 7583703081) (lf 7583703081)) (node (lf 138003407855819) (lf 990899682778251324) (lf 138003407855819) (lf 138003407855819)) (lf 9445872513900345000124)) (node (node (lf 14161436819) (lf 7895990175650529263644) (lf 14161436819) (lf 14161436819)) (node (lf 33539064487979) (lf 8560280116893024223240) (lf 33539064487979) (lf 33539064487979)) (lf 16040911047) (lf 3162419)) (node (node (lf 10537361555) (lf 1080983764853276712) (lf 10537361555) (lf 10537361555)) (node (lf 57729259986953) (lf 114360349753382) (lf 57729259986953) (lf 57729259986953)) (lf 16040714415) (lf 878297595049787416)) (node (node (lf 1368103) (lf 1004384090159480844) (lf 1368103) (lf 1368103)) (node (lf 133605361344659) (lf 1062952873400696880) (lf 133605361344659) (lf 133605361344659)) (lf 16577880279) (lf 119859854393416)))) (node (node (node (node (lf 1409359877) (lf 1117012567442522202) (lf 1409359877) (lf 1409359877)) (node (lf 57728186064937) (lf 107764958707754) (lf 57728186064937) (lf 57728186064937)) (node (lf 14832804037) (lf 1062970465587003440) (lf 14832804037) (lf 14832804037)) (lf 136905641238713)) (node (node (lf 9731956871) (lf 963853888912687128) (lf 9731956871) (lf 9731956871)) (node (lf 2007219) (lf 6789149491433807593480) (lf 2007219) (lf 2007219)) (node (lf 8389369941) (lf 1062958376864809030) (lf 8389369941) (lf 8389369941)) (lf 1958111)) (node (node (lf 14295474325) (lf 819750793317302312) (lf 14295474325) (lf 14295474325)) (node (lf 68723570860061) (lf 891820487754694668) (lf 68723570860061) (lf 68723570860061)) (lf 136905372803303) (lf 3318163)) (node (node (lf 86322065875085) (lf 981880382318772270) (lf 86322065875085) (lf 86322065875085)) (node (lf 6241738765) (lf 990906278371622950) (lf 6241738765) (lf 6241738765)) (lf 1153054011597586640) (lf 1080971123422527516))) (node (node (node (lf 7305658333200028598407) (lf 783705503087001616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12684976269) (lf 1004403883919212594) (lf 12684976269) (lf 12684976269)) (node (lf 14430134471) (lf 8707908135768241799218) (lf 14430134471) (lf 14430134471)) (lf 16980598971)) (node (node (lf 79724190736521) (lf 8855274908481676066840) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107957927) (lf 1062924286098276360) (lf 101717107957927) (lf 101717107957927)) (node (lf 138553297944732) (lf 1044956072983199836) (lf 138553297944732) (lf 138553297944732)) (lf 3326211)) (node (node (lf 14429642887) (lf 1116992771199516712) (lf 14429642887) (lf 14429642887)) (node (lf 4094107697) (lf 1062930883168043028) (lf 4094107697) (lf 4094107697)) (lf 16040943819) (lf 3277173)) (node (node (lf 8117414155484147122316) (lf 1116992771199664182) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 113813078204559) (lf 909834888277475370) (lf 113813078204559) (lf 113813078204559)) (lf 16309182643) (lf 107214061240366))) (node (node (node (lf 10201669766) (lf 9297942718657935556624) (lf 10201669766) (lf 10201669766)) (node (lf 855780147877691534) (lf 1062972120223285308) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1794139) (lf 1044949475108126776) (lf 1794139) (lf 1794139)) (lf 139105067245805)) (node (node (lf 5570207763) (lf 819740897712603164) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136297) (lf 8117414143935113560072) (lf 66524279136297) (lf 66524279136297)) (node (lf 7852630117) (lf 9003056064037875679324) (lf 7852630117) (lf 7852630117)) (lf 3211559)) (node (node (lf 10268876937) (lf 1080977167783411752) (lf 10268876937) (lf 10268876937)) (node (lf 98531217785703672605851654) (lf 1044942875622440980) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7584211023) (lf 878301992559493136)) (node (node (lf 1564823) (lf 9150566961834990714964) (lf 1564823) (lf 1564823)) (node (lf 47834460741651) (lf 909828284765110320) (lf 47834460741651) (lf 47834460741651)) (lf 16980549845) (lf 1135014320695902262))) (node (node (node (lf 7453250302387237781643) (lf 9298239956233342550032) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 990900782491205702) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675210) (lf 8117459208518689669180) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1007735)) (node (node (lf 15944596496389) (lf 9150404801462079504412) (lf 15944596496389) (lf 15944596496389)) (node (lf 67624059232299) (lf 666609713886167052) (lf 67624059232299) (lf 67624059232299)) (lf 15503777959) (lf 3309875)) (node (node (lf 12550627475) (lf 1135039055815114792) (lf 12550627475) (lf 12550627475)) (node (lf 6979919880) (lf 882806693174902822) (lf 6979919880) (lf 6979919880)) (lf 62129722695729) (lf 927848735823216664)) (node (node (lf 100617059360903) (lf 107764958461964) (lf 100617059360903) (lf 100617059360903)) (node (lf 8929206032956583854226) (lf 13960249392) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16577650871) (lf 954876383787122766))))) (node (node (node (node (node (lf 155659) (lf 1135020368882270286) (lf 155659) (lf 155659)) (node (lf 126456052433063) (lf 1099000914021089292) (lf 126456052433063) (lf 126456052433063)) (node (lf 64327135158293) (lf 134153572876336) (lf 64327135158293) (lf 64327135158293)) (lf 66528373276728)) (node (node (lf 86321394720907) (lf 702645109585575960) (lf 86321394720907) (lf 86321394720907)) (node (lf 16308953267) (lf 1062972122370768988) (lf 16308953267) (lf 16308953267)) (node (lf 1810525) (lf 1044949475376562236) (lf 1810525) (lf 1810525)) (lf 2105591)) (node (node (lf 10182981046450943836164) (lf 1080949679992668188) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 102816351084699) (lf 846753699786522636) (lf 102816351084699) (lf 102816351084699)) (lf 57731273269289) (lf 3350935)) (node (node (lf 8043618171440365453450) (lf 8855256906177794457646) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 6107521035) (lf 7305757421183091310630) (lf 6107521035) (lf 6107521035)) (lf 132507192107241) (lf 1116999920173121560))) (node (node (node (lf 4764803079) (lf 684626310882066448) (lf 4764803079) (lf 4764803079)) (node (lf 10994736874783047434250) (lf 105015708942384) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16443416725) (lf 891820490304831538) (lf 16443416725) (lf 16443416725)) (lf 16712016057)) (node (node (lf 11745222791) (lf 7822203197156533583896) (lf 11745222791) (lf 11745222791)) (node (lf 2007225) (lf 8707610875103090622472) (lf 2007225) (lf 2007225)) (node (lf 8389369941) (lf 1044946177378549834) (lf 8389369941) (lf 8389369941)) (lf 17249018097)) (node (node (lf 5838675991) (lf 963865983540641832) (lf 5838675991) (lf 5838675991)) (node (lf 16980091067) (lf 1044942875085570060) (lf 16980091067) (lf 16980091067)) (lf 16644964585) (lf 3309923)) (node (node (lf 121506840682645) (lf 8855392014166615818286) (lf 121506840682645) (lf 121506840682645)) (node (lf 7248510988) (lf 107763548422186) (lf 7248510988) (lf 7248510988)) (lf 8255332435) (lf 107214866432040))) (node (node (node (lf 22541666230281) (lf 954842291477217296) (lf 22541666230281) (lf 22541666230281)) (node (lf 129754989936780) (lf 107764958822456) (lf 129754989936780) (lf 129754989936780)) (node (lf 9076798001593970114710) (lf 9002857885863061717048) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16846119099)) (node (node (lf 114909770817677) (lf 1134990677303164952) (lf 114909770817677) (lf 114909770817677)) (node (lf 135801968418983) (lf 882806691161636872) (lf 135801968418983) (lf 135801968418983)) (node (lf 942183) (lf 1099008064604766316) (lf 942183) (lf 942183)) (lf 3293449)) (node (node (lf 31337759285257) (lf 1080966172666970152) (lf 31337759285257) (lf 31337759285257)) (node (lf 581699) (lf 882808890990231572) (lf 581699) (lf 581699)) (lf 9224444023324234301610) (lf 3244411)) (node (node (lf 1745010702) (lf 9150666024534118629430) (lf 1745010702) (lf 1745010702)) (node (lf 8781650092016033906830) (lf 1062957275608350762) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 68727597867093) (lf 1080971124630487086))) (node (node (node (lf 5033385995) (lf 9150422809263519252496) (lf 5033385995) (lf 5033385995)) (node (lf 3288719401) (lf 122609104093258) (lf 3288719401) (lf 3288719401)) (node (lf 549489738181591066) (lf 8707908139066776682552) (lf 549489738181591066) (lf 549489738181591066)) (lf 141304224653533)) (node (node (lf 10403094675) (lf 963856087935942684) (lf 10403094675) (lf 10403094675)) (node (lf 66524279021593) (lf 114362363740168) (lf 66524279021593) (lf 66524279021593)) (lf 7047274535) (lf 3195179)) (node (node (lf 6789122479188201341064) (lf 1080980466318344232) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 127007486173319) (lf 990906277163663380) (lf 127007486173319) (lf 127007486173319)) (lf 16175194343) (lf 963877532305375248)) (node (node (lf 10805813401) (lf 9298276025712291807322) (lf 10805813401) (lf 10805813401)) (node (lf 133605092925651) (lf 1062950674377408560) (lf 133605092925651) (lf 133605092925651)) (lf 8121147447) (lf 981891933633462330)))) (node (node (node (node (lf 1204359) (lf 1117009268907638868) (lf 1204359) (lf 1204359)) (node (lf 31339370061863) (lf 1004423673115541524) (lf 31339370061863) (lf 31339370061863)) (node (lf 14832804051) (lf 120960238452784) (lf 14832804051) (lf 14832804051)) (lf 16712130805)) (node (node (lf 85771571798154) (lf 9297861658262689251352) (lf 85771571798154) (lf 85771571798154)) (node (lf 1089973376620322962) (lf 6936606350433440595976) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 6241869853) (lf 8560280145480326545468) (lf 6241869853) (lf 6241869853)) (lf 2056439)) (node (node (lf 117108257235091) (lf 8855392004271011168284) (lf 117108257235091) (lf 117108257235091)) (node (lf 7010609527555859234970) (lf 6936804511016068513804) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 66528037642313) (lf 3293511)) (node (node (lf 51129237020685) (lf 7822257252446690033710) (lf 51129237020685) (lf 51129237020685)) (node (lf 120410416439435) (lf 891820489499525158) (lf 120410416439435) (lf 120410416439435)) (lf 132507057856721) (lf 878301993364799516))) (node (node (node (lf 11208302727) (lf 9150269686876188377104) (lf 11208302727) (lf 11208302727)) (node (lf 15772016811) (lf 122609103093808) (lf 15772016811) (lf 15772016811)) (node (lf 9003002017000365523092) (lf 990899682107162674) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8389615675)) (node (node (lf 1187857) (lf 6863008534118911098904) (lf 1187857) (lf 1187857)) (node (lf 1098981675520901268) (lf 801715503818473480) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 139103053766869) (lf 127557309071464) (lf 139103053766869) (lf 139103053766869)) (lf 3195139)) (node (node (lf 10268893331) (lf 1135002771930857512) (lf 10268893331) (lf 10268893331)) (node (lf 1548445) (lf 882796796362145812) (lf 1548445) (lf 1548445)) (lf 7315742763) (lf 3309929)) (node (node (lf 121506572181645) (lf 9150566940944269787182) (lf 121506572181645) (lf 121506572181645)) (node (lf 60478441734158) (lf 882803394908405802) (lf 60478441734158) (lf 60478441734158)) (lf 16846332147) (lf 117660831105064))) (node (node (node (lf 79790579942186610048679940) (lf 1134986279256391696) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941189316623) (lf 1044940129259290680) (lf 26941189316623) (lf 26941189316623)) (node (lf 16711852185) (lf 945863686236028984) (lf 16711852185) (lf 16711852185)) (lf 68727329366109)) (node (node (lf 936836693155233932) (lf 9150539907251877609496) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 9076653869361651826838) (lf 8560117987306438590472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892547) (lf 1044949476316086346) (lf 1892547) (lf 1892547)) (lf 3260685)) (node (node (lf 30788003463176) (lf 116553870278696) (lf 30788003463176) (lf 30788003463176)) (node (lf 1630403) (lf 8117414150532183326740) (lf 1630403) (lf 1630403)) (lf 13429788193594314408036) (lf 116561319460899)) (node (node (lf 1564833) (lf 9298239979323086733370) (lf 1564833) (lf 1564833)) (node (lf 131955422773392) (lf 846774590507466800) (lf 131955422773392) (lf 131955422773392)) (lf 139104933028083) (lf 107214598111286))) (node (node (node (lf 11476770955) (lf 981863889644355600) (lf 11476770955) (lf 11476770955)) (node (lf 7583703087) (lf 122610312052828) (lf 7583703087) (lf 7583703087)) (node (lf 138003542139083) (lf 909834889485434940) (lf 138003542139083) (lf 138003542139083)) (lf 139104127525053)) (node (node (lf 14161207443) (lf 1134992876326158364) (lf 14161207443) (lf 14161207443)) (node (lf 16711622809) (lf 1098986070345678856) (lf 16711622809) (lf 16711622809)) (lf 16577798375) (lf 3326251)) (node (node (lf 3959644171) (lf 1080981565829988392) (lf 3959644171) (lf 3959644171)) (node (lf 1035941177349128326) (lf 846767993437683750) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16040943791) (lf 1135014318145765392)) (node (node (lf 319523) (lf 107764958429192) (lf 319523) (lf 319523)) (node (lf 133605361377491) (lf 945859281344233520) (lf 133605361377491) (lf 133605361377491)) (lf 16712130791) (lf 113262784528456)))) (node (node (node (node (lf 1597587) (lf 1117010368419266646) (lf 1597587) (lf 1597587)) (node (lf 57728185999399) (lf 105014769352746) (lf 57728185999399) (lf 57728185999399)) (node (lf 134705007206611) (lf 1062964968028782640) (lf 134705007206611) (lf 134705007206611)) (lf 141303956283625)) (node (node (lf 5301739535) (lf 83567715876888) (lf 5301739535) (lf 5301739535)) (node (lf 1548467) (lf 882786899952041992) (lf 1548467) (lf 1548467)) (node (lf 6241869853) (lf 945864786552963142) (lf 6241869853) (lf 6241869853)) (lf 2023663)) (node (node (lf 10537345173) (lf 9150666010240467468316) (lf 10537345173) (lf 10537345173)) (node (lf 1548349) (lf 936852085981806604) (lf 1548349) (lf 1548349)) (lf 108807751488355205487820840) (lf 3277139)) (node (node (lf 414364153013288980) (lf 9297996778346138517550) (lf 414364153013288980) (lf 414364153013288980)) (node (lf 1053962173196812426) (lf 1044942876830400550) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 1085498367919587536) (lf 954870333855924252))) (node (node (node (lf 11208417415) (lf 702640711539064848) (lf 11208417415) (lf 11208417415)) (node (lf 1548459) (lf 129757338239024) (lf 1548459) (lf 1548459)) (node (lf 64877025181766) (lf 8560235103986494619698) (lf 64877025181766) (lf 64877025181766)) (lf 16980599027)) (node (node (lf 26389420032012) (lf 9150404799263056248856) (lf 26389420032012) (lf 26389420032012)) (node (lf 531455546046693414) (lf 891787497708060680) (lf 531455546046693414) (lf 531455546046693414)) (node (lf 138553297944788) (lf 1044950575425060946) (lf 138553297944788) (lf 138553297944788)) (lf 3285391)) (node (node (lf 12282159251) (lf 954863182198259752) (lf 12282159251) (lf 12282159251)) (node (lf 1564859) (lf 107762072027156) (lf 1564859) (lf 1564859)) (lf 16846266603) (lf 3260781)) (node (node (lf 8117288054694580748428) (lf 9297996782744185028662) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 114912858300559) (lf 7453331375972059414570) (lf 114912858300559) (lf 114912858300559)) (lf 16577880243) (lf 138551552344104))) (node (node (node (lf 83572548509830) (lf 7895990169053459496976) (lf 83572548509830) (lf 83572548509830)) (node (lf 495422350444249102) (lf 1004413780195098684) (lf 495422350444249102) (lf 495422350444249102)) (node (lf 136353804877976) (lf 1098986073566904376) (lf 136353804877976) (lf 136353804877976)) (lf 563017031416119388)) (node (node (lf 1543675923) (lf 9298239960631389061144) (lf 1543675923) (lf 1543675923)) (node (lf 3825655833) (lf 7305757404690416893960) (lf 3825655833) (lf 3825655833)) (node (lf 133056612319426) (lf 1044956073788506204) (lf 133056612319426) (lf 133056612319426)) (lf 3293461)) (node (node (lf 12416393367) (lf 138546787188776) (lf 12416393367) (lf 12416393367)) (node (lf 14228693186) (lf 114362363838484) (lf 14228693186) (lf 14228693186)) (lf 16980517101) (lf 878287698908119056)) (node (node (lf 1564827) (lf 1117009263874179144) (lf 1564827) (lf 1564827)) (node (lf 1728595) (lf 1098976173398310960) (lf 1728595) (lf 1728595)) (lf 139104933028053) (lf 981891933365026870))) (node (node (node (lf 11476885643) (lf 8855391997673941401616) (lf 11476885643) (lf 11476885643)) (node (lf 62125695639569) (lf 129757338959980) (lf 62125695639569) (lf 62125695639569)) (node (lf 120410684874907) (lf 1044942878306795580) (lf 120410684874907) (lf 120410684874907)) (lf 9445872513899808129212)) (node (node (lf 7748434236364146507923) (lf 8855220867485170778140) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064487963) (lf 8707854069482969071624) (lf 33539064487963) (lf 33539064487963)) (lf 16040911015) (lf 3195187)) (node (node (lf 10537361547) (lf 1117012562409111592) (lf 10537361547) (lf 10537361547)) (node (lf 6979919942) (lf 1044926379994775590) (lf 6979919942) (lf 6979919942)) (lf 8855513644349823500462) (lf 878301993096364056)) (node (node (lf 30239724216359) (lf 122604942131212) (lf 30239724216359) (lf 30239724216359)) (node (lf 8929206034056162730178) (lf 1098981670956531760) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16577880247) (lf 131954482479176)))) (node (node (node (node (lf 1409392645) (lf 1135026965952036954) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128457) (lf 122608701227050) (lf 57727649128457) (lf 57727649128457)) (node (lf 16443482325) (lf 1098999263142838320) (lf 16443482325) (lf 16443482325)) (lf 16712114361)) (node (node (lf 11745239183) (lf 1080947480969150488) (lf 11745239183) (lf 11745239183)) (node (lf 16443138197) (lf 6936723444023752441864) (lf 16443138197) (lf 16443138197)) (node (lf 6241820701) (lf 1098987173883838534) (lf 6241820701) (lf 6241820701)) (lf 1958079)) (node (node (lf 954848893111279762) (lf 837765192095219752) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 8389107741) (lf 909834886264209420) (lf 8389107741) (lf 8389107741)) (lf 136355549880550) (lf 3162467)) (node (node (lf 121506572230805) (lf 1080959575597318190) (lf 121506572230805) (lf 121506572230805)) (node (lf 7315480589) (lf 1044949473900167206) (lf 7315480589) (lf 7315480589)) (lf 1990771) (lf 1116999920441557020))) (node (node (node (lf 1122313) (lf 819734300642836496) (lf 1122313) (lf 1122313)) (node (lf 15906201741) (lf 860290894866645042) (lf 15906201741) (lf 15906201741)) (node (lf 16577650899) (lf 882808893406150712) (lf 16577650899) (lf 16577650899)) (lf 16846315739)) (node (node (lf 114908697059469) (lf 9150422813661565763608) (lf 114908697059469) (lf 114908697059469)) (node (lf 101717107957911) (lf 1098953083654111240) (lf 101717107957911) (lf 101717107957911)) (node (lf 138553297895580) (lf 1062970471492714588) (lf 138553297895580) (lf 138553297895580)) (lf 3350935)) (node (node (lf 14429905047) (lf 1135007169977434152) (lf 14429905047) (lf 14429905047)) (node (lf 491576) (lf 882803393432010772) (lf 491576) (lf 491576)) (lf 16040943787) (lf 3309941)) (node (node (lf 8117414157133615890572) (lf 1135007169977581622) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8781650092566125297862) (lf 114362364018730) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9224480056519836713138) (lf 927848737299611694))) (node (node (node (lf 10201727113) (lf 7822239221555506102288) (lf 10201727113) (lf 10201727113)) (node (lf 1071961176664260774) (lf 1099000917242314812) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51133398278219) (lf 8560235107285029503032) (lf 51133398278219) (lf 51133398278219)) (lf 139105067245789)) (node (node (lf 5570224147) (lf 837755296490520604) (lf 5570224147) (lf 5570224147)) (node (lf 66524279136281) (lf 8560136001704948105224) (lf 66524279136281) (lf 66524279136281)) (lf 1892455) (lf 3227943)) (node (node (lf 12416393365) (lf 1117005965339246632) (lf 12416393365) (lf 12416393365)) (node (lf 98531217821732469624815622) (lf 1062957274131955732) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7584210991) (lf 878304191582781456)) (node (node (lf 1826967) (lf 9150666041026793046100) (lf 1826967) (lf 1826967)) (node (lf 63228026200147) (lf 114361557778480) (lf 63228026200147) (lf 63228026200147)) (lf 1135043461982863572) (lf 107214866546746))) (node (node (node (lf 1155085) (lf 9298275985030361579536) (lf 1155085) (lf 1155085)) (node (lf 11289920813158002606098) (lf 1004423676739420234) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8191345281055680184474) (lf 936859785784541244) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1007727)) (node (node (lf 46731190542357) (lf 9297978754052024352796) (lf 46731190542357) (lf 46731190542357)) (node (lf 270248416591036442) (lf 882786900220477452) (lf 270248416591036442) (lf 270248416591036442)) (lf 9076870068535266164902) (lf 3326259)) (node (node (lf 14698111123) (lf 1135043453861691432) (lf 14698111123) (lf 14698111123)) (node (lf 1663051) (lf 936849888703348774) (lf 1663051) (lf 1663051)) (lf 62129789829224) (lf 954870333587488792)) (node (node (lf 127005875364007) (lf 122608700981260) (lf 127005875364007) (lf 127005875364007)) (node (lf 8929206034056095482002) (lf 115461874925616) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 9150697582724241866934) (lf 963883583041880142))))))
set_option maxRecDepth 524288 in
private def p32815 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ca426446bd8e4e1322096c6d90259002e35e800a8d731ae400546b58d6a002a359c6b300151abe357800a8d571aac005442b88560d5a1f1c34b07c5370619b8dc09a4f13046934d95866e36526d3c3531b4d35c62998d709abf0d446af4d6186a235826b2c5bd1ac9353e1a88d4e9ab30d446ac4d2b867634aa68ec3371a3933f62598cfc84bf0cec12f4265867609921e3c4c5078d11f6260847c87330d441cc439386a20e4a1c8c35107210f0626283c0877f13141df43c5898a0f12165c33905950b3e19c82ce85a30ce416843f786a60fda188c33706210c3e19b830e87ff0d4c1ff43f986a60fe21b8c34f06e1111e261844685930ce416442cd86720b321b7c34f06dd0dae1a7836a86db0d3c1b6439586a20e521cbc351072d0ff61a983fc890b130424244818982120223fc4c108fd120e260848299e30d446784373869e0dca59dc2ed167536761a98d9c9a6f0ce469b4df181b609fc6b581069bdf0344019820884c3081410584f704c137b612e80a7013e015a6f5cbe70ca22fa26f4c56b0b29379e115830e9bcb07ac0684de382f206d25c9cb931735378636b873e9bbf00cc6ed82089bbb13ec27986288aa3154426b4373807613f41b94ddb814e028c00c4dd9899e00441044b3b867217cc09982cc96172cec5f8818d1615375e24f80ff1b9d375618c83409b23364444b82d7126536461708d909ba718ec259867487f70d4c1fd4b939726101c5974dd18676027c6954dcf863237360b581969b97101c65a4cb7880e32da6e4c183013607926e3c1730c6637161ec84649b8707ac0b34dc18c7a0c426dfc4c308a136f627985249b77159c2b284d695330ce409982c891270b8c17282d911252a4e17182e50ee52a3e04681bc951b2a3c549819103262a32549ca99031a2a4a54ac4f30a412a3e54a8a8f031e2b7249ec8ed063225221fdc5bd07f522de49e88b69b7336c43cf4db782ee022c0da4db58d4a155c33943fb81ea0fea6d9c7b505c21e1a6d8c3190fd536be1a8854509ad36b6267801104150c4e19b83129b5707240e981668ddf1c1c377493d85c20b5c49e4da983a2077c0b348b7916e0b544504da781d60ff26d2c01100ad368e6cd8d9e9b43130c22a4d9f805e082a6cec4c109860fda6cdc4fb09ee1a826ccc22b062109fe0f9827e9b2f079c0b34d958c7a0c4a6a2c6a51a89364e1a983fa9b230b544584d8f8aaa135a6c6c4e5004e146c02986c78e5e1c743634d8b8f560b843be4d8982ba01726c3c2cf026604ec02e4d85869e13c41b74d8389e6081a6c0c09504ad0c5619b83149aff0cdc31e83149afb07a404680ce84c70cec1314d7b84be35e62b9856f09ad35de0f88063045135d65928b2907362c7a6b9c39d197d35c60f8806904511b5e38e86d699f3132c26686488dd30c640b98d49032e0cfc13e80f905a60aba2f4c4fd19f104a62af809505e635c412b80b7017216042c1822309ce0094031801b0a5e136411486ed0dd21c743a086b90e461b7c00584c903f604a42f481c70d0605a431583149ae3157c138809504a935be04f80ce8cf70234045867b006600626b6cb0904822faa6b5c0d30da135a66ae86a30d41184e30986230d411bd6034822681a71d0c37a40cd81a607340664d6789ae173c2ac4d6581ea0ffa6b1c01b16410a3600c8d01051a0b326b0c0710725357e0bd81770725357631c863709ad356e04f80d09ab301c41ca4d51996235446504d578a820e4431f84d69aab18ec25986769aa705b42334d51873e2c82135c55f04d6160a1e1c4c501560f0a6a7c071072d353619a86789a9732c41d08b209a9318cc0b983029a8f0cdc3228d458aca1a826a1c4c1066e191c35041bf8bae19d20dec1bd039206fa6a0c077099e132c11a817d00311b0e3a286c29a7f15ac2cc4d3d8c7a1a8269dc6a50ce11cd63a087349a7319442e64d378bfa04fc1664d358af20f3a1aac01506a934ce0ac815103c934c62c685870d4134be20380dd020d1b5639c86d48c2f183430b86a09a5b15a42cc4d2b8ad6098a694c1250bce0aea693c63b0901349628f8d238c2218843504d1f86a2347a690c4f30582167601b820a8b2f165c344859c9a3f151403d83949a3b19141884d1b81ce03940f243c38aea0f0a68cc33b0aea098a68bc33b04c1337e2628575078d19ee0ce81a5011607940728cde8cf319e4342867a99bf023c00c819d034a337a68ac13305d2059a371c4c507851afe35f86e28e1f1b84384c71d0e1d1ab635687088dcb1d0c3724d1387363002688c13503c91c5e297852d17791ade35b87168e5b13941ae46b18d621cb237dc6b70df51c2e358870a8dbb1b743a286f68d771aec37647138e8a1b7212ec33b04b91aee35d87129a1f1b743a286e69a1b10941abc34d06ad1b6e3a186da9a170d341aa4d098df2341e3a086e89a0b139c28d4d03827204f400c4d01827604dc00c4cff8982028404e801907da120423f8541072904c6098812f003133f631d817b090133ee04a826d017133e601d820a99ef157c04a8467016e0e7c2c04cf58396074c0dd4cf398a20e746254cf182ee05ec1cb4cef8d161a241a78351078d33b6625839f18a933ae1a8834d18de0e7c63c4ce9839a07540dd4ce78d1a1a140bc831299cb33943e3826d0ed5339613782790eb5338e346868b19c300cc66fc03703c9) (ReplayFast.packedGroup 6 0x366638486bc8e3b14cc6cc8d708a3729c477989ef04423c745308375004e139479b833706720cec10282071e4200342658a41046a07cc50e8f391e76146c45b872b003a006c50489fd055a091453c85a30e393cee16981dd039e0ce4301889314f20ab40b34f3985a61a3419c869b0286051c3938a09055a18a279bca711de6077419b81cf03ae0ce419d84d909b629d453c89ef040a081c1568f21048a003426582a7055628240b38a4113fa06d411a8a4714a6051c0c68a1d05ea221279ac4cb0ab13cce19885589e63177c797c4d10ab1270e16a89c29e5b19ac2ef4f2b8166018c0424f298e123ca41ca454b8a961c7a790c33706720cec1028207001e3c82029c027028e014a794c3a906b93c9e2a2807b04692a062be85188e3b13941a386ad0e3e1c74299852f07520e545404f2589960e52791c3390676360a790c4cd051d33de0b9863319ed3c7e38586ae9e3b0ce419d84fd0076083278dc5391a9d3c6602c8f17801a023a78ac3b31a3d3c4e2348d4e9e2300c41b84f0f883a0d5a786c5b10bbd10a621483569e170cdc19c8f0981ea16f41474f078a721562782c7350a9d00060008003045234241404f0387920342780c5a301b63c0413f86fd01a61b5c39d810505ca172a780c2d905ae3bfe0828de10b95284e6858a129aef0bd42978d769dfb10041ab435f86ea1394013835e9df710f477cc4f106e13bde2d580e307c13bd621183569de70ce419d8ef1805e08120dbc55f036d35ce1e48d729ddf18bc3414eed899a0dbc1f984469cd716ec7354eeb8c5e196a74ac0191bb63a5267bc27119ed3ba62af82710b053b9e35586d1020939b604c8e6c8d6f1adc2644ee58d0e1a5c2ca4ee38bca049c21d4ee1812e0eba76fc09b013a006276ec17702ea3b6e02a8018860705ac31783029aff0cac6bf4ed98bf60b42666c48b0702333276bc5eb02560aea76ac4a503313b4e18e8e4c9da31824340857e9d9f340400c828505993b360b6848f03313b2e16f8e769d9304fc2234ec78bca181a762c17503693b0e6ba873d194903be07980ef03c93b061f684bc9d7f0f9422c49158942128c24589149d7b1284251888e9d770f1c1e54eb9823a06d2489c4a10946126c4894eb7801a017275ac179064a06d2759c33702f20792758c17906293abe320864509ad3ab62ba80ab07893a6e0958e9a9ceb0cb473a4eab810202da73ec1791cf93aa605381fd04c5043e08780189d4f049c0e34e9f8aea3a7a752cdf5079d09ae316865a836f09c42c0412984d604a2089c175022606da751cddb04c53a861a9835108fd3a7e05582629d3b05e40dc4e9b8bd60ae274cc17f03c93a5e01284e71b0d3a561168d169d27071c181812104fa0b32748c6b10e4137d60558df49d1f1ae437640579b1a015a746c1d501a13a2e2ab8598829f03fc0a74e898136033a743c0ff03293a160f381ba9d07025c05b4e818d4a155c69f4e7f8d22389273ec22b1afd39ee07c814a9cab05ac72a4e7982ea05dc00c4e55863a395273bc125029939d60bc8d7e9ce71a1c34786769ce317d43504e6f870239b62b183ae9cd716dc3504e698ac60952733ccf1078d39660bc8e589ccb00c402c4e6398020e745fd4e61845638940ea8d7e9cbf05ac18c81989cbb0c7c1a04e35863a38d272dc09504da02da6c0c22b0d0a1a2418a81d51c4909ae13b80950abe09ac6c08219017104a613881289cb308ac7128e578d220c5272ac62f060934462618d109ca7042c00c4e518122070c7044e4f80920532726c16b0331392e02480ba9c93076c0b34e478c66119e1c084669c8b08bc2a34e439a020b3a720c099076138fe32384849c7b022400c4e3b890a120c1f284be9c730d6c71bc5eb025610ea71ac16b094a38ce04081989c6307ac0654e2f84f20d02716c133059938ae13683409c5302740684e27813e38961158d169c4705cc2334e21813e35f270fc133059d387601782089c3713cc1044e1982ca017a70bc5690142166c6f383c49c2b05ec2414e138aba0eba708c04b0171383e27e8370893305b424c8e0d8c5a119a705c1e7023206da704c3050446345a703c09f1a2d381604f8df69c071574700c35b076137fe1ad837a9bfb363402d4dfb82da18b46e24df9813e08ac6fbc56b1a2d37d62ba8d1684af158c12b4df389e6367a6f3c4f10a49372631684649b67049c0a64d998dde1b626c6c02b005a07926c3c6b90d7935ee07c81669ae715a41e24d57801a015a6a9c62d1aa5352e2b5825e9a8b196426e865a82530cdc0944cff813633fa374c48f0dd10a3619c828c99ef122c67b4d298672361a549c33b1af522de1ba8d8c8e8f0b7c69447459a9632b23a1c3371bcd1d062608dc88e7b0e7c6b947398c723512396ca931b651ca619d8d988e4f224c45b46f58a661bd238ec3470e591c1e1a88d56837f1a8c0df422583e20892114c1f10451089e0f8822687170d241c5435f868e0d7a0fdc1ef03f507e60f781f8850307cc14043e186960f821aec34706b90d861a3836080171c1c00546c98e0e1b2237fc7070dfd04b638e812c8d731c7435c47198e3a1c62392c7390e791c0e39c87028c6b1d0431a46f38e821bca366c7410d991bc63a286f08e3f1d0c38f46ab8e861aaa38ac7430e2918d63a3863489931c9426447238e461322390c72109911c7e38f84c88db3)) (q (ReplayFast.packedGroup 6 0x32545738375195d29fe27381f894bf131405081e48f031e0426b4a5d98ea0e6c6374a5b8a8a01ec259839694af15b426b4a4b84e228f604a80b6946f025c2ae83b0946701e42388396945f07ac3a08edb1447130474c4a1582d207547044a1184ea0d0a507c3470d5a1c7c1c18f4a940b168c13f48b78e2a0f82362c4c51f5d014e77a850108be22dc07c8a151f6a28445028a6d01ba283c4f88375003a0a9c524814700a61b1436a8104942b3ed450882ad1dea29b450789f1043e28b2508cd0b142928361158d7e93f7130c30f816508a922de77e8501116e284450684010986130450a8a6d07f2367400784cd13f5283620080f903be130c34c84c1142a29b41a98d651b3a283416684cd1b3d284645b8efd08023e1453648b79dfa100407c8a05080a101c50a8a7b14de283c15388b709b23e1c53b48b793e2007407c8da91492368411081470c0222da507c3d70d3a077c0ec8699005e0a9c14e82cd01ee36b474a8204941b1a2c26186991b5218a422a4a059a162812503c2ef08a5281626184c51f51280e20385ca9403059402e49fb84160ba4175845493f306443298fb093ef130c22c85db08a5279e07c89e693631b6c36046f583e2092c37a46c98d921c4222fc9e708be26c42148a0a9363279c4d889f7048a28424fbc9e70a92282c4d88fa508bd27d621084b893cf117c4d881af098212e4210845e93cb19cc25e49b188be10944fa842b13fd117e349868b08be279c7cc89e708be26c415689e515162a2432a8a5e93cb27943278653055229724f2ca870ca20aa452d49b193ce117c2128a730d3a1a4c34581d90b2a27dc4d8848b14062a1c12082390afa296c5118315139e0cf417a8a3c93631a740f184c113ca15f450282391a2e26c24fbc4c1098a27dc51b8a330736358451749e7941e117c508842513ea13042628d610736283222fc42508be09144fa445f88be0914501445f855a0aa4349868b0cea292c539869909820a94314824513fe27ec50389f91f36194c3018a0108be279a525cf7f055229cc349868b0d32130453f8a57055a0a9433a8a830c52292c32986030916279a7dac4131f093e0e07185ab1e8510962128f7f1f063ed47dc841d14153ee61ab8a0a9f6b3f147c183a1141d3e8e20b8f849f0729cc7e284251a1a3e8c7c184d91f2a13042628a1f1f7e29b40f880630a5e10841a58fc10d961cc45358fb5096e12e44f8864b0312006c2a78fb901093e8e6868fa29f8b28446868a769f87092c36f4fc18a5e1c7c2d585a114860a7c53d4fa3874229ba4eec3cb14d510b62108fb4884b10944ee842d0b8210847d14fb38cde12f2216c42513ba3ecc2168fc094bf0aa452f442d885610b453d4fc1855a2a2a7d9cfb3073e0d5c5334fb7831212e27d9c425084227727d6c4e7004a08640fc4f8388323e0a7bdc4c302ca11624eec425141a01fc0e881d913ba06d4505841d1ef60e7c50849dd9416130420e84b8884b3ecc7db89dd084a3e8a4eecfad1f6e27727ddc097017128f614d82a51479277653984c314ce29ec4ee86010c063eec5244fbf8986131427384e51f5328541b98a6293bb29ec7d48a6d0806117c345869913ba0a9431449dd898613044ee811b08b13ef6017805c9f5b3eb42128a6e9f77057c22c4fb9815e34d27d6c35714dd3e8e34586991f463eb27dbc2ad1f653ed6261815d08a53ece507839d14193ec62d08de11a5d3ebe06283cc9f4b10747d24fad8986114a7d5c12702953ea620a8f829f4f00943554fa58d261a2c26084b7097206cc3394fa382be18a46df4fa188220d5a7cfc4c3098a3de27c3c4c11f0d10b633584c1085a12da7cec1d103b2130425c8f7b03693e6e20d8f82936309bc4d84f99855219da7cbc2ad0ce53e5626084c500f615141cc443388660eac3414f93883e19ca7c8c3330ce53e3e26184c11f013e3626184589f1704146f0cde10b9939a604c8e6894e7342c5394f89849607e27c3c66b096d3e0e26184c11f053e162d88d9c9f0703ac1fc4f8186a635927bfc4c1098a3df629c83909ef7130433784b69ef300c41b64f778c8e061418a4f759cc62c222d4c5a90c5e0a02707c03b1c1d3dce2e386069ee30c9c6ca4d3d8d4a34f26b5cd6b05012a0610f8a809edf00a40fc4f6d8a4614942b486129ed7189c2924f698daa1b3a39bc7370e321bf27b3c18d1a5d3d9631d847c9ec714e41ca4f61899608227afc545072d3d762bc83d49eb718943504f5988b63d3c35386a09eaf058c0ab81e49eab12dc0bd84be9ea712dc25f8f5182f612127a7c45b0be2114a7a6c5030b913d2e2728375004e0d7269ccd39031a1cfc36b8d2e9e9318f433946bf8d7e1b62764c7130d5d1bce2fe8ec8846308c40c0830e8dbf07e413d86f30dbd3d1e2348da69e8b004c11a473781c616ac1f14007800e0a02392c7250e6d3d0e14086ff0db11c0606987009e831aac3684f3f8522291c14b8a53067a28aa79ec013011d34e620385a11a713cee30185ca9e730ecc1e7451980a21b1c28c4f378c0625fa000c2f50001284e27285188a37284c19c833b1b06146a794c4d104693c862c783d48a37342c5098ef313de0cdc19d8339040e132c102800d046a137c0108f210a3629c479b8f1d14c2291c5208a1d068e0dd415282a7054207cc5048a7914a6036c2d182f50e3a0a045328f290df9) (ReplayFast.packedGroup 6 0x11b634f8d1108da40fa835d06b02cd44160e98453097211b4223441188b6104422c510381de0fe2880c50f0b05432634f869d1fed274686489d0832f05b42478196a1ff1a4434482a1054e19d283dc6910d2e41ea87ec44708b1432617290c8a0470ccc3488689204543ee344869721f3176431450f788b60fa422c50f5845643ce0bc8329062943c624a8e46a1df0cc4115828b1b8138861e58e20a1db03ac2df50c786621a4434486730ba635e2857c17f215d1b7e27586de93a3431c3c3490593a20c6c18f890493a3246c18c89d0a1d70fac25f4d55866a3552874c1d303b601f409850e78a7a0ed41c850bd8d3e1a7429f8235217a01cc0f24d758b8e127432c473d9aea3b0c39e83a11951420e04090828f1b09b43c64b13962602cc56550e582da3a9a0fdc02903f5438e210845aa1c304740de50df8a9a3baa86ec2f50e3920d618d831f1069436e1ac86f2a1b314d42ac50d786460c5285fd0bf0031428634890a11b75435607a83fca1a7045c6cb50d18d221a5c19190898506422418950cf84da1dd2866c365007921862f28860a1970cbc08881b4a07f1a4434b903ea1930b643bb50c785ae1f6a862c0f50de51b7e01486de931b0c644c650c3894a3baa860c323050608c27e7c1791f9e0c4a85fc69f0d3a03b480250bd80ee42aa85dc54d2019419e1a79066a17303ac08f50b78d221a2425785dd0ce932267fd88d6856b049415a490186362402643cc890afa321a85ac54d1f5142be8578484a167153432d506786a2419c858c0a1078142be24183ed097d42b604e803ca15714fc11a50a994be0f2a853c1e9011a032a852c4f506d53f760e58fdca147027409d803ca1430cc42e98db4a13f091c1898234a13b171c6605067899e419a847c69f0d221a74344908ea13714f41ca509981420f2a84bc4bd085d425634886891b6a107c33b509380da01ac0f25091806a0dba808c5e506b6404421d508f9b36083283bc13120ee00621f7c3ef088d423608d84509d1b0724746508b85063dc4844c1d30599421e009811ea0db072c836508582da071a841c4a3033142060168140a0ff15ac5d149b1824a1d1c4d88ecaa0fb128c0ca507b8ba616fa7f1c4f51fc541e62768522a0b3127c07f804920b207040cb5077821a059a83ac501203941261749048a0e70fbc2df50718bce181a811c5dd20451c063808320a0df0b34165813b041141b60ed80cea0d704d4228506981f20652833c4d30aed3e0e0f98f82a0cb0c6c19f506382f20c94830c28306253e4634886891f21417e14b8672a0bb13b428f4a578ae2295a231c463075d416e1458312a0b303fc0a4505782563f7a82ac1791ee1414e1538672a0a3143c80e46dd8dba0a024d8c9b11fa1413e1a985bd09ad413614382cca0970ba47165049850e38b2823c0ff029541162f28608a08740cc2cb5041815a079281fc48503a6111a6cfc1251b3d40f604c8e00860318bc180503b85ca0cfa81cc40f090940d622c903508b510462088446a06f14541be503587ca1bca6f7ce1d1bdd3a467488a129c2b12cc70a50338ad20f32818c283108140be1418d36a05b04fc168502b890a103c25f5029825610e24d8c9b1029524e6092812712711b26013835f00a31b24028502789220e04652502587b210e2811c4b50ce9332e1c08ccaa043180c0a6501f82ca18a280ec2d91fa1406e1418f708d87049477e46af80a21b0c357501984fa3bf280bc35b0bca10ea80ac12502950e0e1c18e90a02712a407f8b5aa02307141d8500f87962a0a806c50f0afd1b1e01386c71425402e68d8140a0130c1c0f250078bce0b7c304500581e20792801cced1621319632a865118c93afe75f845aa00306140be83fc9fff04fc1674f6f89d63dba7fec42f08a13fee18f833e9ff30f2c0664ff781de0ff27fac4a503353fce7f5803b0aea2a227f8c43108b12e0e22d8459081e111a567c2d912752a765c18acf04262a725c1c21f04222e0a7f7c89f05ae24ea7f6c02d088d3fae01d82089ee7179c7b94fe9807211141b849b1803a26c27f3c57d19610f3e1e78a829fcb00bc01682d09a1f343c0fc4fe387723f8601d836e888311040f24fdf86b610ea7eec1db01953f6e1ba8c9c8d8f1b1c0284fd98c661a0a31ac6350e453f5e07783fe9fab0ed468f4fd3883e116a7e8c5e70c113f3e14981b49f9b00c46c24ba38aea0f2a57dcba304222bea7e5c3b907953f2604f825c9f8f189c2934f419e82041a7b4cf6901093eb60e481d5019526c60128fad136201427e2c1e903693f061da8d589f7f00c41b74fb98b46036c1404fb583d2032a502c0db14093ec60ba80f699ff075467f4f8386963e0a7d7c4071f611c761a4871c851b13541464f3b89b63cea6e3c4891b8d27e620289f89a73137469c4a8189b22a027d4c48d04d5368e7798da29a7b0cdc69e4f67803e3d9a737c0991cdd39661948e589c8f05cc7234dfb892637ea181c31d060539f61958e7c9ae702846b94cfd898233f27d2c1c903aa033a7cdc0630a5e089a7ccc469072d3e1e0188d889f0b186c6de4f7f89da13bc3504efd8bce0ae2776c3291d3308ac7bb4e0980de01ac68b4da18026031c0d5808e9b3f013416d814c9b3b1a5c34885bf1b7535fe267851e9acb00e41b64139801e04e47764a8b8a6a135a544c4f506dd2a1e01a81e49507))) (q (q (ReplayFast.packedGroup 6 0xe3e1c783c6a3331a8c33851978c0a1a042c1519585ca0d0a699c05d1dba34ca8c7d18f125609b44255175a2ea253a8c9c4f90d4146467bf851ea31f09e4137883ca31b383c1318575214905de085833b1bb607940bb8e52a31700646ed802f04c546266628cb716b9461e426827912f5461619781170379460e0998166a3031a5c167517f899a147a8bec4cd2121425684a8c00a2f7016c0158031078945e61b880350dc545de018805aa2eb25a42878966a2e707340ea808d21963b7a8aec5410721455625a8678a28f1a443428594a2871764894c3310cf1447e34886850b31042628e8d5c80a7014c53941038d4e166a001c1090006040a883c4f10a451466013857d09b2087c27283750a3143ee46d826f11d5431e06e80db1859417e10e821316f93fde18d88de97473d547e284be966b063c0c98b3492e3250418c88e092330c6c48c446d893e450a220c20f043a2e321f7d12907de05544b886890d220cc45d186730ba6177433b844109da43ec02a81eb0d3e1a7434b824720be14fc86380c121ba0794228910d146611b47fb50c7819e3e9404f809b213d419e0988a2e92e3447c1f780c501120cc42768ba320a602f434486910ce617741ab844121f644a402a81eb0d3e1a742ad869702aa079462691471b4643fc5fe90c720ce441c00c80f3088e25c2863c44117460cc427686890d2219cc2ee90fb0d2e455486351478d121a44198915d0ce5447e5d183ef069e441c2864fcb83d6045c76e81b49747110434b912907de2e8c8b68e1f0662342c2ab854909da43ec2ad8fcb21fe447c8b9912f841e08745cb511f89da43ec2a48c03223e451a7e5d12f0aae0f2c2b8844122520fbc5d181eb0d3e1a74060815503ca05741988d0b0aaa2f6c88d8edd09ae174c157828b1f952e8e8978557174544be89483ef1a16155c2a48441066213b487d805503d61a5c0aa8245225e0b3c8ba4971973e25c416c914ca2eb07ac067809f225e156c62690ff17fa45cc5cfc20f043a2e7a8b9cacf201a45c6137892c9a73007c69c516f835e44c282ec58720b941362fb904c8d870b7c3614e418ac6390209cc5f5027141262fb90489c2b18ec70a4fff8bfa3ffa7f5c4fd1fd53f0629e8fc0941f13945074f4383e63d0a7b6c4c51ed945561a9912b869e4432894c331225213b6348868909da43248958672a2530cc422083ef21f61a443448697222a116c22c8675081e448602e8fed80623fb288fc21716e143fe8aa90ef85c643ba7f9c4f71fe543be16a89bca1bb0ee454450c98b0e41e2467c2e105c6233a829c0c50b2d11062209052a16f003c02e44418aae11048295023902a206c1ec880c930f03c40c3459fa1de35e2286c0311511141e6d384b3217111061f7816505a60a4487f82a100ba08ec348831107de00bc7e486971fca00b4018809d001e3c3c75b803f0d3e1a742209023216e061c6c680c917fa44a488f44418d220c447e483ef1e1e3adc83c8535007e1a5c22984471f3211040f484b32192167c887911f0a0e09d41339121130e04944554507980614342838bd103e62fac5d390dd17f5447e1a1914f1cee4532887c343133f443c13a8267133d1106787844117fa3f2e894911e88830fbc06080c91f960f2c1da8440a2db00bc89d516b80f211dc0c35169880e2c8a479c98f063223ca897cd6f2275449e65b8cc4a1ab44bc59b5095966e102460349a784ce09d44d343efa24e0fbc8b3916921f64594348833122c6425486a5169a24e0fbc8b29052a2cf162c06651658b1203328b1c3311b69454616c893692e3257c4b8903d1259451614882d0928b05b40b5894487df449c1f781eb0d3e4542894c26704ea0cfc47b831913252a2e04f80ca87df0cc43488689225241e419891270d221a2434b91150cea0fbc87d80cd1fba3f2c5c143ef8d221a2419891150cea0b4c8a283cb0aea15c41f7840f0686446c545829120f50fbe1989115228a0f2c2b880a10aea3f2c34886890cea449c34b916122363f7485383ef151545861698342a2bf13dc103515d8d2e0a74166515b8456435a88fd11f0685456618c833ea2af24c418c88dca2ab255416c8932a2a725541728896a2a303347d68fdd2151453e44f826f1121453648e826f1275452e1418dc0a2932ac45f2821916d9417e3488689053a417a829c6910d120a84829457789ea0ee42bb51478ab61a5c2c0897b159e0b9470f889e93bf145428989dea28b449c0665143891223a28a0c1311b8544fe492826f12cd44f63da82d90f4944ee27b8208a273105485c513798ae101c6275135952e2bbc2038ae8a267111c22a5131883242e2897cc07080e2ffa896c5a10b9944ae2ec8524a25319cc88ac5dd2229449e3488689048a0cc433985d90bba0a9c86ac2ad21a9441e1989106a24b342c888512385d204cc6e1512184ea099c0a688aaa23f0cfc88e826f11b60c6448f511d928e0c64475511ba23609d413387c6a2371ecc13787a2a2330bc488bc6f308b144562ec845aa227111c2295111956a300c1ba8bf8a21f24841378952a21b116c2288135088d442e34886890ce6174c6dd4acf959e25ea884c61f08b52dce013802516e5435622d81eb20d516f62de90d4a20b1fac3e6903f85b20d0a1f7c45307de12e2220c69f0d3a1a5c22984b9220a110481f51078d221a2433985d314ad) (ReplayFast.packedGroup 6 0xffc03a83b71a660e5468f846909962ebc8638c2d2122018c1a58c2700521ae437683d687ff342c0fa8f9707fe2ebc1cf8c29074230bc2a28f5f08de308e5198d191e4e0c8c18943ff9a1630ac1cf8c291f2e0ed41d48f47184e00a4275834703de06c459f801f186209ec52183a1185e018c1ff859317a2488437687090d720d8406a90c7086211a489643ff80c6342c615839f18523e5c1da83a91e8e309c01484eb068e07bc0d88b3f003e30c413d8a43074230bc5e8922104961bb437387090d721c4c1b080d5218e3dbc2188469041e0ffc2938c230c4616d2896c5b507fd3e5e6858c2b1e8e309c7cb839f1852347c5d7806300520d1c0f781b1167e007c618827b14860e846178bd12442092c37686e70a4e1ae438990c71ede11a410790e722ba184c6114f979a160e7c6148d1f175e018c014834703de06c459f801f186230ac13d8a43074230bc2c58bd12442092c37686e70d721c4c8638f6f08d2083c1c8915d1846184c8db4f479a1630c4615827b14860e7c61483b309e23614383800d2136348c29241b19a1630c491581b09a6701d41db839287af48845e841b19a162de4615827b14860e84617839f185206c4237860d1a46342c1d08c2f073e30a45bc81b108d211bc8968c2b04f6290c1eb91d88c1b162c1da83ca87af1a1c2c98f97079506c68968d0b18560e84617839f185218340d886870b260f2c1d983d7185a45fc7a343d787ae44320d8c60d1a160e7c61483a1185e44b425c81b1096e30ac873827b148648c469986a122ba3e5e1d9910c9a6715243478f968c1b0e846858c2f225a12e40d884b70a921a8c699868f0c1a19ca699cd0b073e30a41d08c2f148609ec8968c2b21ce12dc3519231185a0d2c7af8baf0a5e018c25c818903de0d4435085410cbe45741cb8c3507660edc00684dd0b42309c8f684eb07aa1c7c0578d330d962b0400d8084a46316d47a3522b9a1648ac618522f88de4572915cd0b073e30a41d08c2f148609ec61584f3225a149429185930b1648ac2a08545238a48b61058d830066345a915c58b0b2613cc1a885ed09ae47b4350863f096d44b668583a1084230ba4c0c24b1301152e26e85a10a9644b2914c3a91e95467e2f9919ea44f0a0c59d51ed8d46162c8f6522585ae39da911c27504f2213a910c24b1f35487e26883fc9ce3130c738521d899a149290dc3c91a3d4866735828e9dff168406e8efea42f05fc1f6847ea42b0c8c74c5213824a071a908c1d30625119e2458466a41f17dc14382d0a2db085410c8608a26f180422d505b8c82416a805d15f1b06166a802c27305c60d0a79cc55f0b053b9e23583f69d9344dc5a14d358b7a1bca13fc0e304fd2c1e34b916d059d29e629c839694eb099c5834a718d1e0c4a534d00b03c92996347844691ab0b8446a4a6185c22362529c4d30ab1291e265851e94830ce409b9005143b17cc1664a09850a0b224fece79036927be6dd859493033b240fc46f183de00940a38ee684f71bc413d8f3f148227f45158a09241e287419b833b0482294c17a891e8de309ec79f8a4113fa28ac504920f143a260453a851b0d2a0cdc346833b041e291c1208a53054e0bd453c86730ca2265a13dca09130228ac28d807f048e09ec10782a1148d09ee5048a1d130229d4515920f1f361b9c378871300fe146c0f081cf1ede29849088a6514d20ecc53889ef019602cc69a827a94e3282450e898114ea28ac9078f9b0dce1c4c28d8f6f14c248445328a6907661bc434f868d1f9a29c42ca857d1e7209ea908c981073e29d2504c33b066e3c9c532898114ea08e41cf89fc93034844515823b048a2874907898114820cf41488a46930327f418b851b066e073c0eb833906760bd44c082b3148e0a9450481b5031a23c279cc0af1e7229a2908c24314a5483e28d824b1439483630d8524a4170ba470f4b6d8ac640f259ac51505ba3f42583c2d503ee2db257ecb3515fa06445834a6f9a1629ba28cc0b30a31482626184c523f1481e06e840707c716841f1520582fe03da687cd0f044d480e7f580ab237148062528658a3ff07a404681baa3fb36ec2cd51fba2e635f28fcc4f106d547de14e8312a3eb0efc8f786e2a3e70b647fd51f1830a191c18951d586a247528f7c1d5077a12128f6c1090d4147ae1df83c10d2e47a60ed8446a3cf075424251e58c7612128f1c18302fe006271fc1851c7d478631f864309ad477e05083c4a3bb01e41cb51db89de17d426b51d99efe14928ebc43d081e11a47cc84d107ed475629c84d68e331c6439f51d3806201728e8c00f023d473e20c8da6a39b01c400c51cb889a017213fc5ab04fd472618f8e2e9dfb194426e854e81af035c06d8efca38f00bc02d51c5867217cc35051c38aa6135a7afc07b1ebd47061e4809f1a5646e601d91b8a37f147426b51bd8be218a2670cce1041946ee5dd8bc506ea2ab28dcc4fd06dd46de2658524a36b0034051820b1a5546c668f91b1072916d62dc85b50d4146ce2fa86a10b72111a8d8c0a31a2d46be6c284f1212200ec69551ad89e6082a8d5c6271bcd16b62d785ad0d4138461398e10a35304446ed51a78d4e34fa12bc09904ad469618f8196a347155c2cb45ed8bde17b426b45cf8d4617646e945518d4e15442f685cf0c5146861778526a33f0bb470f519d84f20d0a8cdc5571bd1)) (q (ReplayFast.packedGroup 6 0x2022931c63302e60d3c1a886790aae20342338cf70ffa337c3e05261899a14744f7525f8be60b2c6ee906ea4bb05d408881b8a4b716e41fb52598a9a160250ac31b0c5e285292bc1e71d65492e9018d169237246c173888e95130c6c6ba4227844e00c48bb809f24963a7c5448262a4970cec018805d22ee027c8c681eb1a220d3c8dc85e91bea0de417480771d9d3d6e3508475149d3cde33386610d4127860f289e1061a3d6c50e4b9385d62872113c031044e016a527c5b507f926d61368920935f379c2cd499d84da247a4ccc95304e22482113c031044e01724cacffb11c11b8e14182d08a1b0f242cb437989f217f4788422780623cdc2868b930dc6166c1e4836f09f23de409a8595018207ac1138f9f007e0d641a7837904ce265417189af1a2228bc35081690c56417c4cc8467133926be28d821302ca293a4cac549134a155c4da84a1135e0cdc4ca91cd86363baa4d7c13503d6344451786a102d226bc315846686f300c428686e30b360f241b784f91ef204d468580c103d63e7c1a7827b1a2228bc35081690c560de44a6846712a10de601f835906f13cde01f83591e6d417e28a837a972700fc1ac8b931e6f0de44cf490d8916128c24d890c9c7702841e480ce97271b8c82986a50d1a07ac018834f1726165c06083c91ef20dbc68581351a22132c5178e79072212f439e4b9382ca1a141a781eb0dc6414c2c880cf1dbe417c352803101420dbc2659235246e3de47d28e3b006207ac06780a11a163de409c906d1f4a152437182271fd63624225843d0bbe03dc1448f371726099c12188f318e13cde626833d249646248978f37196544be2538caca0bf07ac37190530b22033c1a78edf1f4a432a829c24520a51b8e6f38227a39a441c018805d05de417c351803100ba473437180c51fd6089c2268f7906e20ecc2658d0b0ab244bc801505f806201749298feb1402089c31485c11dea417a92ac4a50cb5453635186290bae114a113d1cd1fd60d648cf914d089a38dc113525389f217c4788525188d619228e6c6e30792472a511c4a1093625aa371d1cb014200c41a791d3089a07ac0aa8371019e132c27a91cd1a1638f4371839704f6288a927c475085d472e01891cb1ef12e4e8c48213172514362b4850ca49b14d429b86a0a49725ac7d48964a4933fec41851cd80264732820d0932081491e7bb84bca48309d4920524592920c6c4bf487d84e621f2921cd7909ae14ec68b5009865e06f24f0c2c5201120b6416889e921f243c7fd89e0939f1a142df49198a6a14ec70349039232240c18f89ce92330c6448c52339d3e426c68f825ea39b00c41a78019239a48ca416c273105949064138279113d461e2d883fc9fcf3f9c657487ba30e09d4139887a90ef21dc1398966a47f3a7c68f523d8542091a113c96f04de249a002c24b0a5e29fc0028226a0bf417c107821318a60a9c662505f972e2e6c153905ea4771a9c8fe523984ce09cc42a4ec19d8212fa91bd0af09791466268851890b309d4133827310b148d6050809b072948ce03586e2a463168c1404b7f84262dfa915c08b210d488616c883ea3db1a1c34b859a800f0bd4003822886e73fac2f48df51a6e0dca8ecc66b0ab144b604f8262a12302842b483c90dc540b604b8e029ec304cc2ce4d198bfa40b2611c4690b7914661178a9287bb0a9c14e8d368363009c272834b003613640f880630a5e1c8435e870b0d720f741af40219a160e7c6148c2b004201d403c827b148614640d88c228a33342c28c8c27073e30a4010807500f230ac13d8a43004e308e56086e703ca055475b46e7819205846ab45199a1630ac1cf8c29004201d403c800d04f6290c1d98f97079a0db45bc8519088a00940f280c9158118367cb8c268363342c0d88519184e0f5c5e845199a1630ac1cf8c29004201ec5d781b11f2e2de43068bd087ff107c30784508043342c1ff8b79036230ac1cf8c2917a20084560802507ae18346138f15175d00860d88d0b07fe2de45e882130afa0e7c61483511856008400c805b00ba04bc28c40219a162f445bc839f18520e8461790c7004200ac3068baf0a8a308c68f460d8426488412586e70e2629fa28ccbd106a209ec0608a2f1ebe0e4c7a38baf076635cc125892a87ff06c41cf8d0b18520d44615827b1f2e309c5e883d7158200bc1ff91c71f7a14640608a2e8a3304c47de43ff872e3d1c7b043d7803614620d8cd0b073e30a461583d716f20e846178c3103620ffc279860d001a01ec1048d170ddb162c83c460d9a1630c41cf8c2918560e84617827b14861bb468c860d2122348c863c54108de0e5a848d1b70a4e0f241ca46ed9a1630c40d883d716f20e7c6148c2b1f2e0e8461783ff09e60d4403f820904163d1c23484710dda1bcc8488d21240a0062848c35104f6290c84880c91a020792848cfdd1b86287422c4f97876646e268ccd191a160f5c5bc839f18520e846178c2b186213cc1a8827b1486081c7a3846f079a0ed41c683d50b261a842f685249e8f3d7c6fa83929a33342c1eb8b79006e0e7c6148c3109e609ec3768393072e15048db8f6d14391bb6685839f18520e846178c2b18620f5c5bc84f3148611bc1e683b507aa164c8e2852487ff0d440ea81db006601d4699846901ee00621ebcd0b03622cfc00f8c2b074230bc1cf8c2903de) (q (ReplayFast.packedGroup 6 0x41c36b86e096930d341a783530fae401c5b287f48f130d341a783530f1220945a684590de61f743fd8ecb200e2d245b2c375192d2d265b282df1d96401c5a4814b003a2da626d8fae969b1e244128401069a0d3c1a98b4d01f6116421886f30fba1fec16f86c31d96401c2858b490b460dd42e68c97116e1cea5a6cb65169a052a5b2c34f06a6049c09292a485470a8c41287890b822d245a6c2e70f6d2d261a783530c0e3b1c326c5e725490a8e2e082a3083e2d24326835106a60c7c7fd84a50cb20b94315862d08fa1e0a5a4c35106a61e7c18f84a50cb218ac316847d10391936326877096830d3c1a987b90de61f0a39bc34f06a61ebc37987a48c9b10cc172860688670d3c1a985e50bce4a3a151c2a30b82107c250927501f20cbc0de8a8f00fe19343c187550c5a196432b84330372073472d831b0eea39643bc464d81f20cbc0de807f151e49d432681b90e6e073440e876d2582396c18d87c9166739643f5464da4ea05e432692c88e6f0cbc0de807f151e49bc1a7835303720734172833f1d8e181c18d85e1088e1f943b38e591cb61f0a326c0f9151e0d341a88a5d086705e493a843306361f9a219c1690c9a05e40ea834d08ce32b41ea927b06361f82151c41f0546047421984a1065e2d3a2d4c8130de61f5a219c29d062e06f41a8835309422da45b28b41047216ac6848b32854717042008353084e10cc18b829905462d249468b691682038c32c862d0e6e16a25a4c34f06a20d4c750847d03a61a3c3158447059a48043cc878f0ee21e7c2f282df0c0d10ce1a7835106a64b4c5a58b49169a2d3c252928b1d4211f40e981d50d1e18ac3488447078e1e642198794a5a70d34969928d16b54b4e1a883531c7e0c6c18f8790a5a316ac68452cf869e0d44966c3cb07aa4b2e05083c6a593195c963c62f0c5a1f9a962c26f0b054b0e0408a4a9aa70e046a952c18c5a196295fc1d90d411cb61698a990e5a35c62f982ca9a13038c140c2f5050234246b852bd85aa1ee295dc179061d4ae61f78e06a56f1ebc1ad87aaa4230a0c16582c90d1e484295ac55f0aba2014959d27d0f914ac62a687b683f713ac0fd52af8d1e19ca956c5010b294aae03f80b4a5531bcc40b52a78bc21a3c30285c122c54a963ee86f310314a8e3ba8ecb0f714a862928594a53f0e0465051e9a3d20f1a8f2c35106a6479294ec5dd0cf14a6e1978eb8a4ab153492a528da5164a343d0529988a63d3c223529787de389a94ad27d07954a4e3d38e3f0f614a463ae86f30ecd33263b587610a1e1d8c008834d069e0f4c6648a8306b601642258766a51f1e3c3798798a51b123c40f4f6586a20d4c7b2528b894a12343cd52898456091a943c0811da54a161e68d50a507047421752818916391a93fc08116413bae18e8eeaa4fb15d41a7835101560f1a937c1d3039606e2813d02704e6099c3ad50278eb209b43d140178efe005c937845324ea045c93681d524f6409a937c49b19321134937527b869e0d442b483c6a4df0d3463a927924de189c628833d180149e6008805c9933116c1a78353099e04d422386870d2e045c0de85250f1b09142ca40178efe0d441a98017093a12243d08f650f350eae2b483be802f1dfc93c8757002e00541a6834f06a20d4c65a8c99194a0eac3ca8569078e023c0558b250f1a398a1d5c34f06a20d4c1ad83ab0f321bcc226878f0f3e44342f3868f0d0611f4230879aa4f3005c1a6834f06a20d4c6b9879509363264652835b07021e643cd844d08fa49de347910c802f126c1a78017023e49dc6b98795069a0d441a98ca51e9e114c22381d307023a843cd52778ee200441a6875700b2012493b8aeb080a2a5a93bc34d06a62ba2813c34d06a649dc81388010ffe12441ec8cb4a04f0d341a8835b204e204a93bc34d069e0d4c64c8c97080a2d4a93ac17b1d4149ce2538491103d49be1a6834f24d732f4575837519311dfe3bf8796a4cf1a441e3526384f21602838c34d06a21cf23bfd0710efe05ec40581790fc618cc0ea8169069a0d3c1a8873d0a92498c4088557101a119c3fe83c70ab615d42c0826f0f81498e18d9262a0e31dfc0bd880b02f21f8c0ea816920e202343b250718c6641c423387fca0e30d3c1a883c70aea15a43e08cf710191dfe936877f20e2499c93587e31ee249bc73a823f0cf149be2ec926f101d49ae750880b09163a84405863302e649b43bf926724ea41c493981c71c4649ac34483ef0cee1d9411f8095012e1f046fa87fca4eb0d3c1a98125024e4992939c63302e60d3c1a9868f0d22388c93581c70242049c2238808a4d70d3c1a88091078e0e043fe5267a4da1dfc408926b0fc60c6c933833ea4e30c6c81d4cdf8156337a937c27d05061b0c3e9526ba4da1dfc8ff926aa4db079c08b81b8a4d71d94933926b01f206e40e6834304da39643e0526b869e0d4c7d588090de640543e9526785c21eb2838ccf5037a06ec07c811703d21dfc3b290710fc6499c16982e505ae203c3e9926985062872933c34f06a63eac40484470d1e43d41a1826d0f81498e1a69266a0e33a84405834d20e2498c4089267891a31d2931d071037607a43b281bd022e1dfc6748ea11016498c2ec903b101d41c60dd81e90eca06f408b877f19d23a84405834f06a60c6c40892630b82176440782e520e23b1c932c7d30de6) (ReplayFast.packedGroup 6 0x192c200834f06a20d4c22c86f308c61e0c2a5879901ae02bc84886c9116e0d341a7835305be179c80386c30c0e142c1ba85a30b9a325c39d87151ded035e352834f06a61bcc32584011362049416f8747029607bc012801d079a1b0c80382df09860d1493d8569141e02440f086a10bc2484c30380d70b46136c2e6873b01a61aac0b7825293631f3c024875c8f33008c1d6834f06a6116437984630f06152c76587990eba0f3493e8cfb25451e663c48ecb0fae0d448488798916f1f5c3ccc7d1091639bc7238b411bf21f322a5c34f06a61164379854b0eee1dec3b9851505ba18223c1c4cf0a4a008c8d18463869e0d4c22c86f3075a008c3c483511afe22dc8f58463015e1e241a6834f06a20d4c3648a83007e1e643c1854b0f0a1df4287855d19aa333c23086828f331e241a88ecb0fae1f643cc87d08d931dec3e787ef024a0b7c2f38747200e3b2c0a5916d003a26c43648e4088c700441a6834f00b23324541877b0fee1fd43e787ef024a179c2ae8097038e118c3414a0f869e0d441a9868f0d2247a245bc02307aa0fbc96747db93a20d0a3cccccd0702384c20f8ccf038a408466847958c7a17748b143ad8f2a0eb40118ff1002a133c3cc84b5083e023c3ed86a50aae14943ff834d06a24a123ffc5690b291f6e1a6834f1afe0f545418cb302ca31343018cae8f33008c7f8834d06a6177408d842e8f2b0eb43b090050f510eb67f880230f120d341a985dd0ee2046c1f7842f090e1e443ed87990f2a1e4c1c0901706b607141d647db8f2207ac2f287f510020d6c82b87d71a2a00fc82f87b08f3305b41f7879908ce391c737867f20221ef471387de8f330fbc3c887ef07de1e4419886e90fc218f471391630f7e200c137850f1e711e461a7835125951e262578f648ee312d41a683530bba4a0a3a4c1e9011a2a2a326c5570ced178e1a783530bca19322a5c4d509a6133c1a783530bca179c3c086f30eed008e2a587fb0a962094011844b103217943db85c38a2a0b8c304454b8046112c08d80110b86079c2a585e30f5e1ed43d8862d0f521d2402d8d150f4a38e43d5927d05b2409c1a147498f521ebc2f281e70ee21ea43d785e50e921e9409982e90ef21eac80b81c108cd1de61a7835124fa42448588b07259d1d261a783510e911dc61a783511a2a1e943a4c68320ae156c96587aa8bc7008c225811b0bc6205c3fc86b710421d2419f8343063609cc13387eb0eda37e43e4474983ce00441a782d305aa1f6c8c1803f00b635cc402835b1bfe390410e87c90682027c18d8b328d6f144c13a92b50b05178e01184cf0d6e145429282e30312112c08d81430802178c1748609208a179c3ea45e386a6317c5a280dd0006182482286d10bc622da35bc2e30046079c08d9005067e1d8418d808d1d6a1f7a2e1c0230b861e4c3c5879f08961e6428a82e32089170e18f80230896170c3fc88170f6a1adc402927d0f92099c1a046b79ff60d0410e821b1bfd170e011844b023612942d287af0f523fec1a0913d05a604cc2e187591b8600fc2e287ab202237fc33f86030cb117161a7927d1ae6446a2e1cffb05a6004405791c900b6409c71a87b302ce15ac3d381cd1c4916961718ffa8a9712c493a44e18eda201404a92b285470c9474e40d9869a0d3c1a88c9280470d341a8835305461e24011818901b2152c71f84bd085e03e48d284e11039152e06c878900461294200831f1ff640ec3f5862f1da60c0c6e786591a8a020e0418f0089c30d3c1a984e102963eac09285a889c30b9c3d843e1863a37321d1c71b1ded07e61a783530fa21bcc3ff4171869e0d4c9484123869e0d4c0e39213024e4aa43ed40d98f12008c1518787094a06241a6835106a603643aa928701021de471f8783097a05b4834842e81b30d3c06c877d24fa35cc3ba877b0f0a157c85d40d9894a0d441a98d530f0638fc3bc831d1da6395477590df04460e7c3c28e6d1c0a1dd2011c78905460d341a980230f0e1dc408e842f090e12c43c1862d01b21df41c08e6f1c8e38343ba87790386384c3c281231bf21d52091d0050ee5036693e8787069e0d441a984590de61ddc2f386830ab60f1c04881d5039a02843aa80d9219e02da06cc07f2535008e1a7835300463fc440b86f30fb61fe46cf87b480471e24151834f06a6445c4e88401068a0d341a7835301b210bc24380231d9605343c7874d02420704093812309621f543eb84470c5a38346e485e10d060e140b886070c1213841f085c50d6d036607c811d029604943c74023868a008c0b880d9024a179c36190070e8e052c30381f301b6136c10c84e7004a007469786d10db6034c38f8a7f04a6158477740d9804605c42008345069a0d4c3c7874d023a10bc24384b10fae036406e801d020e1b4436b87150e7e0f847718ec7208a13942e2854b141e0e8a0b8c5a50b86181a06cc34f06a20d4c0a58fab024207043ea8e0d088e0e043e786970fa201241e380a10eb9008e1a683530046052c092878f023a2d62011c401068a0d341a980f9003a10bc01180d9020e1b4406981f9169205cc0b882530e9a1aac02187ce84a7179c36192310c0d07e61a2835106a638fc25887910e921e3c0b78fa70e8d008e243801d08020d441a98dc9169238fc258879108661e3c77786090d86484c3a3825309c2036c011821903f2))))) (q (q (q (ReplayFast.packedGroup 6 0x37c3f181b110220954406849506a60d4471f84b90656202c93e8e610ffa33341f783d0892b125473e87c0892b0cb41a983511c7e202c3a78e6f02521ff43c4876484ab008c06f87e30362204431e835306a238fc352832b0aae36d433b85c10972035c01180df0fc618f412a90630fa60f7e16c860684d70fbc2cc41b18046037c3f1864b03620d4c1a88e3f1016125425b83df063e09aa1efc02301be0f7c3f141b186a60d4471f880b092a192c1a68549096e1cf40d883df8f2e0ca43bf41b180fe05b418f819881bf037c01183df03621e5c1a78353065e1dfc23e84b68363035c21981b08bc7331c655839f165512261a783530de6008c22844338c5e2a220d8c0df069e0d4c0d886f31032008c408874d1b8e207a0d8c633062e037c1ef87a10866035c2f1802310221d3440f8dc710321a0c2ad8489100e1e4425b8c99036112262448e468e9b037c1ef87a100460d3c1a8835324ee3d42319c0df0fba035c285c2d9067d10ce1a883530c5618cc7a8881e87bf10cc18e816b21863b542a4807f07bd10ce06f80230a1618c406b85e3103e3f642ad8e47100e1e4418c84328c6312b425488108b8744443d4450b81be008c1a7835308f914161a6835109c3297463c4433802a062404783df0a92037c0b5908321861dba1efc02301be06241c2c4bf20e1037e06f83531eca121c1ef8433070a47940ea81c90046133c1a780cf221a14943438697259e11962ab8594886701fc72f43df81be0d4c67e80d70f1610cc2e18792870b037c1a98cfd01ae0e143ab90050f150e1618c801501be0d4c67e808f01ae0e1419f82e30eb10e161a6808106622c5217ec34d06a2329212ac0d700460d3c1a982fc82e309e413a875881bf095435280df0aae05c20fcc39f0ea505c606b8023069e0d4c88684510d2e1bcc2ca90750fad037e06f8254825b023c12340df8046122c0b98633069a0d447118e47070a07e493e909124f602440e380df0f821d941368e5b073e155c60240df8c6605cc23280df0d4a035c0118345069e0d4c6e383df0aae1144886845b0de617840a184e10e9a1f3c0b88b41254e14142858cfb0d7a010409641f98c661a9406b80230ffa371c0fc85e70aae1386341901d0ab64ab21dfc3d920510bf62f285e724c909c62ae855f03f249f45a0425585fa06c6011834f06a20d4c270876d0362203440d8dc7102a0f548f541b189c21db493e81b10c6649f406b834f06a20954341855b07aa0efa12ac5e50bce2d0467b81708363035c011834d069e0d441a9880b0f8a16a43b4809504e23ba42af8a4b0b021a0c1cf82550c6202e464981b1194513863b8928110361da413c8ee109c2160217ec2530eda0bf4940881b0f36375413a87b085fb094c3b6878705fa15742b187c685fb035c940881b0f8a16a4341826f06820bf4734479984de40fa2d4c34f06a617942f385a88f0f094c71047718cfe157440d817308cd1db606b80230ffa200c4008dc70c6607e42f3868305b240742bd834284a7008c1a7835302471e4434b910c81af008c1a7835106a6203c24d876d0ee2208495a80d70fd61e1c86f812281af1dc4011835106a638fc12984b701ad094e1a983511c7e20743b682531cea1e244028e6f04561f223c4c3ef0f211e1e3b8882100464ad43b6834f06a20d4c18d8123904a385440e863302461a0a3b8c34f0eda0d4c3b8881d06a23d44347802322191dc61a782531ae62014011880f093639bc72387c91bf21faa3b6c79f0f0e20740b687710eda094c011880f093606641f787911b7220147378e270f911e1e3b8876d0f3e008c407849b06a20d4c71f91e502d236c40cc47718eda094c011835106a601fc3b884b91c7e47946dc83ef06623e943c88ceb0aae0f2a3b8c023101e126c3b6825309a601fc1a683511eca3b0c40e85490aae208495a8f3307de16043c8826f100a1f247238e610fd51db63cf82530046203c24d834f06a6209425f80d71ae620146a9881d08fb49dc23e426981022c92129c76d04d2008c407849b04a61f243b88825069a0d441a9826d1cb647343f58e3f096e398a3b8c2530f921db4134826d036e20842ab8753869a3012134c76d04d21d4c12987c88ea70d341a88095016e0e7c5fd42698eda094c3e482690f69094e93e8253100911f61a88353090a3d5423e46b780460d3c1a9927689c30e7c7414129868a04a2129c76d012e1fe470887b48247178488640d79042008c407834d104a294c253854d197d008e06b86b70eda094c3c380230f12207427087990ee2201404b87530f9239f4091879e8ee3035c93e87c90ea7035c35b876d004613843cc863d062e1d4c1a28129104217746da44e18d6e035c40b84e10ee1205e06b86b70eda025c3b8c0d704a61e1c0118789103a0d3c1a9833f13a21bcc3b8881721ca1e7a3ccc0d700461dc46dc478387de44b2091c16d0245094e06b80230ff2133c35b876d04a61a942ab87b50a4a012c6f48cfb0f91094e06b86b70eda094c3fc844b102e208495a902d24c6160c27080b9016e0e7c1ba80d88d6f035c3da80d700461fe426786b70a4a2084364c6a50a97155c231c3ef0b29094e06b84cf00461fe43da85250d6e099c41082530f910eb61e68c4c81af0eb406b844b0046133c3d7852505c60d0c5088267102a1f0c129c6a52335035e1d680230f12) (ReplayFast.packedGroup 6 0x1e2c192874281af0b8417980d684a349f43d541b185c20b5c0d8927d04a2025c3d5425184a20b5c17081b10eba49f43e8835306a238fc3eb81c304a60e042458e0d18121f7419e832718fd094e6fc929484a3050c16b82e1036249f40e1835306a238fc16980230be6422c6c587b70f6218b423341b185a6008c0d885f304a6422c128425381220d3c1a88095012e09a43df425183620b4c12982510f46024493d80990f5509a686883c684a71f2c3b7809904d2201a128c1b105a6094c12887c70132200c134d0d10f21094e01185f301220d3c1a88ce50eb60d0404c83170ec6499c844425183860d4c1a88e3f04a21f142468e0d216a0e042a6833d0f7e16042ad879084a309bc106c55f24b106c61a887b9012a02643ae87d121221e443ec855b07de09bc2c0854d0fb904a62f982ce82471a1c33a40df86a20d4c3b48e3f0ebd035e6ec87a705061cb2011c123093606c409180df01ae008c26a834d06a20d4c09485df05fa12dc71f87ed0b8e32aa094c129041a0cc4011834f06a649dc6da420d83620bf42e0864b0362048c06f834d06a20d4c3368ca318de083458f840d01ba063400f83210e0a1b5c080814304a508360d8807f074906c6091849b036208341a983511c7e33f48f2863b098204a41988db50b82155c0eb86a501ae00542698251046a15ac6f486a10a02178430242518252155c3528015099e091c04783ef254108361a981b100460d3c23e41b18246035c01184d5069a0cb40d882710bbe12dc84e881e836304a4196927b03aa02441a78d7324fa094c09180df01ae008c26a8011002a134c267835304e2177c25b910d08a21784379820d036201fc04782690fda4b1c3af82350f76171c34180b7049a2f2a0d8d27d069a0d440d884610d063dd466085c70f9609445ca4271825249ec0ea840b04e21224248c63d065636d2244c129069e35cc93e80df00460d4c3af87bb08a21bcc1369104881749ec0ed8569098a037c06b834f06a617842f28d3d088e1f92138c0230b82035c06f834f06a6181c16c82e3081609c43e6440ba0361e92196c12901be035c011840b0fc2122425c84b70c7a0cb42e090630fa20f7e2f383de865b18f41968db48913035c091802309aa0d3424485df213a201a244c0df0fc204a4352863d064e1932205c0d704a604a406f83810b521f9c24487d70922102c3cd85050c7a1a9419386750b820f7a282c0d723e6207a205c0df08161f9a248c7d701be1f9c06b85a9004612e425b905504fa407416c82b70686084c3d8440b82f209a6194926c84a7008c22d412981be035c011834f06a20d4c09487e91c7e206c13490230de61f642f3840b04a61184341855b259d094e06b812302520d4c1a880df0fd238fc01182692046206c248834f0de61f64129834d194a0e9425b807f0c7a0cb482a827d0d860b643c28c4b02c63f3a205c34d069e0d441a991eb253e200a134c12906a60d4406f87e91c7e206c1a78269102a102c8f58ccb1005102e094835302460d4406f87e91c7e206c2488023069a32d465184b70702200c3c483d484d304a4129812306a60d4406f87e91c7e206c24880d7081617941a983511c7e206c2e388230c7a418c1df87d884a704a41a9835101be1fa471f881b0f3a048c2488023002a0d3425c85050f8e39bc4018253011e09a43b5450586a60d4471f881b24fa200c6a98ccd10464a5c1e841b1869a0d4c65a4129836204a406f8023069e0d4c88282718de611420d8c12901ae008c1a6835106a638fc0d882710a0a15ec25c9055052a14c22bdc50504e20d4c1a88e3f0246035c011834d21aa12e482a82930a630b645ed450584e20d4c1a88e3f004612da138c531024506c60948123036209c42828531893614261a68c008a0b0d34091835321aa0d4471f8023097210c4011811708a909c61a983511c7e048c01184d50bbe141431e825507b21f5c831879b097212a42844255869a0d4c5ff41b186a60d4471f81290246008c1a781b10c7a095428282710de6418c4098491097214261a683510a6109c613885088a6330746898c0a8a1304a406b91010f9d141626a8023064e048c1a683511e5a3dd411f8e7522961e3c24ac4a9180109560d8812904aa1524138858084ab0d34091835321aa18f4011834f04aa1f5419386730d0e111c0a987da84ab18f41a983511c7e0c9c83184b90cf106c6094812301ae008c26a834f06a6177c52992a50b8e1534610412982520d4c2f08023225504a606f835106a604a471f82750f4d04a60948331025209e435b826f0a0a0954091849b004612540d8425581ae04a406f8123093609bc13c864b068a0d441a9874d0c0a181c284857b0a060cf434182551916320c23085a70a621d4431a4255804613541a8835309723cb412a8c85191a39f423087c48e9b04a4137827900461d3424ac49509711d362e0812900460d3c1a986750d0e4432319c68f0ce914162be80d70a0a170430245058a9204a401183310cf212e413c826f092b095473e911a84ab037c3af87870f7504a606b812300460d441a98a53025238fc93984b7036215f43048323067a14120d8c34d197d04a626a80230bbe035c09180df069a1fb42e3854d198d048e01180df0fc606c44088255101a0d4c1a88e3f10161d3c1a7832b092a1f0473781290ffa048c3b244958046)) (q (ReplayFast.packedGroup 6 0x2e5c1ba8b8e84d31e1402687b2802f008c175801681bf037c3b982690ef507e61a8927d2122409a06fc0df0ec2011c3d440df809a01243ac4017802e037c0c5c7b30f0a0054008834d0fee01740268ac681bf005c011834f06a61bcc0c581f90252376493e80de84d3012c3aa41f983b649ec1a783530de6037e6d28015069e09a406f87730eb21ea495b81f881bf00541a782730ece1d543b180df0ec109a600a834d17b5062e00b834f06a61bcc008805d0316114c01186a70be600541a6835104d203342ed86290b1e400a134c023025209546ec418b802201741a78d7306a61bcc09081db1fba062c12ac2391c09062e0c587af0f5612243d4418b8022017400a90a704aa1dec3f787f30f7a1e4c19f814b0132062c7534255802a0d345ed837b009a053206fc04d01bd07e60248ac881bf0d6c564401783f2005c12a802305da04cc93490d30fbe1e4c18c80de84ab008c22780170fe20d3c1a986f30fe6467c6ec856b0be60bb459d813303ea09f419c801500220d340b0815d00b63b24702809f0c36014c4f08268802f008c8cf8dd924fa113c1768b3b026607d41a783530de60ce400a8011069a0954179816100b6027c17d8ec90c36014c14c85d903ca3d5400b863118a10bee00a834d069e1ff4404835b18910bce12a8023233e376417681331b8649f400a834d07590956011829b167507e601182ed069e0d4c37981f9002a008c1a68353089e408c62741f980460d441a98e3f0fd2037c18b831b0632208c2e7879c81bf005419f40d7802a0d341a98c4e80cf17ac1df4015802a008c06b844f06a6113417f840b069a0d3c1a8806703f2444412a850101be1e4405090a70ab6160c811879d1c7e37543f441f9802a133c29180d702aa019c01182ff08160b4c1a68bfd01be03043c8877919de1a5c2ad862903f216042c185130bb24ac20fcc0150f660b543ec40df85fe0d345fe801507a9019e17f834d17fa0f2c00ac2ff069a2ff41c2802301ae113c20583cd24fa00543b287c119f6012c3d64015870a008c06b840b079a49f493d80910752113417f834d069e0d4400a8bfb0ece1f0c72d8cfb073e00fc602858f2221005617f83410046035c227801509a60d341a7835106a6126c5fc8bfb17fe300421a83d9038e019c5d3823505e638fc06f84b70f8a396c2ab81f880cf019c29982fb04521aec1c5438581ae008c22782ff08160b4c1a6834f06820c5c1c2808d018a444430d84370f5a1e5c16a83190fa61f8c0999268886f008c06b844f086e12fc25c863b22c510de01180d7089e0bfc2058017093e14221c2c2ff06820c5c06b81eb0046113c20582d3002a134c1a6834f086e44447ee8a8b0c36163c123823521a612441c2443785fe0d0418b834f1ae6035c011844f06a611342058011069a00fc6c484370a02186c86a87fd1bfe202221bc0d700461a9c22784370a962e8a21bc02301ae113c17f840b069a300457e801681af0bfc2058011069a133c1a7805d01ae148c88840d781ae1dcc16a877708160d3c1a986f309a6133c26a87810022017417f834d086e012c3aa8d730efa0d6c5fc4437869a0bfc55a43b18be609c212ac25505ff0bfc20580d708c249f41698023067a0d441a982730ee61eac226844f012e4adc3d787ad1c721e942f983b10d0219fc21d843703820f64749929285ff008c17f840b08c249f406b87550eb21d8c226821d043637fc3b34461a04e0bfe20580d70046171417f837b089a11843d785058f5612265b687a288c30bfc6ec802301ae0dec8cf826725790dee3b982670ee90bfe2e2840b01ae135426984cf069e0d4c17f87730efa087410d82d506f61ddc1ad846085ff0b4c244802305fe381c7e486970d1236b4314829d16750bfe24485c5004611340f5844f013e0cec19e840b044608ac28287af0f561eb43d38dc70f62130471c87a5167604cc13e81e502d20bfa282c33d069a087411b8c768913008c26785231c0a07ac04f8489234e08fc0674489899e148c702833d0b1e08e411b834d19d62c5223ec7d91c722052230c6f30f0110367dd87ef24fa33ec3de440b881600443b0805b0f5209cc01180d70ef60b4c16a87cf167604cc14190d30fbe37543c9440b88161ea416a87ce8817008c2f9834f06a61bcc06b82d3099e1dec3f987a91676467c13e8dd9089e0a0c3f887df04d21fdc291827504e20d0418d87fa84d31f7c0118e05044609a43fd85d922c618ec6e387f484d30c6c1804253a1a2389a06bc269081615e412980d702860b4c01184cf069e0d4c15886f30be6114c2ed82e10a461cdc3d487a704e218a43db8689063618bc3c883411b16446c7288e0288170d3c1a982690de60ac4196825301ae050c17087b30e6e1ea43d38d73024e4adc6c58b6d0f46027c2b58fdf214e19f4340878b07620c64728432d828649e217ed1bd08a509c635190f884d30b5c17087a484a7094c170875900921ea2129c2530022050c02c834d099e0d3c134852322360b842e1426984a63764008814300b20b4c011834f06a60b5c17090270f4a1ea455b86f302524adc0ed927a84a700440a1805901ae0d3c93e82d705c2362c3d387370eb21ea404b835b00922adc19e8ad7065e1e2c0b58ea683631a4433a40d785ae0b843d2802303620b8416980d724d20a0c09081d306a60d4471f87b1210a) (q (ReplayFast.packedGroup 6 0xd54537841d0986189c22847bf86aa29bc20f89fa88530d542148a6e8f7b0d5453784c11f651eee1aa8a6f083e1eaa3dcc243055d1ede505801d13e11ed62658e1c891b123447447b394ce3e5450f47b18a1e144c47647af9202242a3d6c2e313851eae30d8dbe8dbb003402d435586aa131468589dc86ab1b7426284c106aa0e446858a668dbb0e6c3d586dd0b1e342c53b47ab873a1a7434585951a1609144ff46dd9a1629aa1aac355099613443a645eb8b42168c5368f8f14850d561aa8d0b14ee0e6c5334355898213146b0839306aa29dc1d089fe8b630ff42d886370ce90e061c083a48b5717ac74d87a1087616ac36e8f6e8f5311bc92747a78d4a3a2a3d2c31f063622123d1c6050ecd1e862f590288f3f05945ed479d855647da3cdc5d109ad1e5e35285570d7a16623c9c5a309ba194429785cd0e761b9406980068f23051c77f478f80722a1a3c5c1850c8e0c8c83043bfa0c60a0c29883be8f133c6c1cb85410ced1e1e055918c8f0b079c6d581b48f0302a400c477f866605ec259926c846708cc26b4379896205ec1bc43c39fd60f0c8dc435d9b320d723bec4f309e21dee01e80188ef3062c3b281868eef18ec33947758d2e1a243144773866a06f23b8c4f30a451dbe27a91928e1f13ac014824b06c21c3c7b74011802248ea3b6c01120cd1dae00892428ed30044930476780223a8a28cc0110a311d9600891e08ec700448ed4761802227ba3afc01123c51d7600889fc8eb700448fe47598022462a3abc0111cf11d560089172821300440844551802215422f6c0110bd91d4e00891a882ef00440bb47518022390a3a7c011237d1d3600891c28e9700447e5473780224502396c011217d1c76008910a8e0b004487446bd8022428235dc01120ed1ade0088a568d670044517467b80223672336c0111db519360088edc8c8b004474a463580223b7a318c0111d9d181e0088e52821f00440874605802235e22e7c0111d5d17160088e3c8b8700446ef45a9802236ea2d3c0111525167e0088d8e8af7004433d4563802235a22b0c0111acd152e0088d5c8a6300446804131802204c228bc01119fd14260088d028033004400c44d78022135a283c0db0a0b168c7a144d58d22166a269c1d7257d133e2af92c489130cac730447d85d649a2230c5b91dcd10e609b8a08886f0c9c8a544358022376a206c4190a0d102e1928fce87b707c438e428d8bee0a321ecc17521950efe34782d08043008458643ad84da0d0a1c5c16b1c650e1639a86b28707346422c437b82f612c4705437983ce04640dc435397a60bd45d44351802207ac1a880551db638f47444351802203346f2809d1c790d3e008859e869b48fc7e44345802247ea196c43d1c1d0bfe0508f0285f7183c30c86a085ef06bc179c071011d0bb601384eb04223f0a14cce0f06f2387a134c56b160d095e2f784fe84a3113c25b41f98ad207de35386270b35071e1878648831700443208645237d05c657e8b0a82df020405a40e190b2463a06fc48508fe18ec25f40d991ca3fec4b540d7827e17f45c1404590ee09e413a884680474904416401595aa0dd463b4011802a00440b880de802b004400a827501bd005606f801504a2008c008401581be0ea400a832d002215e41a684cf069e148c80787a8804715e488d4015802215e488d809f075200442bc801500460d341e5804524f20bbc6264045808a37943bd404581b20054011834d069e00fc54186271899005e1ba8c488023038400b804501ae037c0b7876b00461fdc2e288030022062c226847c802300445008017008a035c07080df02de0044267820b0ed6446c7e485c504723fe20b7c16f03f21d84008805b079a03620b7c0230022133c1058015069e35cc6e882670f7a1ee43df8e7706f6113471c87c281c3035c02280e104e61032070c011015e016c06b8023069a0d3c070862704e64442070c045002202bc02d8015069a2b1a06cc01500460d341a78a830c4e2b1a06bc0450022005c267820b0f661e9406b875901be1ea400a80d90ee6049472740d98f52008c22687af1c7207e43d540d79ba21e8c3d480d70ee6049400a814c81af0d3c6b987ab0ac6008c226903d0f5d01160088017099e082c011834f01ae113422780d90f661ea43d287af0f5a01146b98dd10a09011609585eb0f521d2c00a834506a20d4c3ac8e39008a01043d5927d24f61e8c04881d50936071c21d8439077e0ae415d80e109d60f6c3d88e3f090a47943d3862b0f6e0bdc0b78eef0d7235142b086bc81bf00541a140d981ae005c06c82ef0045036600884cf041600541a6825704222f6a06bc017002a0d341a780df01b2062c0fb8c490022133c1058dd104ae0bcc06b834f1ae60054011834d06ea314c30d82ed18ad095e00a834d16f907de00884cf041637443d487cf14ea1ef206cc0df0022005c267820b0046189c06c87a90fee37443de834f1ae61fbc00b87cf03ee0d345cb81f7043e095a06cc0230c4e187c0088017099e082c00a834d069e0d4c1348d731ba20a6417987730f561e943d18b6d0f5e11243d680d9202a0dd489342f3809a1dd40fb877685db00540118773256e1e9422487ad080e405206cc0230c4e0d3c0088017099e082c1a6829903de187c300834506a6036464b8c9b193e168410c84e709b61eac1c185168533) (ReplayFast.packedGroup 6 0x198e33186689797031c05f81e48ff307343fc8d14972b29ec2144b6985d61e6c3144b658676097c68b803315912d36019820a93cf00344f34b4980a60db25a2c4bf097a103c71f4995932a255a5a0c5f305d609c258bcb17104d2cce2b5833b0d4e17b42144b1785ae20fa585c2d7127d2b5e451903b12fd2b26309820a956f2c745938375152121be87b8018892f43c44374381892e0e0243cc64109ad070e73885f909ad05be0e1816e85fb0bf422d483990723fec43c49e38b6a10ba488c9111ff6278a549c4e51d212a263b290728cd319a42144a87968631442048c5694ff2d7454b837516a529ee2fd85f709ad29de09881e494e715042144a6f88921f32536c409197d29ae077842e94d31854312842894cf043431a4a638a9627ea52ec7c7055d295e0e781e101a122167ff84588dcf1b9c4424a5583ce06d234fc68d0d3e1652529cde1020d0da61b48458949f330c7ed8aec949743dc87e4a498d4e1e6c521c5ed0c5129060a9815b03c9005600a8c6c945f3eb47e24a2d82d63b5250fcd1f1aa128265048b16941f27ec505c68f04e128260598ada940307540e68753036927fe352871d0b290b1e0fa851b0d320b1c3eb84d693fb12f425f87652071037e06f84b893f717644fbc6a30ce527c60be81e493df082c3ab853103c9279e007875893cb112470749e183aa27760e681b893a31a3c3428628938706ac0d181e493631b146a184b68d8f0dd43634141828207924c0c1e71a2125462f68562929b07ac06749019aae22de0aa816103c9173e2e78314913b1e6c3ba488582aa079243bc75703c91956327865517ed0e663b2839890b30cdc14487b70031214e41082ce905b142422348258ebe1202411c1cf03c2033a410c6870d2e166240fc129059e13bc28f47218a521c8240ec67b0b31206e13689269033214c1338842902f387c8cf881589de14923bcc00f001a14743bc43998a820e62409c47909a520468cf852509de482a407c309048d20363b2848290170c3411a418b866e062c214480985220a8484f418183021fbe0be801882b315a483c415182a205643db87ef011e06743454807879234b2402c13701ed200e0e68e4890030ce409981e48ffb012c82f47fb86ae32f23fcc10d08691fde0f5809f03c91fd68ef917a8fe70e3432191e7078d1fc617490d28fdf1edc303808e8fdb10a402990dc8fd700dc01981e48fd307546af8cf10fcf15b41e247e589b634123f1cff324963faa3f0c19d03c91f7e5ad8b5908062d823eec07703c91f6e317831d24011e3e0c283150626347c8278e3e80a7014c3c7405780a6015a3b7c0530edd0bee02982fa8fb3014c82047d780a649323eac0531eb51f4e0298a4e8fa3014c92b47cf80a63cda3e6c05314d11f2e0298d228f93014c7ab47c780a648623e0c05314811efe02991028f7b014c8d947bb80a646420bbc05302ed1ede02990928b6b014c2da45ad80a616b23d9c05319c11eae0298dfc8e73014c8e246e180a63dfa362c0531a791a860298f588d33014c735469380a63aca077c05301dd1a2e0298d8c8c2f014c39c461380a6366a2f5c0531b4515ee029857a8b97014c309456380a6158a262c0530c2d130e0298d308983014c6a3445f80a63492216c0531a3510a602986a083cb014c0f24425866a05ec2598e84883b014c2da8fd686df25344a0928112a10d56029878f06dd07ee7b885de83b33ef416741d1805e386a029c05306aa3c3c537405380a60d5453786930982131453581d903f60f2c0e887c7065e1f220e8ca6b03b227fc0fd8a0b003e014c53d835514de3e742078a6d03a21cfc36b8f671a5e29540c487bc83a329ac0fd835514de07647ce840103a213141e5858f14e610740298a7b0bd6172c79d86011ef6292220eca6b098a0f2c0298a7b09b61374539858f14ed07ee0e88355085a29ba0f7c4cd0a45077e275871e80a710a402989ff14d6076636281d080a70d54537841f085207643d58425003e014a0ecc06500c61eca029c35514de3e8c2148a6d01ba07447cf8a630f56014c01487bf149229cc10b81ef06961ae437081fb05660a7452141d183b2077c0e8835514de107452441df83a20d5453787b7083a077c10d8a2c83bf117c34c81d90d161eec314920903a21f041aa8a6f083a077c26184c5113a226444b835b14c51f060e8835514de108420e87b7028e282a3ddc1df1f191ede1aa8a6f03a210744f841df83a207641aa8a6f084236a20e8c35514de130c26081d10f6e114a0e8c1d903be130c0e8816708a51ede08b84b888bf117c3dd8a728d3b0b8c482445f83b214044f381d103be059c4fb41e381ba0d240f78069130107660ec81e308be29cc152835514de1a4c3458f0f05420a9c3db8a7714aa19cc53d84d90ca20d5453784c1097a12dc0c4840f1f5e29b20ecc1e308be0a941aa8a6f0542091478781d103b206d453987b713fe29540c6835514de13047ce84bd083e103c3258a7b16d229b20f1c7c105220a8415382a50f96091411c868b0d2619cc1aa8a6f0d3a078c0ef81d103b21a6426084c51ac212f425b85471b6e103c2df80f70f851f2e15081d1054a07640da82a703c6032c51687c706aa29bc34e869303c6130411d8d1701c21f268b184bc8f8f0d5453784c103a207640da868b0d2627923e2c83510e91f0e3be84d68f83)))) (q (q (ReplayFast.packedGroup 6 0x41404683eb056e100420582d30896342c12282410472451c702829106220cfc48888cb132a1d844829157149e46ec76385e502561e4c15c491186b2232c3b08e3722ad232e4c6834304ce241428a901d208a2612082cd0b02091d86473831f12e504160fc83eb1f5a38c404d82b7013a043c3b081eb05fe3f74225836d15160334200814305a602bc15082910c6a035407b840f07da34cc082823b0e790416187833f11962adc53f91bb003e063408280631ed1232e4c689948ec30cbc52a42b79a1607e40af815703d60fac17f840b05a61d842cb91471dca1a7c465807f011a022405f8bcb097e090411c82a71c0a0a441888911221a25b407781f5030e11dc4e280d909c225c48ab89052376179c7b982b705ea252a4e2c913097e13844e2909515d6087c65e49c591e6263413391109223451c1888913097e11441ac843d074a0dfc270891101b226b66608dcb0fbd244648984bf131a26b448888f3166a39044e049ad980244d410f918892db42b4886896181de1712465c76103f2057c46584bf07d607e40f582ff0542091c68f873c91970cbc47f4761881607e41f5824508a2057c0ab81eb05fe317c8b28e311f5a2a2c60482910c6a03dc09c843d0bf21d32396c32f0e95102e17781f887d705940fcc1f905e10dbe81584bc83f3189c205836f11a61a9c1698de912b6102c30f86a71bd216548af91470d3e0dbc46981f907920b4c68582a105221d8433d8ca5135a031c05f808904723f04396831109c22a3c22983eb1c3a25b446589c512f22584723894a9c3b32fc3288cc0951f142421e803c935b091c7ea873c914b03bc3e9440b914a102a4b6c8c1067e223e18c888e881707e42a4836f11a60f2416982a104760a941228d0b05223eb4187895b05a6268c224840b135a23bc8ac894a88170b4c4b688cb08162716026898c92db0b4c4b649a3897e268c06c89ad11de228c6eb894a935b47347fd88de934725b419f834304ce23cc456901311f125b61a18267239a3fec478495b8942128c47c8e5311dd234e3aa90a686df189c1b748cb88160534454c125024e2712205c8cb118e234c5b688ac86df0dbc0fc8eb7018a0f24353840b0b2a1da4148856521361e6c68587610cf6329439e440b83f21624685840b114a1a9c75b8ef100ba142401882570e9a09ec3de440b8816229611d8e04881707e41b785890792342c2a985ed0d4e114c7bc8ef109fe1d34152840b0d2a1d9425e89e2881709ec534436f83f23adc06280c90d4e0cbc1b78595228e37a41238565081608d21b7c1f9018a0cbc1b78449054a23fa1b7c1f90b12185419790b701820314064803f07921a9c169908108a61a4c75c816902f6134c315823b1c0a0d0c452826706de22a42338b6d12d922a64ad8db3113122964528467135a36cc45448a5934636cc45248ff97462a3a0fcc1f90c4e38720fcc1f905a6189c47f498d867e0d0c3d78267131923fe353859b1d6e426c2b385971a160d1401f82451f4a27f447f4e6f9d6e1d941cb48ff995a3af425084a31cee23fa714cd851f9a38a236fc24b0dbd39ae14385a89cd3032406081e48c2707d428d86a7201613548f680110c2618a42d9906e8387070c21443278d4e1da214ac6a5064e18f467b8677052a17747b881850971398e18e90c29cc31a9433b4e5384ce0d0a724c56b22bd390e08487ca9c7b01e41c94e3990f20a3a711c40f08422012710cd690e7938762cb8e13848a0332708cc3f0ca2315a645c17b1915383623584b69c17042430d8cf69c0718f467b4dff8d2219da2a8c551141d37f608880189917075c2698179191537861108217153d377e08680188dc71b8c3244ddb81de0ff26ecc80100f219b26e6c3370301372685b811e8aa315442f78270913b15942b3889c9b7f07d41038dbb8a36184a6dccd651fd63b641b54db185c20b8c46249f180ba27c400c418180ba060445b4daf8916128c474430b861603c41474dad867214c400c81e501e20b426d4cfed08a5369616b89369b470a0c8254d9d8946126c47245f98bf213fa666c95f199a25da6cdc483090a103c6c9472d8e5a0064077867a9b3317b40c54d8f850a20126c6c44d2149362e6898ed51aff23b416c88dc9af345141674d6981ae11626b3c53102620bc26b0c4cd0bbd357e03b88b71d6d1e4600e87909abb046c39b4b87804e00945c34d57872a35426a9c33909ae29ec34c906e9a8f253475b4d3d85d634c635387691dca165431485650f3534be2fe813f059e0a4468c4d25873e31ba691c777097d346e08d83569a2724fc16c897e9a232fcc559821916dd342614b82a1059934167ee82a90542340e6e187272005340687f833e99ff13bc2ff4cfd83d61aea447c7a5111d33de352867299df416c6d7426b8d4a09aa4ecc9cb13b2391c4e94ceb8d321d3a672ca7b0599338653d8e2c99ab14dc3244cd199f23afc2234ccf94f60b424f1c5ad13c5332e2a384d69993073c0ee8166994b43ac25e4ca39b7a3b6264dc09d1933026c35d4c9780e20f1a43cc33708521306260887894ef1a3c64b49f1826227c2043c0bd018619340438a76992f151c53d4c8d9e1210ba645c7d70c9132163528594990734dc7074c7f8b6a364a231c6a508c5317e0e781e10195135634284d49817014c1b84c098fd608123d9cbcb0f6e061a334c6130f65) (ReplayFast.packedGroup 6 0x3d40e349c588a22714144869c97132e241078bec938b0c3c157841f13891a860c081830aa6161c2c7858d1f4a342c6f98dd10a3a1a846cc834513fa2714677c98d18e1271663888f11ee9258e0c0858f19dd060e0c181810486342c4b18727064607ac71d91b716da164c06081551a16149413d89c50dc12db65248d5092c7060428e86a70486342c197861112c61cf46a8858b0815258e0c082430d4e201c28e8d0b0e0e258c2c58d0092c7201c2cc8565149125664b1895916da2492459c2e105aa22ca0c1c1810486342c0828cef0792030468191b70305341625f84bd07ca112c8904183a0060e541c88eb703061b9e13d86e69a07060428e8cef0b160f241218d0b020a400c3838d0184f61f2a677c105199b342c6264a49a46a351c1ca4755989a486c80146a18a3a163c4118553246a1a844a68d731cde494c26146a19ec648d46a34181820a1a840c0808d0112414c3aa8ccd1492451c11c8d0b1eee0c44677872705361cda677c4bd19a324546284ccd820a34c4524c24503030414524875503023eb48a386a10626091c69880cd0792347c6858fdd0536340a524c181019a0f247ee8fad0d420414121823b1a163ddc18a830f1efa234c14e829b13a2370c39384bd11fd25b648a8acd17c6087c63048f991c20c7c4ab41818d420cdc08288f912da165c0608d3103021c9a4b6cdf91de20cdc11d896d14921c9c060818180aa060247cc6a1020a23e42868d0b0eaa091c68f900299371a9c31448f99bf23bc419b823b149203042c4896d0302015447c496d8476292406082430aa60cdc2f6896d00620602524c4d51f4a435a3aac3230d43326c3508089011a01fc3aa8105149243fc66582411a161a7422085e90029332e393898d1a2635fc7fa80f90e6d29263508c9b011a1d5408282410472342c7028c0f0bd229244c680151a0129265248c4398862f6410f8ac49937414c35049c58d6633e2350c755020a1a844e28a6793221c9a4e2c6a11fba041453389c50eaa1a844698c9b14f9330601284e71f85326e22d84591a163f74772869f020a29ac2f4844721ee104c75f8f09082a18d415782371c0a0984103800d09960e5c68246a1938a165c34f850d0eaa030435087270e5a055445b86b3097a38f4685873c98fb342c80146a18eaa2714350859701820324772869f0a1a04146858b7f02aa22dc3598e3d20052dfe75b90b700ba11643458fed0e973afc0c346a1a28e3b9434f832f0e96091c75b8fbd00ba3744018802d21561a845c190e0938b1d540828553048608ec70289c522ca3eb40668c5f1fba164468588d316fe303c3938a6783d638c45338166981f29ac5cec98d187d2dfe2f48c09040e07ac54ec45903861a3c6684a6b953a45224e2c23b1c0a090c2a48755138a29ac5bf898d1a2635fc86189a296ff3bc434e844188822dbc10b8bf2966b2ff4585c33d18e129ae0828a6b14fb263419f4a6b9a163bc45108a4991e22f6a47cc05d08b2116c01885f90e9a17d41f38fec91e323e44784a2196f62f641098c4293e731745bf8bde938b3bc41a2874b0b120174018802d08b2116c2fc90e10e9a17d45c1499183d6326c718498d932226324d1c93105b225224a5c27b0d6523fe6798b108eab04146988245138a16242a985490d4e04143aa88ff18be3f74121823b1a1617b45218e05085217042ed82ad0c5612fc6e1894b0bd2244c4d18d911802276619e8014929712fc489865713462764451894b11de375c4b549d993b22306170888f911e23024eccde1191d273658588a291ff27142c483c90aa6041411d8a491c0a3bc48e582568eab154c353832f0bda290c52487550bb6429c47f8d891f0e00bc27f49c58d4e041444e859a9377026c6af49a58aae09aa47cc267063e0c644cb48f184ce23c418d88f893230c7c18c894a931b3fdc477498985120c3a4c2c28b062125ce11d8de892db1a9c4b6858904ae21e24b6cfa520b60042205c9fd0816134a49ec6790eee12e2488c69503c923d63bc8bca919742ac006908e8a2f204c217440b88e612f21f5c09b013a006428b83f108a10bfe6778f26856f0c644e642958ebe006425e8a6a83f316a46654105820a1a942ab8807056e023417f86c903f20fac14a835b9b7a374214ac3eb0aae0a54280807f0d4a0b4c15387770cf212e4243844b067e102c1ad9157203a24f21adc34304ce1874822835b1c6e262230ec9911cbe23d21add04506b62692205c8cb13b10fae084861d1b690ade15b81050aae317c7d68fdd03f238c43fb809b05fe091c36482a50c4e28bc8db829504690bfe19881048573031413542b7820a05940fcc55705e205fe19885d908c6042467b41058af202bc0fc81eb081604148db83eb05fe244404680891ab204c415b858b0b2602fc11c82910a4a13c4277877d12da0ae4269817d02fe33e215cc15f0f9203dc28d8ec114fa27cc51882ed14410ade082840b03f224441f581eb05fe46dc6ac808d054214041698579015e37947468a5706a238a404f8c0912da091411c8291223e0c3c91b90af056e0ae466686090bce455a4b6c487122a485c489491187d6102c1508105236e07e40f580cd1c622a2c2c7809b0eaa48d41238d0b046a2d1439e48cb9fa218242f289ba8ec301dc11a42b995e22e741088c0e856f2fc463e8add17160bb45dc410583f2)) (q (ReplayFast.packedGroup 6 0xafe15e82bf1af1060623180f5050a18d4044853103b20a440c0840b0c2506060448531067203140c088528c270a4407a8463011214c404681d90672165c7728bcb059e03c48dc82830c25118e07a829108c636f444244638522076407a8ee508c63f7416791b91a160a5c364c2471a3e3882231cfbd08c5184e81a818688c703d40ec82911dca3adc3a8439192d20b9444d41d988c60e4407a83390aa6173c35381d9047e3814044853114f60b3c52186130b66031c05f874d0f82080c2e245cf8d4e161c675446381ea118c0ec80f5011214c42a98a7b0aae0ce41428287050617143a685a90406173c2c684f11539173e1b484fe8907161c2c684f31aa5060606180bd005e06040f241d981ea0764231c1eb0266154c53d855706724124174828505061d342d48e1f06a2080c2c884290c921d043368cfc83b303d42a98a7b0722118c0ec829d1935118e2a98a7b0672161c2c6858f0d3241b43a684f3059d07661c880f50aa629ec2ab8339050e0a0c3a685a903b216442318fdd059e13f454e446381ea3ef469441d981ea0e442a98a7b20da0764066441185c60b8446443eb95ba2fc410f8c8e872303d415e82bf0aa629ec6bc426b88b243dc379418181e217120bfcbb118921b7c5be410584962ec207ac0f50aae05fc231835b01ea155c082818102fe118c13587270722022406280bf02620fac39b439181ea155c082818102fe118c13591b706620fbc3938a67048e342c02a80c1102a14943628d410dce08d215cd15112d105fe07a855702fd071e0848183866227ea0c0c0f5020a06040e3808907220ae40c181310e6e269405f83eb8a4a04343be4183857206041c881c70112060c05f83e987d214921c8c0f50aae071c0c0851d04a90ae607a81c70aae0ae212ac24114c5071e0e38105132206040e38255236e3f7422c83911bce1d8c208439184aa071c0c091b722ce317c07a85570d4a201c08283eb085218ec1c8900287d711648db876284ab071c0c0916718be390c07a41c7830203d42ab8df31a1637440c1858b019203040e391b7102a1b1413d8255116e1d84198824684ab3adc5bf8235066a091a0e3c1090c36458a0c1c9a501e9060636480f581ea09540e381810ace060c29241c78302360c0c180f50112023403f810507d6071c39384831a2635fc25085cf018a1cdc665813101f20cdc5e581690329173e241810501ea02340c18d7f0e4e022403f85990d1a0d440078cfd017a1db46e68945131a362a241c10503061c9c0f580f5011206044b180c5017e26ec39b8131085a102e3be8524838f06046c1818301ea022408281c7018a02fc29284f107d204c401e8cfc87d313bc278845b08b2142422383e90ef9071e07a818107d6060c0468105223e342c8db852509e2071c6b983511ab242bc91b8cd0838f06040c1852509e203d468588210112023408284590a12111c5c18ebf19a1066e07881e4830703d404681810d4e14740cd833b1c0a15ac6e88183047e16648d6859d11ea2cca0cdc0f50302342c28e86a70112023403f810507d6201c0e3894d0906162c06380bf13d618443968879131a066c227840b097e244c52c419b8a3a1a9c3088879131a186c0cd8d00881710a405f80c70112023443c87651389066e34a89af0e0e1a54353840b0eca229448a841d08a610bc07c819b0b9d27ae07a8483017e031c0c0858b129a071c35383eb100e342c28e8089011a04144dd86110f961c1c12088790eca102c27088c1138b04c439b842d0f65230617087a5118122962248509114a111a4ddc51b042a083c4f549af8a3a1a9c8fc8d8506aa17c43bc84d28907253435383eb100e03d46858089011a447c2cc8e8d21360dbc24189151959258e6858910929b1a9c1f580f51a160234062911f0b321cb42d4894d04722614677494d81ea06040628d0b038e360c488cbfd041e2e42396c24101e9173e44082d711b9071e35381811b0603d4685851d011a041439682410b9e162c3088879173a1d543e58765038d1d5628d8a27042227b20e3c4bd122a071a350cbd9158a08445bd45cf81ea060411c82410e5a342c28e808d020a3a342e786a08e5b1a9c1f5818101ea342c28e808d020a031488f85990aca090411c84d7130a1a8661f8bfd082b23c44c643eb848a03d60c0841506b606046c180f5019a10548db858f0b26459c7ee8c5f020a149427884ef0dc242b4396845b08b22a74350844707d6091a396c1eb193238c2350c0f518be06040668593082a149427891b722ce3f741918a9c882b342c0c080f5019a0f2428e916718be1f2c38385930b1e1844469840b0e79071e5668be304222e020c1c22f1c0903d60c08df31ba2060c07a82471a16071c8db852509e235cc68f84150e4e07ac02a872d02aa2db439e8d41018224441b74415820a03d40c182471a161d521f5c4150612104c15741c7830203d46858df31ba2060c28e81c70b16091c353861110f20fac11a85431a01196e6d2889a87d7060c07a82470d4e201c68f8d0b001a3adc6c4844f17461cf20e3c6a7048e208c7d285990b52416c4dd90aa81eb060c0c08df31ba204142a485530b0e163c2c68d0b20da208c7d289630d421c9c4d7921d0a4a385c1a2894d06a2057427786e1149218ac11d80f5038e344c250865b131226320e3c9c5171103d6682844707d6) (q (ReplayFast.packedGroup 6 0x11641da85f91846091c6658d5f05fd17f61138de1160e0f1c2fe41239136017485b805f0c6a3ef429f80c9048626ec3938c4d00be2a741138eb714ce0f2c1e38a790c76116422d91151d7e12bc0918fec937734bc22c434d9f7a14fc75b805f13760d347e487270476400a652cca318992026137891e8bfb0f2c6a8453f8192089c85b8eb700be226c2fe82a705420a447de8635247a372c6a8873d149248f414882a119960f2c34b869107de14fc35b8809194a16fa524ce9f0795242e251890a8bfb032411390b700be226c2fe823b1f7a18d454e89191492189c2aa825704f62542524c2d3044e299c7d28d7d1b610e0e148838305e128ae2518cac81933adc02f889b17fa03245248da91b122fec02e8a2b1a0a41e41cb827b0d1611ec3e54a2b80be2ff40648a491b5236245fd805d113628ac34583cb071b3ef475b8de5216e0ed412b8e050a8a0e341238323065e061a702c05f1f7a0d3475b83970bda1e6c26b8e6f08ee06142df8f270a1936a602f8bfd1492030475b889b23a62a74121805d1d7614e453c8f070bda1764351863b0cea11a42578da89bf31a8c5214a499bf23adc02e8fbd005a29246c48bdb17f637843934a4980ba00b40188fbd1bf2017c5fe80c901823adc44d824304762a7475d853914f23c1c4648f770c761c9c513845914921a1c0e14df99bf236245fd8eb705420a447de8dcb247937e65fe8eb7113637e429c8f6314f20ed42fe8f070bda1a8c31d827b085117f614885fd05e137e68e9805f17fa030444d8a9d1d7537961d98f251f7d378646482c90a8a14325cac339172922e617082d5117137467568a1e9947328c7f74dcba46632ea6c4cd89180936ee2aa8a7b1b1523de47b827521f536c62ac8f0712b6132c4fe8cac9b4b126c6564d8b87de1f3a6c4c39f161135ce25981bc9abf0c1c794828e91eb08bc47a4d47852e0aa49024d418662283a69ec5f30c6134560f2825902512e263ac8b891389308e18b833e9373115469b8c230de5235646a89b9113d235617188d49a0b132c2914d03853a1b7a675c23705fd3226644888a934f269c89f4cd187de13fc53148098542091c40481790ec1332e1e583c719773d7c8f88f26994709bc48e82d7112124d63ba85730f35226644c82d71269326644a831b11452e8e137892e91673cd4291465b9166196a1f3c3e7129d2e464b5831f11c92e262e8877496ff183c30c8b6d8fae1562566cbdb16e2085c6014a9d87de436253ac1cf03691dae2e8876a94cf3c1c75d4a4988b62e0c8708b7e8f631ec448b851511d527b678482ae93d723ac4be8e63128d271630282628bfb017422c85fd1fc9246648c8e0707de15624ddd0b70a623ef48c0875893730b944bd49af9b62454a4d2cea90c89261e47b831f1366099c4be48f7a1f6099c47b4985998a102465e496399f220524a6cef3005e3bc404f826091eb07fc26b48c994f61d42452c5310591226e078805e90a71d4440cc5f70bf61d3477247f7839606d20c5c6a703151e46203879082ef079c0bb475593761d52320c64113091fce2b687f28fe30cec3fb45bb82661fc2185c5bb061520560fa8dba900f13ec21446f1803a1bc23b6c0f11ff11da613983428e5b1d342d484fe8e4b0bd428347079d7a128c25082e111dd1b9e05681e48d9348e4423826d124919364b58ed511c90f9e4cd8a7513710f26139881886b71b74047418180ba42dc0c3868a81eb10846e440f181ea06042f980f106b6022417586de86b7060407a835b01e23f745c9435b81ea06042f980f116760d6a0c0c0f5030203c41e4855314f6412a1e4c0f5030203c4364864c83030604122818101ea1b9c38383c901e21c941f344638b16164c26943e7867202242988bcb011a116422d84631a3205f48dc85c50de6080c1f382391a3a135a392c0f50e0e15ac75491c104d61912383c0f50302022429880f103b2165a373c181047a381404680f101ea1b242cb832308c7031c19c8459027e34647f5826b08c51b7e29882cc8d93060404480f101ea14c40ec4463a06a1eca1adcfe500b906060c0835b01ea118c2a98fdd01e20ba4672418188c603d40c080f10c9b3b94825446386b603341e48fdd1f5a03c407a833908c6155c2a991650b22090c11d8a7b061e0b4421491b90672116481a87bd0c91118e1ad80cd1a160f2407a8fdd01e2060477282d123720b3415086c886b70d6c231855301ea03c40b28ce088c70d6c07a818101e23b940b28e2c86b7060407880f51d6e01747de85311fca3b6477285f70e99060607880f503023f740eccca30a49060607a818106b60744408418181e203d40c081d1070506060c080f50b163aa402e4181a0da03c407a835b03a23b6429240f181ea0ce40ec81810be6118c326808d011202fc063853103ca03c42e28d3d0d4e162c3bc84288c9b118c0c081d901ea17cc19c8d3d0d4e1da42c584290d32135c2a1850d852e091a231c1810d4e076407a8e6b0b310afe392854e8303076407a8181057e1434772828303d6118c062829b1a29118e0f584631c62027404d82910d75118e099833908c6184e68482468a1b060407a8dbd1021118e0608e690d6601dc32689868817101465d42bf83020d4414280f4830306046b980f503b214341e48821057e102c7f58df5045a00ec318440b89e20b3c7ff813b06e1) (ReplayFast.packedGroup 6 0x23741598b8a96972d2c5b7cbf717ea193c5f84b4b8f4a392c41a4ad996de085455940dd847222e431586011e120a6c6e5833d0942138432c8d45096e100456c80dd00d22ed256ccc8116961e4456c4dcb980a301c64bc65117d5312e12081050d4e1ee430880f10a3a162c3e587651a92158c30d82391a96312c1578d2d192d352629f8d4e9a5b022c088811d079a0064229813d827a38a264bc58f097a3522625c07f020a03c42c5851d0b1e18442b1818b0c361a9c3e38f0905363b245ed83c90d9210bc6d08c55033638446688091109e228c02480b48f73041428e86a701e2312c2c382450f2e154c6cc85ed0b9e1e6c2618765192e372c3dc811d1a59372e45c865b096e44ba696c1ed097a0d347be8a79001a029403c8a6f94de421a64bc4f901e233444374c4b820a1a9c07885991a5a469c2ad8885189a35441bf8d8911323b8470b4bb1887a4292442c24111092a9e205865a910b2cd462647478436083c5538a9f0ca22aa2082c105110a1c9a0bfc06b192d04160bf8bdb048a2c446118bb108b23ffc0bf8a6b01e231341e68e9f17b620fc4268827107a08ec0828746976305fc078858f189613e45ed84591ffe08ec6a58bb119a220fc4268827107a092c3a34c4b848a05fa611c0b3158d21be427906510811d8e418884f1cc621020f1c07b1b9505fe078817f1dca165c6118bdb18aa078c8018c531622091c78a8763158d078e5358bdb079a116411c81e300e20ecc2848e2910de111a0f1c45b1a92438c2078c53158e2df47028bb118962d0c62784e7003a078a3b1c3d718910fa6924884e82ff0fa411b87630af214942788bdb16222b1c059817e8ec709041f4c0f107d2091c62685930b1611641e68e9f200615147af8f270ec6350a714c0a921990fa662680f1079a38a403883b707d138a6078845b079a46dc22c858b1a92103c292876309e247a20bfccd102fd3876418831f109d195e2508656802f314c00b8ac69c2f20f473688449c0b2b1c0128b7c9bdb01d40f24de58d3216b41574dd39d623ddc8ae49ed884212fa240c4bf09011bc620989ec81bb31cc5a38ad5170a0d2c06e86f09a93374c62a48e9928a23a46a488de928b251476a448d894a123216cc26d05b22472491c0f107922f6a05bc0b71d0602544914de181161d426e9cc510736312a6e4c7b7011d36c662a8c5107422c424dac54b22c5233e6be882687930f244da4391919e0e42417c2e105c620ba6d4c56b134936266c4820f04362a826c4cab5042a2dc24dac9b5108535f613688909acb04442bd4d5f84da24b2697c03b0ea133ae2b5876699a32f6c563821116f927366de88168ef745e48fc407d80fa1c143bd488f8ca23eba3d2c7a5111d22e645c89cc994b150c32442e7a3720b9a5efc0f107992c4e910884c937b0f1c1e64897878a02a470d44f996262f7a1b5c6e109ad0b9e7ff836b1aca13e416742df85be225a16dc2db05ce26f2462c82705ca213216fc93305be2552458c4f324590b7645882dd1189328653d82ca982b41bc6c1426583aa0992183c307030d304e3f58e1a97a7157c2c04ba9883e12fa5c4d0c10fde0c3a580c191160129ce4ab831b12810f061e0837091532634481851112090d361a68cac8fef1fdc592819115fd1fde0c9818d16b50f0667c876e829b156435487d68193074c3fb405d80ba030e685827a80bb032402e805f018603c47de807f0d1605a40a680f9033a0f0411c8ded0adb41f447b43c18192017402f814d0536030c15482ad048a1a2c0ce8dc90802031411c81a8829b342c0a641818782477c2b68a32829b0604064805f01860174345802d01e23ef40a686270c3604a41209079055e0c2c3e5414d94e6017c064808d0302017401880c501e23ef401f8245048208e46f687df11ee31c45ab8cb101fe269c22485db196619440a6833d18990536169861505d6053466888a8959323dc07f89a694ef36445ed41819a16060402f80c9018a3ef422c8fff0e4e31320c0c05f019202340c04a738192017c0628bfc83031164064805d0062017c0618fbd1d6e0bc481a8d19050606020d4cbed182a2f4c5d48793182506860d481a103c926b634b8a76915734d422a47dfa29e09d413388aa833703b40cd440b935a1f7c204840a94cf2bfc5af839f16a925364a68fc8945714fc1cb45cb9b122fea29ec53d0a82172c52349858d4618a2411c98516b914fe29e8a72873b425423490d4871b11a41fc434d96420e7465042ff83d23ad2091c739159103d619c85f30fad0326685805f0192226c07a85010a7e048c75b90b71f7a18d417f899f007e0df207ac0f5113614fc09180c91f7a01740168129069a0f2c1c687750ba21ada1c6c89b0192089c29f8fbd00be048c02e802d02523adc85b863505fe03d41a683cb04ae0f1c1c68e6919d61a6c3468247055618a21a6cc4d195e32c45cf83458afa3fba07ac89b0a7e017c09180c91d6e42dc7de863505fe01740168129044e2a74121823b069a34142ac85230bda188430d84cd01ea29e41e383cb068903d685b863b1eee374c33a828f01ea0aba1a2c823068a1f3c51588f6869b2a7409486350bfa299c1a645fd8bb21a8c2aa8a42869b31345cf8ca485ff1d6483c8b888247017401690b700be18d47de853f0192089c75b889b069a048c2fe8727189a400c39385270796)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fc0fd861101ba113c226851d047209041f883e70b16062c4c68beb06121d9468043099a9603c4364846d06110f9e06e83f1223e2e746774309931a03c424a830904da18746e3892884ab36240fd86a701ba03c412a87050aae154c2f6844f07ce31342c483cd17b629ac74f83c9002e2c441d98cf3184626c443744858eca1212382c25507f3163c62643e7848a0956382825503f6037428e920d089a113c1f3815b02a6043467587ad0552091c14d86910aca15a485e867b0f1e0fe23d6c3e701ba07ec08683f119d60aa428e920d136a18440c588f087cf03741f880dd10061eb469581fb089e1474906919f01e20cc41f384bf150d1eb60fd80dd100603c4227844d0a3a4834353919f194a1eb469583e684ab0954382c1fb0d4e1c1212ac0dd03f6467c078851d0472483412a82411a960fc4226844f07ce1eb40ad81530ffe09ec3db47ff81e203741f8808e8f5b20bc15743e787ce036441c86c900962ac2382cde903f603743538595124615a46c6801683f703741f881fa862b2bfc8b48b2a83f707ec18a91a30aae1a9438246f18de235fa15cc7ad05711ee68468daa8e0b03c43ff83cc862b03740fd87b9101e1c1418a80f110322c4c6898d7f0942020455b8b21079a38d41d989a3168a2c9240ccd89101f07ec18a80f114d62f6c5888c2307d11c1606e81fb0f7243fc38247b99032387a382c1fb062a03c453588e11086020458846f185c60b5447e46c58976102a24ac8311c9a210218ac24501ba07ec24a83150d4a07ec350c6bd0b290c5606e8dab03f601fc11c8241228e3b9418a8e1f145a303a34ecffb125d16c6297852d176d1256078808f00d601b434f8a4088272f6456280b3161d07ee06e81fb07e3320460541fb83f60aa4635858f01ba07ec08d921d0b260ab41f88db50cf21ddc34791cf1bce44321f8c0dd03f6043467589cd0a4a0fc40788413131a30fc6bf8b131a2638d44d144138d3a1a845ed43f181ba046c14d84f109de48748f88da7221907ee06e881703f50c264ce884083f731ac06e858b0b2603c40fd8309066203746648c6b0b260c8c4018dab07e10c2619183311992200c90e91b7089633fc21486490a4a13c415587a9137907ee06e8c6b03f6200c6958cc90b2603c429284ef09e21b8418487b9055e358432f8413092a2c4c16c8d5e892b0cf456c44139b1235fc24a82b8861303746648c6b0b26163c29286e10c5613bc0fd88031a5636ac8db858b08960c2415785c10bba104c40782310d3a35fc4c692011a250c2618486f10f8e004c0cd8235048e0a746d0842e86131b143238f81053a425a0fdcc6b01ba200c6648dab0b2607ec198832306120fc629284ef09e21b8467c8241046e1144886847507e201f2184c1fb06460cc463580dd100633246d5921d236e162c2c9844b19fe10a4324852509e20aac3d48241046e01f438283ed1a8d07ee63580dd199236ac90e85930612149427784f10dc21ee415781fb1ac2197c31d8c6b01ba200c695858f236e164c078910d0b62004c11a812c8f73443478486470b790c2606e88031a5636ac18482af241a17742098bdb187e1ee4118880f826203dc3be47b98d422632184c0dd199231ac2c585931bca112c67f8429100634ac2c791b7101e091c18487b8901f31ac8db80dd1992112c2c585931bca33fc214880f100603c479e83cd0f8e0f1c3238d4e901f163c2c5859301e23be4006800f011e203c3e34ca58a9619ca029c05303ca0d5405280188e3b1a9438e859898d703746528c4d18d6302c0788d89162649fc6bf4c0b865e302a652c0dd00fe091412082390f2e31ac88f8d4b173a32044788a2d8d3a26346bf8d13145a268a34ec69d15b32b6410d820f153d320608b8a6e973b435c188829b1b5523c65ed8b9d0d4323c43504c6b9c3e17dc277874d1041319653d8e1e98c72554499895723e62382625c231061e07543be4c0b822e1e12537c08b0fbb04c46cb407380e61f723c8c60309b61e42462ca4f156e0e84935482f87f63b223eac82f1189166e21f87d4820b177469d40dd820a1a9c06e8c0b0aa6290c35380f1113a1e6c2ed8a6f0b35302e06e810517171a9c0788b4fa0861652537c25714de0f325a5c3b703c929be1b18452928b3194635865318c522be17082d5115d23a6427831b10811ee67a287c68e8f0c24652448da3e212da07acb4f028e2b7206ec10501ba04a40ed83390a3a072c0e98fff18161a9c2f98d7101e20a1c3a785a901ea14fc4de859881bb09ec28080f1091a364406e8747046e352c6c48b171afa1d86024837c8e8f037418b834081bb041407887b90b1614742c786110ac6123445c8d9101ba062c3e5861b0d4e091c2a1874f1bca03e44a28f270ec208d403988e9023a196c2e58747093a2c5c6be804902922bac09081a703c923a60f688e8928b3a7c69591af19d6076c3de811508a523a63b08235001a01cc537448d81ba0414078851d0f72162c2c787cb0eca18442b1861b0d4e12341978bdb055208dc6a590030a7e1d3c2da8ec9212e1b22246c0dd020a14743dc858b0b1e1f2c308856303161a9c12385430e9e3794246811119d63c9c801448d867e33444c640dd848204146258d910d4e1ee42c7861101e214742c587cb0eca352403f85630316186c06e82af1a5a27b445c8b4b0e8e26344a2848d11d2) (ReplayFast.packedGroup 6 0x31da6bcc34715252bd657a821f04262a8a6b2ccc518622f143c98cc29ac32bb4572839f1521351e25b8f551ea610f46cd4d3d9bee2d3412f4d2d868e324a693c6971a2d05be0b79082999309b4664483b894220ea5c6c2030c611c16250870495fb2b7c1088b8c882f105c07b47ef861e08c43f7482984ce20a242bc26710ad201e103915f19f2201a06cc2d3054a036243fc83f108e213c4268b131ee5063e0c78afc90cf21fc8e6886689ff10a427f87649a030b1c67040d9881603622bdc10b0af52a2e5458bf6998317b464d4047808e1e9262fc4b121c110767bb830f03aa10724a8c55512a129e684390b91a4e29e25bfcb7f1e61312e2aa866714852c6e1088b1a800b084c00249b1896a26c260dcd1f1ba52a760788a9c96d30bac69e49238ae2248a2dcc5370b710bfe04682fe852b072414a45ab825616aa4f8c33713e11ece06387b286bb0d1c1ae4b1b8afa3302580c1eb1bb128862f98b688f3f1e7c888478980e21e22220c44114412ae6351901e891f123c4bb418f951a087c0c78b01163521a64348ab88c3b18746f68a78983313342fb906e981b10d45f0c6051a2d2f7675481fd0d2e1d421a9c35317d92f5e5f08bd9174a2f749688bcc8af707d428d857a8d371a1c34d4bad952a45fc2d34ba191220b9449648698442306a41ac83510d20c6441d4b6d9e1e05325a5cd0b029926f62f48cdf13792d263208b890406135a554c357029921f6911887d12f92a2e5eb8c19175a4b44606414d8aee05324ebd0bd078d275612f8263047e29ba4ddc781078924661168aa88a23275428889d68aef059402e414d9f8e05321aaca5f169105361228ba1029a18941aa861518be2db21aacba118be0d545a5814d0c2a15da0a6c355029a055c5d082451a022ff20a6c24506aa2d2c8888459088624645d0911118be1164221814c92332e8462f8355169615de5fe91110aaa33fc1e5857707661f3c7ba43559742384c1aa86270a4e0d56121824512322e841aa8c5f0c2a18945b6491986aa15542f68ba104761fac62f83cb01423ed41528d8b06d323dc251881886ab090c1228ba1123207ac1b48b4b151634b47d681eb18be3f7452f8f3506a92466122836912322e845a582f111a623dc4dd8015156e06341528a7e93773fac4dd4919848a2e843a48b4b0a920b4c7d68c4b123233fc00a4c4b9c4e08ac72b4919920a240c2878ed086d30cc41b48ba1169624640f58c4b048a34b60af8a7f002a3eb446c8ab7031a23da625cc4b174124661b48ba116960bc441c8919048a00547d691ff2036264a48ccba1047624621b4ccff17423fac1b48157048a34060f58c5f1f5a42a21b4c55505e229ec6808089018e02fc6b38dad241e0da42cf4d019fba35e267fc23b161d33ce68c8db897433f1c5d0436da31a029c055836c99df0c6c4a34ba196960f545fe823b19de038257acaf504222e82677cdf507a62c3c5414417882e3c32504ca0917d9334605f8eba96a323bc46fc8df0327128486f418f831e064c5a84aa9886a0972407c213043e2aa20b8c3eb151a05c410f880e9993020446d4c81a58624b2635c8ed010221325ffcbff180e100c6004b6ba456023a1a7c34f091121c65b5827304ea21c2625c919047e2a2a611cdf51ebe337a202cc01080a2ffa5a5c23b1695303e4bf91951145302e0cf91d0976f3cbc79a91d521b20f1a5cec08b00312dc60fa851b1ac92dae421827912a52d2e5a5891913fb267c8b0499391ee0c644fe911d04ce264a4fec2751011203679a8f0713fa20323f5cdf50ed91b9e3f582c10dcd2d2e1698a871696210c8ce8952969709cc508887084ef240c4c6922304ee20d2596c21916e12c3e6fa91b90b4e45f412e4a8787aa2ff2537c1d5039a06d2516c25f0b4e097434b8691086a03a487649cd886a345a3d7cf7704620e5a15bc7af063e0ada4decfeb040a457c01983c6936b0c3c0e98c4a8f0302943c049b182321dca0d8c6890361258e0cd87c68c671a1c31949299db20bc2491c3630bf123f65198b4a91e312fc7aa88d982be29520cfc1a7033e07922dcc6610b724942446c4ef0f9d20e619c8dba905f236418f888c90331fdc63a480f96d6063459647ff92c608223e2c7a5131a011e02680470f891eb67bb85bd06220c3c2dc900081e703cc8b54785810202ea34dc68f0d2e1a6c0e1461d8a724772303c2e900b9154653c84b9069905de0fe8176892b0a0c6d1868f062105de09981771b2d09560fa851b0356068c3f5818a83f7181c6cb418b8356068c3ec410d94de1e1206ec0dd0486062a06ec61d01ba0fc4086825503f61a9c2a8898d0316154c521844f1752125463a878f894e1c1625188ee8c3b03c406e83f1021a09540fd86a7064615440c585531486113c5d48d9d180231d45758e1d048a02cc592446d913a040a0e3caef193e0dd4662418b83f634c4086c10d048a07ec353810d0b0e154c6cc80dd0b1e155c1f88255089e12fc4c680f1092a44bc4278341164202cc573410d838e07ec30d80dd089e14741f889b5021a162c25f8744821b07ec30d851d136a03741f88255038e1844227818b092a1874154810d0ece11b230ec61b089e113466487cb0eca496c362446d848e12fc236449581e22394423896b1c6a250a236cf270e790f9e13688da861325044ab8e5511c1071e0fd81c704aa)) (q (ReplayFast.packedGroup 6 0xdb42ba84d919be088c11e823f045e08ac0c0847b22861f2c4c6801506110e960f580f3019603c41e580a106fe022408c83570e6e10b42e28a4102d2054c07c807f08820e94288c1ef1a0a1f0a1d2c3a5097e202c6a04441933e11021d2c4a907720d9c1d289511a810e961d2878f0ada30021d2cb910c990c1e404894681e70e9406080f302660ce41bf811903d611440af8d370d66200418387e2895344444d388f7095249aa1d2c37f03d603cc8c1811908a20a6c69b40f3874a03cc060815501e20f2c3aa85108b0725544a989330f3224821d2c0f300aa055406080f107961d54102811906ae0dfc2c1894b0a4e12e44868959074a1fea4accc6117c6084c5c04755867637d474f86b31ebe26f22c1c11901e60d5c060827b06cb055402a80f10a4e0dfc08c8dcd0d6612e448683650de22b3c4d185830ff50d9648684b918a103ce1bf80f101e61d540f583cb019608e46fa83650a2123e61bf89908fe3027467e40f381e203cc87f8c63067e0d0c1f789711c4e267a079c11906fe07ac83580f10796032c6868451026a149c47c833b0fe237d474f8575047a08fc117822b0bd226f40c0801501e62634739910c91f304641bf81eb20d6343413d836583d6032c044807f02320dfc8358d0d01f2114409a80f10796149c5e5816919fa0d942b691108a2343fc88742b98a4e144415c89a717c9160e28791711ba9110649089530682157c5e9858311f215242808d40876b0ed422044d3878e110603c844109a5202e3358c4a8ebf25644a743a791f20d021d2d0ff0a2a144c16a89c686ff0bbc1bf407780ee134c2a1880a86ff0a9c08c80f11552366411c824102320d5c0ab837f0fe203c429382d303d60e9c0f28bcb0c6a32bc19f83a5131222a21d3c68d0d2a19cc51a84bf17aa2a121d2c2d3067e0a446ca8a9c86ff05947d682391d1a03c41e58df5023211441ab852705a60d0c03f81d703aa05a40b2811903d603c405789a717aa23dc0ca83a7074a0dfc17489bd027a2a642e2875f080e03bc25c8cb48a2314448ba498783d6261c04f863524063bc486282c8930f3bcc02a86b313be082c2f484cd09f6261c22349df9de604640f58d371002066c58083c28a23277c2884987823207ac3598dda900334d469b47b781e2149a3d9c6650cbe134a3c3c61b0a4d110623d839682bf3ffc8cf84508233057c220805503d604640468741865e1d7226cc36d184511060af808d1afd057e0f5844102be0ce409987b709b2015405e80c50032066c11c81650d530b3469382c889b3046c26c45178d0e1a3c7c98e7289b3448c0afc441047211040af894d00aa1d0404481eb017a27c40628d0b18e20314078899317f90d565558abc852b0a5466284dd19850a5626c84db198d057e220808902be3572130c0f1002e2f6c3c381a997aa31420afc4410472342c3a080f1029a057c13081eb1ab60a9c200899f052206a2130c441047203c41e5815f1bea27f20afc44f0896110404481311a1607ac078852702be295c1aa415f81e2113c685814d02be0b4c22080890e8204c40f58239054e2004148827b01e20f2c6fa80bf03ca0a542f48261137a081c8af800f099613ec3d98181072e1aa428b429583ca03c41e58df50a4e100414a8b1b1aca144c4c3834296370f2c6fa8b1a852b03c458d8295131a42b41b38bab9a3a2eaa58dcdc1153b264c1a1480181e2149c0a680af17d6005463c85e910012a665cd8cc515de2c6c5e447b38cf2370425787b2900331dc56a8b8516362ed21aace8d06aa2a0a3a0c241088303c422081db1b32200404e809b021e370c050866d0182027c0ea8d0b0bd608ec4c48bfd132631c22f5ca1f048d11064008d9903d603c42258e3102ba055422080cf0bd60ce43598a9d1532342c3a082ae953b20e425e45eb83d6033c2208e31089603c42f58a998bba0f2c79a8f11176d17ae0f584411b3238c440080551b9a05540ae8d0b055e323454e827b0d66258c33384bc888338c40aa88011b3207ac123844106721acc1838ce1045e1ed2220c801048e088c0f580cf1b3203c42278e310a4e01546e681551a1636b42ea85dd053a1aa454c85eb0882271445490bd1806089c66545eb9de63bc42f586b3045e19226d6c801048e07ac0678d991c6201546e6815502ba342c6468dad129612f26d6c0f107de12bc1e58f5f078e089c2e54c8d991a0aba164c2c9059a13ec6f74801848635fc6d681eb1b76200431a8155067239a46858745052e388a6ddcd7f1b5a05543f88055040a03c422785271b32342c6dd80c117fa31346578cb1173e15f45674dbb9afe36b46dccd0b04f622da6d6c24303a6046c7d682ab03ae075435980551a160cc425e829500f21cf23a0c741085d36660b28d7e9b1b11c471e4d7f83d6032e07880cb01992a664c68d7e8f6b2a643da8ce49aff0cfc4d18d131caa1bc2183c3391002066c1834bd5894623da183c077060d032e84c80ca9757190426b4b898b8a3f7251ac337145222a451a418194be02840c088fd078d2a1619b8a5911522a123a0cf0b1f0207ac1f687410cd92afe05e87b713e12abe2e280ca861f0c3c0ea81d31a3a2e245a4803c90c3179c43046e783b603dc3c0418f97e2307c60e8bd50f262eaa0b8c18f02e10b4629886e705a12aae5558ab3157e1e4c5574063978e018c5944d659aca) (ReplayFast.packedGroup 6 0x3b9419f831713fe21fc6d1886e8603100489b409981e20264095c84f0d4a1a8204cc0f1013221342f28ee5228e192c1928595076a209c1f9884502560b4c5898e2d1b4609f442088e906023bbc1a08223049a37d441e43f381e2165c1d483cc82570fa4095886e813303c43538de9107a16542b488450132156c7008842864b03c42ad884f228e0c941f98830864b21342f286830c5e2104095c179109a418c192883f16260c4c095901887e703c442685e50ad6159c2ad8ee51ff61a0c1698b130c5e40c483743ed81e240ca1dac0f1028615e4353884d0faa3eac8228ec71b66007426d86c71dc50e0e006837f80ba015402d43678c460b062c9852684d72f7c1e5404d9a1609ec026858f169505c6007805a8283155c0a640ad805602b2026ce19054e091402640d999be0f1c0ea81cd03b6299433440bf885e4432026c2a5169616442c485531a16013417482ef02c6055c05f85e9079a26f41db88fd0c3a1f2426984770d363ff205fc04d05de0ba468582a51696155c16983cd1d3e0a8414880bf201203641f4834312b620641f340d982e20d0c57a8273107502fe1e68e9f02ae058c2a985890aae0b4c2a4848711fa23c4225840f017e29bc3e883c706b20364437834304da249c71b891c81b303641e4827310ce218428a860881b32ad45968c02817f3a7c25e8b45240a1e041e38359017e1d8c4c6834319922c5205fc0d9079202fc48287fd106903661f98d11120a1ff415b404d854a2d2c2c885890aa601342ab80d905d6185453483cd137a0ed4150823b052237d43d78c09100e07b4237900881b32d2c02680d90b2216242a9855705e22e541608459206a09ac3de874d0c92080c860801881b308ec3f1404d854a2d2c2a985890b22155c16980d9065e275480480c9079a05041758a6904760a44026845306ca12da026d2bb089201344378343119e0f2449c8e4e809b0d0c1e482731052215c0268db282830bc41bf8b9514f6483c37140d9854a342c5a585530b1216442ab83f507060bac30a8a69054208ec148825f079a07b40a084531226248c3a685b501b2102c91c8c008283154c2c485910aae10bc4f18449083a1d34396864907760d9c1f6847902810fd616983cd097a3a7c1bf86151a860a841fa8415162a02fc66483e887eb2fac3e28ab487e71d8c41a8d1086ff0bc422c8b9506cb248c3b2430f90d6219424b8874858717a44de859b088d07ae04081948137026c046832f145d035e14a8cc719522d7c6198bc7069214cc39240bf95fa087c1098a9e813702fc1508d0b01360a4402a82f1247a32ec0f580d70e7902fe04480c7017e0a8402a82f11ace2f2c148823903d634643f186f3061e03bc3a5409b80aa0bc404d82910fd63eb43b68e9f0aea23d44d2880507e60fd426c409b813e031c11c8fc91c0e0b0c348809a81af035c7f58d1886a33fac679409b813618120ddc687139d03a60f481bb022203a2164cb1d19260e7c64e42bd860622f20f5c05508b1066632986551841060660e8651183d04e634c8747085104d60c68b2882330d1c01386ae819f092c0148d0e80ef348c25c405580ee045c02a81d700ee033c0468a54819f0cbc03b40878a4e341486488b30bda1f3a02ac077019e021c067815d019e01540f5874100ed033e0678077011a0332067c0cf011a01da079d055091903a631a819e81a31a243488672819f01dc07890991f6903066438bec817b1dbc1b8409d891e23b204dc2bd03fa25842df407780ee10b413d407780ee0dfc0f580c10136027c6b780d106a21f0411c894c8137027404d80bd116e05a408c835702aa01dc5fe807f00aa07ac0788bd511ee2afc4c981988137030408c809d06ae05740aa8055089a01dc1bf81eb01e23e940678a5f013603cc0c08d0520f248d43e580e91aa218ec40640f38ebe126c5fe8b57164232b447b84bf031a0cc463840e9897215443a2409d80ee0dfc0f580cd01a2022404e40c180ee0dfc0f580c1013e35bc068835102aa066c11c809f01a21aa44a640c181820dfc03b80f10a4e03a409a409d813a1aea074c08903d604c407480bd0cda03cc0cd82c91de103a6044813103d61cdc74680f306a2302407482c8826b03c408c837f026a055403b8451130e057c06080bd0b060d5c1b241358182022403b837f03d61fc406840c1818223e40aa80f10a4e01dc1bf811908a2261c07940c181e201dc1bf811903d6114409a842d11f2261c7d2815f14be030409c84bf05721e3c656413986a204e40788527189a2b3c5fe8fe707de17e42cf442d82320d5a0c0c0f316d23bc2079c9f3173e304410b8b748183089c1ab8bfc80ef04641ab827b01e203cc1e581810182055422680770d66136203bc0f101e60f2c0c0815503d6297c08c8357018203140ae844d0d661efc25c890d085a183c30c84410556174412386b700ed110630c860f0fae15845bf85710cba0bea216c40b134e30020c0c11906ae09ec07883cb03d6032c0c08261847237d20c0c0f1079602840f5837f0196022439b842d02a614440c080f101e60f2c050837f03d6032c04481190e6e2904156829b0552091411c89d113ee0c447aa8261133e0e9615b834084c303cc1bf811906ae03c41e5844d095209847078d88830303c407983cb01420dfc0f580cb011204641ab87371482054c22683a51bea))) (q (q (ReplayFast.packedGroup 6 0x1a9c02e91391a1a19ec06e88b1066e382492f409780ba0904152829b0472091403f808f1e7a0bcc78b823100d601b420c8df706e6081470d913b037634dc8a389ff078e0dbc3ea8097174209b405b40978822025c741821b01690dbe02e836f1b3625b453e44199a1a037219cc24b02a10cde4d686de8497092c0d78337066227b219bc24b0842092c0d782ad0d1a091403b42b380aa108408f424b883208e46868f3f055a146c34a83370d1a0cec15282a90cea0acc5138a51148a286451d865304960bd44cb42b38472146c19b8339088e28e45128a1714520acc17a8653136d111e11c851b0a860acc223824b067a286a2a1c33d147d111e19c833b0942262a20cca31054a0aa4526833d14b1104e4a28c471882193c62243cf881e116a074ca2f1f5a3f7407440ad822e02b211fc36d1d5902b6227844d02f2079c02a83291d6a36dc0dc80f307f604c43e883cf183638fc25b863d1cea39f411f80ad13ee187c40143cf83ce0ca46db8eb502621f442278179037203cc0548858860332e4663840716bd0a3603f80ba826b04d45af420185c20b8c45f41bb850e30620d8c65103c104b62a18fe90ac61d9409c8ce4822b04b407082ad145a08ac116823901ca0a9414d85191942008c02e82a901f206c408887530ece1e8c00c86970d2216fc0dd8a6b022a45fa0ddc14b151e24e20d8c05d04ee2b142098b7b04220fa2096c0e1055a28b4115823901ca0a9414d851919423a7c02e82a90e4e045413b8ad907a6282458b411581c20ab415281110ece15cc291877481cb0ab415482a5021604b411d81a701c20a6c0d882010ece039408a90b9045e474411681bb09ae0a342789112851b0a94085812d055a0aa411d8679141e438a100c12d054a0ab407082a9053606c408a908723a2017485c81bb0402069c318811f01ce039419d85e904b2111c180412d854a0ab407082a9053606c408a908723a2017485c81bb025a080607082ad04760d5c2cf88711bea28b458784f3079d06ee31b828d037619cc11d8b64822b0a6c15481150ece2734322823b045e080433c8ca509ae10640dd41b18c0a06c4898907a8b0739fc39445719886087410d8ade8adb168450145618bb21a8c49e415b8b1a130c37085ed0a49054e02a815b02a637222adc5270aa336f406e4533805e0dfa26dc375142512a62f98984881b342c06e43cd845a0a3447a438588d23d7a1b5c211049624821b0cd0b18690c86303820485fb03c45a5407980f224020f8cc07038e07c47f58b0f047608e40e381f119663e5c2f141f1901e2bea0f0cd7705ea1bac381832083bb28ac00987d283af18e4722418b811a062a085c10b096a075a085c33501aa4a74000810a83af000406a810b9a82116a06ac2450aae342c0858773055a0352085c5571a1600040a68555096a476433382fc81a3034464240cb89e2443201ec10b1f61000601e824500021e1c06541a78d0e4aba065c03d066a034404680010196069c070877104bd069e01e808d1a16000454340cb847200f601e8335096a438201ec001066a032c0de81cf007a0ed404381a701a2149c351877113f61a3c31e805f02e246849058a5c807b0cd406580c914de000401e81e71b2e36dc76286270efa148201ec001220e00f20e7c1d714e900f619a80cb019235cc00081dd0b7a00f429084ef226500f619a8d7303ba16f40648a6f037a00043b8803d0eba073c04389fb0d1e444a0eecd0b00020cd40ee8a9509e617645318141055d077619a81bd019229bc000803d0eba073c0d382af03ba24a429041dd8c4e0aba0d3c6650cbe17643dd40cb9a16000419a82ad0222045c06a81a703ba034429181ef0a4e13c42068453064a3adc06583d5137617aa0eec1170002148c0f78527220e021c2f7840d03ba444a06ac3351a9a33a40d8823b1a2e01747da805b87aa03845fe40298cca197c2d6836a800303c400083cd0aae0cd438e40018952155c0788579066a192c1d4856909b612d41ab855103aa07340f08a6f01560294054807f0472304c00c805b0f4e035406e83bb0a660edc15382910a4a33dc37384df08c210c41b08029180a2e9c6b68ab517a2301c5fd871703e23bf45b985a300020d2403483848053141438b856100522b8c1088b8e8a0b2bb41088b9886c30d845e38c05193a1c3c5cc43618e2e156c2b080291926327c6368bbb184e0d2426e82f50a0900a61b0802700522a822b0c7110e1a1bbc39a854f09ba32ac5cd86f51791156e6038beb1dfa2ad45fc873116e61ab41b04551866a12a42b484db0a66155c3528d550a4a46dc27883c714b6353c12345338aae382a288c5ff07ee363a26dc5690aae1a946aa83350cee1dcc2a5878909e227841e344a9855a155c19a867919ee10ac08482a5022e123a24bc1d502ea1df2247c0f11b7a123602f80dc88f3057402e4441818a1eaa216c0e5179510764e88670882b0ed48bb440b80aa0f521fac16d1b890fce2d180db14a5033602e80cc845314bc11443b580aa0172192c5f11059033e27580ce860307b43e6412b8d1237fa04cc0f101322e2c426409981e2180404c88270256165435287d5067e0fa418b88e919ce09f414186c3107d04ae0789042813303c409588470132112c424412b8c0203c47728301064a0b4c5898e2d05062104219812a864b0c0407884010c02) (ReplayFast.packedGroup 6 0x9cc43641b1993a2eec0d88b1c86a30bf4419826710610bf613983e683ef2c840c68c70839f011467586c8828305d423b921f19e101f60c6801f01b6168c17a8d6b020d01361408ca88007000c17e804c8007342c12280cd00063864573400387b60a8414882a7054a00fc68584d5048a08ec0a681410aa60324517804d00fa1f8c66781cf0ad2000a0e7ca6f1bee0d440018bb10cf5000e0de8189003a07dc178814314aa3d5420080030da61b345908bfd1e562efa03ec03f145e013495d8a6f1bee03240e781bd17fa0f2454190c90b1a056c313921d078a1a3c2dc8dbd03b248bc64580f700fa0bc226ac2a10476342c01f82910af605340a080f1009a1354313852518e2160c2cdc17d1369135607882a10522135463883110b07263402588348af7342c0a680f1009a0a8411d8d0b052205042bd82b718e115ee05b83c917f9077623490e703b90f6e68582a507b62d7c17e82a5009a342c5ab45218af23f1a24dc4691f6d0f6e24d82a507b6342c57f449b9a160a945ab82a50a422d7424d8577152e2cdc1eb836f16a5148624d82a105220a942bb862723562a5c5a98527166e15e46de80b3165e078c1768b3089370f6c15285491a16299a1edcd0b09360a9c15283550af60a84148858304722cfc598852f0f26100417a85a30ca2137400387310e763bf42e485790c022eb429084df07b63e0c59c8b6304ea1eb4404458389360a9c15283550af60a441598b3f0472168c32884dd16aa2cc438b82f5000e0f6c398873b1e9a3bf2003c6e501a6168c003449b8936160c1ab82a516ad126e15382a506aa166c11c858306ae15ec2cf82a5054e15ec2c182390b36126c1ab835509ba09ec598852f05ea0dbc0778b5316b23e0c26f84e51ed6462224dc35706aa167c24d8b5a8b3f1e4c598459b8b060d5c1528291167d160e2bd82a7054a0d5411c8583054a0a446858b3e8b0710043c98d0b16610afe26e82bf0b99077e1a381de8af70a941508d0b168d15be0e08e868ac70bac094442d801e0dfa08fc32d0029039e073811e856710b41cd82b31a1632f2249c0db0b463e2a159c42d073e3c3c593827b195e124c5ae81af0046039c1594543896a12cc2de4493885a0e7c593824118ee124c629833d1805124e1538c7704722f146628281052230c2140c0db0b460a02216cd0b194d0fd61fa84bf0972116c7a786a30cc61dda1fac41f1752199432f8f4f0851039e073842d1e7904be24983f4807b04bc01e4321805e0c8212dc25b11950e3e052838e82fb05f44c4451f869234b228dc20b099a2f84102424b834a092c3f044e18b563b5a16cc2e305b10cee19d8d1488bf34743d74181899a0602223c4f10ef510ae0c2864721ad106e2eb919887930f24078899e81d302340744419926e3f444b4418f8d36063a209c05508230174853440396da202a066c05501990ff674f84fd1d5903be789846909a234cc1fe8da101dd0dce2a5845e86df0ecc135436593ce0dfa19bc05d00aa0f2402e8055238e05c419b43559a162d8219bcceb10e10b361da840b00bd09fe0138f1f06bd03962c780e484ef128448541f586ca070a0ebd05d0a3e223479a419983ea146c78b8033006e270a0c7c5ed08b106062fa8a88822b34dc1638ffe81cb342c65640c183b60b345a6409796de06640c040478ade075a011c0970472091412082ad04620a9414d8023022a0bdc023818f01ca09dc19b80c0831f011c1208239054a0a6c01182f7022a08c402e8bd9156209fc3e24047848208e4152829b00460bdc08a8231055a025c12280470182063c13f82f38f4a0b844c6427f848209141568231054a0a6c01181152252069c36f8421210d063e17b811505622f3c5fa8bf70b4613741798401031e1734894873b22de034c13f8bee85e70174915811f23a210e45b48a9502a1063e5fb8bf509ba2f3c2d184010b9a1cec069827f17de45bc20d82f28183039443e4047848208e4152829b00460bdc08a8231055a025c12280470be61b7c84380c101c2382483c87748183192c210818e808f192c1208239054a0a6c01182f7022a08c402e809711aa0d540608277131a22a40238aba8183025c152829b00460d5412082390462017415682450182054475280e086ab2a545238ca085ef34745a49210822b022c5b888a480470a6c152823100ba0ab404b8239048a090408a82f701ca038401180b704ee21f419b835515c2086c58b804910e10d561aa836f15ba324410d854d1fdd0dbe3278d0d18f10d562158355162e09e47f7435584362b5219bc413085630fa17bc245055a090411c809704620a9414d811505ee44a42108b6a85ef017417b88b917b22ac45f48ba517ce2f343c98401023e039c4c487c485ef017417b87ef17560c4400789b513a21c9c6f5815085ef063c21582f722de2a2c19b8bd70842196a19bcc97066d063e0c7840116d5063e02e8355031e19543e28bf485e7017404782f3210e1384200898d008e0d5208ac2a504620ab404b8245048206bc5b8811d1a9a0d5c08a836f0826196c253818117e10dbe45c8bda866f305c2018c0508563072118c24b022e054a0a8cab317b22fcc5fb82210c0625ec717884c816f1fbc0538582812f0a9404b824b02a2346c06e857b02a5025e04b82a500ba342c5b880dc812f0a9414d8239048a0ab404b8d3105e6)) (q (ReplayFast.packedGroup 6 0x6c40308431071a0fdc00984d1072d0186272834704fe0d7c030870b0e420e5a074c43d0b5902c600580410ca2000c1538d0b052a0084002857707b60a8415280b1031a007c13d835d1ebe03a41ce435d9a16000c058800b07b6063413d80210aee0a842e580e98afa02cc10f809903c603a447542118e623bf2058c00b0082000c1538d0b052a00142d183db004207cc15282d30162102418a8b25070a2c7c1a4852d04221c8c39a8efd0afa2c22108c4e509ce2c741968b02816319442d1801d01b607cc1f984930b9a1fdc0a2873b01a628140588b23070a2c7c1a4852d0e3e138c27382ba81631c542d181f306960f8c77b845d1ebe2c7c296871f09ce3b5a020c003054e01046858cc68083342c02082a7180d010605886270f6e02c43138d0b0a02010401082a705a636f41ae821117350d76305884c816301042bb82a70162342c65981f106ba3d7400181e286bb02c42bb82a71a1607c4659800b00060a8415280f106ba15f413d809b0c4a03a4475911d063e3d244be435d854e02c42bb8d0b1966071c1b782b28163342c020802100060a9c0588cc5043e15f40f1c099109502c6153802101e2331410f857d12a5010601082a70166342c5958d0b00160084002857705420a4415382390082189c058804b1b7a149c2928d4b0b362f2417a899c8163010431382390a4e36f46a583c88083342c1538cc50472342c00583db0042007400280db03e615dc15380b10082071c6598bc906de32ac1a4859f00d23a3a058c02100060a9c68582950472002c0028bc901620f245878c9e816314bc17a857d043e02c4509872b0dca1ab42cf82251e9609341d7411f908203c44a3400b85420a9c0058d0b18f5002e15080210016342c08f8d2518e2078c63b836f07ad078e0058d0b00060a8408f8d25052201fc3138dbd03c6091a160c2c100ed086610c87e4823f342c00182a118f1002e68582a1000631e415083db000a168c0058d0b00420dac8d58189162a189c26e801d01b607cc08f8dbd0a4e137c5c380f10472023c03080710b62147c6c3411f9ed6002e685836b031215dc00183db05420a9c152800b0802102463a827b023e01dc31284bf01361a941ea411f854231c2005c2a10aee0014010835d06c231c4150852f09ba0dbc005811f18dd002e29782a118ee137400285a307b6008400e80db03e613ac637834900d210645c2832d1c1e002c639843107450d7626e85a303e60054638839b18ee31b401384e506ba0ea4135439b8a5e0d821b5c2a106d6342c638436b86d614bc26e839b1a1613741b5852f0446136c00285a307b6008400e80db03e60a8463b84eb18de0d240348419170a002c36c84e50fc631b2275c2a118ee008400281f317d6087c2be836f1af231b226dc5770542342c1cd8015023e0dbc637411f8542342c2bb801518ee00142d183db0042007406d81f3069201a420c8b85023e383c0058c7308621c6c2038ef688330d240348e9687430ecc6ac439b9a1600142d1802103e60a845f586270a4a36f426f84f1170a31b41a386bf098d0dae26e83db00420074002836b07e6193c1cd82a1074208e47878b1887433c3c5dc439b85420d821b5c2a108020d5c1b0cb1504722ed2010c5770542342c56a836b1a160f6c0028577054e0a940108aef1a161944556879305ea0a042008409226a16ac572849b15d500861b58d0b07b615dc1508291054e0a941b08aef09ba0e6c01083a115d50e6e11c8a8c86c3342c2bb82a715de0dac685857700060f6c11c8a911a720d84574436b9a1615dc0018aec86c30e146b042ed85ea16aa010c0050aee0f6c57584090f2608e4556401f803e06341f940058aee0a440028d0b15810016685800505220a9c1b0800307b60a846158367004210042048407185e09ec61680771ed61b840008e0c80430a440028d0b08320dac8d586270a4e36f42bc8bd1184e342c1cd829100422de411c82ed175d106668582a1052230921b5c2911a1630ac5e88291054e0d841cd865106d6012402582a100060014280836709b613cc27586730c7a09ac74f8d7d05a60bbc174826d009602bc13584191d3e455448f831906a113ae15382a100060d9c26d84f304da24bc74f826a89b7149465282ef1145131e01384eb04223e221b5c39b000a0a4468586270a4e36f45bc802104722ebc6a5836b17a10e6e14880031a1630ca002c29100060e6c2da839b1e1e0a4461882910aee2b0414882a706c2131c32884dd073616e41ed8bd10afa16846168021081e15f410f827b047203bc5d787170a9e1cc439986e50db61ac40028b79065a136c61345a18ca2101c2d08d39057e2c342978239175d131e1cd829105423c3c612439b85220a841cd8d0b18490e6e14882a706c2000c1cd86530ca230ea1cdc5b905220f6c0018577054e0d842de8d0b1582342c6198d0b0b7e10241cd8021185208e45e88baf0afa14bc77e82bf0e621ccc26386e50db61ac40028a8116f20dd430645bf9a1630ba2decc39187a2b0c26e801d13f230dc7d08c308b730a446858c2a8b6b3c3c61945ad881e0e3400991d68b571c047dc459f85ea01a411443d798da0f5c5f5400b81b607cc37f800b140a009c15885e918d9160e5038450874310241f3864f07e60e84586457b991e33743288cda89ab168c6f843e7803e007454843c5929e) (q (ReplayFast.packedGroup 6 0x7e13583b906de107c21e844306c6007400f8fd300420bec32f8485096d008620f8695222a3d4a00fc41f06de10f413583b90886007406f83bb1dea01541ea89810d2a3c747a9866b082a03748d5869e803b1ecc7aa40098cbe199440a400789e63052002c5a90ad6306472440039a16010401083db000a002c012801d063a3ee437b8713000e002400182a5026a007c11c80f12356189c6028bc7152a32742638b98803b001c0048003003a342c030401d86b2018c00180070012342c602800b008200943298cbf04f60f6c010801d000a036c2bb82a1054e0a9431385251b7a09ac04d8e9f0086050c0ab816302020d446db86d1092e034c46c807d1f71010e1e79118804b342c02180070012010400583db0042007400280db03e615dc0018c0500d202140268239004a148c3b88b29195213c428280b300ca046464e40858006001c602806904f60024020800b000a0f6c1508291054a062409a801f04722f1c0448281195214f41ca845f1bea264a034c043000e0024020800b0042001400183db054a03c400f804d04722ca40598875000220da021c0070012010400583db0042007400280db03e6000c1528d0b1f8e03c400f804d047200945948ca90692019460280b3010a1b2c36786ab0daa010c08040639a16001c0018cb080c346ac64e404d85da2f1a012cd0b04f6002415082911ebe01ec68f8cbb246613cc3b28f6c803f062409a8239011e2f1c038804c800f002429080410016001400f852f000e084200fcd0b07b60014010804109ba002c328801d0b46036c0128061031a007c2d5840105f2018c0a181010da21b4c36b80d30e6a1cfc502854f0b9214ac2f3868280c70024313845a80c3002415282a707b600140058041004213743288239235609ec00e806901b60b4c5928b1d00c606241f98401062a018458f852d016204040a280c90e62153a064c3470b4607cc069871f03be281427482ba8163137478286d280c7002411c800b0082194426e80050b460f6c010801d01b607cc00182a105220a9c8d580630802103c00f85cd16462c7439d834b004e1c5435583e308ba0e1c7af8b1e80c7189c1608d511ba232ea012c27b07b60014010801d00160104034865109ba2f0c0128b051a720e7c00f8bc1177a100423484b900c3002431382a105220a940648a6f02821f240ec82f0804b0f6c0028021003a002c0208069178609ec32880090b46000c15082a7004a10042038bc10c4e01840008bbf06ce149470686e080c310041608bbe804b13742e682bf0e7614a438b871501dd002600280410b46002c1ed8021003a018401284dd0ca2342c0348063001202c42e6873b04721c545e180d7057e14a438b80ef9a9e01c47cc845d240e2f0206bc57d174d002632884dd0b460bd42978fb9000e1be4398873b1a0e153c2e482290a06002428340b187b6035c07f81890162342c010804100160094328806304f6018400182a1054e2e9c2be821f01d2023c036806b0f92227c06888a281d303c402a889e81af02c41ed80411a160084002800b004a007403480d7178602c468583db0082101c01080050b4600940318bc1080209ec26e806103e615dc5d3857d043e2efc0f080ef23762eec28f87171525035e32882ec816308e403040698ca21374204819107e5018e685800b00820094030800507b6018c6018fb90df21cd4683865109ba08e45e2852f0a9e09bc11240639a160184005800505ea08e45e240259a16000c153829500c2001402085a303e60f6c1528cc300fa3ee437e86fb016229b41808063004a01c40748f99193a14a42728347099100961ed8021003a001406d81f3000632a41a486b9004a009c5cc832d1939018e15282a700060c0402083db14da001403e8fb90dfa1c24010800900c632742728f4b0a0e14a41c48f131951018e00180e9195201a403140b187b60104002806100fa3ee4069873b0dfa1b5c00182a7052a168c0058021003a036c083831f0b9901f6005800500060bd4031c239178d018600280410b46002c1ed8021003a036c0f98003054e342c14a806116520634661806300fa041c5e386d10d5a02c464e8347004e13947a58f410e3e0ea41c48d1f195102c600180b11961018e0d8800300c20f6c2bb80050042002c0208d0b054e2ca406d81f305420a441528a6d0602018c64e80e9087a035c6a84063965229b418080631986007406d81f3068e09fc21880d71961018e0318065070a32a206bc401060229b40f08c9d198609ec0c6801d08c2035c04d8455028623c40808cf70da20f44356922881af330c0f08c9d09ca009c1a3827b0c020bac312861514d201dc0ee80f31952035c12d806517321ae4397821883c310f42c141b1800601841ed85770082342c153827b16520a945278cb101621004536830104d610f41dc846114d21142058c3db001606340208021003a001406d81f3000601f426a8107178e0ac436a8f150bd232a45cc834900ca009435a4061801601043288003054e342c14a800507b60a940308b27031a007c0f0839f196e208c5e28385194d018600580410ca2000c1538d0b052a001401083db054a02c40308b0503621e4c17a8b1f0802102418a85ab09362c920d8c28116090186328801d01b6063469c801f03c210042048bc1178601841cf8bbc80c3168c0f9846901d2) (ReplayFast.packedGroup 6 0x34e1b080f1134e034c02a88a706cf0b841a1436186c24ae411d809f00aa0174853833100aa158422d436181a6027c02a805d214e03c41b088cd05c2243a1b0c0d300aa09d41b088d11cba22221b0c0d305c22842069c925013e015402e90a706c223940788967067e0e4432d80d312d6153485a8e6312ca1e2c4a140d38662034c41c856086c323945c88319069e250a069c0d325710d7e191928880a33d2c013805086bb07546c687e71465015e0e9815500ad030e06183f4825b030c09641f5818607d21a5c0c312010d26061837283af030c0eb41538186054a0c5c0c3031501e606180788053030c0144347818611020adc0c302b502f606180bc8587030c16140d981860362043c0c3010d04e6061813885a3030c1684345818613fa194c0c312a10c56061861c8603030c605419f8186067a17dc0c312c50be606188fc85ef030c6a442f58186270a029c0c300a50bc60618de485db030c1e042c1818631fa15fc0c31455066e061819a8343030c0d042bb818614fa158c0c31b150a8606185ce8387030c0e142918186198a140c0c3148109fe0618c0884f7030c3f6425b818627ba02bc0c300ad08d606182fa8453030c3ec422581861f5a10cc0c30f8d085606187aa8427030c370421181861a2a100c0c30c2d079606184c483bb030c26141d9818610a20d8c0c303c9064606186a50c761b82012c6270049060e0bc879c81eb48742ef4073818601cc11a407d80060154078807f0482091411c8089011a0ed4100821101ea060c0c884bd03ba342c25f85db13a21dd44f6840f1c0e0abc47b83c903b23fac03e8a83002a1a1c063826b19a206c43188ce30fe628ca0eec00300fe07720ecc1d90a6204a20eec0f103de34143b88225119207620c8c0f504020234122824100aa03c400186a3141e17643bb877113ea06420c1cf77097a18f40c140f5842208041da808d011208e4122824100aa03c48a182151172084c320822501ea0cf40ee420f8436083c55140f581e223dc25680550fbe0ed46c18219067a03d210cc00305360ab44e8831084270ed403f805501e2000c10982ad043208a470387710ee908a645c88f71b0606c4256857b07d60d1464842199f920762109c055117203c410c80690bb6174432d8225094e084c3ef421980060a7478482191a16323210cc357154d085600185f30a622da423e87510dbe07f414d87df17aa084e07a898d1206086c0ef854d15ed084610083b5011a0224120800301e2084410985f30a622da423e875100761dc489282151e1e0adc5f54215856e09dc5f84213842208040468239048a090402a88b90426085404b85db06ae196c2538c00842b0ed402a8d911e1e2ff48928beb0fc60dbc0428b451319084e02a8241048a080410888b9042a022410942158c36025a109c0f11e1e148c27880c301e241e43e58bfd218e3342108c20101120914120800307de283c0c1914314c6342c86384f1259609ac5fe4201811a022412282410006015439382170422080410986df1a6e145c22b42138112015400187270482091404682170422080407883b5053a0a140d385c50ea200ec54a8214842308e4001808900aa1c9c298904d044a084411c8003011201543938531209a089407888d5011a086410942258c0a381a10cc8f7095a077a10bc2390482000c14182f68403015407888d5040215345fa88a90b09080660782011baa246a10ad125135d084e001808900aa1c9c298904d01e223540468239048201fc10a86df05ee1a5c7038212842b23543938283050a3034109c8f703be3b4c100830684230224298800300aa08e4122824103e6084428b87511fd62e0a108c3ef000606ec02a8211034e1d447f581e10a96135c4dc8546842301541ee845483e709141208003225239cc68141e189f62e320efc27517450776078805500ba2b6465141d981e223dc02a88b9095a01740d88ad91da60c1a0d8c8b9063a22bc4c6419180ba090411c824502161a8c0c185d9081a1a3c348863d1a160abc12f805b01121d4406186910f8e0c2c79e80ed17962cd20a8c08501ba023404582410046091411c87dd021606440a881b117b61c9c17283bf193106c64bd88a112fe15345f38abd028e2cf20c8c08b011a1f7406e80e11d3e097c34b8de10e4e0f44626418d81861f2a0bec68f0981039e06180e682c7308c13541578d860f7c13e85c100d10516194804c826b174c26b41238186079c43b411980262462083cdf504d504061918d8081e7342c077c0030ab5037e2b5836481b705f43208c0c81af1a9423240d38476450a042cd0b010903460b8828e8193030c02a81610f5502de79389d68137091c79385ca810b026c0428acc816343fc5ed4085810a01740b28d0b016202dc1078c52816f2e5c058c213043a000c6858b7c813715dc042c09b0162087404240b18162026c552820f010902c604d821b0109026e04d8085044208545bb409b95362aec10b8085800629aa03ec0c30e72048c00787c7052e43cc923406980060aba032c5691d5a225a020c4490081018e2ab80d080c315a422383aa809b08ac05b404387da0f52020c43d06de007c4e889851ea50096078848c80433c8c609401f883e3bd41b7826b07720eec00f83ff08a2114c707801d0c36186430f840b01ba3c4445b84cd0d2a1654335842d1a8d))))) (q (q (q (ReplayFast.packedGroup 6 0x22c4117832f05e2135a07bc05d05a6342c06e8dbd00ba0b4c68580dd09e61a9c08e81110b8603dc1038e49235a167445891b506022dc411785ed16661d9411d82bf0e7903de02e82d31a1603742f981111b520a6c00340e7824e409206cc1090319031611d8e06817b225416b893080e703c4291406f81e241e2036c00d1a5d01661358453096e190c06c402d9e2e00b4039402580060914698826b004a162c0bf8d0b048a0c9c353818d0c221d940858c23078e07540e6834700420372029c2451a6100ee0fe8b68807318a44e885f31b7d009607886a7004a343402c8039007606940ce827b0d22014c06e8e0f237211141dc4053848a1a9c31385948077009411286a701e200e409580591a1a091478b8153011e039c89c806f00da11248a1847f1c1e0bb406e832305261fba01cc5ef017a00e478b40258076091435380f10892113c0218e0f0b2a342c012403b848a03c41ab803b0026003c79e805321ba1a9c00780bd03b21d5c19380010b2a3fa43138efb0eca037407b81390fc500ee01d83570d4e03c486e80bd03b2031409d851d1b0a189c77c8fe901ba0b0c09687e282771a9c01d90dd0f1900ee1ab803100760374177813a801300ec0188008827700ec018800908a504d62d48e3882570aec1d040bd8d1e17c405e412380560f1a085c1d90eca0afa07ac41700d1016619c80591e31039625891f523de07b423881b081ab128c41d407380560682023c2ab0c363bd47c28047083e109c90680d501ea15dc247815502c203c48db829d06fe085401580e523e234ac039810b02b6163c122847b0699042e1bf80f11e2e091a072c61b1dea3e14023841f084e483406a80f502162454072410b86fe00ac7c28d2b0c363bd4023841f084e483406a80f50aee03c4085812307d22f6c13383511ff62172091c34305fa09b4139869c82170dfc0158f851a5603c436e8ef50aee186c2478161042a011c20f8427241a035407a8171030e205c2788567007e1704378810b0c560c34123807f024602ec58982d505c6218a091c12304ce09cc171885a8247344c19e9200821703c436e8171030e0a740f283110fea08e450f40f58aee123c0b0881709e213bc07881710dba48740de8379054606e41478cf908c608e4626839b1346344c1a984a1049503562ee804781e2186c906817101ea13bc2788191230e443201ec187042900d61398d5e801304f413540018006042c0f3803d00020cd401a839101aa0ab40868db70ba627fc3bf80e11e8e18143ac804707b208e492e84d70012169a06ac0030216079c6858335006a0e443358557048a0f542128cf5062900f601e8003021500f606a80011a160cd41c8803d084a091c7af89ff07aa354201ec33503ce045c6db80d5024604d401e81a3253a035400083350246045c0f38db7026a00f40d1812b190a05ec7a38d0b028204ea01ec13103ce00d40dc81b1096612d43328d4f057e0e4c26584d10f020a7401e843f0a2104d619a839103ce045c6db81350372000c1b087dc826b035419a81a3253a03540008335034604ac6428135099a00d411c8175181a38540f381171b6e048c68591870277000c0f983bb057104d609d8135006904ee06a833504720e440f381171b6e04c468584cb09a218e402381f90a8e04ac35b81a305ea08a405483d117f9048e2ec803481ab155c1c8806b87aa018e6858bfc80b7096412d403587220ccc01a80031a16000408580631362045c0f3918507e229540348db71d6a3b142a18019005e00c41ea815f0fd20a3c6a885b71016443201ac0030722008c01a8333072201a41228d4d22aa3e4411c81ab06ae39d403582fb1a2e1a9402d406b848a35340d581a30722042c10a8802806b0ccc1c880d503aa07340ed803500d601a40dc8285096a0d5c3c084350002062c12a84a902a101ae0358333035e37f431980330ea100d606a806b039a07541998391006a06bc08882930ea618cc3c082d0806b0bac17480d500d607340ea833300d206e414284b3096a006401a88aa81ab04ec06a81230215035617480d50116353429882f4827704ec17a82451a990eee2028b3687730eec0d8434b8ad630648af80dc8497000c1208c51067a31d2062c34b00a703147328131011e074413540398072003c0ce81a500a501661258058875f015488a434b80d601b41a543a3846a177a0f2c59303ca075a125c02d0056092a112c1af0842054c07341d7842614920e1c1d70ab21844310822481b3070c0fa846f0eca11ac27e80d8842318d4209407981ba441a03ac07500f100a68db921d0bbe13b401440d98de603620c5c1ab034608440c5439d810a342c1c8805d03ce0cbc20a8001022e36dc10a817902f60e6c29190790a4e33e40c6439b82f607541c88911008609ac2c983c719e20afc30891b6872b0b84463439180aa0174469438d80aa03c417082d51169058e2578162824704cc091438784ba038218ac745062a0d321b0c1a3042907461dd80310245012e1978068808b269c022824906c10076364801d114e0d0c1708924803b034c00e86c922c100764cd838701a62154492804b0d921da41a082d5130604cc8cf85f31b4602ec05c898f11e601fc048831b07e246146dc89ab03a22ae4583801c87130cc4824823309290e1e4cd89a901a621544928373809640da1b5c5010109) (ReplayFast.packedGroup 6 0x4aac5374179851e01a20b7c2a306c23ad20b5c0e1035d05a6191817882cf06546d1415f8a76057a02bc1cb00ad034e342817c8193032402e402d876a00b200ec0d30039056e2418d8282b3000c0ac410f8d461072065c1330f6902ae2b58d3c8063017402a81710a661b7400c80310156090c6858b34815701740b28ccc813b03840314031859a16240b2826b0062155c03ac40d0a7201d41cb8d0b013a056c02384790d1e18fc23a87650f521d3c065409d81e2017c685803f0a7201d41cb85690a9203c4632815d02c2055404e83b3076e164417c83451b7207d469580850bda05ec0c2847708a21d8c4c6842f02de0aac378835117b102762b480f122f501d607880750819025611a8cc080530704476802912fe02544a4809d12f618bc18e9254813b07044768095129205ac014897f063a03c4841884c812b027401481c1012a213407881dc812b24b40e088ed012a00d4755409d805225fc0e088ed0456077418f80f1109a37dc0e681db014e028c7fd834105a6078445080ab021e059c01f816e80530704476802903da0cac10c884d10f608945068e99045605a40e481d3013a0d0c16984370e4e1e140f5803f1af50896014821912f621340e08c8111d908660f6802912f60864137834f125908660f6834300aa0b4c3938213a11610dc2fd85f7046507b64a481c111da05ac014897b063207b4426805506820cfc13782d30e4e24b495c81590f0507b60e0908311d900a60e088ed01e221340f68795005107e60b690828053070447680f1109a1af406b802903db252418c81e480530cc42ab84910c7a00a473041958bf60e220a7c0ff093e053c1a180b3032907960b59082838307b400081c1125a07941a041c183da07044bd8001041a25fa0f6c1c103d907ce25090b283db25ec43d826f00aa24b402e8748838300044bf80f1000621340e080350ad6079419f805903ce0cbc08b83f1007e279c0aa81ed129218bc50a8e51255629520f6c14510b23ad20f2c317248a013472c8289014e2e7450041c181e22134000800306860d0402c924503ce0fc408b803f051a3ad20cac14b038206520d9c49f0ade411a055c1b311da03c4055895f18d60e044bb80f1109a485471a8948836702ac4b4800112fe06cc2a48357094e09ac8e6912f12923bb425b41b3815600044b4856b04d6165c88f91b706ae43d48d88da51aa249140d98c7083c302bc43d856b0912050c0ee80f1109a00d44bf88ed063e0cfc71a872712920a0c191804c83bb25ec4bf854d03b903f607e8f0083bb25ec476897f2392213402a831f216a0cfc73189770e4e1e2c4a441cf913e212c0248952837b0cbc870417982f20a0c3a141b9823a0bfa0d7c3d300c506ae6418d70834b210413c8946817b22bc05e415f8a8a3542085c2cd00c30ed4353851d02e21b7402f84790c361844030858b031a21e43b2810b043214cc408410b8096061c06440618c220ed402f844d0dba342c28e86a700c2042c2cc85651aad042e308851d02be07743b2839904a20d32030c569021601820d1d15b04560992095c12b0251053688e833e824703c40a68190806300c4091419d8c36011c2934199880242546d38bfe83231984333807302ea15544058191056101ce10980728323015453d872682eb05d402a8555031e0ac20bacf0f189a05d41ea418b98460f220bac66f0cd619846da415f8b0e03620acc1fd0799054e01b8d2103b613cc70d820b0ee20f346fb41519dc617946d983750c1105060c681d6827b1884308810a827721cc43a85a5106d04de0c68524826b122c2508978825b2d9c62d8cd315e2335c3c88cd88257428c08cc137171103d630d80030232017440b811101e205c4353851d08f2184407a812d02b204aa07ac6a7026a1d3407a881c8257046402e844f08f2113408880f10dba342c353800309a204b4864812b07f60abc1208d56825b000c2cc824305e104ae08880f1023205c4675847900ba113c2268003102e342c01f867b052e04ac0e78b0b1d9104ae86a8bdb0ebe0b544e08fbb10bd046608880030819044683c8d051a16018c06680e11d3e046412f823b0472355a066c003019a01f462640f782d60c1207ac44f089a364a04bcd0b168501c60ea84d280b30b4c00280711a620b4c00280710d4e154c52185c1048a1524000846d113a0cbc2ed823500b218ac8048cf5053e287432b88b880e30174169840d01ea1c9c02e807105a606ec7f5800500021d340f08203135e342c8608a830b2240d43ff4071800a3b9407b80f505a603c43ea872700ba00040888109004601c436f8631065e0a740cc8097006a016c250857b043a180c4678af9028e0d5204bc09700b62984607411181ee0424002914701ee0b4c39380f50376022c0f081f881ef1c9c07a8feb000a08e411d914720c63c9c6858e2081eb0b4c3938001065e07f42b583cd1b521d5c68b813702220a1407a89dc800b342c1698005091d016e17182e51145001609d805d05a6342c06e84f3000203dc002812d03fa04ac116805a82571a9c39c85f309e6345c06082c70256447a096c5f3025a001a002c0f705a6017468580dd0b520a1c002413b80ba0b4c68580dd0002072c07b8a1d1cd604b62f986a709e61ce41638765223e04e4095c02502130cbc12340f78d4e03dc169805d1a16037427982071c92)) (q (ReplayFast.packedGroup 6 0xf82046c97d000223ac033889f010e259c041884b1bae053c4a382d304263fba033c06711d6052c046831701ce25d404389670c5a35d40568028811b021c4b3806711d6079c08b808d12fa02b401484330b8e251c6f183df042e24ea056c06711d602b44a380e712ea021c4b38dc7089a25ba046c0670119039e041884b00ce23ac08b81e7000225f40bd80e7036a01fc72d892b1d3236dc4a38131063606c419f817d014e0b4c01f81fa81cf019c19788ea80cf020c4258189023e03a44b7808712ce019c4be8dfb01ce25d2033c0670106059c07e8acf0685019e074896f010e259c04181290286489c49d806712ea485404e4143928e04a404381890106212c71a897d223a0cc41ab8c708253020c1ea40e981d225f40418189089a04a4567834301fa0532094c0e912fa0624041884b02ce047e4a3911d03c903f61a780e081d303a41698ffa81d3020c4258e35128e021c4b3902f127611340148acf1ee5039e041831f01fa0d02043c0e901ce021c4be811f11aa3fea08fc0e9010e25f418f80e70106212c7fd8341159e038471a8947064608ac24a40e991d603a444f81e7022e039c041832f023e0b4c567810d0896254c29383d50532049e685802e823f021c4be8083067e0d0c18d80e1128e051472c8eb50512029c5ce40e991d6039c014808310960b94074893b024a044e727895281d3039c01482e5010e25f40419271128e05a4070834281cf021c4be80831096041407488eb1c6a251c0738e5d12ea03f690a80e081d3113c04183d5010e25f4082889f039e017c9128af11276108420f832f00960a0c6778ada810f020c4258087062e0cd419580fd11d5021e04380e90106212c0df863b0c7a00044ba911d03f223aa043c0e90bae12d447584af12ea05b447580831096420c18b911d0c7a27dc043840281fb07944a340e98106212c074889f020a00044758081023e396c88e834f125503a60018083028603a402f81cf07aa2b2a074c14311a9039e041884b12fa0c7c0b68e32811b0004475408381d2049c082811301d218ec041808d01ce259c02a85dd066244a40df823b11aa10ac0a640e9811a23ac07380e900aa25f42528ffb1fde04a44ba878b128e27ac3ed83e10606137407e4129863e3ea4766839f0931049e04688eb024e39744be412781060234073896700aa0d0418b911d0c7a06fc46a834281070234475805501060d0c1a082d311aa3fbc18b911d063e484481785f305064344713897d000e4532041c48701ce259c04184af022725d404688eb01d2039c4b385dd06621ba44a3834f125605b4089833d024e03e4034827d050624ec909824f0569049e02a805d01d24054093907c822704a40cb408380aa0234475848712fa3fec0738fef063e12f43c5894713d61f6c72683e106061374041408d800205444a380e712ce05cc0f4808d022608420b9c97d0c5e039c4b38055096225d40b9846712ba0284208415181ce06e44b340e781d201540a882d31fde0e444758dd7128e40bc073896e82a303a41da839111d6053407f8ffb036640544be812780fe24ec7d6901a81cf03a409380551bae039c823894712ea1e2c7f7414b800225f2094c11f113e40ec19f802905a63fbc0a3833100ba2d0456d877107aa441c095411f80aa212c1a080e1069e0e2c4a340ed801a07f43a8402f97fa2a0c1bf811f01da2a0c017802b048a08e42cb8386823f2a0c08f802b00ba00c46dc8d5106ba1d1208fc37f150503b61da8a8281cb116c19680e5085d02be078823b161e03b402a8feb0a92041408f8fef127602bc685897d0322314208fc05501e2227c88383591ffe25bc093843b1dc61784014806d229a3cd41b840ed8a920d6411d8b0f023e3fac094854906b208ec587811f00aa01747f5826f02960b9c7ff80a1124e049c21d85e1059e01b416581cb01da2aba0a5c26f0a920d6411d8b0f023e015402e80f119462474092814b067e03e471b9051124e00a42248ac9011a0c5c5174129a32a2f4c1a1858100520b5c340891d02523ffc090843b124d047e02a80f111221f7c5e940af820a03c402a889f015e47347fd8343202a047c47b80f905fd04be3198191034d038e74d87a101c61382082c0730002288c250810500e6121c09a812f12fa05440de884f114601fc4ab8049016a071402c8e4e82a3213c08b837b06f20c5c715892f0ad60cfc1698e09047a1f740b889cc825f213c09788a306f20c5c717412fa446213c0a18c0f0682467418b82d3117204742ed8c5f00d201fc1428a3d173a022c5ee892e820b0e44039c705090e128c6d78d9d0c7604bc4408073083600a408282e511c21ec40a8900711ce23741bb83e521b501ce2ab8549110218ec0ca88e1036e1a8c2eb80730382000c31441c18a9206dc34b85ef065106de47580290f620b94768419591c220c4475888100920f5402f819508921ec42938af2832b20c42a481b711b6239c816823f11c504be6ce84a300aa113c014812f0a92070447588e1201a1574225819511c507062ab812f9b5e367402a844f0c7604bc35281d7169d04be25188e1094623ac2438daf1b3a0154418844f005218ec3d8852707aa04bc2e08ef51fce465a0cac8e110621ec447583d51dd208fc46d412f8cf234ec18b8e2f11d5039e097867d01cd06161698059021b045c086417d8122) (q (ReplayFast.packedGroup 6 0x31545ed854d03bd002e03c8085076a234c028912d1f9214641b6868909ea08ac3cd91bd131a002a03cc09f1fc6383c7f587e30bd21114175904d00f1027e02880c3019a0ed46859111013e234c07c835f074903361da8d0b01864444469805101f601440618003076a342c888809f01fe080c27d8d0b04d60284066847d17260a142e28d09013503fe1da8d0b2222015453b409f876a234c078809f1e6a03ee1048207006e11f41d240c380a2030c04f80fb01e23c1c96640fb8d1214d48af84f71441027e001809f018a1dd42b9876a8187000c06183b511a60144685805501f20d7c07f82470446056407d8d91056e310c18440ff855608dc09b8e0681f7005c8dd823705e6005207cc26104d503361da8fdd006e02245b482390a35030e00180779a160ed41e48a4f11a6015400b807714fe44e406181c7084e114c8438324818701440788055076a234c3ef88f70792342c061821b00ce077c252865107c20054191830681870f2453f91390292048494c84210e0e2baa03bc0f100aa0ed43ef88d311ee342c1e4801700a21804564814701fe03ec2ed8295038e2f5457584bd081e1174574856d0e320f8a028c051000603f2028c3ef031a18ec31b862700ee176468583b500aa03c40008783066201442298fff220e030c09f86790332091496687df11ee3eb453c901280a30cc402880f10c4e17641f7818d076a000403b87830c7a342c0a19107032204ac64680f9019a2f5447b8dcf060d03360828c0080ef0fbc078807709e60d2203bc6a307de176403b8003237a09ac70780a1078e14e46fc407780ee000c087407787de015435185d91e9e44a4000807680a3000c0284077852201da028c3ef1a160ed407880cd0002043c042878306d6050c2a4824503223f7440f8051076a03c41c6858517aa083a0a1d107031a18f431d86110d46450c14892cd1e4e0bdc123410f88920fbc2ec80f11c1e1dc43518039018a058c08740cd8d460fbc2ec8331025e076431d80f104e207bc68583b500021dc4883812b027e030c33c8199048a243410780cc8187000468580550246030a09fcd0b00aa03c4022865b17b504de03787748263319c568821f17cd0446287851300510336685805081670acc661407991ea44b2013cd0b004d013e027821b043a2bca027cacb043e3172019ccf90745009e03c8027006602cc74f804f0ee2469c6f340b3804e01e401984f1235e148a03cc033004e01e48d58c4c80f3009c019841505a63fac03c404f80c6000c1218b0b189900ce008802700c602cc0198cff1fcd00ce657802700c6089c033821f15cd009e0318027009e00cc65780111fce019c10f821d06d62b9c1908c4c8067018c066802701c2000c280802700c600cc01f837d079100ce02780dd004e386c019800d1042001c6c182c509e63134066828709ae044404781a1030904460af8612809f009c001804f0222154c0ad812580620372088c0270167033404e404f8006313401380cd00c632bc0178011043a2664421402780063ab464a8063189a04945738027009e0aa4585404f80c622145908ae70166358c626821b049203345ab8111009e209c36083f10dca04c44188bbf03ee3e6c1218cb0824b221475680cd00c604c4092802f066d04c611d815f045a355a092c05d024a07540e68214824b09745f090491be5025e0928e7b02ad0146588805107f203740a984f3007a006c6268ced0b1609ac09b846f0a823d7c25e82f9035a091a028c01b00a231546268ced01de1bb41358c5707aa0edc02a90a7018610842078097189e34e461f83310dda12f4237818d0a4d014600d81750385006e6d88c4d02523c84028801a82532f6c47f8db10a7248d411d80f100a21fac7da81a880a300c46d8401b91fe31345888ac700362f6c059826b158e314c1d483b31892005c028821f17b5047e0b882150dba061a089c0c11a2d03be30d8ef5033a03ba088cae7028e2d5a086ce730401011e4018d16807b1e5c086803d1a16011c088403d821a342c07880010b1e1a9400180dd0dba05c402f816106621ddc701803c82230a9c06e410d9b7a040e2c580d881fb17f46a040e980624442073c0d901ad02b66de8d830d4e06ec2d487388023000c2cb80311a16165c00880dd08da155c056874d09fa00bc1f880e70792018a073c1ff00c643fc62e8acb043e2652056c59700220374236855701e202b401790490bd102b605683f12092318a056c2450486043409d84f9209243ba008d1ed00ba000c05680110206326c2d98ef5069502b605680031a1600bc4d78c4c815b342c02e80ad00060372056cfeb0bd21f8c70783c3045a23d409f8f47050e41340c085d5221102360ea8e66810f14cc1668110810714cc01186850d0e09041ad82391d62021c00181711a52020c90e819d02f1021e68582450a6600fc03f808517fa0f5405d809881071a2435381af07aa1fd2033c06701d203f4033833f05a623540438967011a127407e80e711d602b404185f3068203840b480ed128e47342a48113048e08b45b4411381162da207ec0e711d60234041884b0636251c07e816912560eb4831868f21820a0c16986de81fb019c074c89f127604947f780830226212a073c08d063e021c4b38067113e020c425905912a502b60468067113e021c4b3832f064623ac4a380ff0956) (ReplayFast.packedGroup 6 0x4cc13480f10dba00fc01c800f06823eec18b89d3017202ec67d8091134202041e3890906f23d1a036c9af21fe04cc16990d300b6114408d8dab135e43fc0078dd500c6368c141832314e1018e4a082e31395016e47082e31211015600783408073210c17188728033155c02a806d0ad2016c00c83c703b6018c2c8858f0006154c0c780390f0203ac5259299084e290a01cc243003201b400180631a16015402e80dd137a09142b4805b078e07340ea8cdf0b22163c0da806f175200e46b4406f848a01b42b4805b00320f1c0e681d5036a0154031805d1a16163c078806f01d249ac06a827300e501be0078f7480ab01b4001856900b600641e380a9014a377c0188802803300c4031858f00b6342c00c80e90006005c12189d88033342c29c806d00c6163c2b480030a92003c00c809513a218ac2e08055048601bc0c28ba904ee21a202ac65712ad006603680630006342c06e85390b2215a402d806f135e43fc02a8133172a29ec67281bb1aa6368c66a828504060e3c00c406f801e000c5ed406380da016c00183ab00c6019401e807480c7018c02d812680c7003c031406d8062154c02d80030476342c06e806d04d62a0c2c3858d028213cc0ad88b10d1e0b1c089406d801e09ac031405b8006016c8dc8d0b0249016e018856900b6000c2c681411bce14dc15081ab0bd2103202dc00300b63fac206405b8ad2000c1b68e9f06c617a4008859102290086017800e8037113c1ab400f8012000c438800f1a160cdc06e400f90e20f2400d800f00b601ba007c01b1b7a192c007801b135e0f2403680711ff620dc87a802080e301b4007801b135e0f241398995067e43d4539406d90e200441e4868500e1006e43883c90d4e006c038801080370f24438800f0ad614740c680d901a601bc00d805900da210c170882a80db09cc4708e35128100868328864803721c41e4856b031a1474069876501b2003c02f801b08921364135911f048a13e4187401b8d4e0d5c25b801b004a0082007c871079215ac03680e710e201b435383c9001e1744077875b00e325cc083400f90e201b422783c50d4e0f242b58ddd1ec201c40078739209227443a78533045e1fe45f0400f8d4e3774227844d0ad6082c0558b4d001e25cc1ab82c1031a1de43b282810d8901c619b90d280df255c139887480db21c41e4806d21fe0cdc3fc81591bed01b619b88710792016c1f8899504e604ea02dc56b1b7a035a02ac1ff1a0101461118e548043091469f4009804e001e00383af000e0cc400180088017180c0144009800e342c028800902460914094400980a2001c010805508b609ac050845901e204bc68583b50cf2002c257805b018e02240cd8aaf0a1200245c1405b84d6016c80183b303160d0a02dc527002e2c441b78cec80a3001c010805504d6116407885271a162354393807d135e34dc088829b00a219e405983b31ad1014600383ef0722342c0788549018a048c1b4858480430144003400b8cf21084034400780b6002c1c8800700da0084038806f1c4e26345a8407191de03c447b820d11b501b607880710a0222cc03640718016016a036c003000e01b41c88077004201c44c68079125e077c79c40798456036a038c055000e01b402d807700420ed4267892f00e217cc07681191726158c14285c502b2091a036c31f00b600842a681f30cfe01b42bf405b800e00a403b80210722015403c88a3181e016c81d81df131a01341418097127d01e6003802900ee0e4402a80f100f2263418f8881232a0b9447b804d0506025c46e4079800e00a41c8805501e240ec4408ffb05a6224c1a087df013e094c03c409f80aa0e440038029207622042528ffb1a160ed431784330606373c6a2865900fa0f9c78040778042001c18b832300ee027c0c98077062e001c02a8ad6813f015403cc895207600a203bc07700f20c5c2528ffb064600841da8055052e09047ee8b9321be02f203cc07707220c8c18b8021000e237a03bc317076a015414b82411fba2e4c038c8b9067d008600380f100cd001e03b8021000e0e441da8071067d01de0108007072203c4481907f1c4d01c602a80f105a60e3446a82e10be603b444588d702322e4c23e827d0579008613a8343000e09ac2ba8e2704ea0e4402a88c10681001e0108a11000e00841c8805504ea0b8c170882f0681001e010839100aa01c413a82e1000e22b472e8882800f01c4010827505a60e4402a855f24b20d0445c88c10be60c8c1419211000e002a038ca11004300840e580f100f20e44038800b0ee2158c1c680771b3e27247fd88fa80e3015407889db120e230c1708ffa804301e4005807901e23414037809f1b063fac01085f304d61884038409f81e202bc03c8391076a148c278812b071a027a057c0790c4e002a04fc0f1013e394c4d9409f81e23fec47b834280f303c41c8805511aa01dc03c8ffb122e23dc8ca407993d226cc133919480ef01540788c8880db1404005c003001601e41da812b00f201b48968519126901b607883b500aa342c005806d00a201dc13580a1176d01b68888d910685002e1da80f100f2021403388d300a2342c02a800b0006027c061806d117236442a680af1809030e02883b511a601e4042800b0006027c02a80f1194601b62f984390ac601b45c4409f81e2019c6858995015e)))) (q (q (ReplayFast.packedGroup 6 0xa0c817868f0626032c3dc403381260064010803d13fd008601d8037066200c404480331c6a008201bc26d006d00ce01d832f0065008601d8323004100de009803b065e0c8c1988033004200c401b8097013500de0098029006e0c0c2f085e704fa412c043403b84e6099c198832f002601f403b85a500d900de3178683049a395200dc44b003500ce46d826d010500c6497826d00d5008648f826d00fd006e40d808a8027018404980030036004c2e886050469006e009806f0d22008428c801b04ae1e6a00dc06100422924685806100423a7c03780850d22098c0ea81cd06b2006c12f81db0676019c6268899146e0262010c06f0026018401b8021084627940544021806e0084030805e8043004c0108323053a0132010c03b002601bc01880370b5e1a440198fe1004100ee03780130c861e6c27e80219dea008201bc0131bea08bc01d83fd0f3500c60378a0a80370184018806f0035004e0378037002500c6226836d006100de030844d06da006c018c40b1d59006e030801a802701bc3ba80af002600dc080806f00620174027803b80c2001a01bc77513a22d941178a428063018404f80370061004e01d8013134900c6030806700d201bc07e809d00a200c4686806f00ba03f43ba89d100c237d468b80a700620f2c7878fa1025a209448a4037815e01bc3ba80371bea345c051803b0bd2342c1358020806f02bc02e806100de03f404e822d04b205642f480711bfa047401b80450602003c685849d24d501c603080af02b217a411c806f20123c3c03840af80c201bc07e809d010a1dd44e881a3013e18bc131825f0446019c11c82371402263407b80688037113400d836d0153017c0104071800e0082037c0610ee2018474f805f01e901a613c808280c30064353832700b6009403881030b16018403780030c22342c0c680dd0eca01a2037c05b004a01c42c580ef00c2040c00c83270d4e189c3088d0b031a01bc06e87650272360c12382c51a1101a668580ef0b16006405780c11bee08b411b8069057e1cf421080a9097502be09c850c8157024470d40a5854a3434052862108f203742cc86910ad602b2054c153033d029623c8d0d0aa102867078065005d00c66fa83cb0061002600480e4813f00240d240438012010a04ec00910f9008e0048022813700241f4409980122c5a04bc0090fa90256004883481270024070409180123c5a047c009011d02360048850811700244244089801220f2043c009107d020e004883080ff0024420407d801220ca03bc00910b901b6004885a80d70024427405f80120f42018cb0f004100ae02e837f00560ed436e91770062017c0b2853300fa01ac0008d2b010a214c04c80771a16023c036879f16120204378406d80520ed41a8808105b22c42035c05f00d614cc1da80e11d3e0f4c685806c80d70ed4035407d86fe00ac1da803100be05942998d3100fa098c1ea809c80fb1dd42e889c50d6e05aa02fc16102ca057429984151a16204402f807d0002021a02fc3b5042a03bc29385250002159c277805b0b26118c03f805f0c7a047a03fc4ef0ace03bc2c9846300be0c2c67c832300d101f61bf8533076a03d478b810a80f3342c56a4075800615c2020c5f1008101ce00c809880af0ba401cc13300ad00160078343000a016c169803902060ec2002c079000a04cc03a82d300af00048694005801e01cc03c8057001e1a9c2f9807505a6001431485db0682114c18d902f11760b844a04079801e015c72e83a700ee01e41b3888680f3003c59d82830749015e4ab800f00ae0e541a1405780ee255c007807505aa015c4df92270b760e9203bc03900eb003c1a14007800e0f52025cd0b17b500fe16f82db05b900567cb8014805b342c63b40018a6603c444d8171022e079c0b780011022015c02540019136079c078821502f60dfc0159177022e05bc0aa8171003215e401f8011010a00040f18ceb005e010c09a808d016e01d4294810900fe0bd401680b5170231645d98093019d012e077921d051e012a03ac0111136055400c80f1005e15a42ca8d0b00ea07441978083013501d60b08d0b01e215a40b89177042a047c3c083c708e23002039c0390685017e0ec881308e602fa02bc02f0ad2015c01284150fe9015e0308070805f09ac02d402d9a1601c4078803900fe006401f805f22ee015c1bf8533005e0584015802d04d6010c064869302f60234086839d026a31d4474833d017501c600c8b8a80db089c010405b802203bc685800300da006488f805b002201cc03882391d6101c6036801100b601c4039808b0032208488f80f100ea01a405680f50ea2037490e80d080eb004400c856b234e0d942ad407381e23c5c79e837f01ba386c2b5864480e301b4078802280b70044120805a80db004402dc01900b601b40018d0b01ba447c056406f81ba156c6c186a724bd01b602d8019234e03ca031cd0b0ab5016e06f84151a1600646a8847900b60a5c1238f27051616a43fa8d1e80b7017400c8d0b1aa21d1407880ef00d2012c1918161042a11c408f402fa2ee00ba02ac0190b3100e687f82d3135e00e47ff80550a6616ea02ad0ff05a600e4817806300b60c6402a403981e200e44d7800f00da00fc228811b00de0b8c02a80bb010223840f3816f000229ca037c45105a643fc4d7806d0532) (ReplayFast.packedGroup 4 0x342c06e8037006a112c707802f008605fc00d403b9a16004401b803501ba112c05040379a1603746de8037002609840174039a222001201bcd0b01ba00dc11c87e2806f4444002803f17b500d622d8023046236ac01b8d0b01ba02ac01182311a1603747f58dab006e00d48888091000a081201bc03903ce09fc20640238ad608e401180468037023c00d8058806b004c2b58e09011e004c2b58e090036116a010ca9700f22ba41f380208067006405240318032469a016c0190b2900a600c911e80431374447401b822e1f72009c003003609b400980210056018a010c01b04ce01cc049401b802600a4036801b0042024c00182e3003200cc4ff8077006a003c28a8031005a0fc418f807c806b00a40108093003200cc4ff8077228e004c036801b00060b8c02e807502620c6c18f8651011a01f40c18c69043e2b4a019c0130052006c04980031b7a01b4171803d00ee1034018c0011ff601f2014c013006a006c1b9800e803b004c6de401b806e236c01980310126006404480130052003c01d9147008a015c48e82d90a163dcc18d801d01c6006a022c029011222445d080491cee40ec48e831b20c6247a01dc0130052022401b88db0126140480e891d00ae1d844484037806600c404480130052008471a8ffb123e0b4c5d082d91b46)) (q (ReplayFast.packedGroup 3 0x1ec008400d801e00bc68584f3000600ac2b48e1b001a004609e855a801f342c0178569005a004435380250006004c00780050161004e01783b70d4a000c01580dd004615a40008019002e2adc5279111002a004c6fb8e25030a23141c2898d012a27b45d481f1043602040104025805e00441db8025046e37da012cd0b000600ac0118013004a1a9c01c91110161009601785690059008e01783b30021002675681ff1fd20cb400481771b56112c240401b80020064164400180360e0c047801b0006000200dc00300360094353805500461a442b580ad0819008e029801b8036008c009804a8047008c01b401b8076) (q (ReplayFast.packedGroup 2 0x400480191a161cf401580dd001a016c280822104d626f400283750036007c70785e30082002a006c009003200040158d0b1ac100260158003081a00bc00683b31fd6003c01985e91c1e342c1de80ef000600ac2b48df71d0200a401880091ebd00360178003001e019468583b709e600ac2b4800d1bee) (ReplayFast.packedGroup 1 0x9c003800300120014000801918f9001601580090002006468580dd000a02cc00e85ca800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32815 : (runProg 6 (evenMask 217) (s32815,get4 s32815 0) p32815).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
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
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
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
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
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
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h32 h34 h38 h40 h48 h82 h86 h88 h90 h100 h102 h108 h112
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u16 := (R u48 (R u32 (R u15 Z768 15) 32) 48)
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have u176 := (R (R u48 (R (R (R (R Z2479 u16 16) u40 40) u44 44) u47 47) 48) u64 64)
  have u206 := (R u176 Z3758 176)
  have u208 := (R u176 Z3759 176)
  have u210 := (R u176 Z3760 176)
  have u212 := (R u176 Z3761 176)
  have u213 := (R u176 Z3762 176)
  have u214 := (R u213 Z3763 213)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3885 u214 214)
  have u136 := (R Z3395 u211 211)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3618 u214 214)
  have u164 := (R Z3654 u209 209)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have good : Claims4 f s32815 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4632,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z962,Z6080,Z962,Z962⟩,⟨Z2136,(R (R Z7527 u34 34) u88 88),Z2136,Z2136⟩,Z3071⟩,⟨⟨(R u38 Z262 38),(R Z4904 u84 84),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1260 u26 26),Z6622,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2344,Z7706,Z2344,Z2344⟩,(R u63 Z3241 63)⟩,⟨⟨(R Z480 u26 26),(R Z5128 u100 100),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R (R Z1469 u31 31) u157 157),Z6898,(R (R Z1469 u31 31) u157 157),(R (R Z1469 u31 31) u157 157)⟩,Z2647,Z3598⟩,⟨⟨(R u79 Z658 79),Z5431,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u38 Z1873 38),Z7339,(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R (R (R Z2883 u40 40) u64 64) u184 184),Z4100⟩⟩,⟨⟨⟨Z88,Z4724,Z88,Z88⟩,⟨Z990,Z6334,Z990,Z990⟩,⟨(R u108 Z2175 108),(R Z7566 u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u108 Z3114 108)⟩,⟨⟨(R u79 Z335 79),(R Z4935 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R Z6769 u34 34),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R u48 (R u38 Z2362 38) 48),(R (R Z7741 u34 34) u40 40),(R u48 (R u38 Z2362 38) 48),(R u48 (R u38 Z2362 38) 48)⟩,(R u127 Z3263 127)⟩,⟨⟨Z512,(R (R Z5212 u84 84) u100 100),Z512,Z512⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z6994 u34 34) u40 40),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,(R (R Z2695 u84 84) u114 114),Z3767⟩,⟨⟨Z705,(R Z5471 u100 100),Z705,Z705⟩,⟨(R u38 Z1944 38),Z7392,(R u38 Z1944 38),(R u38 Z1944 38)⟩,(R u49 Z2920 49),Z4188⟩⟩,⟨⟨⟨Z148,(R Z4772 u84 84),Z148,Z148⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z6410 u34 34),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R u108 Z2219 108),Z7639,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u127 Z3163 127)⟩,⟨⟨Z386,Z5001,Z386,Z386⟩,⟨Z1375,(R Z6808 u34 34),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7765 u34 34),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3351⟩,⟨⟨Z562,(R (R Z5248 u84 84) u100 100),Z562,Z562⟩,⟨(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160),Z7103,(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160)⟩,(R u113 Z2743 113),Z3854⟩,⟨⟨(R u15 Z731 15),Z5625,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2025,(R Z7447 u34 34),Z2025,Z2025⟩,Z2965,Z4344⟩⟩,⟨⟨⟨Z194,Z4832,Z194,Z194⟩,⟨(R Z1179 u88 88),(R Z6534 u34 34),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2312,Z7682,Z2312,Z2312⟩,Z3211⟩,⟨⟨(R u1 Z424 1),(R (R Z5063 u84 84) u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u32 Z1411 32),Z6838,(R u32 Z1411 32),(R u32 Z1411 32)⟩,(R u49 Z2595 49),Z3505⟩,⟨⟨(R u108 Z609 108),(R Z5291 u84 84),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1791,(R Z7136 u34 34),Z1791,Z1791⟩,(R u63 Z2821 63),(R Z4012 u100 100)⟩,⟨⟨(R u79 Z754 79),Z5851,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2107,(R Z7506 u88 88),Z2107,Z2107⟩,Z3018,Z4484⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4652,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z6130 u34 34),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2155,(R (R Z7539 u40 40) u88 88),Z2155,Z2155⟩,(R (R (R Z3096 u44 44) u64 64) u188 188)⟩,⟨⟨(R u86 Z276 86),Z4914,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u90 Z1267 90),Z6700,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u48 Z2349 48),(R Z7716 u40 40),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z485 u26 26),(R Z5155 u100 100),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1491,(R (R Z6949 u34 34) u88 88),Z1491,Z1491⟩,Z2658,Z3642⟩,⟨⟨Z671,Z5441,Z671,Z671⟩,⟨Z1887,(R Z7346 u40 40),Z1887,Z1887⟩,Z2888,Z4120⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4736,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1048 u22 22),(R Z6358 u88 88),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2179,(R Z7589 u34 34),Z2179,Z2179⟩,Z3119⟩,⟨⟨(R u79 Z344 79),Z4961,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z6778,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R u38 Z2366 38),(R Z7746 u34 34),(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R u15 Z524 15),(R Z5217 u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u86 Z1534 86),(R Z6999 u34 34),(R u86 Z1534 86),(R u86 Z1534 86)⟩,Z2700,Z3774⟩,⟨⟨Z711,Z5492,Z711,Z711⟩,⟨Z1977,(R (R Z7404 u40 40) u88 88),Z1977,Z1977⟩,(R u49 Z2930 49),(R (R Z4216 u84 84) u100 100)⟩⟩,⟨⟨⟨Z159,(R Z4778 u84 84),Z159,Z159⟩,⟨Z1129,(R Z6456 u34 34),Z1129,Z1129⟩,⟨(R u108 Z2271 108),(R Z7643 u34 34),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3175⟩,⟨⟨Z397,Z5034,Z397,Z397⟩,⟨Z1388,Z6820,Z1388,Z1388⟩,⟨(R u49 Z2524 49),(R Z7779 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3359⟩,⟨⟨(R (R (R Z587 u16 16) u44 44) u140 140),(R Z5256 u84 84),(R (R (R Z587 u16 16) u44 44) u140 140),(R (R (R Z587 u16 16) u44 44) u140 140)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7119,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2753,Z3902⟩,⟨⟨(R u79 Z742 79),Z5651,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2066,(R Z7452 u34 34),Z2066,Z2066⟩,(R Z2987 u26 26),Z4364⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4848,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1188,(R (R Z6542 u34 34) u40 40),Z1188,Z1188⟩,⟨Z2326,Z7686,Z2326,Z2326⟩,Z3219⟩,⟨⟨(R u65 Z440 65),(R Z5068 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1423 90),(R Z6842 u34 34),(R u90 Z1423 90),(R u90 Z1423 90)⟩,(R u49 Z2608 49),Z3521⟩,⟨⟨Z618,(R Z5296 u84 84),Z618,Z618⟩,⟨Z1811,Z7159,Z1811,Z1811⟩,(R u127 Z2840 127),Z4032⟩,⟨⟨(R u79 Z786 79),Z5872,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2113,(R Z7511 u88 88),Z2113,Z2113⟩,(R u63 Z3031 63),Z4504⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4672,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z976,Z6164,Z976,Z976⟩,⟨(R u108 Z2164 108),(R (R Z7549 u40 40) u88 88),(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u108 Z3105 108)⟩,⟨⟨Z300,(R Z4922 u84 84),Z300,Z300⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z6721 u34 34),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u38 Z2353 38),Z7728,(R u38 Z2353 38),(R u38 Z2353 38)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u90 Z491 90),Z5176,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1495,(R Z6972 u34 34),Z1495,Z1495⟩,Z2665,Z3651⟩,⟨⟨Z690,Z5448,Z690,Z690⟩,⟨(R Z1918 u102 102),(R (R Z7355 u34 34) u40 40),(R Z1918 u102 102),(R Z1918 u102 102)⟩,Z2899,Z4144⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4751 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1057 86),(R Z6386 u88 88),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2189,(R Z7594 u34 34),Z2189,Z2189⟩,(R u63 Z3137 63)⟩,⟨⟨Z359,(R Z4981 u100 100),Z359,Z359⟩,⟨Z1341,(R Z6794 u88 88),Z1341,Z1341⟩,⟨Z2381,(R (R Z7752 u34 34) u40 40),Z2381,Z2381⟩,Z3320⟩,⟨⟨(R u79 Z543 79),(R Z5235 u84 84),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z7072 u34 34),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,(R u49 Z2717 49),Z3810⟩,⟨⟨Z716,Z5502,Z716,Z716⟩,⟨(R (R (R Z2002 u40 40) u47 47) u167 167),(R Z7424 u34 34),(R (R (R Z2002 u40 40) u47 47) u167 167),(R (R (R Z2002 u40 40) u47 47) u167 167)⟩,(R u113 Z2946 113),(R Z4236 u84 84)⟩⟩,⟨⟨⟨Z164,Z4801,Z164,Z164⟩,⟨Z1136,Z6490,Z1136,Z1136⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),(R Z7648 u34 34),(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,Z3195⟩,⟨⟨(R Z404 u88 88),Z5041,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1393,Z6827,Z1393,Z1393⟩,⟨(R u113 Z2534 113),(R Z7802 u40 40),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3412⟩,⟨⟨Z593,(R (R Z5272 u84 84) u100 100),Z593,Z593⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7125,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2781,Z3954⟩,⟨⟨(R u79 Z746 79),Z5707,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z7491 u34 34) u88 88),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,(R u90 Z2995 90),Z4440⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4865 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1192,(R Z6558 u34 34),Z1192,Z1192⟩,⟨Z2330,(R (R Z7690 u34 34) u40 40),Z2330,Z2330⟩,Z3224⟩,⟨⟨(R u65 Z449 65),Z5090,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z6865 u40 40),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,(R u113 Z2623 113),Z3546⟩,⟨⟨(R u15 Z633 15),(R Z5301 u84 84),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1815 u100 100),(R (R Z7310 u34 34) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u127 Z2849 127),Z4052⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5992 u34 34),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2122,(R Z7518 u88 88),Z2122,Z2122⟩,(R u127 Z3050 127),(R Z4564 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4692,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z980,Z6302,Z980,Z980⟩,⟨Z2169,(R Z7556 u88 88),Z2169,Z2169⟩,(R u108 Z3109 108)⟩,⟨⟨(R u15 Z320 15),(R Z4929 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1321 90),Z6744,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2358,(R Z7737 u34 34),Z2358,Z2358⟩,(R u127 Z3258 127)⟩,⟨⟨Z498,Z5191,Z498,Z498⟩,⟨(R u32 Z1503 32),Z6988,(R u32 Z1503 32),(R u32 Z1503 32)⟩,Z2670,Z3704⟩,⟨⟨(R (R Z695 u16 16) u142 142),(R Z5465 u100 100),(R (R Z695 u16 16) u142 142),(R (R Z695 u16 16) u142 142)⟩,⟨Z1923,(R Z7360 u34 34),Z1923,Z1923⟩,(R Z2909 u88 88),Z4168⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4761,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z6398 u88 88),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R (R (R Z2212 u44 44) u47 47) u171 171),Z7627,(R (R (R Z2212 u44 44) u47 47) u171 171),(R (R (R Z2212 u44 44) u47 47) u171 171)⟩,(R u127 Z3152 127)⟩,⟨⟨(R (R (R Z378 u16 16) u40 40) u136 136),Z4990,(R (R (R Z378 u16 16) u40 40) u136 136),(R (R (R Z378 u16 16) u40 40) u136 136)⟩,⟨(R (R Z1364 u31 31) u155 155),(R Z6802 u88 88),(R (R Z1364 u31 31) u155 155),(R (R Z1364 u31 31) u155 155)⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z7757 u34 34),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3325⟩,⟨⟨(R u79 Z551 79),(R Z5241 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7087 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2732 113),Z3823⟩,⟨⟨Z720,(R Z5610 u100 100),Z720,Z720⟩,⟨Z2009,Z7440,Z2009,Z2009⟩,(R u113 Z2955 113),Z4320⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4810,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z1167,Z6518,Z1167,Z1167⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),Z7656,(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,(R (R Z3200 u64 64) u190 190)⟩,⟨⟨(R u1 Z411 1),Z5056,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u32 Z1401 32),Z6831,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u49 Z2542 49),(R Z7829 u40 40),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3428⟩,⟨⟨Z602,(R Z5285 u84 84),Z602,Z602⟩,⟨Z1765,(R Z7131 u34 34),Z1765,Z1765⟩,(R (R Z2800 u102 102) u114 114),(R Z3984 u84 84)⟩,⟨⟨(R u79 Z750 79),(R Z5781 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2084,(R Z7501 u88 88),Z2084,Z2084⟩,(R u90 Z3004 90),Z4460⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4888,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1202 32),(R Z6566 u34 34),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2340,(R Z7695 u34 34),Z2340,Z2340⟩,Z3228⟩,⟨⟨Z459,Z5101,Z459,Z459⟩,⟨Z1454,Z6880,Z1454,Z1454⟩,(R u113 Z2634 113),Z3557⟩,⟨⟨(R u79 Z647 79),(R Z5306 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R (R Z1840 u34 34) u40 40) u44 44) u164 164),(R Z7322 u34 34),(R (R (R (R Z1840 u34 34) u40 40) u44 44) u164 164),(R (R (R (R Z1840 u34 34) u40 40) u44 44) u164 164)⟩,Z2859,Z4076⟩,⟨⟨Z940,Z6056,Z940,Z940⟩,⟨Z2131,(R (R Z7522 u34 34) u88 88),Z2131,Z2131⟩,(R u127 Z3061 127),(R Z4584 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4640,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z963,Z6088,Z963,Z963⟩,⟨Z2142,(R (R Z7528 u34 34) u88 88),Z2142,Z2142⟩,Z3086⟩,⟨⟨(R u38 Z265 38),Z4906,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R u90 Z1262 90),Z6628,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2345,Z7708,Z2345,Z2345⟩,(R (R (R u63 (R (R Z3247 u31 31) u47 47) 63) u64 64) u191 191)⟩,⟨⟨(R Z482 u26 26),Z5135,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R (R Z1470 u31 31) u157 157),(R Z6922 u34 34),(R (R Z1470 u31 31) u157 157),(R (R Z1470 u31 31) u157 157)⟩,Z2652,Z3602⟩,⟨⟨(R u79 Z659 79),Z5436,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u38 Z1874 38),Z7340,(R u38 Z1874 38),(R u38 Z1874 38)⟩,(R (R (R Z2884 u40 40) u64 64) u184 184),Z4104⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4728,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1023,Z6336,Z1023,Z1023⟩,⟨(R u108 Z2176 108),(R Z7568 u34 34),(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3115⟩,⟨⟨(R u79 Z340 79),(R Z4936 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1327 90),Z6775,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u48 (R u38 Z2363 38) 48),(R Z7742 u34 34),(R u48 (R u38 Z2363 38) 48),(R u48 (R u38 Z2363 38) 48)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z513 15),(R Z5214 u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z6995 u34 34),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,(R (R (R Z2696 u84 84) u100 100) u114 114),Z3769⟩,⟨⟨Z706,Z5482,Z706,Z706⟩,⟨(R (R (R u38 (R Z1945 u34 34) 38) u40 40) u166 166),Z7396,(R (R (R u38 (R Z1945 u34 34) 38) u40 40) u166 166),(R (R (R u38 (R Z1945 u34 34) 38) u40 40) u166 166)⟩,(R u49 Z2921 49),(R Z4196 u84 84)⟩⟩,⟨⟨⟨Z150,(R (R Z4774 u84 84) u100 100),Z150,Z150⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z6412 u34 34),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R u108 Z2223 108),Z7640,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u127 Z3164 127)⟩,⟨⟨Z390,(R Z5018 u100 100),Z390,Z390⟩,⟨Z1376,Z6815,Z1376,Z1376⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7766 u34 34),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3352⟩,⟨⟨Z565,(R Z5251 u84 84),Z565,Z565⟩,⟨(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160),(R Z7108 u34 34),(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160)⟩,(R u113 Z2744 113),Z3866⟩,⟨⟨(R u15 Z732 15),Z5636,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2027,(R Z7449 u34 34),Z2027,Z2027⟩,Z2966,Z4348⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4836,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1180 u88 88),(R Z6536 u34 34),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2315,Z7683,Z2315,Z2315⟩,Z3213⟩,⟨⟨(R u1 Z426 1),(R Z5065 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1412 32),(R Z6839 u34 34),(R u32 Z1412 32),(R u32 Z1412 32)⟩,(R u49 Z2596 49),Z3506⟩,⟨⟨(R u108 Z610 108),(R Z5292 u84 84),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1808,Z7146,Z1808,Z1808⟩,(R u63 Z2826 63),Z4020⟩,⟨⟨(R u79 Z755 79),Z5852,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2108,(R Z7508 u88 88),Z2108,Z2108⟩,(R u63 Z3019 63),Z4488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4656,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z6132 u34 34),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R (R (R Z2157 u34 34) u44 44) u170 170),(R Z7542 u88 88),(R (R (R Z2157 u34 34) u44 44) u170 170),(R (R (R Z2157 u34 34) u44 44) u170 170)⟩,(R (R (R Z3097 u44 44) u64 64) u188 188)⟩,⟨⟨(R u86 Z281 86),Z4918,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u90 Z1268 90),Z6712,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u48 (R u38 Z2350 38) 48),Z7719,(R u48 (R u38 Z2350 38) 48),(R u48 (R u38 Z2350 38) 48)⟩,(R u127 Z3251 127)⟩,⟨⟨Z486,(R Z5156 u100 100),Z486,Z486⟩,⟨Z1492,(R Z6955 u88 88),Z1492,Z1492⟩,Z2661,Z3644⟩,⟨⟨Z677,Z5442,Z677,Z677⟩,⟨Z1897,Z7349,Z1897,Z1897⟩,Z2891,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4741 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1051 86),(R (R Z6362 u34 34) u88 88),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2180,(R (R Z7590 u34 34) u40 40),Z2180,Z2180⟩,Z3124⟩,⟨⟨(R u79 Z346 79),Z4963,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z6779 u88 88),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2367,(R Z7747 u34 34),Z2367,Z2367⟩,Z3317⟩,⟨⟨(R u15 Z531 15),(R Z5219 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u86 Z1535 86),(R Z7000 u34 34),(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R u49 Z2701 49),Z3793⟩,⟨⟨Z712,Z5493,Z712,Z712⟩,⟨Z1989,(R Z7407 u88 88),Z1989,Z1989⟩,(R u49 Z2932 49),(R Z4224 u84 84)⟩⟩,⟨⟨⟨Z160,(R Z4781 u84 84),Z160,Z160⟩,⟨Z1130,Z6464,Z1130,Z1130⟩,⟨(R u108 Z2272 108),(R Z7644 u34 34),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3177⟩,⟨⟨(R Z400 u88 88),Z5035,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1389,(R Z6822 u40 40),Z1389,Z1389⟩,⟨(R u113 Z2530 113),(R Z7797 u40 40),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3372⟩,⟨⟨(R (R (R Z588 u16 16) u44 44) u140 140),(R Z5257 u84 84),(R (R (R Z588 u16 16) u44 44) u140 140),(R (R (R Z588 u16 16) u44 44) u140 140)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7120,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u38 Z2761 38),(R Z3906 u84 84)⟩,⟨⟨(R u79 Z743 79),(R Z5670 u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z7485,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,(R Z2989 u26 26),Z4368⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4860 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1189,(R (R Z6544 u34 34) u40 40),Z1189,Z1189⟩,⟨Z2327,Z7687,Z2327,Z2327⟩,Z3220⟩,⟨⟨(R u65 Z441 65),(R Z5070 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1424 90),(R Z6844 u34 34),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u49 Z2610 49),Z3522⟩,⟨⟨(R u15 Z621 15),(R Z5297 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1812 u100 100),Z7167,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u127 Z2841 127),Z4040⟩,⟨⟨(R u79 Z789 79),(R Z5974 u88 88),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2115,(R (R Z7512 u34 34) u88 88),Z2115,Z2115⟩,(R u63 Z3037 63),Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4676,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z977,(R Z6254 u34 34),Z977,Z977⟩,⟨(R u108 Z2165 108),(R (R Z7550 u40 40) u88 88),(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z3106⟩,⟨⟨(R u15 Z302 15),(R Z4924 u84 84),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u90 Z1317 90),Z6727,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2355,(R Z7733 u34 34),Z2355,Z2355⟩,(R u127 Z3255 127)⟩,⟨⟨Z492,Z5177,Z492,Z492⟩,⟨Z1496,(R Z6975 u40 40),Z1496,Z1496⟩,Z2666,Z3668⟩,⟨⟨Z691,Z5451,Z691,Z691⟩,⟨(R Z1919 u102 102),(R Z7356 u34 34),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z2902,(R Z4152 u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4753,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1058 86),(R Z6388 u88 88),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2203,(R Z7595 u34 34),Z2203,Z2203⟩,(R u63 Z3140 63)⟩,⟨⟨Z365,Z4984,Z365,Z365⟩,⟨Z1343,(R Z6795 u88 88),Z1343,Z1343⟩,⟨Z2384,(R (R Z7753 u34 34) u40 40),Z2384,Z2384⟩,Z3321⟩,⟨⟨(R u79 Z544 79),(R (R Z5237 u84 84) u100 100),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1545 90),Z7078,(R u90 Z1545 90),(R u90 Z1545 90)⟩,(R u49 Z2719 49),Z3811⟩,⟨⟨Z717,Z5507,Z717,Z717⟩,⟨Z2004,Z7430,Z2004,Z2004⟩,(R u113 Z2947 113),(R Z4244 u84 84)⟩⟩,⟨⟨⟨Z165,(R Z4803 u100 100),Z165,Z165⟩,⟨Z1148,(R Z6494 u34 34),Z1148,Z1148⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),(R Z7649 u34 34),(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,Z3196⟩,⟨⟨(R Z405 u88 88),Z5046,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1394,Z6828,Z1394,Z1394⟩,⟨(R u113 Z2535 113),(R Z7819 u40 40),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3415⟩,⟨⟨(R u108 Z595 108),(R (R Z5274 u84 84) u100 100),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7128 u34 34),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u86 Z2783 86),Z3966⟩,⟨⟨(R u79 Z747 79),(R Z5766 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z2081 u100 100) u112 112),(R (R Z7494 u40 40) u88 88),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,(R u90 Z2998 90),Z4444⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4866 u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 Z1199 32),(R Z6560 u34 34),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2331,(R Z7691 u34 34),Z2331,Z2331⟩,Z3225⟩,⟨⟨(R u65 Z450 65),Z5095,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1447,(R Z6866 u40 40),Z1447,Z1447⟩,(R u113 Z2624 113),Z3547⟩,⟨⟨(R u15 Z634 15),(R Z5302 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1817,(R Z7311 u88 88),Z1817,Z1817⟩,(R u127 Z2850 127),(R Z4056 u84 84)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6014,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2125,(R Z7519 u88 88),Z2125,Z2125⟩,(R u127 Z3051 127),(R Z4568 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4700,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z987,Z6306,Z987,Z987⟩,⟨Z2171,(R Z7561 u88 88),Z2171,Z2171⟩,(R u108 Z3111 108)⟩,⟨⟨(R u79 Z328 79),(R Z4930 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z6765 u88 88),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u48 (R u38 Z2359 38) 48),(R Z7738 u34 34),(R u48 (R u38 Z2359 38) 48),(R u48 (R u38 Z2359 38) 48)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u90 Z501 90),Z5192,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u32 Z1504 32),Z6989,(R u32 Z1504 32),(R u32 Z1504 32)⟩,Z2671,Z3706⟩,⟨⟨(R (R Z697 u16 16) u142 142),(R Z5466 u100 100),(R (R Z697 u16 16) u142 142),(R (R Z697 u16 16) u142 142)⟩,⟨(R u38 Z1932 38),(R Z7361 u34 34),(R u38 Z1932 38),(R u38 Z1932 38)⟩,(R Z2910 u88 88),Z4172⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4767,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z6402,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R (R (R Z2214 u44 44) u47 47) u171 171),Z7628,(R (R (R Z2214 u44 44) u47 47) u171 171),(R (R (R Z2214 u44 44) u47 47) u171 171)⟩,(R u127 Z3153 127)⟩,⟨⟨(R (R (R Z379 u16 16) u40 40) u136 136),(R Z4992 u100 100),(R (R (R Z379 u16 16) u40 40) u136 136),(R (R (R Z379 u16 16) u40 40) u136 136)⟩,⟨(R (R Z1366 u31 31) u155 155),(R Z6803 u88 88),(R (R Z1366 u31 31) u155 155),(R (R Z1366 u31 31) u155 155)⟩,⟨(R Z2397 u112 112),(R Z7758 u34 34),(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3326⟩,⟨⟨(R u79 Z555 79),(R Z5244 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7091 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2733 113),Z3842⟩,⟨⟨Z721,(R Z5611 u100 100),Z721,Z721⟩,⟨Z2010,(R Z7444 u34 34),Z2010,Z2010⟩,(R u113 Z2956 113),Z4324⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),Z4811,(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨Z1168,Z6520,Z1168,Z1168⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),(R Z7669 u40 40),(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,(R (R Z3201 u64 64) u190 190)⟩,⟨⟨(R u1 Z414 1),(R Z5058 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1402,(R Z6832 u40 40),Z1402,Z1402⟩,⟨(R u49 Z2543 49),Z7849,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3498⟩,⟨⟨(R u108 Z604 108),(R Z5286 u84 84),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1770,(R Z7133 u34 34),Z1770,Z1770⟩,Z2806,Z3992⟩,⟨⟨(R u79 Z751 79),(R Z5787 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2086,(R (R Z7502 u34 34) u88 88),Z2086,Z2086⟩,(R u90 Z3007 90),Z4464⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4901,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1205 u22 22),(R Z6568 u34 34),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2341,(R Z7696 u34 34),Z2341,Z2341⟩,Z3229⟩,⟨⟨Z460,Z5124,Z460,Z460⟩,⟨Z1455,Z6882,Z1455,Z1455⟩,(R u113 Z2635 113),Z3559⟩,⟨⟨(R u79 Z648 79),(R Z5310 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R Z1843 u40 40) u44 44) u164 164),Z7332,(R (R (R Z1843 u40 40) u44 44) u164 164),(R (R (R Z1843 u40 40) u44 44) u164 164)⟩,Z2866,(R Z4084 u100 100)⟩,⟨⟨Z941,Z6060,Z941,Z941⟩,⟨Z2133,(R (R Z7523 u34 34) u88 88),Z2133,Z2133⟩,(R u127 Z3062 127),(R Z4588 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4644,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z964 u81 81) u84 84),Z6096,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2143,(R (R Z7529 u34 34) u88 88),Z2143,Z2143⟩,(R (R (R Z3092 u44 44) u64 64) u188 188)⟩,⟨⟨(R Z268 u22 22),Z4909,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u90 Z1264 90),Z6690,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2347,Z7711,Z2347,Z2347⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z483 u26 26),Z5136,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1471 u31 31) u157 157),(R Z6936 u34 34),(R (R Z1471 u31 31) u157 157),(R (R Z1471 u31 31) u157 157)⟩,Z2655,Z3603⟩,⟨⟨(R u79 Z660 79),Z5437,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u38 Z1879 38),(R Z7343 u34 34),(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R (R (R Z2885 u40 40) u64 64) u184 184),Z4112⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4732,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1045 u22 22),(R Z6350 u88 88),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u108 Z2177 108),(R Z7578 u34 34),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u108 Z3116 108)⟩,⟨⟨(R u79 Z341 79),Z4958,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z6776,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u48 Z2364 48),(R Z7744 u34 34),(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z518 15),(R Z5215 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1532 90),(R Z6997 u34 34),(R u90 Z1532 90),(R u90 Z1532 90)⟩,(R (R (R Z2697 u84 84) u100 100) u114 114),Z3771⟩,⟨⟨Z708,Z5486,Z708,Z708⟩,⟨(R (R (R u38 (R Z1946 u34 34) 38) u40 40) u166 166),(R Z7399 u88 88),(R (R (R u38 (R Z1946 u34 34) 38) u40 40) u166 166),(R (R (R u38 (R Z1946 u34 34) 38) u40 40) u166 166)⟩,(R u49 Z2926 49),(R Z4204 u84 84)⟩⟩,⟨⟨⟨Z154,(R Z4776 u84 84),Z154,Z154⟩,⟨(R u86 (R u82 Z1121 82) 86),Z6450,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R u108 Z2224 108),Z7641,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u127 Z3165 127)⟩,⟨⟨Z392,(R Z5019 u100 100),Z392,Z392⟩,⟨Z1381,Z6818,Z1381,Z1381⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7767 u34 34),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3355⟩,⟨⟨Z567,(R Z5253 u84 84),Z567,Z567⟩,⟨Z1659,Z7115,Z1659,Z1659⟩,(R u113 Z2745 113),Z3868⟩,⟨⟨(R u15 Z735 15),Z5642,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2028,(R Z7450 u34 34),Z2028,Z2028⟩,Z2976,Z4352⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4839 u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1181,(R Z6538 u34 34),Z1181,Z1181⟩,⟨(R (R Z2318 u47 47) u173 173),Z7684,(R (R Z2318 u47 47) u173 173),(R (R Z2318 u47 47) u173 173)⟩,Z3215⟩,⟨⟨(R u65 Z434 65),(R Z5066 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1413 32),(R Z6840 u34 34),(R u32 Z1413 32),(R u32 Z1413 32)⟩,(R u49 Z2597 49),Z3517⟩,⟨⟨(R u108 Z611 108),(R Z5293 u84 84),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1809,Z7148,Z1809,Z1809⟩,(R u127 Z2834 127),Z4024⟩,⟨⟨(R u79 Z757 79),Z5867,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2110,(R Z7509 u88 88),Z2110,Z2110⟩,(R u63 Z3024 63),Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4664,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z969 u81 81),Z6140,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R (R Z2162 u34 34) u44 44) u170 170),(R Z7545 u88 88),(R (R (R Z2162 u34 34) u44 44) u170 170),(R (R (R Z2162 u34 34) u44 44) u170 170)⟩,Z3099⟩,⟨⟨(R u86 Z287 86),Z4919,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1277,Z6713,Z1277,Z1277⟩,⟨(R u48 Z2351 48),Z7722,(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u90 Z488 90),Z5173,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1493,(R Z6961 u34 34),Z1493,Z1493⟩,Z2663,Z3645⟩,⟨⟨Z688,(R Z5444 u100 100),Z688,Z688⟩,⟨Z1911,Z7350,Z1911,Z1911⟩,Z2896,Z4132⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4748,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1052 86),(R (R Z6364 u34 34) u88 88),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2181,(R Z7591 u34 34),Z2181,Z2181⟩,(R u63 Z3127 63)⟩,⟨⟨Z349,Z4965,Z349,Z349⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z6783 u34 34),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u38 Z2368 38),(R (R Z7750 u34 34) u40 40),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3318⟩,⟨⟨Z536,(R Z5220 u84 84),Z536,Z536⟩,⟨Z1536,Z7031,Z1536,Z1536⟩,(R u49 Z2706 49),Z3794⟩,⟨⟨Z713,Z5494,Z713,Z713⟩,⟨(R (R (R Z1999 u40 40) u47 47) u167 167),(R Z7410 u88 88),(R (R (R Z1999 u40 40) u47 47) u167 167),(R (R (R Z1999 u40 40) u47 47) u167 167)⟩,(R u113 Z2940 113),(R Z4228 u84 84)⟩⟩,⟨⟨⟨Z161,(R Z4782 u84 84),Z161,Z161⟩,⟨Z1133,Z6478,Z1133,Z1133⟩,⟨(R u108 Z2278 108),(R (R Z7645 u34 34) u40 40),(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3186⟩,⟨⟨(R Z402 u88 88),Z5039,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1390,Z6825,Z1390,Z1390⟩,⟨(R u113 Z2531 113),(R Z7799 u40 40),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3375⟩,⟨⟨(R (R (R Z590 u16 16) u44 44) u140 140),(R (R Z5269 u84 84) u100 100),(R (R (R Z590 u16 16) u44 44) u140 140),(R (R (R Z590 u16 16) u44 44) u140 140)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7122,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u38 Z2767 38),Z3922⟩,⟨⟨(R u79 Z744 79),(R Z5671 u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z7489 u88 88),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,(R Z2990 u26 26),Z4424⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4861 u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1190 32),(R Z6548 u34 34),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2328,(R Z7688 u34 34),Z2328,Z2328⟩,Z3222⟩,⟨⟨(R u65 Z446 65),(R Z5071 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1430,(R Z6846 u34 34),Z1430,Z1430⟩,(R u113 Z2621 113),Z3524⟩,⟨⟨(R u15 Z622 15),(R Z5298 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1813 u100 100),(R Z7308 u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u127 Z2846 127),Z4044⟩,⟨⟨(R (R Z810 u96 96) u112 112),Z5982,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z2116,(R (R Z7515 u40 40) u88 88),Z2116,Z2116⟩,(R u127 Z3045 127),Z4512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4684,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z978,(R Z6256 u34 34),Z978,Z978⟩,⟨(R u108 Z2166 108),(R (R Z7551 u40 40) u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u108 Z3107 108)⟩,⟨⟨(R u15 Z308 15),(R Z4925 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1318 90),Z6737,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u38 Z2356 38),(R (R Z7734 u34 34) u40 40),(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u90 Z495 90),Z5186,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1497,(R Z6982 u34 34),Z1497,Z1497⟩,Z2667,Z3697⟩,⟨⟨(R (R Z693 u16 16) u142 142),Z5452,(R (R Z693 u16 16) u142 142),(R (R Z693 u16 16) u142 142)⟩,⟨(R Z1920 u102 102),(R Z7358 u34 34),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R Z2907 u88 88),Z4160⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4756,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1075 u81 81),(R Z6390 u88 88),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2204,(R Z7596 u34 34),Z2204,Z2204⟩,Z3149⟩,⟨⟨(R (R (R Z375 u16 16) u40 40) u136 136),Z4988,(R (R (R Z375 u16 16) u40 40) u136 136),(R (R (R Z375 u16 16) u40 40) u136 136)⟩,⟨(R (R Z1362 u31 31) u155 155),(R (R Z6796 u34 34) u88 88),(R (R Z1362 u31 31) u155 155),(R (R Z1362 u31 31) u155 155)⟩,⟨Z2393,(R Z7755 u34 34),Z2393,Z2393⟩,Z3323⟩,⟨⟨(R u79 Z545 79),(R Z5239 u84 84),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u86 Z1546 86),(R Z7084 u88 88),(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R u113 Z2727 113),Z3813⟩,⟨⟨Z718,Z5508,Z718,Z718⟩,⟨Z2006,(R Z7434 u34 34),Z2006,Z2006⟩,(R u113 Z2952 113),(R Z4248 u84 84)⟩⟩,⟨⟨⟨Z172,Z4806,Z172,Z172⟩,⟨(R (R Z1153 u31 31) u151 151),(R Z6496 u34 34),(R (R Z1153 u31 31) u151 151),(R (R Z1153 u31 31) u151 151)⟩,⟨(R (R u108 Z2291 108) u112 112),(R Z7650 u34 34),(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,Z3197⟩,⟨⟨Z406,Z5054,Z406,Z406⟩,⟨(R u32 Z1399 32),(R Z6829 u34 34),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u113 Z2537 113),(R Z7820 u40 40),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3417⟩,⟨⟨(R u108 Z600 108),(R (R Z5275 u84 84) u100 100),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114),(R Z7129 u34 34),(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114),(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114)⟩,(R u86 Z2788 86),Z3976⟩,⟨⟨(R u79 Z748 79),(R Z5771 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z7497 u88 88),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,(R u90 Z3001 90),Z4448⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4867 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1200 32),(R Z6562 u34 34),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2338,(R Z7693 u34 34),Z2338,Z2338⟩,Z3226⟩,⟨⟨(R u65 Z452 65),Z5096,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1452,Z6878,Z1452,Z1452⟩,(R u113 Z2632 113),Z3553⟩,⟨⟨(R u79 Z645 79),(R Z5304 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1828,(R (R Z7313 u40 40) u88 88),Z1828,Z1828⟩,(R u127 Z2852 127),Z4064⟩,⟨⟨Z917,Z6032,Z917,Z917⟩,⟨Z2128,(R Z7520 u88 88),Z2128,Z2128⟩,(R u127 Z3056 127),(R Z4572 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4704,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z988,(R Z6310 u34 34),Z988,Z988⟩,⟨(R u108 Z2173 108),(R Z7562 u88 88),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3112⟩,⟨⟨(R u79 Z331 79),(R Z4931 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z6767,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u48 Z2360 48),(R Z7739 u34 34),(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u90 Z504 90),(R Z5209 u84 84),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1510,(R Z6992 u34 34),Z1510,Z1510⟩,Z2678,Z3756⟩,⟨⟨Z702,(R Z5468 u100 100),Z702,Z702⟩,⟨(R u38 Z1933 38),(R Z7379 u40 40),(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R Z2911 u88 88),Z4180⟩⟩,⟨⟨⟨Z139,(R Z4769 u84 84),Z139,Z139⟩,⟨(R u86 Z1110 86),Z6404,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u108 Z2217 108),Z7630,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u127 Z3154 127)⟩,⟨⟨Z380,Z4999,Z380,Z380⟩,⟨Z1369,(R Z6804 u88 88),Z1369,Z1369⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z7763 u34 34),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3327⟩,⟨⟨(R u79 Z556 79),(R Z5245 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u32 Z1617 32),(R Z7093 u88 88),(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u113 Z2738 113),Z3847⟩,⟨⟨Z722,(R Z5615 u100 100),Z722,Z722⟩,⟨Z2016,(R Z7445 u34 34),Z2016,Z2016⟩,(R u113 Z2958 113),(R Z4332 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),Z4812,(R (R (R Z191 u66 66) u84 84) u100 100),(R (R (R Z191 u66 66) u84 84) u100 100)⟩,⟨(R Z1176 u88 88),Z6528,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2295,(R Z7670 u40 40),Z2295,Z2295⟩,Z3208⟩,⟨⟨(R u1 Z415 1),(R Z5060 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1403,Z6835,Z1403,Z1403⟩,⟨(R u49 Z2546 49),Z7850,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3500⟩,⟨⟨(R u108 Z606 108),(R Z5289 u84 84),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1788,(R Z7134 u34 34),Z1788,Z1788⟩,(R u63 Z2814 63),Z4000⟩,⟨⟨(R u79 Z752 79),Z5845,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2087,(R Z7504 u88 88),Z2087,Z2087⟩,(R u90 Z3010 90),Z4468⟩⟩,⟨⟨⟨Z244,Z4902,Z244,Z244⟩,⟨Z1235,Z6586,Z1235,Z1235⟩,⟨Z2342,Z7701,Z2342,Z2342⟩,(R u63 Z3237 63)⟩,⟨⟨Z470,Z5125,Z470,Z470⟩,⟨Z1456,(R Z6887 u88 88),Z1456,Z1456⟩,(R u113 Z2636 113),Z3560⟩,⟨⟨(R u79 Z656 79),(R Z5311 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R (R Z1844 u34 34) u40 40) u44 44) u164 164),(R Z7333 u34 34),(R (R (R (R Z1844 u34 34) u40 40) u44 44) u164 164),(R (R (R (R Z1844 u34 34) u40 40) u44 44) u164 164)⟩,Z2872,Z4092⟩,⟨⟨Z960,(R Z6062 u34 34),Z960,Z960⟩,⟨Z2134,(R (R (R Z7524 u34 34) u40 40) u88 88),Z2134,Z2134⟩,(R u127 Z3063 127),Z4624⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4648,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z965 u81 81) u84 84),Z6100,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2146,(R (R Z7530 u34 34) u88 88),Z2146,Z2146⟩,(R (R (R Z3094 u44 44) u64 64) u188 188)⟩,⟨⟨Z275,(R Z4911 u100 100),Z275,Z275⟩,⟨(R u90 Z1265 90),Z6696,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2348,(R Z7715 u40 40),Z2348,Z2348⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z484 u26 26),(R Z5154 u100 100),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1490,(R Z6948 u88 88),Z1490,Z1490⟩,Z2657,Z3613⟩,⟨⟨Z669,Z5440,Z669,Z669⟩,⟨(R u38 Z1880 38),Z7344,(R u38 Z1880 38),(R u38 Z1880 38)⟩,Z2886,Z4116⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4734 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1046 u22 22),(R Z6354 u88 88),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 Z2178 108),(R Z7588 u34 34),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u108 Z3117 108)⟩,⟨⟨(R u79 Z343 79),Z4959,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z6777,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R u38 Z2365 38),(R Z7745 u34 34),(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z519 15),(R Z5216 u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1533 90),(R Z6998 u34 34),(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R (R (R Z2699 u84 84) u100 100) u114 114),Z3773⟩,⟨⟨Z710,Z5491,Z710,Z710⟩,⟨(R (R (R u38 (R Z1950 u34 34) 38) u40 40) u166 166),(R (R Z7401 u34 34) u88 88),(R (R (R u38 (R Z1950 u34 34) 38) u40 40) u166 166),(R (R (R u38 (R Z1950 u34 34) 38) u40 40) u166 166)⟩,(R u49 Z2929 49),(R Z4208 u84 84)⟩⟩,⟨⟨⟨Z158,(R Z4777 u84 84),Z158,Z158⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z6454 u34 34),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2241,Z7642,Z2241,Z2241⟩,(R u127 Z3166 127)⟩,⟨⟨Z394,(R Z5020 u100 100),Z394,Z394⟩,⟨Z1382,(R Z6819 u34 34),Z1382,Z1382⟩,⟨(R u49 Z2515 49),(R Z7768 u34 34),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3357⟩,⟨⟨Z579,(R Z5255 u84 84),Z579,Z579⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7118 u34 34),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2750,Z3869⟩,⟨⟨(R (R (R (R (R u15 Z741 15) u16 16) u31 31) u47 47) u143 143),Z5650,(R (R (R (R (R u15 Z741 15) u16 16) u31 31) u47 47) u143 143),(R (R (R (R (R u15 Z741 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z2029,(R Z7451 u34 34),Z2029,Z2029⟩,Z2977,Z4360⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4847,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1187 32),(R Z6540 u34 34),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R (R Z2319 u47 47) u173 173),Z7685,(R (R Z2319 u47 47) u173 173),(R (R Z2319 u47 47) u173 173)⟩,Z3217⟩,⟨⟨(R u65 Z437 65),(R Z5067 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1414,(R (R Z6841 u34 34) u40 40),Z1414,Z1414⟩,(R u49 Z2598 49),Z3519⟩,⟨⟨Z612,(R Z5295 u84 84),Z612,Z612⟩,⟨Z1810,(R Z7154 u40 40),Z1810,Z1810⟩,(R u127 Z2837 127),Z4028⟩,⟨⟨(R u79 Z785 79),Z5868,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2112,(R Z7510 u88 88),Z2112,Z2112⟩,(R u63 Z3025 63),Z4496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4668,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z975,Z6156,Z975,Z975⟩,⟨(R u108 Z2163 108),(R (R Z7548 u40 40) u88 88),(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R u108 Z3100 108)⟩,⟨⟨(R (R Z295 u66 66) u102 102),Z4920,(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨(R Z1287 u81 81),Z6720,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u48 Z2352 48),Z7727,(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u127 Z3253 127)⟩,⟨⟨Z489,Z5175,Z489,Z489⟩,⟨Z1494,Z6971,Z1494,Z1494⟩,Z2664,Z3649⟩,⟨⟨Z689,Z5447,Z689,Z689⟩,⟨Z1912,(R Z7353 u34 34),Z1912,Z1912⟩,Z2897,Z4140⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4749,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1053 86),(R Z6372 u88 88),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2187,(R Z7593 u34 34),Z2187,Z2187⟩,(R u63 Z3128 63)⟩,⟨⟨Z353,Z4979,Z353,Z353⟩,⟨(R u90 Z1337 90),(R Z6793 u88 88),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2380,(R (R Z7751 u34 34) u40 40),Z2380,Z2380⟩,Z3319⟩,⟨⟨(R u79 Z539 79),(R Z5221 u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z7058 u34 34),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,(R u49 Z2707 49),Z3799⟩,⟨⟨Z715,Z5501,Z715,Z715⟩,⟨(R (R (R Z2001 u40 40) u47 47) u167 167),(R Z7413 u34 34),(R (R (R Z2001 u40 40) u47 47) u167 167),(R (R (R Z2001 u40 40) u47 47) u167 167)⟩,(R u113 Z2943 113),(R Z4232 u84 84)⟩⟩,⟨⟨⟨Z162,(R Z4783 u84 84),Z162,Z162⟩,⟨Z1135,Z6482,Z1135,Z1135⟩,⟨(R u108 Z2284 108),(R Z7646 u34 34),(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3194⟩,⟨⟨(R Z403 u88 88),Z5040,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1392,Z6826,Z1392,Z1392⟩,⟨(R u113 Z2532 113),(R Z7800 u40 40),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3376⟩,⟨⟨(R (R (R Z591 u16 16) u44 44) u140 140),(R (R Z5270 u84 84) u100 100),(R (R (R Z591 u16 16) u44 44) u140 140),(R (R (R Z591 u16 16) u44 44) u140 140)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7124,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2775 u22 22),Z3946⟩,⟨⟨(R u79 Z745 79),Z5706,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z7490 u88 88),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,Z2992,(R Z4432 u100 100)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4863 u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u32 Z1191 32),(R Z6556 u34 34),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2329,(R Z7689 u34 34),Z2329,Z2329⟩,Z3223⟩,⟨⟨(R u65 Z447 65),(R Z5072 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1436 90),(R Z6847 u34 34),(R u90 Z1436 90),(R u90 Z1436 90)⟩,(R u113 Z2622 113),Z3525⟩,⟨⟨(R u15 Z632 15),(R Z5300 u84 84),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1814 u100 100),(R Z7309 u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u127 Z2847 127),Z4048⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5990 u34 34),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2121,(R Z7516 u88 88),Z2121,Z2121⟩,(R u127 Z3049 127),(R Z4560 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4688,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z979,(R Z6294 u88 88),Z979,Z979⟩,⟨Z2168,(R Z7555 u88 88),Z2168,Z2168⟩,Z3108⟩,⟨⟨(R u15 Z309 15),(R (R Z4927 u84 84) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z6738 u34 34),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R u38 Z2357 38),(R Z7735 u34 34),(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u90 Z497 90),Z5190,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1500,(R Z6985 u40 40),Z1500,Z1500⟩,Z2669,Z3703⟩,⟨⟨(R (R Z694 u16 16) u142 142),Z5453,(R (R Z694 u16 16) u142 142),(R (R Z694 u16 16) u142 142)⟩,⟨(R Z1922 u102 102),(R Z7359 u34 34),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R Z2908 u88 88),Z4164⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4758 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z6396 u88 88),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R (R (R Z2210 u44 44) u47 47) u171 171),Z7620,(R (R (R Z2210 u44 44) u47 47) u171 171),(R (R (R Z2210 u44 44) u47 47) u171 171)⟩,(R u127 Z3151 127)⟩,⟨⟨(R (R (R Z377 u16 16) u40 40) u136 136),Z4989,(R (R (R Z377 u16 16) u40 40) u136 136),(R (R (R Z377 u16 16) u40 40) u136 136)⟩,⟨(R (R Z1363 u31 31) u155 155),(R Z6797 u88 88),(R (R Z1363 u31 31) u155 155),(R (R Z1363 u31 31) u155 155)⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z7756 u34 34),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,Z3324⟩,⟨⟨(R u79 Z550 79),(R Z5240 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7085 u34 34) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2731 113),Z3814⟩,⟨⟨Z719,Z5597,Z719,Z719⟩,⟨Z2007,Z7436,Z2007,Z2007⟩,(R u113 Z2953 113),(R Z4252 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z4807,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨(R (R Z1154 u31 31) u151 151),Z6504,(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩,⟨(R u108 (R Z2292 u100 100) 108),(R Z7651 u34 34),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,(R (R Z3198 u64 64) u190 190)⟩,⟨⟨(R u1 Z408 1),Z5055,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u32 Z1400 32),Z6830,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R Z7827 u40 40),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,Z3418⟩,⟨⟨(R u108 Z601 108),(R (R Z5276 u84 84) u100 100),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R Z7130 u34 34) u40 40),(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,(R u86 Z2794 86),Z3980⟩,⟨⟨(R u79 Z749 79),(R Z5772 u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2083,(R Z7500 u88 88),Z2083,Z2083⟩,Z3003,Z4452⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4886,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1201,(R Z6564 u34 34),Z1201,Z1201⟩,⟨Z2339,(R Z7694 u34 34),Z2339,Z2339⟩,Z3227⟩,⟨⟨Z455,Z5099,Z455,Z455⟩,⟨Z1453,Z6879,Z1453,Z1453⟩,(R u113 Z2633 113),Z3555⟩,⟨⟨(R u79 Z646 79),(R Z5305 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R (R Z1839 u34 34) u40 40) u44 44) u164 164),(R Z7317 u88 88),(R (R (R (R Z1839 u34 34) u40 40) u44 44) u164 164),(R (R (R (R Z1839 u34 34) u40 40) u44 44) u164 164)⟩,Z2855,Z4072⟩,⟨⟨Z922,(R Z6048 u88 88),Z922,Z922⟩,⟨Z2130,(R Z7521 u88 88),Z2130,Z2130⟩,(R u127 Z3057 127),(R Z4580 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4708,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z989,(R Z6312 u34 34),Z989,Z989⟩,⟨(R u108 Z2174 108),(R Z7563 u88 88),(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u108 Z3113 108)⟩,⟨⟨(R u79 Z334 79),(R Z4934 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1324 90),Z6768,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u48 Z2361 48),(R Z7740 u34 34),(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u127 Z3261 127)⟩,⟨⟨(R Z507 u66 66),(R Z5210 u84 84),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u32 Z1516 32),(R Z6993 u34 34),(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R (R Z2694 u100 100) u114 114),Z3765⟩,⟨⟨Z704,(R Z5470 u100 100),Z704,Z704⟩,⟨(R u38 Z1934 38),(R Z7380 u40 40),(R u38 Z1934 38),(R u38 Z1934 38)⟩,Z2912,Z4184⟩⟩,⟨⟨⟨Z141,(R Z4771 u84 84),Z141,Z141⟩,⟨(R u86 Z1112 86),Z6406,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u108 Z2218 108),(R Z7633 u34 34),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u127 Z3162 127)⟩,⟨⟨Z383,Z5000,Z383,Z383⟩,⟨Z1370,(R Z6805 u88 88),Z1370,Z1370⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z7764 u34 34),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,Z3328⟩,⟨⟨(R u79 Z557 79),(R Z5246 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160),(R Z7097 u34 34),(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160)⟩,(R u113 Z2739 113),Z3848⟩,⟨⟨Z723,(R Z5616 u100 100),Z723,Z723⟩,⟨Z2024,(R (R Z7446 u34 34) u40 40),Z2024,Z2024⟩,Z2961,Z4340⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u84 84) u100 100),Z4831,(R (R (R Z193 u66 66) u84 84) u100 100),(R (R (R Z193 u66 66) u84 84) u100 100)⟩,⟨(R Z1177 u88 88),Z6532,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2300,Z7675,Z2300,Z2300⟩,Z3209⟩,⟨⟨(R u1 Z421 1),(R Z5061 u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1404,Z6836,Z1404,Z1404⟩,Z2594,Z3501⟩,⟨⟨(R u108 Z607 108),(R Z5290 u84 84),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1789,(R Z7135 u34 34),Z1789,Z1789⟩,(R u63 Z2815 63),Z4004⟩,⟨⟨(R u79 Z753 79),Z5850,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2089,(R (R Z7505 u40 40) u88 88),Z2089,Z2089⟩,(R Z3012 u114 114),(R Z4476 u100 100)⟩⟩,⟨⟨⟨Z247,Z4903,Z247,Z247⟩,⟨(R Z1259 u26 26),Z6616,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2343,(R Z7705 u40 40),Z2343,Z2343⟩,(R u63 Z3238 63)⟩,⟨⟨Z472,Z5126,Z472,Z472⟩,⟨(R (R Z1468 u31 31) u157 157),(R Z6891 u34 34),(R (R Z1468 u31 31) u157 157),(R (R Z1468 u31 31) u157 157)⟩,Z2645,Z3561⟩,⟨⟨(R u79 Z657 79),(R Z5312 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1871,(R Z7336 u40 40),Z1871,Z1871⟩,(R (R (R Z2880 u40 40) u64 64) u184 184),Z4096⟩,⟨⟨Z961,(R Z6064 u34 34),Z961,Z961⟩,⟨Z2135,(R (R Z7525 u34 34) u88 88),Z2135,Z2135⟩,Z3068,Z4628⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32815 ok32815)
