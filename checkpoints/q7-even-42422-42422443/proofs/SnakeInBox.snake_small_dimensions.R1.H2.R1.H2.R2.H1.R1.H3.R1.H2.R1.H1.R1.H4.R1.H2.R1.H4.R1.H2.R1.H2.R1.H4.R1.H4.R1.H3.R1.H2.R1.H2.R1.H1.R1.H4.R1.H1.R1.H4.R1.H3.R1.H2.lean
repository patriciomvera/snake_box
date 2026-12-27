import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s35048 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326259) (lf 9002677717688710758412) (lf 90117)) (node (lf 88255274414894044026257412) (lf 136350381572148) (lf 990906273405468740) (lf 88255274414894044026257412)) (node (lf 6778691653) (lf 9150548923247225389096) (lf 6778691653) (lf 6778691653)) (node (lf 843847) (lf 909808494965243924) (lf 843847) (lf 843847))) (node (node (lf 756683911430455428) (lf 3375457) (lf 801722104780570644) (lf 756683911430455428)) (node (lf 8633913991695816810658) (lf 1080981565829988387) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8781650092016033906830) (lf 819750793317351470) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 925805) (lf 1004403883919212594) (lf 925805) (lf 925805))) (node (node (lf 79724123619464) (lf 927831143100301328) (lf 828752495953510436) (lf 79724123619464)) (node (lf 92487031319406406267060242) (lf 1134986279256490000) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 134704470319253) (lf 9298239977124063477814) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121131065) (lf 1098987168514957382) (lf 8121131065) (lf 8121131065))) (node (node (lf 14698127515) (lf 1116985074618228776) (lf 9002902914162754109482) (lf 14698127515)) (node (lf 12416639145) (lf 8855419025868775440412) (lf 12416639145) (lf 12416639145)) (node (lf 16980353243) (lf 765686709819359240) (lf 16980353243) (lf 16980353243)) (node (lf 8658067553) (lf 6789149491433807593480) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1204363) (lf 3326269) (lf 9002812825677532119052) (lf 1204363)) (node (lf 100616656707719) (lf 1080971125167358006) (lf 9003002008747719229510) (lf 100616656707719)) (node (lf 663623) (lf 8264925065921484406828) (lf 663623) (lf 663623)) (node (lf 991345) (lf 122606552907812) (lf 991345) (lf 991345))) (node (node (lf 15944059559947) (lf 3244397) (lf 909808493555908628) (lf 15944059559947)) (node (lf 4094009357) (lf 1135030264486920288) (lf 4094009357) (lf 4094009357)) (node (lf 132506252353743) (lf 8855401021365870575662) (lf 132506252353743) (lf 132506252353743)) (node (lf 16443662547) (lf 122607895085112) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161240211) (lf 756694358065217564) (lf 990882084149559332) (lf 14161240211)) (node (lf 64325524299827) (lf 8855419019271705673744) (lf 64325524299827) (lf 64325524299827)) (node (lf 15101255893) (lf 8043744299713359953998) (lf 15101255893) (lf 15101255893)) (node (lf 16846250203) (lf 1098992666073096272) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663780156267462668) (lf 963877534184423468) (lf 891810587452407858) (lf 85837127663780156267462668)) (node (lf 103916399583387) (lf 8043555127638289121320) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843423) (lf 945830694914506760) (lf 1843423) (lf 1843423)) (node (lf 3195139) (lf 9002776794681489833992) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630814725) (lf 3195211) (lf 9002947933666353479692) (lf 4630814725)) (node (lf 2751782921) (lf 1135009371618508858) (lf 2751782921) (lf 2751782921)) (node (lf 15772278987) (lf 8855256905078282829868) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930667) (lf 801731999512805414) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10537279629) (lf 3219847) (lf 8117513229723985657876) (lf 10537279629)) (node (lf 1433647) (lf 7600815242275805528080) (lf 1433647) (lf 1433647)) (node (lf 102158438020455122562727954) (lf 1116994970222805044) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329300533) (lf 1004413780195098684) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 954848892909928580) (lf 963877533110681628) (lf 9002812839971183280166) (lf 954848892909928580)) (node (lf 93091568025198314593222676) (lf 8855193845887406506012) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 138003542139091) (lf 9298140914424935563348) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067049149) (lf 6567671468958578475016) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 270363) (lf 878301994572759086) (lf 945857082321043512) (lf 270363)) (node (lf 33538661785629) (lf 927833887449972776) (lf 33538661785629) (lf 33538661785629)) (node (lf 942187) (lf 828739303625916428) (lf 942187) (lf 942187)) (node (lf 3277077) (lf 9002839845076273135624) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355786375) (lf 3424597) (lf 6789149498030877360148) (lf 13355786375)) (node (lf 92919873962120) (lf 963886881576763476) (lf 92919873962120) (lf 92919873962120)) (node (lf 61028197556295) (lf 8855392013067104190508) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449927727) (lf 1099000915765919782) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745222795) (lf 107214866432035) (lf 7305676355290286866468) (lf 11745222795)) (node (lf 3154452497) (lf 9150359758868735950864) (lf 3154452497) (lf 3154452497)) (node (lf 64327672045651) (lf 1135026961187029044) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147507) (lf 120952655151172) (lf 8121147507) (lf 8121147507))) (node (node (lf 12416376969) (lf 92363473453096) (lf 7748434245155675324458) (lf 12416376969)) (node (lf 828762948696850582) (lf 954848888547082268) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725718605853) (lf 9298239996915272777818) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007679) (lf 7748299118475156291592) (lf 1007679) (lf 1007679))) (node (node (lf 6509830161) (lf 1135014320159031342) (lf 7674737350748855124028) (lf 6509830161)) (node (lf 516151) (lf 8264979106917989695528) (lf 516151) (lf 516151)) (node (lf 1597603) (lf 1098955282677751820) (lf 1597603) (lf 1597603)) (node (lf 3326245) (lf 7748524298456525225992) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 155655) (lf 3408183) (lf 6789140486433576091660) (lf 155655)) (node (lf 1026915284316102818) (lf 138551552344116) (lf 1098993765584617540) (lf 1026915284316102818)) (node (lf 6912860231) (lf 9150566937645734903848) (lf 6912860231) (lf 6912860231)) (node (lf 16040911047) (lf 1004418175557320724) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033517067) (lf 3490145) (lf 7453313349478921994260) (lf 5033517067)) (node (lf 1417261) (lf 1135024764781297750) (lf 1417261) (lf 1417261)) (node (lf 5436465169) (lf 1116988373152989230) (lf 5436465169) (lf 5436465169)) (node (lf 140753663541456) (lf 122607492431922) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 114358941221000) (lf 963859940119330832) (lf 9002839860469435924516) (lf 114358941221000)) (node (lf 133603213598867) (lf 7822257235954015617040) (lf 133603213598867) (lf 133603213598867)) (node (lf 134705007206549) (lf 8265096210403906191418) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712114361) (lf 1004418179181199434) (lf 16712114361) (lf 16712114361))) (node (node (lf 14698111115) (lf 783720904101576748) (lf 9002956957358282653738) (lf 14698111115)) (node (lf 16711622825) (lf 9150593952646429409308) (lf 16711622825) (lf 16711622825)) (node (lf 16980386013) (lf 828737104602660872) (lf 16980386013) (lf 16980386013)) (node (lf 17249050873) (lf 7674593206973476683784) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1597587) (lf 3195205) (lf 9002839847275296391180) (lf 1597587)) (node (lf 8486322024707362447522) (lf 927843788759089210) (lf 9002956978249003581520) (lf 8486322024707362447522)) (node (lf 565257) (lf 819749693805723692) (lf 565257) (lf 565257)) (node (lf 13282196226605658701864) (lf 1004413778584485924) (lf 13282196226605658701864) (lf 13282196226605658701864))) (node (node (lf 9887652997285959254020) (lf 3285391) (lf 81371108769812) (lf 9887652997285959254020)) (node (lf 59927477723173) (lf 1135039060579942512) (lf 59927477723173) (lf 59927477723173)) (node (lf 15101206673) (lf 9298140893534214635566) (lf 15101206673) (lf 15101206673)) (node (lf 16846315731) (lf 1004413779926663224) (lf 16846315731) (lf 16846315731))) (node (node (lf 29139004465171) (lf 783715955829489692) (lf 8117459195324550135844) (lf 29139004465171)) (node (lf 33538930286629) (lf 9298167898639304491024) (lf 33538930286629) (lf 33538930286629)) (node (lf 1843415) (lf 9298140911126400680014) (lf 1843415) (lf 1843415)) (node (lf 68727329366109) (lf 122609640243282) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506572230805) (lf 1008913530458210348) (lf 7674737345251296985138) (lf 121506572230805)) (node (lf 846779546229620890) (lf 9297933724652820332584) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1843297) (lf 74774039224328) (lf 1843297) (lf 1843297)) (node (lf 3293443) (lf 7305712368694143107080) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000375941) (lf 3342667) (lf 6272631656766815633428) (lf 10000375941)) (node (lf 31338833158153) (lf 963883580894396494) (lf 31338833158153) (lf 31338833158153)) (node (lf 8634058124478159274122) (lf 8264979109117012951084) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68726792429613) (lf 91265841004582) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 11610988677) (lf 3441021) (lf 6567788577942053109796) (lf 11610988677)) (node (lf 96218744414351) (lf 9150341744470226436112) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410819158163) (lf 981901273039798324) (lf 120410819158163) (lf 120410819158163)) (node (lf 112434676543674628493180980) (lf 103361341546556) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1237139) (lf 1008913529384468508) (lf 8117396146029278461990) (lf 1237139)) (node (lf 30239992635415) (lf 774704901304713244) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410684874907) (lf 9150666041026793046100) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104664395965) (lf 7305541231908302716936) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 778267) (lf 954858789453594670) (lf 7674737348549831868472) (lf 778267)) (node (lf 11658900734476825231388) (lf 1080956277062271016) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1990885) (lf 76972189843468) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 7674692286165279014920) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355901063) (lf 3424599) (lf 9002758786880050085908) (lf 13355901063)) (node (lf 1400875) (lf 1080980466318344227) (lf 1400875) (lf 1400875)) (node (lf 131405666967755) (lf 8855401020266358947884) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194319) (lf 1004411579963850794) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892968591) (lf 734172510832263184) (lf 8117333094534983532580) (lf 13892968591)) (node (lf 7583670313) (lf 6862972500923845558288) (lf 7583670313) (lf 7583670313)) (node (lf 64327135158293) (lf 1117024657037197364) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986798647) (lf 134148203995204) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220745) (lf 837761900606865448) (lf 828755794488393770) (lf 1220745)) (node (lf 1107986125593821334) (lf 1116978477548339228) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725718556701) (lf 9298276029010826690656) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105583) (lf 6125057697579801018376) (lf 2105583) (lf 2105583))) (node (node (lf 352291) (lf 113260637044788) (lf 9002947960054632546364) (lf 352291)) (node (lf 17181409464) (lf 7822347321140702724136) (lf 17181409464) (lf 17181409464)) (node (lf 958565) (lf 1004393986301149204) (lf 958565) (lf 958565)) (node (lf 3309863) (lf 9002920909869565952008) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3178809) (lf 7674584201973245181964) (lf 1138821)) (node (lf 1368103) (lf 927848737836482614) (lf 7674755370644922777670) (lf 1368103)) (node (lf 1035945575865442498) (lf 9298167911833444024360) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15503777959) (lf 122605479493652) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 3195235) (lf 828743702544842772) (lf 13624254603)) (node (lf 7315234859) (lf 1080983768276009050) (lf 7315234859) (lf 7315234859)) (node (lf 7584096337) (lf 8264979110216524578862) (lf 7584096337) (lf 7584096337)) (node (lf 140753663541456) (lf 936846585403932722) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 5570453523) (lf 1008895936393117712) (lf 7674692301558441803812) (lf 5570453523)) (node (lf 1089973376418857106) (lf 8855364976076177129488) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12617996332616565440534) (lf 8855446063959214129210) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8389615723) (lf 1098989367538212938) (lf 8389615723) (lf 8389615723))) (node (node (lf 18143888187405) (lf 819749701120606252) (lf 828760192534904882) (lf 18143888187405)) (node (lf 33539064487979) (lf 9298275991627431346204) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053717661) (lf 74773166587912) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249018097) (lf 9002758780282980319240) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 936825693676273676) (lf 1409359877)) (node (lf 1384489) (lf 963872585778118714) (lf 1098999263142969436) (lf 1384489)) (node (lf 58829979639883) (lf 963864884029063212) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742763) (lf 1004418176631062564) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731940491) (lf 3252619) (lf 8117459186528457113620) (lf 9731940491)) (node (lf 95119232770189) (lf 6420169578360718196752) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 9150666020136072118318) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 990893079467360312) (lf 2007157) (lf 2007157))) (node (node (lf 10182981046450943836164) (lf 878301993364799516) (lf 9002947946860493013028) (lf 10182981046450943836164)) (node (lf 64325255864357) (lf 6346436651858344083484) (lf 64325255864357) (lf 64325255864357)) (node (lf 2040021) (lf 9298239990318203011150) (lf 2040021) (lf 2040021)) (node (lf 114852675792889672658419804) (lf 1098999263142838335) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506572181645) (lf 1080971124496269356) (lf 9002920932959310135346) (lf 121506572181645)) (node (lf 1126002723126591642) (lf 7600842277067709333544) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 106390194929471084095471648) (lf 666609717040283660) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3457287) (lf 6936804508817045258248) (lf 3457287) (lf 3457287)))) (node (node (node (lf 1105927) (lf 3490127) (lf 738671707312914452) (lf 1105927)) (node (lf 335881) (lf 1008919577168183374) (lf 335881) (lf 335881)) (node (lf 14832771213) (lf 7822347323339725979692) (lf 14832771213) (lf 14832771213)) (node (lf 13429788193594314407980) (lf 1004413778718703654) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1140973575) (lf 3383707) (lf 7453232293481722200100) (lf 1140973575)) (node (lf 96218677297294) (lf 6715389541134645952528) (lf 96218677297294) (lf 96218677297294)) (node (lf 133605361344659) (lf 1135023662652096564) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104664461525) (lf 108858027065412) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12282159251) (lf 1134996726765027356) (lf 1098969576328691750) (lf 12282159251)) (node (lf 93696104730989123407855638) (lf 8043555121041219354652) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 9150566962934502342742) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1139548161054572732) (lf 6051198663690790535176) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1269903) (lf 981891932828155950) (lf 9002956965054864048184) (lf 1269903)) (node (lf 103916399599773) (lf 7896026211044618059816) (lf 103916399599773) (lf 103916399599773)) (node (lf 1990887) (lf 909804096918732812) (lf 1990887) (lf 1990887)) (node (lf 3473695) (lf 9002857859474782650376) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2751602697) (lf 3391835) (lf 765693307761541140) (lf 2751602697)) (node (lf 90068884532266470469812234) (lf 1117009268907638868) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405666967695) (lf 8855419034664868462636) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911055) (lf 1004418177033715754) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140957193) (lf 774708755769425936) (lf 6936777502612443775012) (lf 1140957193)) (node (lf 1369155862459154472) (lf 9150368766067990708240) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 64327135043605) (lf 8265069186607118663734) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130743) (lf 936857580520210502) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 963877533915988008) (lf 828755797172748330) (lf 1269787)) (node (lf 66524279136297) (lf 7896134290838605381660) (lf 66524279136297) (lf 66524279136297)) (node (lf 12839492372788973043740) (lf 630578720997998600) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2056415) (lf 6936714436824497684488) (lf 2056415) (lf 2056415))) (node (node (lf 1400995) (lf 117660831105076) (lf 1098981670956924988) (lf 1400995)) (node (lf 1597507) (lf 9298086847040151207976) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 828743701672427540) (lf 7315693637) (lf 7315693637)) (node (lf 3309867) (lf 9002956938666584981512) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 7674611223571009454092) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 981884785264377910) (lf 9002947965552190685254) (lf 88859811120682653817520134)) (node (lf 8486466157489704943750) (lf 783720896652492844) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 991335) (lf 1004400584444756004) (lf 991335) (lf 991335))) (node (node (lf 13624369291) (lf 3342691) (lf 7674692292762348781588) (lf 13624369291)) (node (lf 59926403964941) (lf 1135026965952036954) (lf 59926403964941) (lf 59926403964941)) (node (lf 12396716473473078771728) (lf 8265096203806836424750) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7852679219) (lf 122607492759602) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161191059) (lf 1116982327450206224) (lf 9002857874867945439268) (lf 14161191059)) (node (lf 31339638579221) (lf 9150539902853831098384) (lf 31339638579221) (lf 31339638579221)) (node (lf 16577650899) (lf 8043735292514105196622) (lf 16577650899) (lf 16577650899)) (node (lf 16980599003) (lf 990906273606893648) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569869) (lf 927836092177694764) (lf 9002839868166017318962) (lf 51131384569869)) (node (lf 94905178124558541550665754) (lf 6862963506918730334248) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794719) (lf 909801897895477256) (lf 794719) (lf 794719)) (node (lf 2105585) (lf 765686708007419912) (lf 2105585) (lf 2105585)))) (node (node (node (lf 2483134469) (lf 3375433) (lf 7674737324360576057356) (lf 2483134469)) (node (lf 2751782949) (lf 1008913531397734458) (lf 2751782949) (lf 2751782949)) (node (lf 12175328513094792527882) (lf 1135001672419278892) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250187) (lf 122606553235492) (lf 16846250187) (lf 16846250187))) (node (node (lf 86321394720901) (lf 3449251) (lf 9002920916466635718676) (lf 86321394720901)) (node (lf 103365704237220) (lf 6420223621556246741008) (lf 103365704237220) (lf 103365704237220)) (node (lf 63228026216531) (lf 1116992771199516724) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727329415221) (lf 103360468910140) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14295408787) (lf 927848736091652124) (lf 1098968476817391652) (lf 14295408787)) (node (lf 64325524299797) (lf 6862945485923151052828) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133398278219) (lf 9298122900026426048596) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852565098911132447113276) (lf 134155384815724) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 990878240020267148) (lf 1135014320024813612) (lf 9002857885863061717048) (lf 990878240020267148)) (node (lf 68723570860085) (lf 9150368779262130241576) (lf 68723570860085) (lf 68723570860085)) (node (lf 1153045214564942032) (lf 747674510333100044) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293453) (lf 7674674271766769500168) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79187223900077411688054791) (lf 3227987) (lf 8117306064141126238228) (lf 79187223900077411688054791)) (node (lf 101716168335497) (lf 1117005970372755534) (lf 101716168335497) (lf 101716168335497)) (node (lf 14765605004) (lf 9298086849239174463532) (lf 14765605004) (lf 14765605004)) (node (lf 7584211047) (lf 1004423674323501094) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956875) (lf 3539327) (lf 6567806592340562624548) (lf 9731956875)) (node (lf 1071952929991475342) (lf 7895981161854204739600) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8929206032956583854226) (lf 1135024762163740724) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1117027414004498644) (lf 114355585286212) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14429905047) (lf 783718705078321192) (lf 9003001991155533185062) (lf 14429905047)) (node (lf 135802102669491) (lf 9297933718055750565916) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057755) (lf 9298167937122211463254) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056863) (lf 6936642379230459625480) (lf 1056863) (lf 1056863))) (node (node (lf 1826959) (lf 1080971124630487086) (lf 891816085010546748) (lf 1826959)) (node (lf 16980091037) (lf 9297978760649094119464) (lf 16980091037) (lf 16980091037)) (node (lf 1925315) (lf 990868890211549196) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 990866690986770440) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11342520455) (lf 3178845) (lf 801722102096216084) (lf 11342520455)) (node (lf 102815948431499) (lf 981902377450422358) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092566125297862) (lf 9298167914032467279916) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 122606955888682) (lf 1974385) (lf 1974385))) (node (node (lf 79724190736521) (lf 819744752043212816) (lf 8117369123332002562084) (lf 79724190736521)) (node (lf 32439284441139) (lf 963849490866274320) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443416787) (lf 8855419040162426601526) (lf 16443416787) (lf 16443416787)) (node (lf 16577781943) (lf 990900776048754758) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107389979) (lf 1080956280485314600) (lf 936842186350690346) (lf 6107389979)) (node (lf 1405189058262892584) (lf 8855392004271011168284) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 123709890977949) (lf 738665112055087112) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153058960071049438) (lf 738665112927502344) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 88253503491431971867082756) (lf 131952334995508) (lf 108858899480644) (lf 88253503491431971867082756)) (node (lf 680003) (lf 9150539916047970631720) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 81370236354580) (lf 6778560549) (lf 6778560549)) (node (lf 3211569) (lf 6567707499954620760076) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 286725) (lf 3391797) (lf 6125057699778824273932) (lf 286725)) (node (lf 95119098552453) (lf 136347495456820) (lf 114356457701444) (lf 95119098552453)) (node (lf 11953940565910645915652) (lf 9298122875837170237480) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 843815) (lf 1004413777510744084) (lf 843815) (lf 843815))) (node (node (lf 1138699) (lf 3408225) (lf 9002812830075578630164) (lf 1138699)) (node (lf 8633859947400709554314) (lf 1080981569252753494) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 954858784151732270) (lf 1712209) (lf 1712209)) (node (lf 8657969261) (lf 846774592856358962) (lf 8657969261) (lf 8657969261))) (node (node (lf 936828446616682632) (lf 927848735286345744) (lf 7305739405685070168100) (lf 936828446616682632)) (node (lf 102816619585683) (lf 7822239221555506102288) (lf 102816619585683) (lf 102816619585683)) (node (lf 16443482325) (lf 9298276005921082507318) (lf 16443482325) (lf 16443482325)) (node (lf 13872528070710259515448) (lf 1099000917913403462) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12550627475) (lf 1116999921246863400) (lf 9002920928561263624234) (lf 12550627475)) (node (lf 136901614297257) (lf 9150566931048665137180) (lf 136901614297257) (lf 136901614297257)) (node (lf 14832853149) (lf 1004396184519131144) (lf 14832853149) (lf 14832853149)) (node (lf 8658034801) (lf 6936723444023752441864) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1335435) (lf 3350935) (lf 828739301813977100) (lf 1335435)) (node (lf 127005875314855) (lf 1116999922186387510) (lf 1098987168515063878) (lf 127005875314855)) (node (lf 581641) (lf 8855220876281263800364) (lf 581641) (lf 581641)) (node (lf 8121098281) (lf 891802892548751396) (lf 8121098281) (lf 8121098281))) (node (node (lf 24740957921293) (lf 3260781) (lf 936830091722784788) (lf 24740957921293)) (node (lf 7315365933) (lf 1117024659922944112) (lf 7315365933) (lf 7315365933)) (node (lf 123709085573265) (lf 9150548926545760272430) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443662515) (lf 891813887665029176) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161436819) (lf 878294296783290396) (lf 90167201792036) (lf 14161436819)) (node (lf 29140480991253) (lf 9298140877041540218896) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711868629) (lf 8265105228598277226574) (lf 16711868629) (lf 16711868629)) (node (lf 16846119099) (lf 990907373118521426) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736230924) (lf 981879287706239020) (lf 936846584397201458) (lf 85837127663781805736230924)) (node (lf 138001394393259) (lf 8264916056523206393896) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827035) (lf 1004418174752014344) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 6789203534629336137736) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9463472261) (lf 3244363) (lf 9002956940865608237068) (lf 9463472261)) (node (lf 3825541157) (lf 1135014320964337722) (lf 3825541157) (lf 3825541157)) (node (lf 13893197963) (lf 9150404810258172526636) (lf 13893197963) (lf 13893197963)) (node (lf 68726792478765) (lf 1004400584578973734) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11611021453) (lf 3375485) (lf 9002956945263654748180) (lf 11611021453)) (node (lf 3154468903) (lf 7822176171160722800656) (lf 3154468903) (lf 3154468903)) (node (lf 102158438020456222074355730) (lf 1008919572671742004) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727329169461) (lf 936852082962071612) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237015) (lf 981874339434151964) (lf 828753595465138214) (lf 1237015)) (node (lf 1499191) (lf 9150341751067296202780) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 8855446078252865290324) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224719069) (lf 6789032397843495747592) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 270359) (lf 837765199141748782) (lf 990893079265837112) (lf 270359)) (node (lf 68723570810925) (lf 954855485616848936) (lf 68723570810925) (lf 68723570810925)) (node (lf 106994141370981130044981282) (lf 1004403881369075724) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293461) (lf 846751501300236296) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208351879) (lf 3490133) (lf 747678906567671828) (lf 11208351879)) (node (lf 828755251310133384) (lf 981901277938794580) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100949364644900102929465358) (lf 9150539918246993887276) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 1004403883382341674) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892706443) (lf 117658683621443) (lf 7453250307880231714852) (lf 13892706443)) (node (lf 7583686697) (lf 9297933711458680799248) (lf 7583686697) (lf 7583686697)) (node (lf 51132995624981) (lf 1080987063388209204) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147479) (lf 122610311200836) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237129) (lf 107213658423336) (lf 8117369126630537445418) (lf 1237129)) (node (lf 1107986675685277862) (lf 981870486713958428) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 68725987057749) (lf 9298276025712291807322) (lf 68725987057749) (lf 68725987057749)) (node (lf 115457138689183988937637950) (lf 8117233999950018412552) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1335331) (lf 107214597963828) (lf 891816087560699964) (lf 1335331)) (node (lf 516143) (lf 8855274917277769089064) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 1099000914021089292) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 8117459179931387346952) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155659) (lf 3424567) (lf 6936714439023520940044) (lf 155659)) (node (lf 8412490009117514285188) (lf 837769597188259894) (lf 120953527566404) (lf 8412490009117514285188)) (node (lf 98531217821735768159698950) (lf 9298140890235679752232) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 990873288258060308) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722763) (lf 3514795) (lf 7674674278363839266836) (lf 9597722763)) (node (lf 3020251173) (lf 1135024766928781398) (lf 3020251173) (lf 3020251173)) (node (lf 62128917192783) (lf 8264961095818015064110) (lf 62128917192783) (lf 62128917192783)) (node (lf 17181843694) (lf 1004411580500721714) (lf 17181843694) (lf 17181843694))) (node (node (lf 1204243) (lf 963877532305375248) (lf 846766894463025188) (lf 1204243)) (node (lf 837769598262853778) (lf 8264979093723850162192) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1098999269653364884) (lf 8855392020763685584954) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153058410315284664) (lf 990902975072010314) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698373275) (lf 878297596391964716) (lf 9003001993354556440618) (lf 14698373275)) (node (lf 2039993) (lf 9298167905236374257692) (lf 2039993) (lf 2039993)) (node (lf 15101304989) (lf 1004403881100640264) (lf 15101304989) (lf 15101304989)) (node (lf 17249050865) (lf 7748380183268449107976) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 846753700323491852) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 927848738104918074) (lf 1098992666073202768) (lf 8486285992611741450374)) (node (lf 663561) (lf 837764092583641132) (lf 663561) (lf 663561)) (node (lf 1925227) (lf 936838888822538276) (lf 1925227) (lf 1925227))) (node (node (lf 9887652997286160605188) (lf 3482023) (lf 1098959680724041748) (lf 9887652997286160605188)) (node (lf 59926403915789) (lf 1135043458626453624) (lf 59926403915789) (lf 59926403915789)) (node (lf 16174948497) (lf 8855446057362144362542) (lf 16174948497) (lf 16174948497)) (node (lf 16846315699) (lf 936849883938816056) (lf 16846315699) (lf 16846315699))) (node (node (lf 29139004465157) (lf 878297595318222876) (lf 891802893421166628) (lf 29139004465157)) (node (lf 33538930286613) (lf 9150666003643397701648) (lf 33538930286613) (lf 33538930286613)) (node (lf 2040023) (lf 8855446074954330406990) (lf 2040023) (lf 2040023)) (node (lf 68727329366077) (lf 1098993765584617535) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 103914386186381) (lf 1080958476085461027) (lf 8117459203021131530290) (lf 103914386186381)) (node (lf 1126003273486450858) (lf 783718697629237288) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 12987084341976450695248) (lf 122604674187272) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3318163) (lf 8117369107938839773192) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 3359055) (lf 6567779561946705330196) (lf 11074117765)) (node (lf 3825541157) (lf 963883583041880142) (lf 3825541157) (lf 3825541157)) (node (lf 14832771275) (lf 8855274919476792344620) (lf 14832771275) (lf 14832771275)) (node (lf 13429788193594314408036) (lf 122606687125542) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11611119757) (lf 3506557) (lf 6789149506826970382372) (lf 11611119757)) (node (lf 131403384971431) (lf 9297915697060171284496) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361377491) (lf 1008922871206674484) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028083) (lf 122608163848252) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1237127) (lf 1080953531236483100) (lf 9002857875967457067046) (lf 1237127)) (node (lf 65424633258007) (lf 6715389547731715719196) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956933029675210) (lf 9298239993616737894484) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606975708) (lf 8117197971152999383048) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 188431) (lf 954870335063883822) (lf 891813888537444408) (lf 188431)) (node (lf 12685107373) (lf 1116985074618105896) (lf 12685107373) (lf 12685107373)) (node (lf 1876163) (lf 122604942295052) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 7748479262460251439112) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3490135) (lf 6567806583544469602324) (lf 13356032135)) (node (lf 32438747504683) (lf 1080980469741125716) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912858300559) (lf 9150548925446248644652) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194287) (lf 909820589593149482) (lf 16175194287) (lf 16175194287))) (node (node (lf 7600842263877932630150) (lf 878287698908119056) (lf 765702103854563364) (lf 7600842263877932630150)) (node (lf 7583670289) (lf 7822203192758487072784) (lf 7583670289) (lf 7583670289)) (node (lf 64327672045637) (lf 1135039055815114804) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986667575) (lf 134155384815684) (lf 7986667575) (lf 7986667575))) (node (node (lf 1515669) (lf 878304193193394216) (lf 7305739408983605051434) (lf 1515669)) (node (lf 1515577) (lf 8855256896282189807644) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861204) (lf 9298276037806919712880) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105567) (lf 6272631650169745866760) (lf 2105567) (lf 2105567))) (node (node (lf 417827) (lf 113262784528436) (lf 9002956967253887303740) (lf 417827)) (node (lf 17181409464) (lf 8265069178910537269288) (lf 17181409464) (lf 17181409464)) (node (lf 827461) (lf 1004396185324437524) (lf 827461) (lf 827461)) (node (lf 3326247) (lf 936823496532164616) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3211577) (lf 738667311950757900) (lf 1204357)) (node (lf 30239724216359) (lf 954863187500105782) (lf 7748569368537659473990) (lf 30239724216359)) (node (lf 963883583311200390) (lf 9150666016837537234984) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1108016365720617126) (lf 1099000914557960212) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 11476787339) (lf 3228003) (lf 9002839851673342902292) (lf 11476787339)) (node (lf 24741897609229) (lf 1080983770423492698) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223377) (lf 8855274920576303972398) (lf 6510223377) (lf 6510223377)) (node (lf 17181843664) (lf 1004418177570586674) (lf 17181843664) (lf 17181843664))) (node (node (lf 10134659219) (lf 1008913528579162128) (lf 7748479277853414228004) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 8043735258429244735504) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12618104422856248672278) (lf 9298167921729048674362) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615707) (lf 1099000918181838922) (lf 8389615707) (lf 8389615707))) (node (node (lf 33537050976269) (lf 878301994438541356) (lf 7305739413381651562546) (lf 33537050976269)) (node (lf 67623924949035) (lf 6420241649148895789096) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980353181) (lf 122604673859592) (lf 16980353181) (lf 16980353181)) (node (lf 17249018081) (lf 6567806576947399835656) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 945832893065232396) (lf 2483101701)) (node (lf 2751782949) (lf 963877535123947578) (lf 2751782949) (lf 2751782949)) (node (lf 50033081278475) (lf 1008900880973856812) (lf 50033081278475) (lf 50033081278475)) (node (lf 7181262891) (lf 990882084351082532) (lf 7181262891) (lf 7181262891))) (node (node (lf 95118293049483) (lf 3375481) (lf 9002902902068126203924) (lf 95118293049483)) (node (lf 103915460059277) (lf 7822122127965194256400) (lf 103915460059277) (lf 103915460059277)) (node (lf 50033618231379) (lf 9298239972726016966702) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867123) (lf 101162318291000) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10182981059645083369476) (lf 837759151358033948) (lf 8117513238520078680100) (lf 10182981059645083369476)) (node (lf 64325255864341) (lf 6420223628153316507676) (lf 64325255864341) (lf 64325255864341)) (node (lf 2040033) (lf 8043744303011894837332) (lf 2040033) (lf 2040033)) (node (lf 114852675792889672658419772) (lf 1098999263142862940) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121508719730837) (lf 1116987276527599660) (lf 9002947954557074407474) (lf 121508719730837)) (node (lf 1548349) (lf 7822203205952626606120) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450596896) (lf 1004384090159480844) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3260681) (lf 828737102790721544) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617319431) (lf 3211601) (lf 7305649324896429572116) (lf 2617319431)) (node (lf 3825541129) (lf 1008919579315667022) (lf 3825541129) (lf 3825541129)) (node (lf 14765654218) (lf 8265069181109560524844) (lf 14765654218) (lf 14765654218)) (node (lf 13429788191944845590572) (lf 936839988334166054) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 3154255887) (lf 3408255) (lf 7674593222366639472676) (lf 3154255887)) (node (lf 130853629149350) (lf 6862963493724590800912) (lf 130853629149350) (lf 130853629149350)) (node (lf 8929206034056162730178) (lf 1008923970718318644) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9298276040563618513108) (lf 122608834625604) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14429642899) (lf 1135014318951071772) (lf 9002902911963730853926) (lf 14429642899)) (node (lf 93696104730989123407757334) (lf 8264916049926136627228) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 9298140915524447191126) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609204125884) (lf 6124985639985762959368) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1826971) (lf 1008901984982138926) (lf 990893080339775544) (lf 1826971)) (node (lf 139100906021037) (lf 8264961092519480180776) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892547) (lf 936825694683004940) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 891787497708224520) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740061023700435124228) (lf 3440987) (lf 9002776801278559600660) (lf 9740061023700435124228)) (node (lf 102816082665643) (lf 1135023662652096547) (lf 102816082665643) (lf 102816082665643)) (node (lf 131405532717255) (lf 9298140892434703007788) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911023) (lf 990885382885965866) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957261) (lf 878296495001272336) (lf 801730898189238308) (lf 5435957261)) (node (lf 11216124825265393434640) (lf 9297942718657935556624) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 12544200348022960848916) (lf 8265096208204882935862) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577880279) (lf 1004417079401119814) (lf 16577880279) (lf 16577880279))) (node (node (lf 1946378259) (lf 981891932425502760) (lf 9002839863767970807850) (lf 1946378259)) (node (lf 66524279119913) (lf 8265069172313467502620) (lf 66524279119913) (lf 66524279119913)) (node (lf 12839492374438441811996) (lf 1004379691844468744) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2023663) (lf 738665110243147784) (lf 2023663) (lf 2023663))) (node (node (lf 1466531) (lf 119859854393396) (lf 936857579513495620) (lf 1466531)) (node (lf 565315) (lf 8043735271623384268840) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 1004403881905946644) (lf 7315693605) (lf 7315693605)) (node (lf 3326251) (lf 9003001974662858768392) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 765688909715030028) (lf 1204359)) (node (lf 100617059377319) (lf 981891933365026870) (lf 8117513257211776352326) (lf 100617059377319)) (node (lf 5436399685) (lf 6715398563727063498796) (lf 5436399685) (lf 5436399685)) (node (lf 8121098341) (lf 1004403882979688484) (lf 8121098341) (lf 8121098341))) (node (node (lf 13624500363) (lf 3211625) (lf 846758101054357524) (lf 13624500363)) (node (lf 4094009381) (lf 1080987066810892384) (lf 4094009381) (lf 4094009381)) (node (lf 15101206735) (lf 8855392014166615818286) (lf 15101206735) (lf 15101206735)) (node (lf 7718199347) (lf 1099000916571226162) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013723795) (lf 1116999919636250640) (lf 891802890871013412) (lf 12013723795)) (node (lf 64325255864371) (lf 9298113855443775946768) (lf 64325255864371) (lf 64325255864371)) (node (lf 16577650887) (lf 8265096221399022469198) (lf 16577650887) (lf 16577650887)) (node (lf 16980598971) (lf 114356457824336) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127537679366701088780) (lf 927848737165393964) (lf 846774591044419634) (lf 85837127537679366701088780)) (node (lf 94905178124558541550600218) (lf 7600833269868454576168) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778331) (lf 1004413776705437704) (lf 778331) (lf 778331)) (node (lf 2105569) (lf 7305676339897124077576) (lf 2105569) (lf 2105569)))) (node (node (node (lf 4630618117) (lf 3424585) (lf 891789699281633292) (lf 4630618117)) (node (lf 2751782921) (lf 1080966176089964602) (lf 2751782921) (lf 2751782921)) (node (lf 12175328519691862294538) (lf 6863008545114027376684) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846250155) (lf 1098968476817285156) (lf 16846250155) (lf 16846250155))) (node (node (lf 95117487743109) (lf 3506553) (lf 7748569341049868779540) (lf 95117487743109)) (node (lf 95119165653132) (lf 756683905725431824) (lf 95119165653132) (lf 95119165653132)) (node (lf 102158438020456222141603906) (lf 1135007169977434164) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867093) (lf 122608163520572) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537312389) (lf 954852741669879836) (lf 6789203551122010554406) (lf 10537312389)) (node (lf 64324987297813) (lf 7822176177757792567324) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608357357961242) (lf 8265123246295321624660) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792886373586534460) (lf 5460866824533992112136) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 990895282651873428) (lf 95668450787374) (lf 891813885987291192) (lf 990895282651873428)) (node (lf 33539064438813) (lf 9297942731852075089960) (lf 33539064438813) (lf 33539064438813)) (node (lf 843877) (lf 1004393985764278284) (lf 843877) (lf 843877)) (node (lf 3326221) (lf 7748461248061741924360) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9597689991) (lf 3277139) (lf 738671709997269012) (lf 9597689991)) (node (lf 101716168319113) (lf 1135020366734786638) (lf 101716168319113) (lf 101716168319113)) (node (lf 14765654156) (lf 7896161321232462676012) (lf 14765654156) (lf 14765654156)) (node (lf 7584211023) (lf 91266713640998) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956871) (lf 89619861889040) (lf 6789167521225479897124) (lf 9731956871)) (node (lf 3154485289) (lf 8043555114444149587984) (lf 3154485289) (lf 3154485289)) (node (lf 8929206034056095482002) (lf 1008926169741606964) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135041812513980628) (lf 122609505796164) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10134659209) (lf 878297596123529256) (lf 1098969576329019430) (lf 10134659209)) (node (lf 101717107859607) (lf 7822203199355556839452) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555816989) (lf 8855446081551400173658) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007735) (lf 666607516205088776) (lf 1007735) (lf 1007735))) (node (node (lf 122056126677134) (lf 1116988376039227438) (lf 936852081955340348) (lf 122056126677134)) (node (lf 139100905906333) (lf 7600896320263237877800) (lf 139100905906333) (lf 139100905906333)) (node (lf 1925283) (lf 1004423672578670604) (lf 1925283) (lf 1925283)) (node (lf 3227941) (lf 74774039003144) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9731907717) (lf 3244381) (lf 7305712375291212873748) (lf 9731907717)) (node (lf 129205167038635) (lf 981902379597906006) (lf 129205167038635) (lf 129205167038635)) (node (lf 8191291231262545068174) (lf 9150666019036560490540) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584211053) (lf 1098971775352168490) (lf 7584211053) (lf 7584211053))) (node (node (lf 114908697059469) (lf 878301992559493136) (lf 801730900873592868) (lf 114908697059469)) (node (lf 63225878470707) (lf 1008885487811067920) (lf 63225878470707) (lf 63225878470707)) (node (lf 14295916693) (lf 8855446061760190873654) (lf 14295916693) (lf 14295916693)) (node (lf 16577650871) (lf 1004423676470984774) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361555) (lf 1080971124227833896) (lf 93465736675370) (lf 10537361555)) (node (lf 12416639145) (lf 9298113862040845713436) (lf 12416639145) (lf 12416639145)) (node (lf 14832853205) (lf 1004392885984198664) (lf 14832853205) (lf 14832853205)) (node (lf 2105473) (lf 9002749773083725561864) (lf 2105473) (lf 2105473))) (node (node (lf 88255274414894044227608610) (lf 131948912074804) (lf 1098987168514752580) (lf 88255274414894044227608610)) (node (lf 1630403) (lf 9298113868637915480104) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 122605479165972) (lf 16443547813) (lf 16443547813)) (node (lf 3244337) (lf 6789068428839538032652) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 548869) (lf 3424565) (lf 6272631652368769122316) (lf 548869)) (node (lf 125905692598437) (lf 136352529055796) (lf 1098992666072973380) (lf 125905692598437)) (node (lf 1630279) (lf 8265123222106065813544) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 936830092729516052) (lf 7986798663) (lf 7986798663))) (node (node (lf 2885787659) (lf 3440993) (lf 828743699860488212) (lf 2885787659)) (node (lf 8633913990596238000266) (lf 1080981571400237142) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6510223439) (lf 1008901980485484590) (lf 6510223439) (lf 6510223439)) (node (lf 7584194641) (lf 1004406082942500914) (lf 7584194641) (lf 7584194641))) (node (node (lf 114358941237388) (lf 954852740864573456) (lf 7674674287159932289060) (lf 114358941237388)) (node (lf 133603213631667) (lf 8264961079325340647440) (lf 133603213631667) (lf 133603213631667)) (node (lf 14832803989) (lf 7896134307331279798330) (lf 14832803989) (lf 14832803989)) (node (lf 16712130805) (lf 936859779543466058) (lf 16712130805) (lf 16712130805))) (node (node (lf 14698111123) (lf 1134999476013858856) (lf 936842188229836842) (lf 14698111123)) (node (lf 16711622839) (lf 9298140883638609985564) (lf 16711622839) (lf 16711622839)) (node (lf 139103053766813) (lf 801715506838388744) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034785) (lf 747672309497905160) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1597579) (lf 3547567) (lf 7674674273965792755724) (lf 1597579)) (node (lf 100617059360903) (lf 1135007172595253302) (lf 9002947967751213940810) (lf 100617059360903)) (node (lf 663621) (lf 9150368781461153497132) (lf 663621) (lf 663621)) (node (lf 925737) (lf 1004411579561197604) (lf 925737) (lf 925737))) (node (node (lf 9887652990688889487364) (lf 3309933) (lf 945837291111743508) (lf 9887652990688889487364)) (node (lf 7315234829) (lf 1117024662070427760) (lf 7315234829) (lf 7315234829)) (node (lf 132505178595473) (lf 8265123225404600696878) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577880275) (lf 1004411580903374904) (lf 16577880275) (lf 16577880275))) (node (node (lf 7748434236364146507923) (lf 774708756574732316) (lf 1098968476817063972) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 8855446040869469945872) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761493) (lf 9298122896727891165262) (lf 1761493) (lf 1761493)) (node (lf 9298289549712696230074) (lf 1004423677276291154) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 86322065875085) (lf 981891932693938220) (lf 990889780730953778) (lf 86322065875085)) (node (lf 138001394393243) (lf 8855211866882985787432) (lf 138001394393243) (lf 138001394393243)) (node (lf 1827031) (lf 990866691188293640) (lf 1827031) (lf 1827031)) (node (lf 3227907) (lf 6936777487219280986120) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000343173) (lf 3260747) (lf 9003001976861882023948) (lf 10000343173)) (node (lf 2751766537) (lf 954876381639639118) (lf 2751766537) (lf 2751766537)) (node (lf 14698504331) (lf 9297978762848117375020) (lf 14698504331) (lf 14698504331)) (node (lf 68727060930661) (lf 1004403883113906214) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 95118293049477) (lf 3391869) (lf 9003001981259928535060) (lf 95118293049477)) (node (lf 7449468971) (lf 8264898028930557345808) (lf 7449468971) (lf 7449468971)) (node (lf 120410953392339) (lf 1080977167783411764) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676557187077582389332) (lf 1004418178241675324) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3691175943) (lf 981891931620196380) (lf 7305739406784581795878) (lf 3691175943)) (node (lf 31339772796967) (lf 9297915703657241051164) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733373595) (lf 9150593983432754987092) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224719037) (lf 6936606350433440595976) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 778273) (lf 878304193596047406) (lf 101162318069816) (lf 778273)) (node (lf 68723570810909) (lf 963862685005807656) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892581) (lf 846753702135431180) (lf 1892581) (lf 1892581)) (node (lf 3326229) (lf 7305757404690416893960) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355835527) (lf 3359063) (lf 7748380189865518874644) (lf 13355835527)) (node (lf 101166412513416) (lf 981901280086278228) (lf 101166412513416) (lf 101166412513416)) (node (lf 100949364644900102929432590) (lf 9298113870836938735660) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194347) (lf 93464864260138) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222791) (lf 119857706909763) (lf 7674611236765148987428) (lf 11745222791)) (node (lf 7583686673) (lf 783705503489703952) (lf 7583686673) (lf 7583686673)) (node (lf 64327135158341) (lf 1117015860944044084) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147447) (lf 7248535620) (lf 8121147447) (lf 8121147447))) (node (node (lf 1515671) (lf 819747502097350696) (lf 801734199408476202) (lf 1515671)) (node (lf 1107986675685277846) (lf 1008892084880834588) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 53332555767837) (lf 9150666047623862812768) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105595) (lf 666607518889443336) (lf 2105595) (lf 2105595))) (node (node (lf 303139) (lf 102265520603188) (lf 909830486070214716) (lf 303139)) (node (lf 17248526521) (lf 9150422822457658785832) (lf 17248526521) (lf 17248526521)) (node (lf 1876069) (lf 738671709124853780) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 891787500258377736) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506487) (lf 738667309266403340) (lf 77978150488493595035746308)) (node (lf 1026913085091496068) (lf 878304194132918326) (lf 1098999263142838340) (lf 1026913085091496068)) (node (lf 127008023109831) (lf 8855446054063609479208) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 1004423673115541524) (lf 16577781959) (lf 16577781959))) (node (node (lf 10403029131) (lf 3539297) (lf 7748461254658811691028) (lf 10403029131)) (node (lf 4094009387) (lf 1008926174237950042) (lf 4094009387) (lf 4094009387)) (node (lf 53331750412305) (lf 8855256906177794457646) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175186128) (lf 909824987639660594) (lf 16175186128) (lf 16175186128))) (node (node (lf 3422724115) (lf 981874338628845584) (lf 7305757420083579682852) (lf 3422724115)) (node (lf 1089973376620322978) (lf 8855274904083629555728) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1761367) (lf 8265105217603160948794) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 111057922941002) (lf 2056315) (lf 2056315))) (node (node (lf 8043618171440365453450) (lf 94568939159596) (lf 1098971775352274986) (lf 8043618171440365453450)) (node (lf 16711622825) (lf 9150666010240467468316) (lf 16711622825) (lf 16711622825)) (node (lf 16980353237) (lf 846751503112175624) (lf 16980353237) (lf 16980353237)) (node (lf 17249050849) (lf 8117315064743311228936) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1089541) (lf 3260741) (lf 846753703007846412) (lf 1089541)) (node (lf 8486322021408760414342) (lf 954865386523361338) (lf 9003002015344788996178) (lf 8486322021408760414342)) (node (lf 1477224662940811272) (lf 927836086473228332) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 8255283307) (lf 1004417077119418404) (lf 8255283307) (lf 8255283307))) (node (node (lf 86321394720907) (lf 3277173) (lf 7674737328758622568468) (lf 86321394720907)) (node (lf 59927477723149) (lf 6198808649475800924176) (lf 59927477723149) (lf 59927477723149)) (node (lf 132506252353681) (lf 9150593962542034059310) (lf 132506252353681) (lf 132506252353681)) (node (lf 16309182643) (lf 945857083193573432) (lf 16309182643) (lf 16309182643))) (node (node (lf 46732801187861) (lf 107212853116956) (lf 9002902910864219226148) (lf 46732801187861)) (node (lf 64325524332597) (lf 9298239956233342550032) (lf 64325524332597) (lf 64325524332597)) (node (lf 16711950549) (lf 9298167932724164952142) (lf 16711950549) (lf 16711950549)) (node (lf 68727329235005) (lf 1099000918718709842) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121508719730843) (lf 1080958479508570156) (lf 9002902918560800620594) (lf 121508719730843)) (node (lf 1126003273486450842) (lf 6715398561528040243240) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12986944728738600452128) (lf 1098953083654496264) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326211) (lf 801715507710803976) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074183301) (lf 3440975) (lf 6789140490831622602772) (lf 11074183301)) (node (lf 2751766537) (lf 981897979403911246) (lf 2751766537) (lf 2751766537)) (node (lf 14027415693) (lf 9150422824656682041388) (lf 14027415693) (lf 14027415693)) (node (lf 110016824881924623630630956) (lf 1004411579695415334) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 6346382602072256233604) (lf 3539325) (lf 6936723459416915230756) (lf 6346382602072256233604)) (node (lf 131403384971407) (lf 6420241635954756255760) (lf 131403384971407) (lf 131403384971407)) (node (lf 120410953375891) (lf 1080980466318344244) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028069) (lf 1098981670956818492) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1499287) (lf 1080971123422527516) (lf 891803990382641190) (lf 1499287)) (node (lf 93694038668630720082395158) (lf 6862963500321660567580) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8191345281055680184474) (lf 9298276022413756923988) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606975676) (lf 630578721870413832) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 86441664369572614215221262) (lf 963877534318641198) (lf 9002947957855609290808) (lf 86441664369572614215221262)) (node (lf 12685107357) (lf 1134999473396023336) (lf 12685107357) (lf 12685107357)) (node (lf 1876131) (lf 891789698409218060) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 8117414143935113560072) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7305658333200028598407) (lf 3539287) (lf 6789167512429386874900) (lf 7305658333200028598407)) (node (lf 25841543503883) (lf 1080980466318344259) (lf 25841543503883) (lf 25841543503883)) (node (lf 131405666967751) (lf 9298122878036193493036) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943823) (lf 1004413778987139114) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187857) (lf 756694357259911184) (lf 9002776810074652622884) (lf 1187857)) (node (lf 7583637521) (lf 8264925050528321617936) (lf 7583637521) (lf 7583637521)) (node (lf 51132995510293) (lf 1135043453861691444) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130791) (lf 909835982755938374) (lf 16712130791) (lf 16712130791))) (node (node (lf 1515657) (lf 927848736896958504) (lf 7748461266753439596586) (lf 1515657)) (node (lf 31339772813353) (lf 9150404801462079504412) (lf 31339772813353) (lf 31339772813353)) (node (lf 12839366271999406669852) (lf 122606687084582) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2056439) (lf 6567779555349635563528) (lf 2056439) (lf 2056439))) (node (node (lf 1351843) (lf 116561319460916) (lf 990895279363031100) (lf 1351843)) (node (lf 2097340) (lf 8855364989270316662824) (lf 2097340) (lf 2097340)) (node (lf 827429) (lf 801722103908155412) (lf 827429) (lf 827429)) (node (lf 3162411) (lf 9002947931467330224136) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 9002749775282748817420) (lf 1335429)) (node (lf 88859811120685952419553314) (lf 954870335600754742) (lf 8117504250012521594950) (lf 88859811120685952419553314)) (node (lf 1035941177349128326) (lf 9298239969427482083368) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121098343) (lf 1004393987374891044) (lf 8121098343) (lf 8121098343))) (node (node (lf 13624270987) (lf 3260771) (lf 846758098370002964) (lf 13624270987)) (node (lf 59926403964965) (lf 1117012567442522202) (lf 59926403964965) (lf 59926403964965)) (node (lf 7583965201) (lf 9150422825756193669166) (lf 7583965201) (lf 7583965201)) (node (lf 1990771) (lf 990889780932476978) (lf 1990771) (lf 1990771))) (node (node (lf 10403094675) (lf 1080953530431176720) (lf 8117414159328276348964) (lf 10403094675)) (node (lf 33538930286643) (lf 8265096187314162008080) (lf 33538930286643) (lf 33538930286643)) (node (lf 12618104422856248573974) (lf 9150666026733141884986) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615675) (lf 945870277333106768) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237020685) (lf 837764099630121004) (lf 7674674294856513683506) (lf 51129237020685)) (node (lf 94902964506261946789871642) (lf 774711498374479912) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9298167940976811344028) (lf 891787499385962504) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2105593) (lf 6789167505832317108232) (lf 2105593) (lf 2105593)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 76973062258700) (lf 4630585349)) (node (lf 31338833174565) (lf 981886984287633466) (lf 31338833174565) (lf 31338833174565)) (node (lf 12175328519692063694914) (lf 1080958476085526572) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943819) (lf 1004423674189283364) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537246859) (lf 3408249) (lf 7748542319452104507412) (lf 10537246859)) (node (lf 103915460010125) (lf 8855139796094808195088) (lf 103915460010125) (lf 103915460010125)) (node (lf 63228026200147) (lf 9298276001523035996206) (lf 63228026200147) (lf 63228026200147)) (node (lf 66528306159669) (lf 122607895412792) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 83418980840616371454885892) (lf 878304192388087836) (lf 9002956954059747770404) (lf 83418980840616371454885892)) (node (lf 33538661720085) (lf 756690502795198492) (lf 33538661720085) (lf 33538661720085)) (node (lf 136354475983060) (lf 8265105231896812109908) (lf 136354475983060) (lf 136354475983060)) (node (lf 114852675792889672658288700) (lf 1099000919389798492) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121508719730829) (lf 1116999921515298860) (lf 9003001997752602951730) (lf 121508719730829)) (node (lf 33539064504365) (lf 8264925063722461151272) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101305041) (lf 738667311078342668) (lf 15101305041) (lf 15101305041)) (node (lf 3178765) (lf 7305739390291907379208) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764803079) (lf 3293521) (lf 7674584206371291693076) (lf 4764803079)) (node (lf 101716168335525) (lf 1080977171206242382) (lf 101716168335525) (lf 101716168335525)) (node (lf 120960239353996) (lf 8855364991469339918380) (lf 120960239353996) (lf 120960239353996)) (node (lf 13429788193594314358828) (lf 1004418176765280294) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 5301739535) (lf 3441023) (lf 747687705345048612) (lf 5301739535)) (node (lf 130853629149326) (lf 7600833256674315042832) (lf 130853629149326) (lf 130853629149326)) (node (lf 8043744303020015894674) (lf 1080981565829988404) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1135043461982863588) (lf 111057050353732) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12282159239) (lf 774711505823563816) (lf 9002947947960004640806) (lf 12282159239)) (node (lf 93696104730988573316399126) (lf 8855211860285916020764) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810525) (lf 8855446079352376918102) (lf 1810525) (lf 1810525)) (node (lf 1056891) (lf 6567707497755597504520) (lf 1056891) (lf 1056891))) (node (node (lf 1237135) (lf 1008913530592428078) (lf 9003002001051137835064) (lf 1237135)) (node (lf 12684992669) (lf 8855256902879259574312) (lf 12684992669) (lf 12684992669)) (node (lf 1892515) (lf 945832893937762316) (lf 1892515) (lf 1892515)) (node (lf 3522847) (lf 936823494653018120) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9731907719) (lf 3490139) (lf 6789203541226405904404) (lf 9731907719)) (node (lf 96218878664843) (lf 1135023665269669972) (lf 96218878664843) (lf 96218878664843)) (node (lf 113813078204559) (lf 8855446056262632734764) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 1004423674591936554) (lf 16040714415) (lf 16040714415))) (node (node (lf 5435957257) (lf 89619861766160) (lf 7305712384087305895972) (lf 5435957257)) (node (lf 1369155862459121680) (lf 819734300642934800) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 12544308438262509879316) (lf 8855392018564662329398) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880247) (lf 945864779774967878) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959660571) (lf 1008898686447255592) (lf 846770195682263082) (lf 3959660571)) (node (lf 1405154423445291048) (lf 8043735265026314502172) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 15101305051) (lf 666607518017028104) (lf 15101305051) (lf 15101305051)) (node (lf 2023647) (lf 7305649318299359805448) (lf 2023647) (lf 2023647))) (node (node (lf 1351717) (lf 123158389325876) (lf 945864778902454340) (lf 1351717)) (node (lf 581699) (lf 8265096200508301541416) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 846758100181942292) (lf 7852564549) (lf 7852564549)) (node (lf 3359023) (lf 1098953083654602760) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 6789203536828359393292) (lf 1335431)) (node (lf 96218610196615) (lf 1008913531129298998) (lf 9002956972751445442630) (lf 96218610196615)) (node (lf 581701) (lf 6862972516317008347180) (lf 581701) (lf 581701)) (node (lf 991333) (lf 1004406082002976804) (lf 991333) (lf 991333))) (node (node (lf 7453250302387237781643) (lf 3309929) (lf 9002857866071852417044) (lf 7453250302387237781643)) (node (lf 3020201997) (lf 1080987068958376032) (lf 3020201997) (lf 3020201997)) (node (lf 16174948559) (lf 9150539919346505515054) (lf 16174948559) (lf 16174948559)) (node (lf 16577896691) (lf 1004406083345154104) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161207443) (lf 1134996725959720976) (lf 936838887815807012) (lf 14161207443)) (node (lf 33538661834789) (lf 8855401004873196158992) (lf 33538661834789) (lf 33538661834789)) (node (lf 14430036119) (lf 8855392031758801862734) (lf 14430036119) (lf 14430036119)) (node (lf 16846315739) (lf 122609506025552) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736280084) (lf 954857689941966892) (lf 8117414167024857743410) (lf 85837127663781805736280084)) (node (lf 103916399648939) (lf 7822194198753371848744) (lf 103916399648939) (lf 103916399648939)) (node (lf 778327) (lf 936823495659749384) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 7674611221371986198536) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483200005) (lf 3457353) (lf 9002902897670079692812) (lf 2483200005)) (node (lf 335911) (lf 1080971125435793466) (lf 335911) (lf 335911)) (node (lf 99740291233317385788735498) (lf 7822239236948668891180) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772246187) (lf 1099000915631702052) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731940485) (lf 3539321) (lf 936830093601931284) (lf 9731940485)) (node (lf 103365704237196) (lf 6715371526736136437776) (lf 103365704237196) (lf 103365704237196)) (node (lf 102157552558725185994768402) (lf 1008908577555300404) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727597867061) (lf 1004411581171810364) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14295474325) (lf 954870333855924252) (lf 6936777503711955402790) (lf 14295474325)) (node (lf 93091568025198314593337364) (lf 8043537106642709839900) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104576584825608357357895706) (lf 8855419056655101018196) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245789) (lf 6051162634893771505672) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 990895282651873420) (lf 107214061076526) (lf 909828284765208632) (lf 990895282651873420)) (node (lf 68723570860077) (lf 819747494782468136) (lf 68723570860077) (lf 68723570860077)) (node (lf 876645) (lf 1004396184787566604) (lf 876645) (lf 876645)) (node (lf 3457297) (lf 8117396129536604045320) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134560903) (lf 3293523) (lf 9002749779680795328532) (lf 10134560903)) (node (lf 828755251310133384) (lf 1135020368882270286) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1695823) (lf 8043735273822407524396) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 122606687453222) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745239183) (lf 94568939282476) (lf 6936741473815424745508) (lf 11745239183)) (node (lf 3154485265) (lf 8264916043329066860560) (lf 3154485265) (lf 3154485265)) (node (lf 1744981) (lf 1080983764853276724) (lf 1744981) (lf 1744981)) (node (lf 1135043461982748884) (lf 115455096930372) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 12416376981) (lf 92362466721827) (lf 6789203553321033809962) (lf 12416376981)) (node (lf 135802102669479) (lf 8855220867485170778140) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605909) (lf 9150593986731289870426) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007727) (lf 7305577260705321746440) (lf 1007727) (lf 1007727))) (node (node (lf 2214830097) (lf 1116999921649516590) (lf 103361341325372) (lf 2214830097)) (node (lf 1135011022429847708) (lf 7822257249148155150376) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1990851) (lf 76973062479884) (lf 1990851) (lf 1990851)) (node (lf 3260709) (lf 1098953083654275080) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11342520453) (lf 3277149) (lf 7674647256766074994708) (lf 11342520453)) (node (lf 102816082649227) (lf 1008923975214694486) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092566125297806) (lf 9298239971626505338924) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211053) (lf 1099000916034355242) (lf 7584211053) (lf 7584211053))) (node (node (lf 114908697059465) (lf 837759150552727568) (lf 9002812838871671652388) (lf 114908697059465)) (node (lf 92487031301390908245950482) (lf 1080943082922737680) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134705007206611) (lf 9150593966940080570422) (lf 134705007206611) (lf 134705007206611)) (node (lf 9150697582724241866934) (lf 108858899685446) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537361547) (lf 1116985074618007587) (lf 1098971775351947306) (lf 10537361547)) (node (lf 1515703) (lf 8265105201110486532124) (lf 1515703) (lf 1515703)) (node (lf 139103053766869) (lf 747672311309844488) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067577) (lf 6272640657369000624136) (lf 8658067577) (lf 8658067577))) (node (node (lf 88255274378863047984037892) (lf 131954482479156) (lf 1098989367538040900) (lf 88255274378863047984037892)) (node (lf 1663171) (lf 8265105207707556298792) (lf 1663171) (lf 1663171)) (node (lf 16376438948) (lf 891794096455729172) (lf 16376438948) (lf 16376438948)) (node (lf 3162419) (lf 666609715228344332) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 90119) (lf 3359031) (lf 6567779557548658819084) (lf 90119)) (node (lf 774711505958748292) (lf 138549404860468) (lf 990907372917112900) (lf 774711505958748292)) (node (lf 5839118407) (lf 8855419032465845207080) (lf 5839118407) (lf 5839118407)) (node (lf 6912794663) (lf 945837291984273428) (lf 6912794663) (lf 6912794663))) (node (node (lf 5033271307) (lf 3473761) (lf 7305739396888977145876) (lf 5033271307)) (node (lf 8633913991695749628042) (lf 1117010368419266646) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583965263) (lf 1080959575597154350) (lf 7583965263) (lf 7583965263)) (node (lf 925777) (lf 97862910771250) (lf 925777) (lf 925777))) (node (node (lf 114358941237384) (lf 954870333050617872) (lf 828752498637864996) (lf 114358941237384)) (node (lf 133602945163411) (lf 8855256889685120040976) (lf 133602945163411) (lf 133602945163411)) (node (lf 16443416725) (lf 8265069188806141919290) (lf 16443416725) (lf 16443416725)) (node (lf 17249018101) (lf 945866978798223434) (lf 17249018101) (lf 17249018101))) (node (node (lf 12550627467) (lf 1135014319756378152) (lf 9002947950159027896362) (lf 12550627467)) (node (lf 1515689) (lf 8855446047466539712540) (lf 1515689) (lf 1515689)) (node (lf 15101305045) (lf 1004400582565707784) (lf 15101305045) (lf 15101305045)) (node (lf 8657969249) (lf 7453232278088559411208) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1335443) (lf 3178821) (lf 828739304498331660) (lf 1335443)) (node (lf 6715398561535624495238) (lf 1135014320695902262) (lf 9003002010946742485066) (lf 6715398561535624495238)) (node (lf 5436383241) (lf 9297942734051098345516) (lf 5436383241) (lf 5436383241)) (node (lf 991273) (lf 909817291058266148) (lf 991273) (lf 991273))) (node (node (lf 9887652997286160605194) (lf 3342701) (lf 990873288056537108) (lf 9887652997286160605194)) (node (lf 33538124849165) (lf 1135039058432458864) (lf 33538124849165) (lf 33538124849165)) (node (lf 16175079633) (lf 8855419035764380090414) (lf 16175079633) (lf 16175079633)) (node (lf 16577880243) (lf 909828286174543928) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 878296495806578716) (lf 7674737337554715590692) (lf 1220629)) (node (lf 64324987412501) (lf 9150593946049359642640) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711950551) (lf 8265123242996786741326) (lf 16711950551) (lf 16711950551)) (node (lf 2072701) (lf 115455969452114) (lf 2072701) (lf 2072701))) (node (node (lf 103914386186389) (lf 1008900885470511148) (lf 1098976173398458418) (lf 103914386186389)) (node (lf 102816351084699) (lf 9150359772062875484200) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827023) (lf 1004423672310235144) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 801715505026449416) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074084997) (lf 3293515) (lf 1098955282677858316) (lf 11074084997)) (node (lf 335909) (lf 954876383787122766) (lf 335909) (lf 335909)) (node (lf 129207314800843) (lf 7822257251347178405932) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930605) (lf 846767995786592294) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10537246853) (lf 3416479) (lf 1098959680724369428) (lf 10537246853)) (node (lf 91277957943849737030778894) (lf 8855193839290336739344) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 133605361361107) (lf 1117005965339246644) (lf 133605361361107) (lf 133605361361107)) (node (lf 112434528969722038816768052) (lf 990895278490615868) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5838921751) (lf 1008892084880695324) (lf 7748461264554416341030) (lf 5838921751)) (node (lf 31339772796951) (lf 6420241642551826022428) (lf 31339772796951) (lf 31339772796951)) (node (lf 138003407855819) (lf 9298167936022699835476) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224522429) (lf 630578719186059272) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 221207) (lf 927848737299611694) (lf 1098979471933341752) (lf 221207)) (node (lf 68723570745373) (lf 1008898681950601256) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925349) (lf 1004406080392364044) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 7453331357280361742344) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208417415) (lf 3408215) (lf 747678909252026388) (lf 11208417415)) (node (lf 101166412497032) (lf 1008922877850550356) (lf 101166412497032) (lf 101166412497032)) (node (lf 114912858300615) (lf 8265105209906579554348) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194343) (lf 122606955561002) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706439) (lf 136352529055779) (lf 7748398213060121411620) (lf 13892706439)) (node (lf 3020234769) (lf 6715398548333900709904) (lf 3020234769) (lf 3020234769)) (node (lf 46734814781461) (lf 1135030259721961524) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896951) (lf 14966161476) (lf 7986896951) (lf 7986896951))) (node (node (lf 12416360585) (lf 878301994170105896) (lf 9002812842170206535722) (lf 12416360585)) (node (lf 1107986675685179542) (lf 1080949679992504348) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 68725987057693) (lf 9298240000213807661152) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105591) (lf 9002677715489687502856) (lf 2105591) (lf 2105591))) (node (node (lf 319523) (lf 107214866432052) (lf 936852083834486844) (lf 319523)) (node (lf 1540280) (lf 9297996775047603634216) (lf 1540280) (lf 1540280)) (node (lf 893029) (lf 1004392886789505044) (lf 893029) (lf 893029)) (node (lf 3227943) (lf 9002902895471056437256) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 7305649320498383061004) (lf 1106053)) (node (lf 1026915284114751620) (lf 927841589735833654) (lf 134148204101700) (lf 1026915284114751620)) (node (lf 118211393151111) (lf 9150593959243499175976) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781927) (lf 81371108990996) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 3162467) (lf 8117396136133673811988) (lf 11476770955)) (node (lf 3020251149) (lf 1008926176385433690) (lf 3020251149) (lf 3020251149)) (node (lf 62127843434513) (lf 7822257252446690033710) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753663541456) (lf 1004413779524010034) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 5570207763) (lf 981891930814890000) (lf 7453331372673524531236) (lf 5570207763)) (node (lf 1089971177395601554) (lf 8265069165716397735952) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 65426780905495) (lf 9150566947541339553850) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389615731) (lf 122609103372362) (lf 8389615731) (lf 8389615731))) (node (node (lf 1286173) (lf 107213926858796) (lf 6936804531906789441586) (lf 1286173)) (node (lf 1531963) (lf 9298239962830412316700) (lf 1531963) (lf 1531963)) (node (lf 14832803997) (lf 1004406080123928584) (lf 14832803997) (lf 14832803997)) (node (lf 2105597) (lf 747672312182259720) (lf 2105597) (lf 2105597)))) (node (node (node (lf 872488965) (lf 3293509) (lf 891789696731480076) (lf 872488965)) (node (lf 8486322024707295297670) (lf 954870335869190202) (lf 1098993765584830546) (lf 8486322024707295297670)) (node (lf 1663051) (lf 954857684640104492) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 945846088077295652) (lf 7315742795) (lf 7315742795))) (node (node (lf 95117487743115) (lf 3309941) (lf 7748524305053594992660) (lf 95117487743115)) (node (lf 103915460059301) (lf 6346382602065745772560) (lf 103915460059301) (lf 103915460059301)) (node (lf 1080987069898670224) (lf 9298167915131978907694) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9224480056519836713138) (lf 1004418177973239864) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182836931262867980292) (lf 819744752848519196) (lf 936838889694953508) (lf 10182836931262867980292)) (node (lf 31339638464533) (lf 9298275985030361579536) (lf 31339638464533) (lf 31339638464533)) (node (lf 1843413) (lf 9150666037728258162766) (lf 1843413) (lf 1843413)) (node (lf 68726792364093) (lf 120953527591004) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103914386137229) (lf 1080958476085649452) (lf 8117477217419641045042) (lf 103914386137229)) (node (lf 1126003273486385306) (lf 6862972514117985091624) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 12987084341976450695200) (lf 1099000913752653832) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3350935) (lf 9002812823478508863496) (lf 3350935) (lf 3350935)))) (node (node (node (lf 738671712145571973) (lf 3457359) (lf 6936714443421567451156) (lf 738671712145571973)) (node (lf 466985) (lf 981897981551394894) (lf 466985) (lf 466985)) (node (lf 14832722061) (lf 9297996777246626889772) (lf 14832722061) (lf 14832722061)) (node (lf 13429734148749317144620) (lf 909818390569893926) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1171471) (lf 3359103) (lf 7305658340891777351716) (lf 1171471)) (node (lf 131403384938639) (lf 774698304234946576) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605092909203) (lf 1117009263874179124) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028053) (lf 1099000917242314812) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1761431) (lf 1116999920441557020) (lf 945847186716393510) (lf 1761431)) (node (lf 93696104730989123407855654) (lf 7822194192156302082076) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675162) (lf 8265123247394833252438) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606779068) (lf 9002641686692668473352) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1269911) (lf 981880387217866798) (lf 945857084065988664) (lf 1269911)) (node (lf 16980091067) (lf 6863008542915004121128) (lf 16980091067) (lf 16980091067)) (node (lf 1925351) (lf 1004411577950584844) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 846751503984590856) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122313) (lf 3359067) (lf 765693305077186580) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 1080980471888609364) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912858267791) (lf 8265123224305089069100) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943791) (lf 936842187357421610) (lf 16040943791) (lf 16040943791))) (node (node (lf 1140973581) (lf 878294295977984016) (lf 6789203550022498926628) (lf 1140973581)) (node (lf 1369119578441187344) (lf 8855220860888101011472) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 64327672045589) (lf 9150422830154240180278) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130775) (lf 1004413780866187334) (lf 16712130775) (lf 16712130775))) (node (node (lf 101165137297544) (lf 954870334661230632) (lf 8117396148228301717546) (lf 101165137297544)) (node (lf 66524279136309) (lf 8264979100320919928860) (lf 66524279136309) (lf 66524279136309)) (node (lf 12839492374438441861148) (lf 122608834625599) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2056431) (lf 6789140484234552836104) (lf 2056431) (lf 2056431))) (node (node (lf 1368227) (lf 117658683621428) (lf 9003002003250161090620) (lf 1368227)) (node (lf 2097336) (lf 9150512894450206359592) (lf 2097336) (lf 2097336)) (node (lf 7852630117) (lf 1004400583371014164) (lf 7852630117) (lf 7852630117)) (node (lf 3195179) (lf 8117513223126915891208) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 6567806579146423091212) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 963877534855512118) (lf 936857581392625734) (lf 88859811084653856798556166)) (node (lf 1035945575395639430) (lf 9298275998224501112872) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 925799) (lf 1004396186398179364) (lf 925799) (lf 925799))) (node (node (lf 11476885643) (lf 3309923) (lf 7305757411287486660628) (lf 11476885643)) (node (lf 59927477723179) (lf 1135026963804553306) (lf 59927477723179) (lf 59927477723179)) (node (lf 62128917192721) (lf 9150512897748741242926) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679251) (lf 97863783407666) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013707411) (lf 1080971122617221136) (lf 846766897147379748) (lf 12013707411)) (node (lf 31339638579237) (lf 8855391997673941401616) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134471) (lf 7896161339924160348238) (lf 14430134471) (lf 14430134471)) (node (lf 8255135803) (lf 1004418179583852624) (lf 8255135803) (lf 8255135803))) (node (node (lf 51131384569877) (lf 878304193461829676) (lf 828760195219259442) (lf 51131384569877)) (node (lf 94905178124558541550665770) (lf 6715389554328785485864) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1826911) (lf 1004411577682149384) (lf 1826911) (lf 1826911)) (node (lf 17248952545) (lf 6936741458422261956616) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1409392645) (lf 3227975) (lf 1098955282677530636) (lf 1409392645)) (node (lf 22542605918217) (lf 981891933633462330) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175256455500754599946) (lf 1116987273641361452) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943787) (lf 90167202013220) (lf 16040943787) (lf 16040943787))) (node (node (lf 11610988683) (lf 3424633) (lf 909808495837659156) (lf 11610988683)) (node (lf 846771849111306380) (lf 6346436645261274316816) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 50033483997203) (lf 1008906378532012084) (lf 50033483997203) (lf 50033483997203)) (node (lf 68727329415253) (lf 1099000916973879352) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10537312403) (lf 927831143905607708) (lf 9003001990056021557284) (lf 10537312403)) (node (lf 64325524299813) (lf 6715371533333206204444) (lf 64325524299813) (lf 64325524299813)) (node (lf 1794139) (lf 8855401042256591503444) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 134148204101727) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 846763051944411276) (lf 1135001675037114412) (lf 1098976173398786098) (lf 846763051944411276)) (node (lf 33539064504349) (lf 8855220874082240544808) (lf 33539064504349) (lf 33539064504349)) (node (lf 17248821457) (lf 1004392886252634124) (lf 17248821457) (lf 17248821457)) (node (lf 3244301) (lf 7453313342881852227592) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4765048839) (lf 3162451) (lf 7748371182666264117268) (lf 4765048839)) (node (lf 92919941079177) (lf 1080977173353726030) (lf 92919941079177) (lf 92919941079177)) (node (lf 13960298636) (lf 9150512896649229615148) (lf 13960298636) (lf 13960298636)) (node (lf 1957999) (lf 990883183862710310) (lf 1957999) (lf 1957999))) (node (node (lf 5301985295) (lf 3506559) (lf 9002758795676143108132) (lf 5301985295)) (node (lf 130853629116558) (lf 7822194185559232315408) (lf 130853629116558) (lf 130853629116558)) (node (lf 8929188018558074372242) (lf 1117010363385823284) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135043461982863572) (lf 122609103093828) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14429642887) (lf 878296496611885096) (lf 9002956955159259398182) (lf 14429642887)) (node (lf 101717107957927) (lf 9150359765465805717532) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555817045) (lf 9150593984532266614870) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056887) (lf 6789068426640514777096) (lf 1056887) (lf 1056887))) (node (node (lf 1826967) (lf 1080959579020197934) (lf 1098979471933669432) (lf 1826967)) (node (lf 16980091053) (lf 9150404808059149271080) (lf 16980091053) (lf 16980091053)) (node (lf 1990891) (lf 1004418175020449804) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 945830694041976840) (lf 3178789) (lf 3178789)))) (node (node (node (lf 92918464454791) (lf 3539291) (lf 6936777493816350752788) (lf 92918464454791)) (node (lf 129204361732267) (lf 1135023667417153620) (lf 129204361732267) (lf 129204361732267)) (node (lf 131405532717199) (lf 9150593961442522431532) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855513644349823500462) (lf 93465736896554) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 82209907356971112272592904) (lf 107212047810576) (lf 7674647265562168016932) (lf 82209907356971112272592904)) (node (lf 1466419) (lf 954842291477315600) (lf 1466419) (lf 1466419)) (node (lf 14832804051) (lf 8265105215404137693238) (lf 14832804051) (lf 14832804051)) (node (lf 16577781975) (lf 1004418178912763974) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107144219) (lf 1008913530189774888) (lf 891806189405896746) (lf 6107144219)) (node (lf 11511308765289750364200) (lf 8265096193911231774748) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 139103322218715) (lf 1004384089891045384) (lf 139103322218715) (lf 139103322218715)) (node (lf 1958111) (lf 7674584199774221926408) (lf 1958111) (lf 1958111))) (node (node (lf 29140078370853) (lf 131948911951907) (lf 990900775847247940) (lf 29140078370853)) (node (lf 614467) (lf 8855392010868080934952) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 1004406080929234964) (lf 7852564517) (lf 7852564517)) (node (lf 3178801) (lf 6051198665889813790732) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597575) (lf 3522875) (lf 801717704049704972) (lf 1597575)) (node (lf 127005338443943) (lf 1080963977066709046) (lf 990900776921169990) (lf 127005338443943)) (node (lf 4765294601) (lf 7822203208151649861676) (lf 4765294601) (lf 4765294601)) (node (lf 827433) (lf 90166329376804) (lf 827433) (lf 827433))) (node (node (lf 1155085) (lf 3178861) (lf 891794094777991188) (lf 1155085)) (node (lf 7315234853) (lf 1117015865977405536) (lf 7315234853) (lf 7315234853)) (node (lf 14027448465) (lf 9298113871936450363438) (lf 14027448465) (lf 14027448465)) (node (lf 16846332147) (lf 101161445654584) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013756563) (lf 1135014318145765392) (lf 945846087204765732) (lf 12013756563)) (node (lf 33538661834773) (lf 8265123208911926280208) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798001593970114710) (lf 9298113889528636407886) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315707) (lf 1098992666072973375) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280076) (lf 954870334929666092) (lf 9002857882564526833714) (lf 85837127663781805736280076)) (node (lf 103916399648923) (lf 7895981175048344272936) (lf 103916399648923) (lf 103916399648923)) (node (lf 778319) (lf 1004417075240370184) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 765686710691774472) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 3162443) (lf 936825695555420172) (lf 4630683653)) (node (lf 3825541159) (lf 1116999922454822970) (lf 3825541159) (lf 3825541159)) (node (lf 14698537163) (lf 8264961094718503436332) (lf 14698537163) (lf 14698537163)) (node (lf 1126030764498567338) (lf 765703202493775910) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 95118293082253) (lf 3187075) (lf 9002947938064399990804) (lf 95118293082253)) (node (lf 103365704188044) (lf 6862945479326081286160) (lf 103365704188044) (lf 103365704188044)) (node (lf 102158438002440724053245970) (lf 1080966172666970164) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528305913909) (lf 909830485197799484) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14295408773) (lf 963859940924637212) (lf 8117369124431514189862) (lf 14295408773)) (node (lf 93091568025196665124454420) (lf 8264898035527627112476) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 121510733439179) (lf 9150566961834990714964) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245757) (lf 6124949611188743929864) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 990895282651824268) (lf 819750800632234030) (lf 936849882932084792) (lf 990895282651824268)) (node (lf 68723570860061) (lf 837761893560385576) (lf 68723570860061) (lf 68723570860061)) (node (lf 876647) (lf 1004400582834143244) (lf 876647) (lf 876647)) (node (lf 3178773) (lf 828737105475076104) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208302727) (lf 3342675) (lf 6567788569145960087572) (lf 11208302727)) (node (lf 101166412513444) (lf 963886879429279828) (lf 101166412513444) (lf 101166412513444)) (node (lf 44535523139655) (lf 8265096202707324796972) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449927759) (lf 1098969576328912934) (lf 7449927759) (lf 7449927759))) (node (node (lf 13892722831) (lf 10939293748) (lf 765702101170208804) (lf 13892722831)) (node (lf 7583686701) (lf 8855211853688846254096) (lf 7583686701) (lf 7583686701)) (node (lf 51132995625029) (lf 1117012562409111604) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023543) (lf 122609640030276) (lf 2023543) (lf 2023543))) (node (node (lf 1237141) (lf 92369915904040) (lf 7453286339975785627690) (lf 1237141)) (node (lf 100617327796375) (lf 9150368772665060474908) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398294557) (lf 9298167939321234718810) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007711) (lf 7674512142180183867400) (lf 1007711) (lf 1007711))) (node (node (lf 6509830173) (lf 1135002774548742190) (lf 1098981670956597308) (lf 6509830173)) (node (lf 516155) (lf 7896044225443127574568) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 122604942622732) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 7674737322161552801800) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11342585993) (lf 3318163) (lf 8117369114535909539860) (lf 11342585993)) (node (lf 6862972516324592599178) (lf 1008923977362178134) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8781650092566125265038) (lf 9298276000423524368428) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584194641) (lf 828760192199360562) (lf 7584194641) (lf 7584194641))) (node (node (lf 114908697043081) (lf 878304191582781456) (lf 6936804524210208047140) (lf 114908697043081)) (node (lf 92487031319405306755432466) (lf 1116971880478572560) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510330785941) (lf 9150666024534118629430) (lf 121510330785941) (lf 121510330785941)) (node (lf 2039929) (lf 122608834936902) (lf 2039929) (lf 2039929))) (node (node (lf 12550643867) (lf 1116985077504344104) (lf 891806191956049962) (lf 12550643867)) (node (lf 16711622839) (lf 8265123215508996046876) (lf 16711622839) (lf 16711622839)) (node (lf 121510733455517) (lf 1004393985495842824) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658067569) (lf 6567788562548890320904) (lf 8658067569) (lf 8658067569))) (node (node (lf 88255274414891845003001860) (lf 136347495333923) (lf 945870276460675140) (lf 88255274414891845003001860)) (node (lf 1728707) (lf 8855401018067335692328) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 1004411578487455764) (lf 1892455) (lf 1892455)) (node (lf 3277107) (lf 7748299120674179547148) (lf 3277107) (lf 3277107)))))))
set_option maxRecDepth 524288 in
private def p35048 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x134a116c1ef045908a60f78228845f07bc117428583e20a12185c1f306150c3e0f9830e89b70ffc26d44d587fe1352113c1ef044d105e1fd84168a3f169428f431383e60c4a186c1f306190c460f98310850f07c4143441987f6106220ac3fb082910461fd841088270fec20944d987fe13622a9c5a30aa5153e2d1854e8a9b168c2a645518b4615422dcc5a10b714ca61fd9350a29f0e148a7531b87fe4c6a983c1f1260d17862f09328a6d317ec96452ab83e64aaa9b3c2db05d233a49b2d2a119114d8e0838063045549be2cc85af1106231c3e483df02ea49bc0cf80cf013e04029b0cc8901ba076a9afc227045a182c16a535d834e076a9adc5d10da94d661708c8890d7222c435480b9172202a9abc66b0d154d560bf81b6a2af089c114800f0b8a0832457c82f115d418e8319156a6a71f0c45742cf8ef20b3c0ed535180d6184420c534f81ca0384015534d802e172c105534b8ba6007c115514f8de241960a6836489af0ffc26b5063a0c64194278914ea0c713a42729062a693037479e534789d2481a9a2c18901b2076a9a1c7850b3a4cec259886f10e22344463888110ce16bc0e18512a6831e142b28f63267f077c99ec88d033a1f3641287cca67705e438b84b30a754ce638d83aaa6274c4c88f905109c644822d9c5990b654cde2d285a10a694cd633386650bc54cce0a68360a663221445bc8b9116d3d8e2cc81df0aca16ba7a5d3311e96065c0cc8f3a9e973d8c0c98f4aa6633d647a281951f994cbe862920d09ce48b226bc6ad09ad455e834915709ce4542996ce131e5a139c77551eba13a47ac27391de89af048c26b532b87fa18f42f153298ba6007c1165327839e05ba992c631010a170c13788990fe7208c3f9532383ae05ba990c11909b14c7e98c931d80be08b298dc5a30b4a134a98cc60f0c161de217ec1eb05f94c5e1ff811909ad4c5638d83aca62744cc82b84df20b144ce27684e722650a5e31881e9052e4a4a988c78f07d54c3e1ff84d6a61b05341b3530b8e360eba984c17f03794c1e31e809b05094c163be86bd0e69083e0f685fb041d4c0e97b92fca6030b4c97fc6730cde178a97ec1e9010a09c23f6c2990fd94bee3cd83eea5f307b412a8365045d4bde92b87b481eb03cc07a8f42a5eb08f47c752f38efe1cd2978c03b25d54bbe0f4808904e14bb60f682b525c54bae2f884028fdb17c431883f303d2021401d82710fda100a417c87f105d4ba62fd86d4a5cf49ac09947c390fe1f0a972c04b040d4b8e025820ea5c31d24952c5030dad3fce1f9819524ee4a9441887c590461f127f7cfef1fe613947ec52df8b9e174439252418c22490296ec12d03394b6e3cd83eaa5b31e3c3a752d78f360fb296ac0dd02094b4e1ec92d18f1e0fb2967c5990f0e125c2d852558bde4952966c3fb0b4e169420c52cb811209ba3fec8bf0ff94b260f6804d0419040e06f8102a58f17dc2f9920ea58b448c2f79124a587048c26d435187c20d42960c3fb00ca03a420c52bf86ae4902183c02b248a0c1c1b252bd8b4a491c3e0c7c100551fd646887f4a57716642d8819b2573220c95bc8c70f914ad606e8106841707b4105422b83de08aa920c1ef24814ace3ca837f07dd4ac60bb853c88fb169c074847c898f1c74263854e9113222c444528180924a02957c71702f20e62956c5a30e461de2955c6ad02460c3a954c0dd02014a9e34e85e30dda1b62949c5c32526194a952c32709e2043409a52a38bda07fa950c66b0d1d4a7e45087daa53b09340fe529b8e52194a94cc5cb0b8a105294bc1f50bf94a562e19293913e22fc447529183ca00e41558200a51f19fc946c62f0c9d4a2e31882990c9d4a2639585bc8f8305ec0ed47a7905a1e9c3e08130a50f03340d281daa50b0e840ed527d9056228645888a08fdb49f43f65283848e07f2940c113005549fe37d815906c920fe41f927d917e209a93dc6810c9d49e641f88bf0fad056e0ad81daa4ef17d401f84f1080549d63558723062149ce274810f026949c62fb833b040149be0ef81cd0b5e1f3c4688880a4db04d4935c7dd24d322a43e05267907e22fc3da5265832a02aa931c49d24c319a43474f3d8cd60b5a349c7190a9d195632a829f053a3d3232acf3d054a3de2328c08f019916f632a85bd0ca11a3634687690d25497e31786528227045408981daa4bb07b412a820688fb19d423e47538b4e19d424047518ea21d943a9523b83e648ea92dd24703b549662d3847c8fd7490c0ed47af8f5e1faa419c8bf107d1e7e3cf8832a4af22fc3f652558e56194a44dc14f03b5216e3d3885a8f471e8c44d47ff8f4e1ffa41ac7a31069494e3d587f0a4a3194c423c83f117e227a3f2c8c10fc91eae3d58846a49f1f9446087ee8fc722fc3f1524d83da083a925c11909f60502924c8870f7b22ac3de524782a6055c015524582aa0544015524382960524015524180d608b291fc3cd07d948f640b88d111851b7608b830e8daf1b742e486d6a0370a7c14e828b203548ee08b86a3061d46e60e781bca1ff07440de41fd83ca07f2878c1ef0ba20c141174315862a43fc8789119062e467a18ad1b9065a0c5419490fca4731d940bf83aca1e30c6c19890f0a1ff43fc8dcd1b906420cdc87751b9a2120c748cc50ffa1fe463c19291b8a46f1dac91ac06300ce076a919c0490281) (ReplayFast.packedGroup 6 0xf541748c36a73706042a8536b8cb6118a667d3af19ca2da40ef8ccf0ed21dec6748bcb0f1e33b42b384910b624e6c32382e3186e322496582af05aa03749b553af8f36333a9d6c7130a794e6e1d98883115a1cdc38a8cc105d20f2c61b4ccf979633a4667939aa75710fc2a853a98be60aac94893a7a53e194a9c9c1df27254e6e674886d03ea2f2c9cd8ceca74b04f40dc53a382da0fba9d0c18b0e4615429cfc0df273b030c082539b8efe0bb417482e315fe30dc64480dd01860f540828b69090612a4672856703be4e6696585b0a72f037416a5395808e08329c7c42f08b14e1e368874a90db21b45e5938f270d4e4e9679391a572067a9c7c86d27172f2c6678ce909564e2a9c6c0dd26f94e2e5e58ccf0d1a33a29c4c175033d4e1e5008afea6eb1c642a853618cb6101c2324a0185ce2802958c5551c6b12a42dc4ccf85d228061eb8c3690db28042aa886d19da2f2c71a8ce50ac615646678cdf030204f40dc80c101962bfc1738c369c6b28042aa8bcb26ea16e2500c86d07aa30dc5e58a01140b0b9c57f4a0190da0fbc1be83d514024e1c03a8c3717964ac4174822719d212ac96a4a0187aa30dc5e58a05140206ac05c81b5015a490c9728e3505b64d829c3cc3717964aa49c2c2db19114e0e02e8080a70305dc38984b30a7521b643683eea6fb19ac16a53678cea0b52932c5b109064e02436cb6919da21b42b3856919ca14bc667486d96d221b4672936719ae077c67687810b320df465c83e117960ecc9be8aff02da4d4495481011102322406f881705b6331c61b8663079633040ba871524ca0e641a58892a6ff212c232536796d221b46728ced17964dfc9c19367186d4e0e0ef8781259616c49c0c491090a33a49308cc6a6ff077c67687811796120c2d892cb186e0b9c1748aff095633a2965c883256e220440b83b3079633040ba87150736067c134809f057521b64368cd726fa2bfc25490cf82da042266bc2b525c921b61be8cb906d6433c0b6816b0a52335c29781470dd62f2c36b8ccf2596144c436880f047a0d4a867cbcb00de08ec0388aff09524ad4083852901be036c66b8cc70826089c20390cea6fb2f2c17082ed19124d5c674537b90b620b29bcc3cb06214dde389853aa6eb12a4253936ca6e722b444c53718e6e4dbe4568882a6db33a49b5c2ed15fd4d7e06081b8a693162c2dc5345905e1f423f9c7f30fa54d0e449888080bb016c02e81daa6771ea43e85325839a225a98fc66908fd4be60238206a5d71e042b39350a5973d442748f7aa57719ac16952b185b60ba41738c8919d24d2457f52a387364a6e40f888ca50f048c3568310a4e3003c00d8140a4df1cd42f78736a4cb077c9374ff380924a1a46cc1e92649235e97c822a91ab07bc9af48d38dc64d0a468c1ef263d233e0ef92ba8b5f1e142d748c7806e4992462c5ef253523062d19344917f166c99d48b987e64baa458c03f1fe522ae31992ca91171e64347487f8b364ac243ac03d24e120960f292a283f307940fc427183d209c2137c1e904dd10f61fb843c8b6316642d8435387c20d4a10cc1e7043108560f38214842f079c10b443987ee10e21aac3e106a90d3e1f0834e869b0f841a6439787be0e5a163c3e3058d07fe0f281fe83f707940fd420183ca0802180c1eb06010bfe0f582fe88070fcc20144bf87f212fa205c3f5081512ee1fc84ba89870fe426144bd87f212f229ec59b0a79118e2cf84628f6320943d8481f904a207a407c825101d073644581cc90c7222c43147cb91161f2a428c88b10a1208e4458874801b208c0064821904620823f0c8230fc11eee41187ba9003208c40047a990fe1ea242ac87f10a91ee643f87b890bb21fc42e405991560162427c8ab109d20f6455883c90c322e4430480591722012434c8b910d120ee45c883a915b231c4624871918e21c240cc8c71031200e46388029127234444947ad91a21eb2437c8d110dd2196468886490972344425481791a2205a403c8d1100d22a645488ac90fb22a443e48159152205243dc8b110f5210e45888428ff722c43fd47b791621eda429c8c110a5204e46088128ff323043fc47d5917e1f523cec8bf0f39215e45f88568ec723643b1489991a61d8a44bc8d70ec5225646a87629127233c3b145c3912a170a448c8930b85223e44885c28fab223c2e147d39132170a3e8c8970b8507363e981cc8f9f1f440e647b18faa07323d6c7cf039901663d88058801b1eb400647a98f5200323d2c7a500191e863d0800c8f3b1e7400647c983be16642d88883118e1f240ba819d118a1c5439a888111a2205c1938398872b0f7c1ca439987be0e621cdc3df073514ee2cd853a8a27167428945118b3a144228ac59d0a2911962cf8464886f0fdc21b443b87ee10ea21ac3f7086913061fc84c0a6a316642d745ab8b3216aa2d6c5990b591a4e2d18692a63b07bc98e532b83e24caa990c3ff26414afe30892bea5c707b497152e583da4b92967c1e1259d4bbe31992eea5871ab4961527787e649da948c5f325214a660309298a4eb07cc93a52af87be4aba263c5a3098d4976026925c841b07b4106420783da081a104c1ed041112062d3848084ff07c413f428383e20a0a140c1f10501152e2d1854a88930ff422446dd83e61b7223dc5a708f511e62d3847888ff169c23f44d387fe)) (q (ReplayFast.packedGroup 6 0xe24a2a546185ae19bc3b4923ea76f0f1c13593b6a8bf159c0cf545d9016206aa2dc81911311f4e3f087d2a8b3159c5fd5457a6de1ceaa2ac79507dd4a861df92a0a8a709441238f6ea503023c0f89280a8a3077c0bb855b27234e449a8544f854a0a7c8045027a04e0a748834b5196a231cc2ad8b5896a315642b38b50a89b188460b544b8c8e1ceaa24c1590a3d511e3899370a88b1b8c3815443824204740ed544182fe076a9e4c17f075d43c687893c89a5f35942428d2ea87f19d4074847ea7ff051c9ff543d8506024c0478104999f1c5c667543b8b261d3aa1cc6a30db150de0b48262a86b05dc2af92dca8674b9410482070b8e00442248458a863051c37581cd101a0d42a17c0e5044a0b5aa16c139027e00aaa15c04301995086a1081850615500e33a9402a8530b440ea8368a8434aaca10830ca84f172497654258c760a12a11c7130e6d5086355854ea83f1db493a8364a827158ca09415182a20d82231c463109f213c443541d86c21bd4188541b800e02a2a0cc2f9255d505e17c8398a817051ca055415822e0c2aa09d2f326de4b3aa08c2ed05d62e9aa07d351281b4dbc39a540b8b3a0f7c37582f906a2203e4078762a6e31e049b8519d85f24672a04d34f05ad501e1ff83fd0a995016065813d037d500e07482d6a8030b9461253ff8dd60d429fec47d260e4d9a9f9c43f27e54fee361812d2189196632c884ca7f3051c3759324a7ef06140ed53f58f3616e29f9c7650ed215449f8c1d124b1343e38a87131a1d4fbe1bd83ef279f1d9c3b493cea7db40640cf53eb8f36161c2dc52a182ea1c54950819ea7d3012406647c98ace1f229f3c2f706c94f960bb853aa7b7112c2a953cf84360b5c0ea8366a79b18440358416a7170f2c9c5536781d24d9a9d5c7bb10611fc63d487f0817704a405d4ce989061a32081c0c102053226022805d005530de9b79350979707440834aff8e324eaa077caff279a03bc9df83e707da4f6c6748769186e0ba416f8bcb191203749e792b4a7c7036408253e18b8e175c36c53df8bf608229eec207041200442e38282a7a709e49e953db95fe030c57f93cd021203bc96a93bf191233a4171807f17954f664388882a7af0df496d53d58cd2222a9e6caff09564f329e9c30300554ed60ba93b4a7a305ec0be802aa79b4f3467453cf84b20b5a9dac3bf27694f3607783e7070e18945e553cb80ea00aa0dec18103794f261af830ea78f1eec45353c58f161a2a9e1c66308c54f063538778a77f1e641f653bb809a083a9d7c04d24994db60ee93bd0cc30efc3304affa75e2bfc9dd936ca77b159c3c085b0a7772f2c1708c8927731e649ab536da75e4db45e5538b87da09cc3b28769075e07449c553b782ea4ed638a839aa75f03bc9a4c38707cd226e2d2889a99db1e5c9a4486d827604dc01540ef81de280c436465990d21452077cce919da03bc1ea8c3710da030416f865899db33a457f80ef07aa33b271ac78d0b1238d29cec4ab0d1903be43680ef259519be16882d70cde0a12932c1d10d2503be3c780ee99db0bac61b4ce58fc220c266fc07f0696331e0ea816e99731e2c9ce4b69a48a0d9a0b9c0d708c903be6768b6910da4ebc67280ef186e0f740b98ce914071e6496549ff8e46154a0b9c4910766159c1758aff0c8e1e040ef85b1110a220c40588ad0e6e1cec3ad87110e261c3c66f82df0b46062c64480dd03b6050c2f4886d140627fc30b87d5102205cc16b867d8ed24b2a0b9c86d0462084410d8cb906f20d4a05dc173033902be05d80af005503be0778b6919da4ebc33e8ce499831bac0a385148cfb33a414485670f02077c1d98a0313fe1e641e58cc124ca198638a817507be159c3c081df0b3222044418817256e22b41cd8399033a067c39b873524de02143188699021a193c44f92570ffa1f5413782fd0dd2198444940ef96d233b49d780ef19c9196664480dd069701fc08040ef851221b41e58cc101de0d2c57f80c300fe04221a5c28907963304077871502ea0f7c2b3878103be166443682310766280c4ff8497259e22044418817256e22b41cd8399033a1cdc979926f0c621a640868659070e2044413927706f246fa077c71502ea0f7c2b3878103be166443683b3090616c44408883102e4adc456839b073206740cf873725e649bc042863105ee1a6401b810d198e2bfc1c380ef0cfa1eb4449814306961b7c1b28cb88cb31ff43ea82fd0dd219644494cc7940627fc076849f014a331c3da865b0ffa1f5444986e905f94ece253868ca75f21b49ccc79b25951c7e009830e86131c7c0c1830907614e2e13982d4a70b21bc3e353658892115a965c38707dd4a8639b90198f9a2332500c2ab203121b64368bcb14024e2c57f4ccf82f214f2502c287057521b69cc886d17960f5461b8a051796030461b92d5270921b69d792a119ca33b43c08b6903be159c2d89399199e1e6443681f525964d9461b53b180be08aa9d7cccf0f324a846729263090a331a9b8d3710b614e662418ccf0f3221b40fa92a119ca33b43c08bcb275e2bfc0f082e7186e0f545b4856727314ebe2558ccea73b129c9ac52a1a542129c66753598b1216e2950cccf0f2e21b40fa8ccf17964d9461b939d25424d6457f536597960b6c9b2539d87964e74061888b2542036415d8665050d333e6678ce91796) (ReplayFast.packedGroup 6 0x168c25b8e3d054a567415f8c6118d212cc63844b78c5e021c1fb85e70b4216942d182a524f6568c44f88a5114220cc3dc843b2a1602a4078818f0b2a1c9c25b840314d234dc25c9591252512de2f385a5096612dc25a8a810f4a4a4c02885ff0c061804966958d1b2e393412b9368a91b1dac7898f09ab3a0fb2728c7770ed61a2c2f395832b265664ad482a5291a3c247288e2907f21a5c3408ed709ca31842018a69104e20ac3ea88a10c6216f4736872b055e3b02a46c5e72b32568c317808707ee1ac43bb876b0d16179c2d2948d1dbe564434b868124f6227c41987d5087629a42598a80ab4718bc04385a10b4620c441587bb2b4556a6ac185052b25569e1fb87d70fbe20bc2018edf1dd6564434b87d4ab4b16842d187df0fb61ee4ad1c8a10152194c0c795a18e4e16526cdd5a102d2366aad0c4291dad2c8630180530482085a58ecb17164212cc58e529d8bda4a72acfc5ed03f956760d985a10b461424aac559b885210742128ef32ace367aaccc4ff2a7152363b58775291a566270ac6030c0238549948e24ab33100c26e9336ab27564c20e8dfaab2f19e425755958b4a169c214841300c235daac9cdff2ace35dc2148dfa9bd316942d386030c0237a49948dfe9ca316942d386030c0239449948eeeab2316942d386030c02563e72593291da5397672e93291dfd56362d285a71cc24ca4781553b8b4a168ca9d558baace3beaab2c76b0eea559272cc5a50b4e180c3008e5926523beaac4c16d1d4153d629c94f4ab0f1a8cac2c1170621560e04f8458ab030d5c91d55018bf25402abfc5fb2afb011c926557b85324d4ea5093ab117149ce34b935324e555e626a931b00361744966557789f654e2abac83f117155ce317885910b6210c416843b000222e2ab8c2b52aa555be2e38284aadb0184966556b8c5e14e421a55698e124cdaab3c5a50b4e54b2ab2c16b0e164cdaa6dc29929b5558e2eb84daa9d353a441855618b42168c5bd8d410ab6351aaafc37d07d50e360ec955d0eee0b549b485fb009a075c3ba85a30b4e0504010801b022e11242e785d711ae1b641c6816904c955762d185a72ab7026c31e8448aab31d242ca55578d460c423d3c037021e0fe427387a725e1555600c80ccaaa717ec97155518b4a168ca99554f8b4a168c2d384110826173caa6c0190891538602094e0a6a74d4c364554b854a549aaa4c76b07dd551e2d285a30ab2158c6994d538b4a168c69c85571aa555162558690aa871ddc3b5868aaa83030c1a5545b8e2e516ca0c553f838616caa9ec2c3042d54ee08c84daaa7316942d19534aa6f1a8498d553582321352a99c3ff258554c619d81feaa5f373c9948dbaaa5b0184209552b8b4a169c20e8dcf0852104c0308d72aa531e0439d4b758ab22dd2a93c62f29cb17c4a724ced894e33b2a92c38b07dd548e2cc85630d7616bca90d3310e05547e1c08366aa3b510c27c930eaa370e3c142551980ae085a43ac2ab10e9545ea8b8325064e3d42a8bcf5506763db23e7c5c10981016602c87cea96b1f140985295a52a52d2a8ac337054e0802a89c7190a9554462e8822caa1f0a0c2e7822aaa1b1174a82550b810e0292a84c16503b5541e0c08552aa0b021c3178438a5fb18c414c92fc8fcb0d5c11647a18fca1e82a81c357061d512637d9448aa0301041005251810e18bc92884388fcf085c17987fb0fcd53fe9bd8402a9fb01042fc8402a9f7137409954f98bee1a640ff82fd0ffa1f5aa7bc70925c153d6088869b098153ce00582fea95752ac10054f18c62194aa77c7090db153b638486d6a9d70c9c2fa803f29d620c420154eb821a53a63e28132a9c7538c4528652a9cf18c432754e5880649f432754e3905e49daa70d4ab03f90bc616182f0a9bf139c20154aba9561f7aa6ec2ab03f9536e31888c4a9b3021c29c843aa9af4a7c32754d58a6612baa69c6810c51455e0f79156a9a31a8498754cf821e04ca1e4c72f07914bbe31987f325dd53363d18628a99714fc26954c98e16531e38080eea98b175c36a54c38d420464280930ea983021405254bf8b9e08baa5ec63d01360a1aa5dc255259120960868323104952e642e87dea96f1844035822ea953021ca5454b58cfe193aa59c5172963018420b54af811218cc21d54ad810e02a2a55c82f080552a63ef87b90151529e35086d2a93b527405254a58bce49eaa51c6a30619528604280a8a93f0e4417f549d8f6e1f6aa4dc1b1246552663ec87a30fb622842f6829f0d025262412c13324d62092a4cc64f0b7e18a2a4bc03d25cd525628b9316a5cf4b9c0ff54938b92004c10654918d321b1aa47c6a1264152360b5870aa917011ca44c5fb04194c7e02f8226894b129498f548787be1c5444950dfa1be107487044cf8ba21054267548583e207bc16944cf899e147a9e0c7910d151aae35593c0a9071b9417c836f069d1cde38a8736a903422c8e6833b220907e601e81f8a8ff07740cf547d8f2e12b42dc53c381ae4f0aa3dc7670ee61a2aa3cc5590e261e040ef93bd078a5032a3bc0950116115a231c1e101aa118c2d9547583161c8c2a7540f8f02503aa39c0d901b600aaa38c17d02f64f2e03d93caa6b31e349ac546f82ea1c541cc530b87a64c2aa36c6f906d151ae3c085590b6151a61ea83eca8cf078424985b2a8cb1bac0a38352a8c7))) (q (q (ReplayFast.packedGroup 6 0x3a2c6d98ebca4d316ec19883331e3916ee2dd95909adf09340ff45bb8c02180c2dd842902da35fa6b6c5a50b4e35bc9948d6c9e6b05acac94f1d842a371a765d5671c9a396612c805f0fc9390e01e81329bd33a2c9948e428b7737a474c85ba9cab16942d38e5526523bda2ddcecb0c0618047228de91afe094c72c85bb0ee21dac00182152b2638546e381172476141c0248033068605040ff81af03621f7440a83770dfe1d3c36b4ecb8c061804722876b0eea5324ac64e99824e4c8a6f4ce592aa21804ab38ef702d237a47658e99021e16ec0999269105a3cd274cc03f2b21396630186010bfe075c3ba83651d3237a472c8e4d1e3a00f40188dc71b2e497612b931c9cb317fc72c4f1d9d323c7279ac4032b213c766f481d70eea0d9430086030bfe1dac99195671c9a3a2c98e823104ae371c41284dd266e1c2ca9b8ef71d97139cac84e998c0618040b48d7f1cbb10a4ac84d7f8b4a169c6cb93291afd39662d285a7082139162d285a71d4a4ca47224e518b42168c5d08ba30ab62cc270ac5a50b4e54ba708c2592639376e11c824d1afd371e2d285a71c2936ee04782829b67045c697c1af246534a668c85631a51329e2809538963b0d5c186464d8b46169c0488448842b0a5c326821508a2566c6fd4297842a19340b584512b361ddc3b584510d122c742d087750b4e3b9cac88ea11db619fc14b870b1dd61c046974297ab323b7c1fc81b10b42168c9dd85092b3a0ac42ca8ebb1cce39443938296963b179c2f58ee68fdb0764083464d800654ac6e5421580061dc43b585a503a6169c58e87ed0e4e1d2c3a785fb26d24eec15792ed04620a249858dbd1bbe561c31885e70d0236fc326889f0fc605ac6e182151b764ca412b8db2842b180c161834504291fb658e80030fda55246538dc71b9f1dac1f64dc78ed64b2c66b4ca78eee07643b585a10b46376c6ef87290e5e378c6e385fb27760abca5d82d51b7a1a2c6dd82c30d02329c2ac8caa9b6735cc2118dce9b370c3c1d847ed963a000c3bb876b0d1636cc7088d9b0fda376a708c76b0b46358434087ed1bbd366e14485a50b46366c34086871bbe397478e82b5056211347658e791e1e38340f483f707fe4b0ca9d8e991dce1a541c885eb25dd366e2d08d671b36155c09e8d4a9b671ddc3b5868b2a92013492e93af040e171c2e4825b2a7636cc7718da78852369a6d9c1d90eee0b5c2d085a31c2236cc6cd86810d0e377c706844d1e39366e6cd8b8e9c23168c2d38e112aba11240488ddf1b7a1a041488c7c9c231dac22c81af07d9383678785391e5136ce6398d6105be32a258ece0d1c22396470987290ee21dac3a580031b662c7479a927b0ab64a0c0608e110eee07643b5868b0d0231f459682dd05ce32cc60a83ef04aa0b5a941ce110eee1dac3458681171d49ee70887770ed6168c34586811ac13cd670887770ed6168434586811acd39d66f58b8e9cb3000c6d99553163b000c6d9876b0fdb0ad41f640038006564a1c6c4fd2a6d000e0028003071a4a0c710438d963a000c1c6955d0fda4a0c728d5990ee2074c76f86970d363bac744959d075e561a3f6d5990bce55749418e672b223b7c0f482990c620fe494a844b1db50e36aae838d1cce557420e954f1cd11ede39486c4871b0a640f485e72aba55dc93d8f35071a3b7c1fc8e75113e39421c6d57724f63cd431882990bce0fcc01d8e590f6e1a541c68f2d09be1a6c3f68e9b071e56121c6c5fb0a0e0e3436d4f35aaba1ddc0ec81d70eea168c2d385ff0c061804ac685fb0a0e0e3436d85d70d46112400c92cd1c9a0b5446b47b780760fcc318829903d222443ea92930f6e209ca50856925e139660f4804d0b46169c72c8f350bf6141c1c686db0d2a175c44884490f6e0084a50818f028149ee31881e90bce4eac1f9927b1cb23c942728697268a4bc29d5c631053207a42f38edf2b223b8c1fc87290d2e4a4a941c41d0852553c0b48d96a4f70fcc27594db24fa4bc278bc6bf1a950e369dd87710ed61d3c1ed838c963b000c58e8e109cbb16942d386030c02397258ed54f1dfe108c58e4c7198e22d52784d595083a37fa73ac63124ae1f5497e869b0d2e0e3c74495871dd537ae6b08d9b8ab6359a638c5a10b4631d42ad8c70800b12d43ed88a1053a17b4001955d000a37ac25b8e10800b55740fa809f05761ddc3b5868b096a1f6c45087df0f720a7401c85ed000a39d473c8d9b298139d62d085a30d0249ec2de8c7518e218c42ac8e749ca33b9c73384b78c6249ea002c7770ed61a2cacc85050896566c0028ede8007560cac9800300720a7425a87df0f7212dc7878087014a366e0788b1d82d236aa540c5a10b4616540c780a8896f07942f68039053a12d46cd862f010e5664ad284dd0a12569a25ac0390bda0a749414003ab06564c00184b6800b027c0ec8edb020a1a1c54040038eee1dac345803b2b323b9c76f85e70076001400080030b4a3b5cac8862f0d020a9493d889f10661f5421d8697097212d477585091a6d2a0607985a50b462c7225bd5832b2612dc35885052ac91e9620193ab015112deac19593096e1dac7848f38896f564cac187770ed61a2c72884b709ba14247898eeb0d02552a25bd599291a1e9434084b68f4b18bc2f385a10b4e0a9493d88a50f72542c07680f3095e3c5a25bc09f0b4a) (ReplayFast.packedGroup 6 0x123c32d8464a4bb5414317845d2b2e193a919c04129553c9604782849e3b1da43b7874a9e1323049e58eff8b464fda77dc7952a493bce24f939e9ddf490c0b74ecb82ee3a62762c1df03393af60f0848d28d53a660ef819e9cd31e14a224e59807a0cec9394d7f9e26557473e42fd8d320bf2653c33b064e3862540c857097d231e087810d1d25136e2d285a30d42136a02accd500aa3b9a3e7c6a30da9194e01e926d03fd015666a8e691c4217b40f281fb1dbe39646b6800507ea16ec74c8edb1afe231c087803d053e07f43eb86531cce1f3c6e5844d1dae022402a47cf99aa16ec00283f51ada39647348e210bda3a6476d8d7f118e194c733803d03f63b7c14f81fd0fae043c0f2808500ab1e7402a8d93194e4b9a329c03d03f63b7c14f81fd0fb622843ef87b90f861f5c42b8833021e0794aae8ed70c5e1f5434a869b1d123af46e587cf010e194c77187270a062a0275ec03d03f63b7c0878ebd1d760cd409a819708a23b8a75ec08f073a0acc186827f06ae086c750832f172935feac981691afd3a6621080049b7b557414a8dbc9cd333546b68005252a35fa72cccd51ada396494a82511b25396666a82471c41395619781fe9c9b17ec12a820c9c971f54315864c9c8b1e14a284e1584ae02026b6cd6d00091f3e29c87cf29b135b620e8e4a994f0cbcac448c7800a231c6b68ca7066a0cbc70a8ea102da35fa70ac4dd2a6e13b42738f251d8a53dc7574ca7800a329c6f4c41d1aff108c6c94ca7800a107426e88c7007a17b42d085a502da3a8412581ff194e52647734d6d918e00f426e80050b4a168c66a8e4b1dd60cec2748edf07fe4b0c26a931b1d12042c2e884231b2635b47088343048e53e26b6ceeb0ed61dd438594c71d41335620e8004994f1bfc29a48c7918e329c66a8e2109e238f266ac4dd024e16942d18cd51afe13c49968d6d1cc135fe26e85a50b46392c76f8d6d84aa1354a49931a99ab137409381d70b4a1dd42d18d6d1c96335476f4d6d89ba049c0eb85a50eea168c278932d1cc233561ff92c326364c8c1b285d124b9329e46384dd000a54dc20e8ede918f1374093876b03a6139c27184e91c42392c7758ee30bf64a5474c870904aa1f4c970820d0ba21a8c75d800f009608ac744831f1b9606dc9ab80ef03262cd43118b668fa717eca7744b98b4a168cabc44318b4a169cac74191822e0502002c0051afe16942d38191265210a47694191800a06446bf41fb89f254da0c8c4291c9501669358e42800b559c02c8e25000a3bcc0c880ed01fe385414e84b50fbe1ee40018037118e542c77d844b1ddd0646ab380051de616842d39543095d0166ab38190800b559c7348ebd0d0e1dac24187770d2239346b680590b9e16ec94a8e250bda0014123829b1c2a193477781fb2b260cd472c41fb87ee07942d285a30b4e329c72a8de9198a335466e81fb086212e43e94de9863a0ca46f495811c8939a6ab386870ed6120c3bb86911c9a35b402c85cf0b464a5471282471cd2000cac98e15194e56743268e551df63bbc29c8c0719ba088c12c923b1c8a0c5c6f44e69aace35b472692951c4a1dac24187770d22017c02c85d103b23964191832f1bd239141ab8259061a0e7446a4e598d0e16842d38cc5054f1214671400580b217442f680051cb20cd401e82a70326080472ec7df0f8604ba72cc5a50b46042c08784db1ca9371e0d793e89adb01642e9958d1b8e559c6b64dc78b4a168c34b86991caa4b0c6f44d6d832238940f28e4d00be56342f480590baa174c2e885cf0b76371c72c80032b26091c70a80452a7635b43268e551dde0fe43ea86331cd2023c015810b022e3bfc6f44e5983223894ac6876b0eea0cec0b694c91c89371e2f487d71b8e00f419d81ff049605b47224dc78fae39342f480590ba2564c1238d6d03fe01047694d6d864a0cc46f48e4506ae1b720c8ce4d00b2171412b939480b31dac3ba956d1c9a01646f48ecb1c8a06447128215252a563438586c78666531a0c8c0591bd23b2c722956d1c9a064472c83310652000cac9958d1d7a38541a3c117035e141c9194191aada3b4c02c8de91d96391412585ed008207fc3ef882f008217b402c8de92aa2395420184e702d23c22068c4e90d8d0166ab68e4d00be01bc6b685bb0eee07640eb85970eea07ac17b816d1c8a0d94116822f0462095c71282d50bda0c5caae8eef07ee3974ac68f1d021a00f40ff87d70fbe1ff43e187b91b8e395434d82fd05fe3bfc1a38e15053a021c3ce80a9014a05d40c880d100b13bfeaae8eef07ee07ac0478eff05661ff40f587d505fe18aca8d4f1d9c9a095c71285ed046207ac2dd80032b263854653808f1caa1a6c77f81af056601fca154effaaba3bbc1fb8ebd053607ec3eb87d50c5e3bfa72ece450ed61dd435894c89b8f53eca9b4db3981a12145f645bb8bfe180c3008e5d1afe55b42dd95931b6637a478e81671c8936ce2ff86030c0239746bf956d0b76564c7658e4524d236cc283958c8b77180c3008e5d1afe16ec2ff8e4d1cb2371c12b9395252a1724ac6833306720c9c722927b1bd13966191832f1bd23964722529584ae522a78ec5bb062e0c6478e528380360c3a93dc77703b2393475e8357061e0c3400d839d05aa08ba6f4c5a50b4e37a26d9c5bb0c02180c00182152b2638546e383170652)) (q (ReplayFast.packedGroup 6 0x108c8705613a24e1714b09961504c1585eafd81daa02743ac1479012ac27171417482df05d62ae4b0b84192c25585e2e29615abde584e3409598ac23304c5e486bd182920264018808ac1f3de47b5c2911ed5449e33e9126a00b0a941489004ac1b545c7bd5127abe2582433a912716224fd4a7b85fca24f17147bb960b0846560420c9126ac1744bc14890e4abef19d4130821d05964fdcacc829121ca10ac7b555218d7a54842d955db8d7a51e278bc6bd1e2d4b06a8e92c12bee126c2e485fb0ed2576c965960aabd70744af582d09fcf3f9c20e8fdcac171dbc2da94332c16081c00994330a5214bc987854eac17062c0c083dcac13582456382db15dd582616e82e7176d57de3b492cb2bed581e57e82dd190d57e6034851d082d57de2e28207001e3f542948416a9770e7c18852c1a9763d943b492cb25811066afb8418a583171410392e5001e56fcafc8ac705b64b0457755f985ba0b9c5db92c18cea12bc20a8fd4883319d43bb841925820064afc56058d02480a85ec687217952eea8e8f650cfa52eab01c2f92a35576e3b787692bb557de33a87770a3a4fdc00c80e52bed128e25195d4a17b1a0485e54bb85d20b7c17594baac031a0486354bb840e003c97285fb0b921714adf8ab90cea10547ea94bb0c422b22a5dc4af040e004c3b7852d0a4e16d498794331e3a51d4a5d83dc9ecb3d94ae955ed8efa1af4381558981ba5624af64f659eca1da4965838b2bc1555600795549ecb3d94ae955b5ab6a44aaaffc39d1e4957f619390c8abf706ac06655f5abea0b8c1768acca4fb49f445c55f980d257de337928505a1493e92782169ecb0e1c0b68f64abdb1ddcadb816103b6025caf655898ede1ddc3b49588abe70b0c46c55edabda56da7b2cf650d0257ca1adc35b045957d655b82e5172557ce7bc82510c420e2c5d355f18d021a1c8975387a70e2e72af7c46d00d61052af6c3a10cdd5666acc8f78abab171c2e295d4abd70e8404b866eabd31ddc187830d073e046c0ed55e7880e1452af1c3cf06215726a088ae09ecb3d943b486812b924b2caf155e58dca1c0aaf1c5fb0ee61da438595e198f6577e3138ba4ab933d941c395c8abb716243a555c98d0230d42fd9591174a081c11e8251001e004c023837d0b921714116830f1ea63e441938f7e9ecb57247b295daabbb47142148fbeabb7576c33e92f8abb7576c33e8ba4abb7093c1288fbeab7f56fcaecc1d502013d96ae48f64abaf037c33b51f9884610a48fc55d5a56a571633b80df020d3d962e285fb070e30d4ac88ba5040e08f4128800f008e3fd47c795c51ec95726ae495d38ed20fbaae8c7172685573e60c82e5159d57261c395c8ab9b30bc63286bd18c5572e01080ccab9317149728207001e011cae5822b25ea5722ae5c38b25ca081c02392a92b2a0bb43118ae0ab93171c2e2867717260b9455b95c781be040297ac25125e9571619387e51f59570e10d951eab830bb455755bf8b8e1714ad68101259a037433b40ab8dca3112053c0ab0002029a62ac48d18a944562289114ab7b4cc42d955bb97520bb457155b988a20402adbc0dd05a156d620e9122ab6756545d255b1900e560aad7c6c30d7e31faad6c1d1020156ae030841485ff1a6408682feab5310a47a655a78cea4fdaad2c46d27ed568e26e86d6ab33108c895502b885240aa805d00b05460a84809500ba0160a9488b559788da4a62ac0c5c70b8a5602acac621174d56460268206ab1f448c2148f78ab1b002c054528386ae4a0c3f2558986fa2342ac1c8b30e053fb690284291fd95606165822b2af30064141551d8ed20fb20fdc1fb2a3950c62ce943091b30a6446c43078bba0c1a3dbc5ef0f6d537e01f94deaa471df4a915499848e5262a23c559288d209601e882488c7123423150f180ce43c2a25c77f2895517e0ef945ea7f715a49fd47c987721f22a9dd54b2a754bbe08f92eea587077c96152338bf248ca765c55b1d9535be2f68d6ea9bb00e4a6e4e55807a395243ac1e510e9551e01d84029aa7551c6a9525f8be2497a947c5e7251d55de2c69386a6c3121c9b053818abe4e022d7c5990b5d54be14c952e9fbf1e641f7415582aa3f7a081c49f02054a76019929caa3f0534a8f546f877e51ba27dc4fb29294ef60ef93bc95ff160457f52f187e64bc2455c1e9115549ae24d926a852f049c14b548f8a02523a252c0df094955960e88104aa9f1084212911aaa970b8416e8954aa7723b416d88f09cb313a472c5453849e514aa97c0850c6209baa95c04d03660502a6cc113028115fe2bf94d8aa371b941a854fb811e022c16a54f98b62213c23254d9898a52ee0c0854ea9570cbc1998f7aa9271dcc3b786af2669523603484129a57073c0dc44cf8036054c2674b119622523424484951a5552365888b0f090e2c92a35c63508912c462498491090a2c429fbc609082947ce03281da9fbf08841b34fd5a3e6108c8f98fdf08423f528f9d1f31fbe3f4a8f9c429085647ca9d5c41d084a449a9cfc41d084a48629a2c603042d4cb69968323067646ca996d0bf064a41f2994d329064a0c8c8595329a0f60cec8d64fdf884a10747ef52ef83a64b9e3558310a59b169c06f81daa587156c9a8485990f621626abc5990b3a355a93dc2f9067949ce1eb92d0a4db19b42f1526b8aea4fcc2dc526981aa) (q (ReplayFast.packedGroup 6 0x30de61b87368cb3101c3758658acc736ec1418093020147268e4841d237d4e7e9cf842123f5598635e86bb185d4e6e2428b9aa6c712ac0d14fa182123e446dd82c31f41434e9d89362a037091c11e90d29f3f0a2c7cf5005a03640122c2c585273545961359164acbf521cac1565d8f0a16ca99ecc63189a15940ba933d0b59596e18795e92cb3008400d80eaa2f310a48bc565782b20da2b2ad65505ce0b6c572565595760b745d5565397760b74565565197522e645cb8ba3173e1c543c0940aac9f2b741708c20aa5330dca94564d959e2e541708c18ac972e9c57082e11849592655782e1168d591e1239130ac8b2b8c1708c26ac871e1435e9456ac8343d421184a2ac7f051c289536f87824dbaa2bc567277a0f14a2b536f8d7a4dbab1bd6371681516e1f0945aa67f4cfc2d8563d85be0bac572563b8436097ab1bcb5505ce2ad2b12d5c905d25892b1ad2b926a158c63c28c12ac1b1a1c996d32d2262415419390f68947128cb0655a798260b9c5954419ab4e1062b17d631156d58b661986bd18f1588616f82eb15e1575e16f82eb15cd196632c8464a7574e7c9025389a75644721ddc1df07764e22aeac5510a96061498755bf8dc61452994c7870b6543d699490f4ab7741cc145905c8397072c232511b8852108c88d4f779eee10a488e5597abd6076aac4c0410805560605e9244874f0e9c0ed41a38b9a068aa8cc6070815545e0ac8366a977124456e517f808207fa8bdd17b083a45fa9d2d5bb20693d367a6903b884640ea0d1c67d03454e1e0f085b32493492407b47338c0e54620d1c7330346575c24f95bf0ed20fb41f785c70b8a562433b52b1823e52ea7b2c58f27491fee25481048fd751c40ed41a38e663d940d1828b053e171c2e287eb0cee36ec24f9185084a45ea3f5c76907da0fbcac480dd017a02c43b483ed0b961ddcaea87fb0fd53e3e0bb93ed28451fee2e282112b0257bc3fd842322fd1fee7cf95811f1d068e7b282470345128e0fa95171ece0c8c7d742ef8ed20fb4ac483ee838349e421d41a38ed20fbc04f87331eca030459893871746068c71a8ba883472e543b48ba501da171c2f285c5034607f43ed87fb05de0b0433b816d0945068e95883ed076600f41c58ba72b2e06860d081c10345565e35e877f0f96232c340873aa70f1ccc04f8f6501822cc43b483ed0766077cacb83cf173205d41c58ba7270e3a6495b88830b5d4e1e3b787690aaa15949c35597813e2cc43b483ed07662e9407685cb0b8e17942e283dd1752565c33b80df093e02c405e810724864b340c193caab2f077c160867505de2e6c3fc848b0fb258d4a25c03d03f91cce7b28733048e512a407c80f2905512eafa876928962e9480d881f2b0257ac1f782cd0eee5422a25c1f528960a7c14e90350d0e40fc21486552b2e56ee20e903aa8973becaca5411825a4d0294bc4b109e92adeb168bc8903f0a6c14f829d20591cce3b483ef1eca091cafa951d2c760ecc33a85c90b8e4a5c40f8bc9174a2fb4563829f05161ccc5a0838b06fa2f5455b83cf1e4a2f8c186916585f2459255bcc130d62305436b877d0a5e3034246856728ae4ef2399c6b10766171c1ec83cd182a3c945f190710e2a0e2c19183971826205c3be88c30e65207e94b86b12bea5474b1d83b30cea171cb16881f053e0a2c1758ac1156e57041c59411079e1b447929621025a41c2a08d5c105d61ac456586d70a5e2b14245936f8ace4ef49b7944a956f0ecc1ec83cd15963c9455f877f20e21c541918733247a0e5a40fd62d252e57d4a8e963b07660dac33a85c9103e57041c5837d172e2adc1e786d117320c345ce82f9025a1a048404ab7956e5044b17962d013e56ec36b96370a5e2e8a40fc6751736167c55b962d07660dac3b7865707b20f34add8b990efe0f7c38a870928221b5c1be8b970dca502c3b18b9f103e15fca0c8ba0ac771ddc0d793e902ba038404681daac7304b45ce563783ba58d42b393bd06464e4c44281c71016546ab1ac567277a4ae40d156338d0246dab18cc3505ce2bf2b17cab7091e2e6ab16cb9505d62aeaae0d62d05d25702b16caad05d62cc2afad5c52bea2e9456f82e118451f263c087c8a93713fca4d53fb979230545a093fb17ed58ae20a80e505a1569eb0c806b2b4d58a614890da8fd757ac3f5562799620b74595562595920bac6095623a0520a948eb4f659eca574ab10c2eb05d22b0ab0fcac7158258762458ac4a027094411e8f80a00b401480955d78b8e171496a95d7020943d68969053064e43d2b0dccb305ba2cb2b0ac08d2bf5583e79283cd0ca1582616f82e90c422ee2afbd5f7083a56d4152900cabef403c152912aab8b582417582df05d22ae27b2c16d1ec9566689782a520214b0612d92f8a24f16043a54f65a24e4b047b2959904c2171c2e295c52bde57dc33b80df21c236ec1a555f78b8a0984b0a95c58b8e1714afb95c4ab33449c9608f650b8e1714adf95d52b3254747b292c1224e5754adf80fb0eee583cabc561980d608aab09c23d1ed10d6e033835aab3319dc6dd846d21c155e6af59508a24f54747b292c1224e1714acc82612bde584c13085c70b8a0dec8709579045d5856af7961385964382accd613224e1714b04960f2bd61064acc82910eee05940ed82cd21bd583e2e295812bde4386b0795990522) (ReplayFast.packedGroup 6 0x1dccae48c65079e311c0ba945b05f2520cb05943118ba201c9a88c5b1166155426587032842454a9b9d38719461da46118c7b18ea31843c283ef25960dac1be8ba5188230d410986e50d7e1c0c45d88b31112201c7b1948316aa48fc6254c1d8efa30646168c2b18520f8c2cf87150dca4dcc39a457f828a1994333857f19465944aa54ad395a659f460e5019833a40649825667a7ee147aaa5c6670cca328c0a2857f2a964cd2b30c1870505596e0ea8106846741741199068acab07540825653879e30e2b28c98b05c2255aaa5d54b1311593e2b49666a5bb1df496e562d829e14d2b05c2f9110a2204405881729060b0c1ca53878ed24b2c651876907de0e2c3109386a5bb077cae4525b82ea0edc96e40b98eee040405c81ab015a496aaf0c49f02092e86b308ba118710d8e0f781f306c5577e31b8dbaab930f142b386bd2b2b59dc9a8547d8b3a4e04389943d90e22262a05c37b07dd4e1e61282e3174d4dfe96595f4a4db19c493653638efa1aec3815181891219623e0d2430f8145961ff83fb134251244c951538d621aba651c67d194544fe4d989b50bc526a64d389a90bc543664ce899f0bc5405e428936099d315d42a54ca39df619ac64ed5e11df61894aca4c9796aa158c9698c7c989b1884aef4bd783e207bcadb4bb18e921b5a2bfc8f311e2178a256d5c918f50d46b34960a869306040dc42f5829a41940b781170a0a54aa0d1c6bd0f0a59ea0a2c1a30cd617242e3876914063bec1f783ed06fa15fc25683cf05020c340a2835105ea0d2416d8cb919590d461a882db197232121a8ca0319722f1a17ac1450ed212b40d1866b0afe189c1f785c906fa0fb41e7830d0b8e0a04501835117620bd465c8be097630df45018cb917a50d465018cb9176905160d1866b0afe3bec501814528150d260778bb917ae0bd45f241458b321da41f684ad079e4b4c2bf83b307de0df40d18a030cd2195c3c2814507c60b6c1a88bc1177a2cd45df80d703be05d413584850b6622043fa88170f5a0b1c1a4839486a3068c501876907de0df42bf84ad07da0f3c33585c705021724186814526c60b6c16e8abd157e0bd613582f922ca0a7c15290d925ca405a0a2c76907da12b41e792d30afe0fbc1be836b034619a433586570c4e1e14501867917622ebc5d58bad16660be437281df189a0bd43fb87e3090a16cc442880b29060d440a29344989b1e1406a848d0146519c9c3888108464dfa256c57f034619ac2e28a030ed20fbc1be82291df619a42e38c4d19d203bc89f8c9705b6303c5f78c1728fa12b4294852f254a50f42088c0117f2101c36191530586460264bc0ef195a2ee465a8c9728fa12b40fb85290a5e05b4952841119463274084840725ca44b2674c62719d155de256868c99d315fc0d18c4d2aee33a416e8a0327662b12abbc66b14064ecc5da4c4d834619ac5018efb0afe3134a05d39d227d4d06361812d09e931363138c4c99d34e740d14c4d8afe068c501866b189a4e74b2a4c4d8346280c3b483ef06d60df42bf8c4d05ba4e743c285990cd219ac3b486572ca62b0455e84850d7a1b9438188bb11662224a4393bd19d131363c285990cd219ac3b4865717622eac5d68bbb090a1b9435e8703117622cc4449487277a313289fd13f05ce0b6c578513f97720b745644ce9955a48fc55f4c4d966648fc5d74ad98d7e1af45fd457f834619ac2e28a030ed20fbc1be822907da3bec2e48ad925a60f3c1868ce90afe30945d380ef18862d5c6268c63042604b417c816b20bd33a63b787692aed15fe0d1857f15b2189c5018cb917452b662bf81a30cd61714501876907de0df41148efb0cd22b64b258c2518ee31fc5d380ef1886315ca3e82130a5214bc952841118d6318c20386c322a52b6e0b68f9095b3068c3358a030afe2b642978ba3273a593a56cc1a30cd6280c3b483ef0afe2b6477d86d719d21714501837d04524ecc56d4ba18d7e573256dcba3187e58b4b2782130956455256cc627172515fe3b4876f268255dc0d18ce903464e7432b81a30cd619a45018efb0ed20fbc1b5837d26825a142cc85c504520fb41d985c92c965934b2d96450f0a15fc56c9649247e163cb4182e115a22b4c10982f9227d2b660d1866b0ed20fbc501964d1df6592c35e878507da0ecc1b59677277915feb2285a90ede1da432b85670ab2592491f8ba105c22b4456d8ad30afe1c54a058ad897431dbc32b96510afe2e82b42cb930c4e3092b41cb9717321b9438a948711864c12b40c627172959fe3138b968157221445b86bf0e0659dc055567bacee16aab3ac4830b554d060d1866b1df61da41f7836b06fa59cc50183ed076659ec96983cf273a592cb2696752c9204b49a0817515a659f61708b98ac935924598567b834619ac77d876907de0dac1be967314060fb41d98669273a59e6b25964d0f0a5914b3096750ac659dc2d785ab03c22b562428ad4acef221444188b7115a1c0c3ad9304aceb2b5c1708b9cac8b59145d456738b321da432b8c1f184a306c60c86bf0f0a0f843728703117622cc44488931ec62d1c91f92d3183a1c546135363a6c61a32b38c093050559a614f9668acdf035c32cc1470cb1599e39a901903393276b338c9d2cdb1b0c077566b8d86431ab34d185051644ba5e1c6bd0d762f0ab33c6bd0d76320ab32c715072d))))) (q (q (q (ReplayFast.packedGroup 6 0x560621f847aaaf302c4ac05577a672598498a554b8186115aa9fc1190d5d4a6e9de929b276949ee402927aaa433f040789028aa371e14a9052858f0a56f473446378eee18dc14392850126076aa8cd51b038e0e62a84c57d0e95409635d8563281d03d607a902501e23ee2a7cd2872891520e02b8218989f313c9da544f878a344aa18c335217d50a61728c98a843099c12f8079045d4fee1eb858d25b1492692485b0a76f048c26c53ab8aee1d2a9d2d3590dad4e7e7bc851ea737015ca8c53878f0253e29b9c6bd0d7e2c6a99ec3d725b1103e207806c994b0b946525329883a43d294bc4ab08ad30de091944886d3159c61b425986ca09641b45285812e41228bdc5d50bb619da8a9c68123cd3fae34386811fd54386351830ea1b3037c23d50498c6e0a1a80cc0bf02013c760108310860f1824208415582aa0c1a426c2050bf919960f881ed05751196061810888330b0c8314281a41a107491041618d464ba205cc40708ca21344258869110254fcaf3405d8eee1da433e80b908320a0433983ed07de0df40b08e11203257ac02e866500860202332c76901563c741f74281883202e433e80ab0eee1da4ae2866907da0fbc0b082810086199482480eb2c2d41263bb9027811a022c0ed466580861ddc00c95fb00b90a0633e80b901565714332876907da10641f7816105023c769609004883319f40a287691e3a0fbc10483ed02ca40643b480ab07da19cc20c8c5aa0331ddc16582cd2b2d0a063bb82812ce24a127d0c00f002203aa560cac5090a2b027cfc11f073e0c2a7bcc06508293c7633e80b91e3a02acae286651b7605143b4820907da199c334877718b6104420a814f001e006403296169e3b02acae281450ed20fbc10483ed0cca1ddc802828105060e84049950883971b8c20381cb0a2919b60b692fa85df3e7c7bc40b98cfa02e433682ef1e3919b605c866d1e3b19f4b0480aa994718dc14140b981721da49d140b9a73a02e4336c66d0ce619f43b4841907d919b60a2867d041202ac62d82cb01ba1ddc3b483ef2af20fb205cc0ab0cfa051410480b90b9e1824b318c5a817319f43b483ef06fa0fb40a282090cda328c1fd8fa10cee10542eb85db01b657a405c81070c6e02ac80284511e393e8606f846d020d3c760a2867d015605ac29286d91e3a4fec16d82510946321a651c0ab194619dc24f8fd48cdb02ac7d0866d01be598c083846d18b53e8633b8411194718dc62d4c63812e076a62dd0e105160a7c8bd4c5789064d62628c41d24290eee2b393b718a2207415287cb077531461e393b7189f48f439b4c4d894e4faa623c5992ba24b0a61ec7130ac205dc80c4c3b8d7a1e14aca4c33a0920a4482d4c2b8ace58d4a2f42818c6e0a02610c01901ca19ba60ed5f7053a4e9260dc29f218d2e860ef817526524a6c1ca4b4f809619425a6c29121b92b6ea27902695a71dbc3b4874c95a30a7c1459070956f155428548b591de0bac4bd486383e207bc0f99428901f2adc174962e90135704b1b4803ac4a569a055cefb015515fe30495ee867b1214203857f0b6502ae19e80ab270e31ec2928c6b0cd2315c6518c250ed20fbc965836b06fa2e9c62182130dd6051ca32880d10d6579a2bfc84f02e5132e2498ad48727007420a434f81ae121432c433d815614bc651876925960fbc1be834f0cd202ac32b85252cfe0cf43138ba317262e6c9cd966e867b189c5cf40ab867a02ac9c38c7b1946280cabb964a86a74e7c9d5433d81560d3cabb80ab069e33b4651834f140602ac97d837d07261b941a9964d0d7e15fc1b59649067a4d8c65c9644867b328c05592fb2c9a04b41be839325ae0ecc1b5876f0ee622ec45a8863100649ec19e8ad305ee0f3c36b96450d5e15a494b439398362e5c1708ad086a7189c5ce434f8ed24b2c626423383de07b412e40aba6e6199c3348ca3028a1da450183ef06fa08a410480ab18ee315c6128ba707de0df4621821301de318c1f6823316ae4b4c63f86d70d86435c1228ada846703bc63183b303be04b411983cf090a4cf2119c0ef18c631fc36b86c3046502ae3b483ef01564b4c5d0923f26e6132c1f683b306fa0dac3348ca30cae0d4c1a78c390ac630721a9cc53187e31e4624859f0dca1df4b2f434f8ed20fbc6518665247e4b4c36b8ba11406199c1be822902da0fb41d9836b0cd2195c3c296732cf20d3c5d48c45189e1b9410995b129050d3e3c285990766158cb4181a3090604247d081b504764562055d3730996280c0a2876907de0824651866706fa08a41f686690cae0df41b580ab16a62d1c5988b4b16921e1410986e50d7e1c0c459880729060d4c5a681c3079e548c5ac40ab86fa0dac0558c33183230b45ca8c290b321e147b181df07c6035c10986e5110a2204a91880b0fea224cb29834f058e0e4c61540ab87660df41b586bf025a02ac1e7880f18422e8c61f8c49042649ec4049482901f1afc3c28f63282222140ba88b72bca30ea055c12d0d7e0dac36b80ab174608ce0b5823281571e147b185650155132e3b483ef06fa280c651865718be307c5ce8c3d185e16643c283e304261b9426592d3247e31946238715101d132e6518c1f0ed20fbc1be8c3d14062e74109866918a2035c0a286670cca43641b583ed169e077c61e86e51946307c1f187850b3230bc1d9876f0cae) (ReplayFast.packedGroup 6 0x16642418a8d1ab6125458f845708a603042ca94252dc718846ae485390a6145cb6d48538a5214ac2cd85991aba16642cd8483029e214c34496e18c42356ab6fc18500555b7621f9258adb314cc6a856d588f211ec3b981d50a3d5b2e2ce859919a54fc62a5854d0ede4fc24ffc18b13fd5b1e2c0854aad57149469d528f8e3a1c842f1489d9aba1afc66d485581be11fa429c77308e6147a325c5291a7517fe2cf859b0b32349c2908d1889335b1cb5596d9084a17fc6e496cb084a19fc2f4859f0b2e1664b59864b108220cc215872b10a6227c6c88eb909324a3c02181b501da0a240668163204d17feb6d96ab2db2109433f85e90b3e16642158d9102da17fc74f8701049e18a442a889cad4b042ca4b485590aa5a92b63d6db2d565b64212867f0bd23b8442c87291dba192c76a842b1b2252cc2e896c72da95b6e21284211da15b662128ee4adaf012c06656d58b3616742cc85172a5a10fc699852f1a9d5b4e42296d190fa15b2b62c5171dd95afe6ea96c51b9a35c42e894b2887b167c2cd80890c6610f22ffc0610bfe105ca5996bead9f05b474f56cd82d2383ab61d6c31af1192e31796b3108e192ab53d6b32d4e5adab17c59f0b3a16646918d570cd258bab65c44f1da95b2692886c325215b1e27084ef1dba13ec6fc56ad8b3e166cb5656c59baa36c427d8dcca64313fc99056c382d23792b5bc59b0b325adab60c59b0b3a1a5c25d56bf9dba16640b4816d0a5614942948df91d3e13a43808d44ad7b05a46fc48598b36167434b84e12d7a216425d56bd8b36166439484e10ad55aee048802aad73023c015537b8b361674272869726f622e2b5bc7290ad55ad60b48dfca6f74dec25d56b38b3e166c3178434ad63092c72a56af896a3782b56c087086d5aae2128ee8ad53166c2ce810f09795a9e4198878ad4b03cc24c56a38c5e10eab50d3950b8a4ec23f9c1e90fe51aae1eb95e300ba1aaa70ac04700be3852a12c6cb0d9a49b291ac6f10ef145de0359424a23748d411750f3a1e60cec19290789f3345dc2118f989eeb446c7ba569782da05acb2054258c2210527bacf73083a3dd21d1c3a3284943ce828832721e53cf63358f3d2d2e0b4ab4fc6ab06195a76b4e8a7715561afc504569dacda29c435e89ecad375a6c33587990b6a1a3ab4dc4a727e95a6616a80e5045959b635d966c8d4b1aa43528778ad2f038414256958efa1c549da923da47a1cd2b49c4a70d211a7e34f869d0ef15a462fd86daad1f1c4c2ae8730a81b1e042b186c30e2a50342d5568d87664b5a1c2c38526195a1ea8592672a0916ce3c381e1092e16cab42c4d10aa515c6277927710f615c29bfc411060e1fee306877880cb5a2c03296870ff65a14676879b26fd5a2e3cd9468acfb2b64b3e56878b1601940e8968703715a269e682d70cea0c1a0bec13b026e4d3c0ed817d10d95a16b42968782d64beab42d6850cea162c03281b902fa0604a358458ad0b162c03281b902fe07440df82d507aa59e2b41c49b287d59eeb3d80eeacff5214015934f00be0b5ab3ec0ef17f21b0c60b567b8c4e18845e442d983de0b62b3cd30708b159ce00a801d010159a625984072435598e1fe8458acc305340b7565f893611f272ec03d1cba07fa032d39900c9594e2e886d8aca321ac42881caac9b0ff42294acf8d42134a1c9c5d507251bf62e88f7880cb33b4299852f0a52032c06080b5018e162c2d095f500ba1e6c91f92d727ea4b4c97d964d035e06ac66b849b0dae0df40b2806503b6039456782850b9e175c31d86fd0ef12b3eafa82d318b608b42e8830d2c822b3c61a82ed172959360b6938303560faab25c55d0d764cba032c307279a1044a4684130b9e0194a20828505b159260308080ac8b2fe43108bf69f1f07741e380a31f1d58de2c68750ac6b1dbc3b2868aac5f1e44348562d8bf2139c0879496ac4b0914a6e56198c5e0a7ca5250ada146107485650f1a1e22fec2ac8bf2ac2f356c6b38561170d57de6088561167d43c62b295f69cb317dc72c48d3823643c2379c55711a505ce3318172899f1bcc2674d6f806635baa6ec5f329b9161638c8584aa2f1beca8b4a018c225862305c0ff0d190a4e500860b207e0a4c8975185950a2a4c2598a6ea26b01849fb50e58ad621ee43d882aa06713a48195057a0ae44d482e505789ca13c482b460b94024612114c60b04511fce31987f311552806872829514014396808829921c9584e304846d0ced582e7a1842920453d2620e8f48ac13189c3128d48abef155c59e533b80ae4ceaaf7c1f103da0ae28e8c251048e584a7f8d085212613948464f69a3a23fc47b4823f1edd3fc61258ff0a3a3094c126824121953fc611c8f809faf3f5c27884e723a13f5e8e384e923813d867eb8f5b1ec213947b34fd79fae13c42738ff09faf3f742748fd6a26b139c89a55e9904e20cc21d55e78d2e1b22866d0cd1ee208e47c150cd849a090486655d18482418a88fd11f20a213a489255c9acb62f2c08392cd1ef156f629a95b1829e147a8bcd1bf08523ee27ced1791f3210947ce5179885645e27e4d5b11f8610947e455b1885610a48ed53a785564e9a9dbd00d083e403a356c6ad276d569e2f981feab333e5414a8f6eab2f566414f903f053a5662427c84f27855656b16816ea393472421284212375430686084e5214d)) (q (ReplayFast.packedGroup 6 0xfa2401c59508b512b640184ac874f1d9c1f7435f86be0e9a357c7650d5d313e3c08567189d315656f8c5518e95be61be96f8a98b171ca6256f9a4e65bc2a79cbed091a3032223c06107f600ac22394f2adef17b42f585e722455bd636586cd0bc558161ea83e69acf1a1cb024d11892e1f2267dcce31aca33ec6b393e51a215bce3b49396a2a71a1c8a956f1979230545f18c1327ca2f52b77cbb905ca2b22b76c47508ad5bae157820eadd31d24b4856b9855e4b02003c291000d4d160f8806107f6010cb5c4007858618c49a2800704dd5b9e12d948aa1ab08f412390d4a5130a8c94440a781e6064c05350d1848e08f486847f98bae1fe2a79c08b24b1432e123823d219509c61c894f304e15b9606e82d6acbb0784b2e56df8f164d5ab2bc3e10dca225aa2ec6fb2cad306ea2e83231835517614f91b6a70b4e1489253ff8a7e1ab23fcc27726011fbe1dc82f9283251749ff42f38fde1fe417956dd847a1a04152962f0fde1fe417856db858254ba8cfc46722ed427629f84d8a0ef0c9419b833b20ed420e8418323066a467a841d09d063a420a1c2c6f107095b661e286bd0e755aee0ba83bf033d16163ca8584a9f353e493f543b8f1e0f64a1d56ab8b8e175c36d4a058022010c0238a04acdf13acaa34b2185862c82b17c2c32a5d579e01f94e8abab0f5c1f6439987ae4efa1cbd3b502ea4a6c40e84830f96041404f945e869b0be444288811016205c1cc8397038e09a41a6821105a51ba63cb96928dcf205c2b3871502ea4ed41df94870e6e49bca2f86e70dd223622a6c185099215329aec1130282057c9ae55158bee5452ac5c4df27b156061ee83eca7b317e4aa3453d8b624f6429e5529893a1a42a8cc3cb25ad53be3cc83e8a9af12349de52d98e364b62a1ac3d726214fce6f38ca71c794fc697292a8a7db17142e886daa7cb0ee4403437f8f2a0dfa631c27f0126318a9d2c54109a53fc67eb8ff097872f0c5e653918d5a51228edd1db0842476232cc4870cb619629c2c1f521e6469c19190aa8fd7490c3f542d983e20b6299dd3d1036d1e8699a868a842f1e8410b52f38be6535ca6e4ee38cc659ba6d3cda71dc54ab6a6082e529cd49ee0f3933a9b4f369c20e958a915f1394aa388af2bcd49963c09528a49f0614092514fa49e09ba403c36f05f21b9438a8807116657b274bc7990d15201e40388172a313a0e17c946f025a49ec40d4df5940203a48bb4d578ace077ca074d558aba22fa438c55f27c9219e2af9435270a22fa3abc7570eaa12cc289853b0f2721c4433469d8ce61de224cc1df27210476241811d0d3a126429993a48d3b14bc08e45978b02349a0c4c1892dbd111e02196ba823b16742cc859f023a348c292859d0b32167c08e8d230d3a147428b879314a629442cd8d2709325604ad585d10b2e111c3838b110da63c242c092648b2f047434e85990b3e5604ad585d1226a1674691851b0f26166c69384990b2e355436987190ef1355608e85990b3e16742958d228d3b166408e859f0f26167469184990d3a149429586d88d3b16642cf859d1a461a8434e95b09aa30f549df4cf79d8e3ae42768df494fb4fb439a47938b8a0474b6d95ab2b01111e3c8878b0da50476223811d0932120c38393f308f71d0c952444788f604742cd85990f32356c310844688f71e6c08e4447823a11ec294844688f7166c2ce85991a9e1e4c6a84447823a12642cd85990e0e357208ec599088e047424c8a7d0a0633dc24192611a8610fc24c85550d621d7c0e481c50b32120c2c1858108ae2ddc6a3809f08f60f146654cf794fa111c08e84990b3616642818d3a94fb29f422385990b3633dc08e96aa9a1b120c2294a7d94fa111c2cc859d0b36353c67bc483087e114a1bfc37f07d529f6223859d0b32047469a859b0af6353a223c4470b0e14a408e859b0b3a49ac6994447890616e208ec483088e16e408e8589088d047624c84dd023a1bfc36b447ba7da4bca223c11d0dfe137424c86d70b3616642ce847b1a9e126424185810b3616642ce8d4f0e32137421f95d50d424fc208ec47b09ba1264358875f0b36165c0e481c50eb216742cc96d91a9e29fc53e8d57023a2df4669812d19ee0eccb278d590e32509436586cd0e92111caea4cf7adb2167423d8599023a2df4669812d1aae166c6a784dd0932165c6aa8df529863a5c2cd85990b3a353c67b923b1d060be4686818b0e460eb274bc6f1229e05343519585031627fc956847703b535561e28d590d961b34a7783e8823b5b6423d8d57023a16161c583ea823b137423d96d90b3216742cb84990b36353c53f8a7d1aae161408e83b30b3a166424196dd2c5e355434283d19e4e139c772411d8b3616642ce8d4f0302355c24c859709061a8426b930f0db6453c08e85c72c5e355474b8723075a0ec4a2083d101d259c22c2c719284a1b342c28447888e4a9c3bc56dd893216742cc84832c5e35543428ee51c1e3b24a6181b31e4e137c7974e978b3a16646868cd319ee0c3417c867f1d2d5b66935847b0b361674b6c447badba11ec294859b0b32037c58f849524c6356ab6ec47b03a22bfc29584dd0dae1262429c89f29cd11ee23d84832dba11ec42985170932120c295847327e216049525581884a10ac6c848538906560223dc48309ba214c92c847b0a520fec33484990b36) (q (ReplayFast.packedGroup 6 0x24c4a248940ae1b248c0128017019a007c25792d725f60ad41be80810bc24742b85c96f0a5a18844c15709803e174c00b85a125f61e6c04091d1045a0d6c167570587fa0ffca03854b03a21dbc16a4c4f877e313ab81c95706bb0bb44d842cf86ba0b3ab80c3fd07fe544ab7eca3702e2501ab7dd3bd0f921982b63c78f259558463c783cf07d94a869c592a0a6d74dac2b08567151d4dae4a4855912894a869f792a1125a24d449893e528c6253a950c567147228744fa93e528c62a7a49ec93d0ad2159c533493d927a158c4a4520d895e115a81dc3fb2075481e253964c8d6f04b4361964e8c8b0efc0ba871507be1dfc32d848f01aa167c2b496bb254229f43e38645102e212c44986b7276a4dac93486050fe515e62bc965e8e6f0efc39b50b187fa0ffc38c96c6a14f160cb2f4fef8cea0fec1fe80e909010a061408fef214e5844272841f2435429e1fd920c85030fec140816907fe42c490384e9214d42c61fd83ff083a486c27390b0adf30fec1fe866909014836910841f24195bc63348478addb1db4ade565f8302501ab08c3fb1fb2583621191f6ac030fec1fe86570cb61204523499f94de0bac4cf52af87f60ff406980d5255d57860748752a47348e41f653fd942a512453052af948e1d4c4e5523daaae4a1c08f86928f4317142e887a0a3e305d40ef8785258622144408883116e205c95b92af033a0c641939444a38f4904a01509b8f321aae1be83ee86bf12748bb414982924ee41af469da79a500ca9644998d0a4a6a1cac4af08a90d7e0a48499072a559c030835f2806151ca96841527ee074406e85d105a64e0c00980450d3a09cc188945d04e617442e28efb24e65bc436a93a30f3612bcb06909a8d3b559c03081490a8e03740e89383008a010c009940327ee0b4c20a860d0ba2038424c8efb2dda0c3c355869d07460fb2355c5d10b8a1e6c3c784af16221b54acb932d17290d7e0a4956700c237d48bb924126ce2cdc35580810022004c8e391f106fa0d7c83251f1a2ee10fc2338b37279a4ff48f8837d20c947c61ab83e711360f540c651c7829212641ca86ab00c20204022801300224f349208b3722ee4d9c6fa847d2cbe120c77d837d07ce0fbc44d9065073e1e3c9439557062214942eb828507aa426cb3e91c7181a2d04b7d8c14a38f58048e3832f1fe259128e3c6812271434689291c7065e42aa84dcbc91f43188407746aba79a490459b814922ee4d9c6fa81ef00c20fec3554be9a136445c19d91f0940b1ba419b90828dd31ba482e832120951ba618f833921f91aae03d889b02da025c35590648a8f500c9fb82d68933011cb2480dd25f24e542e295ab26ce0ac4af043e98ef2151c3744395829236cc8bb936704d24f349208159166e37d40f7956707f605b483281db06be05c408f809727960bdc29285290a5605b49d183e707d21dec1d996090c4a12641ca86271ac90e565028395103a2224a334a058c4e345224ccb2516562c3459683950e2a1aec2b1923c82930184500814901021264b0895c52bea011c0219703005a435415f82bb17d20f2ca5e85cf140a4344ad582ed08ba5a1a502c289008e010cb8190d52dee0aec50294bd0c56173c868864f2b56021cb82889e89333bec0a484992dde584460944998292126402e8e972be91ba635284d8893301840a48081008e010c24c83d5057d12660a4927309323e841e586e90cda30427d0d3bf25ae222eb7e8c0c8dd31264374866d17c11ba60a4849911162804b7680610102010c02382bf07663e844038bc717560b943748bc8addb05341be95bf966e0d9a7d0c1490932222c5e98bad25f60b94b7c86e9ae021ba2445d27315962b1455d92d725f60f2c1be8abf27ca2af224cc14924e61264adf849109062b1cb80888a893301840a4808124e6010cab384052c22124c24c8fa12cbb11bcb765611ae023a5a24cc6212cba3054b088bc9110a21a424c8b412df751e43e48c0703162f8aadfcacb15762ab43e48621157e2b1c1e593be97d3011c15f83cb14092cde30686fb296105260a48a01166e4be46d94b379de62fa23f5c37d2665126644d81db2b7e2ffa0a4cbe9093e0522223cb39168a4f9459b414997d2037c03d956700c20fec0828499082e175430484472df6037c08280c30292175406f807b03b61fac0c193a30f1e05b41ee83e6ac972d046069451180d12665f480df273a3bec24c50f192f218844bf4499913605c42948105013e05b429293a307ce1dec3c783b3035643c4b228621168230342b28498a1e3303c60b8b4303be30aa5f4ca011df64e74a968061082a17145f480f907f60e4c03d947321e207442e8814f272a05a40b685172a2e0f9c092830d07960e7480295b297d3018420a8a0117d21714878d3951b6705b48654c4998924f9461f4be980c210542e885c52a5a053c1c9939d00f63bec20283fb11363c249e8852902d205b428b852527461dec3c786d30b2a36cc5f48c0f180a3044b258bf497d343c45f44db38d0e36ca5f4c5ab1102212c5f48ff1265e1c045dc817317dd5c1e0ef855b267d2fa65f48173176556fe0a195bea6e3159c0ef9370a197093c8655705906610e622e8438ae0708f41239002ae0319a489a5385a1e64e12b7fd39505755bf656282e517695bee02180210046111a355c11f00550fa63c783570d56) (ReplayFast.packedGroup 6 0xdbcb0142fb919a0f847f782c107e21c541df96bb276a51bc17c82fb13d603bc3be86e50e6e49bc3b1865f11b108ee1f08343271607747f7801f0ba61f343d88143028e08ec116899b003e0d0c2e9822d1df625bc4f88a3327ca2a1a4b7c5cb002e083400f80810a4a47444b7896b24b6258a4cdc01f0b96005c4c3820d010247424b6cefb028e4b5c1d9852913e228cc4038a86847716c411d83fb07fe4e6496582e714fd16c61fd83ff1516091617392ca84770fec1ff8a0325965c3c3b3851f13e21f24519419f85d207747f785dd0b9617642e983fb07fe067c4cd89b90b3e035411d93ef13260f849cc89a9091a4ef444082450f5a050c0a392cb13420b9e3b3851e848b0ff41ff817702ea26944ff899684770ba40cf89b9031e009400b80cd0aaa08ec174895705da03cc4d885d30bb2172c2ee969b1352007c1fe83ff1df6426c89f822d1e7a27fc4c795db134908ee4ab934d1fde266c06a89b903ba17742e585d90ba60bb44d8969b135212343c0924904760914801909b0bc1067e1748fef033e5a6c2d8896d05ce25da4b6c0a3031e009400b80cd03ba15544b680d5091a31449a680a307f64edc14f903a98a349241738781130d25b6173896c8b63280c0cfc2e9031e009400b80cd0aaa3fbc62882eb0146063c1fe83ff14ae2aa474183c7033e2a4c4ff85b1147a2a7438a937105224a6a0cfc1dd02ee067c95b88831d7a4e6454e4c5198a20ba2741c3fd0906115a628c2eb05ce25ea481c18f059e009400b9273019a240cb63934d004a1764b0882852009240e17496df0f1e4b2cb8148fb8f1e0fba373ca1d289229fa296c3d725ad0ba617489132d3614b4373858b11d51b9e47992d70b9600942ec8017031e0334373891f079e0a1492690048dcf005c0c788f3122e177401485cb0e4e191c2c3890711ee050436d812d2cd516c63cd95808a5b0ba448992d707664bec1b5879b28d24e2c1eb88eb11fe23dc48f8587120e1b0c741837d11f50ba617493b9122d0ba61748efb12350ba63c385550a5a23ac0ef8fef1206122c2d888890cb6167c1fd83ff18a223fc1ef82e911e61b9c44b86e50dc623eca24890a8dcf1c54939891e85d3314447f83df0f0e155429688eb03be3fbc481848b0b62220c45692b71112220432d859f05820fc417488ef27de23ec37386e5123e225c2c08717121d31463c385550a5a23ac0ef8fef1206122c2d888890cb6167c9c588f318a20ba447793ef2cae23ea628c3ff07fa27fc48781770e26247c47b83c128221634483452d9fde240c2cf855507fa0ffc29688fb07c23b2c48d87850dca314448b865b091644dc44088930e1a541c48787130b26247a89bc7850b5531463cc92d3247e0fb4628891e9d97518c2e58017041a1e5401285d928d248fc1f688f3050a06d4802452d8a5a4acc48d452da7de23bc84d8623122d0b3e167852d213623ec7658efb12361b94296969b12261e147f789030b3e177401483fb07fa4b4cb8088eb121e156c9df83b32bc60f3c47b88ff05f2516c8d58461235d3b2e296879907da247c77d891b0a5a5a6c48987990bba00a42e5801707fa0ffc1d98c5113fe4e2c91f890f26d623ac47b830f0daa49340ef86bd187a44dc19191b498a30ecc47d88ff100e23da296c52d1236188448b452d9fde14b42998907122e240c2438913095e31442b2855711d6597c4874c5187f63144900452d9fde007c00b83fb0a5a518c2578d0d81023f52167cd0d25a60b3a60dcc1b153e1e1c5524c1b8f061e1454e48b5a69a17742e585d90ba60fec89f80ef13060e560fb8f74859f0b3c1c38c1a859f306cb2f85dd003e00942ec85d3072a19ac3cc8d51247e0b3a1cacfef116a0f5496b83fd01960e5245ad65f1fde0ff445a84592c9a12bc9a685dd004a176400b92d7079a57ec3929708916b22d44ab4c1b98360f9c2ee85cb07fa0ffca2a86d52832142a74cc3d92621306e9508ecb2cbe177400f80250bb2174c9698c1b0cd61e6491f83ef059f0a143928f3d06b60b5411681d103b20b3a60dcecb0b964b4c9c992a1269a597c2ee802907fa1b6c74c83cd0622306ca0cc1af08b13a667f783fd25ae3a629c9d2d31df65a72950cecb25a6518cb31969d0bba172c96994630da64fbcb2f8029070e3f7c1f383cd035e4bb41898c1b87fe267c989932f183626e42ae89a498370bac60d89fc9d970f549a480cb28d21da41ea83e7003e174c87f82d706fa08b274cc4af08a534366868fef277212bcb264d0dacc6009400b80cd2e1a34340ee938b0512027c7f782c10bba00a42ec83f125ae5a6c15982b507ae5c140c687252e1225b44b5897b130e1914b854d0da7324e2c04f8d0d2e223a64765927314853b2e9de8883256e5c4ca2f8ecb2df93a6668693ef03ba05d49508e99076e5c542ad8ecb27261f1c95b8817110650642d88a210f0a19ac9e08a22ae2b0ff41ff927315324b2c3b2854a9d333a642ad8a092e0227ca74cce992e270ecc9a44e9982ea077474c92b7110616c43bd92caa54305d414483f125420efc9de929b0f924e4c0f48660ae234fbc0ee938b013e28e450e927315424a84b5d87c7102e51bc17c89f49a1b0ff4686570f891a125c52b570d804a005cb3180cd2e1a4e2c9f78931126a5c3c77d894eae1f49cc4a993e512595c367f7966307fa114c9dc970c9283)))) (q (q (ReplayFast.packedGroup 6 0x249a491c0250bb2050c14183b30bba00a44c783bd078e279c496817f27920ea43b2955f061d22f609e91aa916b04f41ff91aa8cdf14bc45a858f0286172c00b924d0bba1b54014801f0ba60fec282866f06fa0e1c0b6822f061e4744b2089628cdf00942ec81430506172c00b924d07ce0fbc3b387650f3222f43379661264e40ea337c07f269636cc98689230cde25da45ec025002e033480288bc916b17742e586d50a5e005c92683fd07fe142c90f812702d204f41f383dd13fe099c45a945312ee25cc491896303be30f290fc3ff02d6142a89fc3fd07fe224ca438713138a27fc4e8498b8bba172c2ec85d3227e262c4d8423b8906121411d8a5ca41b01fc0b7433d8cc60cf2373c3fb07fe1b8c37286e6a35f107490f51658efe1df45524a7b8b3a166c53d4a4b895259320d8c3fb07fa06c2508c3fb07fe2844a248a4a9317262c1f1865d112e1b8c3729164a357163c2854e698f0a0fec1ff87031cd21d8e3728762a2ff1884510507787f60ffc4e094491399259e1fd83ff12e251244b3494187f60ffc37186e5128140ee2ee80291b360f7280cc0df0901400e2e580170f360fac1c3820c9e7b0f8c765c14313a93a0e54789ff1471343e32d865d14a63fbc4ea4c5185ca31422c5c58b129d31460a189cc946f0df41874a338cba295a4dcca3313fe29ea4d0c38b0da9266e1f18997828626f24c9c9e3289227c24b7c0410bf253fca7a496d8bf245fa4b5c1431395256e0bf83a892af16742cd84c2920717e4a7048d9861e0d0c10c48cda4ea152a45ec8f313620b940a1898a911b1e04615481d8a121162406c5f903f91ec632e865b14b23fbc4ee47ad87aa1612319c6072905022604486332bd11d8e513944915151ba614c86608cdf261c4b1896713060dbc96e465f87c20f8c4e045778f1e16a400f801707f615dc74b84af1faa4b2c04045e19406256a2bbc78f0b6215dc31286212596260a2d8c78f2a8915de5528627259625ea250c5930182116a1cbc49d04770fec1fe96f08363127c86c419f87f60ff433484a108f1050e0a1819f036208ea15bc0c3056d0d761df8396869724d44a993e5126108ee2ee802904764e2c18880dd003e174c17d834b045a56dc16b876907da0fbc159816d25510d6e87a841d27090d2e06e92cb26920d2c3b482b3272d08ee2e58017249a08ec1a6c38700fe099a11dc2cf272e037416b823b003e174c11682e986fa0bec1ce83e6859f3bec02e423b804a17641ee82852de60fb20d8c19f028642c496883cf004a17649398285272e1ddc06e866f0f1e0fbc01485d3031a076c965835a834715dcb80419f828603742ee8029004a17640cf946103460c3c2f0831528c606c20d1c19f004a17649f792b303460f340d8c28500ba4e5a0d1c0dd004a067ca30801f0bb2174c1f683e70ed21f949cb83150509067e2e9960506fa0374a3490192c0a1da470882d682870b3c1748143033e4ee40d181b113fa08ec176896284770ba40d889fd0aaa4b4ca318a0901de1b9411d82eb131d08ee3bf8fef13d6196c2cf938b2d16279c4fa948711024b3a0d8c2e90aaa0ff41ff81b10b1608ec9c583d52c0a4b4ca34836b0eca1da43ca9507069a4d244c3434d869a4f949a4896a869b2a9454f8a3f1a1e4b3c1dc834c847706c42ee834300520c3c11d895725a6518c4dc89b527ca265c18ac3cd247108ee2c9858b05d2160c2c782eb155225ec54e8a9314de0f0ca3181e10e26409455241b18b16007c1a185d3046208b42e58017041a1774014830f05d206c40fb835d07aa5814a34879523a2059c96986d520ee420a0d8c3430462172c00b820d0bba00a4187823b036206d42c9858f0db61ba418a838b2d3a446211dcfef07fa48320d1c2e9277225340d182ed1245068e1c382e9277225347f78939091e24b42aa85cb004a176400b81a312a65844a1a8285249a249c066900483474bec4a4946307ce253c1d9836f0345067e0a182cf05d215542e580250bb2005c0cf823b0b621d8c0da83cd07aa0a1492690050cbd1d8e2e580170ec6493432f837d0bba172c51389e3078616141c386d51446259c35e81f722311d8e2ee802927160fb418887630f2a5a2c6a887b10f5a0df451047b186fa28723d6d2cf110622b41be8a27141a288c38a83b926091d8e17d89e28cbf0df44c945b1ac0a172c00b924d0bba00a401285d907ce06d41e682850622401417d899284771774014893106fa3f7c11d938b074f0c4417d423b929a0bac493419f8f1e4b4c355893082870b3c481819f27160ba47f7814301aa29745158efb047627ac9f28a5882873fbc0cf938b05d215540a1823b83ba15542ee80291df60c4411d82fb1422288c51389e3141a1df435e8715077e1adc39a8a15119622242bd858714363af450e42fb86fa05341d38364847700a41fe83ff02e205dc0ba8a37141a154c1be814d283d050e7f7823b27160ff41ff83e1028605c40bb8175146e290c51585531df61c343b289e7147e0f143be86e5260a230c449865b26ae28f211dc5990b3a167c52985291495050e1a1938b03ba3fbc00f85d30476223445e8efb05f6050c0a3865f0ec616c4116899a8ec73bec4b683bf0ec6201c4f594d713e91d8e54f94d714b10bee45e83e10f5a07343e3880d103a0bec32fca4313ce28fc1b786e52bd90bee17d8a091556) (ReplayFast.packedGroup 6 0x66c07b80b907fe0ff41fd96ed0a9503de0cf819b153e02e45388a950aae0e5c52c83fd08a6116424184ab013e246c06a81e10b5a221c3de80f700e2280c4c1419f81722a542ee85cb033e164c36c894f02ee066c54f81df017229c42ab839714b214ec077812d0b221f1c95b886f11063d8c2d6875510e221fc22f83c08b231e2c05c83fb07fe06741d996ed0e9914ee05c85118052005c0a0419f83362a7c05c8a71152a155c1cb8a590bba172c3698aab0b2a1c4c2c8891b033e3af45438885110212cc434886f0a76071c20385108b230ff406092968b170ffc8ff84f12451067e1fd83ff2892288c389819b153e02e45388557072e296448d81e1091a3af4442888110c221bc0cf853b02e2162c2c8940f24520ecc22881b68b2302e4b368a708b1702e453881272cda13d20cfc39714b2066c54f8ebd11020f843898781033e06cc9df419f872e29640cd8a9f0b3202e453883fb07fa0ffc0cf84e909ce47f48fd84610afb224c279c6df2b79067e05c8a71072e29640cd8a9f0b320fec1fe83ff078256f436f889308c2428427290b88337066c90385890aea2a54294819f150d0f061fd90b309ca427a0cfc19b19da253c05c8a71155615a42ee85cb0da6129c0cf8a5907f60ffc259938110e621841e084f3080e487427891f489e70fec1fe83ff216a42ec22f90ae8783066c253819f14b202e453883fb07fe049c2798169080e484c2138fe083370f042c4858b1556066c4da83c70b21066e0cd857d25f6030c8674591878216245558575152a45942c58555154a02e453889b50c8e508c4658823270214a4543457d8782162c48d81dd2d1a0f042c58575152a05dc2c48aab0e26459405c8a710d6e03ba1e0d64d033702e453885dd0b960f043698aab03362a542bc894f0ad215d4140c3fb07fe0a021e0c1a3152a066e24d819b14b109ae7ec841d1fc5066e05c8a7107f60ffc2948a87080e12cc2da921b0abe01944a740b9833602e42be8a950a5e2a7c55b814313ba03bc93992d3136a28dc4a78a3f03be05dc2ad83c10e2e09ac95185ac8337066c29280b90cde164403f862712e1164605c819b0a4a19bc1fd85911fa919be485862712e2314444c8a848b2314940cd84ab072b1884542419b817216440cd852f0bba172c2ec85d3072a0e644d44395851214bc0cd85910cde007c2e5801707f627d49268a0301020e544bb45918a5e066c3108a9c833702e440c866f0172009400b83fd03360a242c68591019a11622c8c0b9103607842c848cf81460f0416e81431c8a274240dc66f017215f4487819b051223dc40d88eb1b6623fc0a18a36903719bc05c88f70b96005c0cd8289249a007c2e98143146e3a641ec88ff06fa0e1c0b683b5045e4334477419b8f0a19bc05c857d07fa206c48788f30b1a116447b809f019623ac0ef81770ab63914467819b06724a1240dc0b907fa163422c80b90b1a0784337881b017216462c886b1250a0dac74c481b804a005c06681e110360daca1a481ba50a1ac41eb87509033120c4ad466f9246206437180b90afa177401485cb004a17642e9801702861e3c939852f249a26a41418a3713ea252454789d507820c4451c81770e2e09ac1cd881b116e24ac33783fb124e1ac499490f28cdf141c282866e92570dac1f749278e06306c3138a0312ed248e96980b891331e2c33e868a8b230ffc09e85910a1520663c286e3017215f40a19273146e265c969881913e624b44f389bd1246311a40cc9970f0a1b8c2ce8c3d128a249c49a892b02f21c5c1da826b0736206444c86570cc627ac49c4c3d8f0a077c61e8db313a20cf40d88a4e9b670edc2ad91f0987b077c4e2833d036228aa51bc5dd005217641e79577146e4c424f5c3fb07fa40624cbc3df07c627122bec57d2e01066e3c292c311064adc0ef855b02ee3914195819a92b70ff42c684528ec70fec1ff86e30ec522d61e6895a8cdf0ff41ff866f132e27ac29c88b493d746241929160932f460c192915e916b458c192918a8cdf0ff41ff90e721c6141429c90e8817302e455586270c42261c5018aa8847708ec2488aa8817319bc29280b9116a2a1c37584a5144522d629286e30dca285c252c37d132502e633788b5132e149429784a50bba172c36a80b90d7a27ac45d8889187a343e24183fb06a530f63c083ff0b564ef42aa850b243e04f41f3899307960d2a05cc8b5132e149429784a50f022a1c55b8c3d0cc6035c05c4c3d932e29640d8891b05ca0e5c5524ab787f60ff42418493090a246c86c8a5893d757b41b5836f1fbe45fc4c9c5dd0052264a252c3e3153e29fc373877d0b3a12944e688b32bda0dcc310897714062a72252c2c10b96005c1fd8d0f0cc62a7452984a52df2169c0e88a03041a4d2c4bb938323a127361fe83ff1126521c3898e82932f22d433785dd0b961b541fd83ff0a4a14bc4cb899b0efa1af40a189cd13aa511496e8353117624ac2418889027a2adc2d54997932e266e0a189dc932f0dac2ee802906de050c4e0899385f64de41f348b58bba172c36a80ef132e14944f8859d0a5e27d44c788bd0efa266c45a892d0ace077c19e935113d62204449865d072e27f24c7c3fd07fe1c5438989e713fe27ca491c3fb0cba198c4fe84a513d522f61fd83ff0dc61b944c9466f8b96177436a83ff0cde248c1e283c3117a)) (q (ReplayFast.packedGroup 6 0xda438987350766072c07b80b907f60ffcade86df0ece4d8c1b583ea838f0da40e5828101aa03dc1fe83ff14ba28ac529877d13fe16642b19137149e2214440888311121c4c43488b710de22b4b47873507660e4450886e30966144c0e3937687231df41f086e5112e4d8c33d836b29de295a1b4c3130697072c14085dd0b9602e436983fb1faa0d4c0b484e921590c4e07b84a7093619ba0e5c0b90396291c7f781b1072e272c48382e514dd072e14080b914ee0d2c28a80b906260ffc1fe80d5145e27fc53287130b3603dc3be8369112e21ac42881cb0a5229821a5c0b9062629dc1ff83fd01aa28bc4ff8a650e26166c07b877d06d20a045338559226e220428a889286270f8c4b5428181725a742ee85cb01721b4c687423b81725a720e1c3fd244a16d491340d581aa01940e140d581ee03542ee8281071e00a411d41c381aa0a041c780f70bba00a40e1823b862224b417d834a838710640e1823b01ee02e41898511142a4f944f6431381ee08ec3be87150bba172c05c82810da60e3c01480250bb20ff41ff86bb0ac64cbc288814306260a1c8da918b072247bc39a81af1196115444496748387155407b823b0efa1c541ef80b903860da453385990afa050c523853b1395070e2aa8583038603dc11d83fb07fe10642d886df2b6116c62aa85b10b321aec3be871507be0fec1fe83ff112e22544498889116e230c2d593630e6a1cc4241836b07660ef433f96d507d6115c3cc80c1019631522d8c1430d7615543be871507f60ff41ff86570b6216ccb6a8481090607542d5851f110a220c3b388b7115a4d8c39a836b07660faa2d9c19b1466271a2d8c5550e2a16c41d993be8b631e6435d877d0e6a232445b892b26c5106611d80f70a2228749f289f48387144411d80f70386106453f86e7151e28741e0c3c10f26355220cc23b01ee14440e18419142e4f944f841c394f603dc11d877d0e2a0f7c05c836914ce299453081790afa291c0e188970a2b198c4b541c3911221ac41193510b564eb40e1845f0a2915f67f781b1072e272c4838a6f0b6619749a1451187f60ffca2480b90a69106653d823b01ee1bcc20c83b913e5106637986e30d761df438a90250e6a0784461890f0286521c0d889d10cc6293a11dc28101aa254c853828101aa254c11d8065154108ee1408a990b3603544a9841901ee1d8c05c8a7707be1e142ab823b1102224c0a1857d13c108ee3c2823b0b5510661fe83ff0e1a1c5ca838a9881ab106414080f701aa2a840ef878507be02e453b851126a2220c95b925b1411162ea2485348afb198c32e8a5d072e2aa206ac0f707be0a0420c80b914ee14440ba857d01aa1e0c55492070aea2a642c58757028e426c513457d87fa0ffc386871719d22a6206ac0f707be0a0420c80b914ee14443b183fb07fa0ffc06a8a5d1fde0e5c24d926b13c22aa4b6a8a7b153219742be8a8a81ab03dc1ef8281083202e453b85110ec6035455492070aea2a642d8969b13c116c62cf83df0cc6225c41185b081ab167c07b83df0502106405c8a770a221d8c32d88971046035448f8a4b0aea2a642d8c8bf0b1714a454540d58b3e03dc14084190ec60f7c32d889710a203542949361151514463b183fb07fa0ffc2aa855f0aca2a6455094070a9649ac5259207039e1db43868a5d123e2aa428f859f0cb6123c3c18a8b2ca2225a20cc18f07be03dc05c83fb07fa0ffc38a877d0832155449e85610ad2292c9038a6506d2241c53794070a9649ac0e781d10eda291c95796010a3e167c44b901714c110661df80f7071e02e42ee802908320c444f6880705f6285220cc0b90bba172c14086d30e2a03dc3be83bf0d765a5439a88c9116e355c0c7838f003e174c1ff851123d60f740a1858b13264bec117841913a9162e0a183ff06d605b41c38703288a3d849a586e52ba2259a288c0b9031e1442140d0b1050113a6274858a894326f44f1821312c50a0605c84a10b6238d42538281120e49cc4cf457da87a22fa140c4a10afa1ba42c4855f017217742e586d905011ba62d884a101ee129c0328621129919be3108a568b6312ac250436981ee02e41fd83ff06d115f607b857d0b231884549457d8942129c255c3fd0b12114a250c4a1071e02e4014801f004a0e5c2c884ab028603ac2be818d113614d22c8c3fd08a6164c22b8025002e0e64066805d0b6115de05c83fb07fe15dc3b995bc8afb02e41fd83ff2dda50ea29dc6631126220424285aa894303dc05c8c1b033e29bc54e8a930942050c4ec878f0cc6295c0d889170c4e25ec1c395d51d3226c44fe88cf129912861fd83ff0de62a14a248a210dca1c5c2cc855707be311c449894d110216ac2d7848303c2128448b43c1896658fa1b4c6e30dca4ff20cfc62101ed066e32d866313b103de0cd8a9f0b320da444080f718362a943d883c1033e224c36f80b907f60ffcade419f833e2a5438b8a3f0e26584455543c187c6266a1b4c19b153e02e4538819f152a155c07b8c1b154a16cc2d5891b091606c452c419f833e429c4a7419f817229c40cd8a9f21622aac1ff83fd13fe28fc38a83df01ee2a943d88c1b0b320fec7b1857d110103de0cd8a9f017229c447383f107fa0ffc33c80f713fe42c451f8aab0e2a1e040cf8583129e077c7b183bf02ea22041b486b71856205c37493b4833f) (q (ReplayFast.packedGroup 6 0xb44067865725761c541e08a6314d624ec50981790efe07749fc43c182ce52143b9886303de07c495d83c111ca250c548845583ba19121e0c8bf078205e443b892f0f9a51fa20cc91d11f223f44868905078224221feca5b141e29145248a29078229321fdc3fb07fa24bc499894312760f044a843fd87fa28d4203ca0b145a28ec52083e10dd61dfca3e43ff83ba0ffc53a8a9710ce281a1ffc17507be07742cf87150efe1cdc46588c310a20734449850f24d10ff60f681f1200a19944d189b7132226741e0c6eb07810fee52f8a89146224fc5418a790e260efc3bf817503ba1adc4f743f18ee6599a1d4cb4d222d0e8e1eb95ee82cf07cc0f781670fd626fa0b3cefb0746059c4e181f303da07c44ed83a913760be49f2836f231e457487789df07ae465c14a89888753276c0b389c303e607b40f783871376256417c93e513be0ea44eb8399131207dc11e90c88753276c31189588747059c4e189bb076e0ee41d189de856f07b40f882b687474b4c494416783e607c445a89290bbe17344dd83a326720eac4ef8765078a0fac1d48167134207cc0f690832231059e4ef83a9125226ec1e285df03da17340f781670b0a0e1c36a89592296446411b8fd0875326ec35e838b13b50e8e1e58989079e277c4dd81f303e222d449485df004e07b42e680150746272436d8141025a1b0cadd43a3874614bc4e943a3879e277c1d186bd0a62276a1d1c3cf13be07cc0f888b5125209144e787130766355a122c18b048902be00b83a300ea4f2c05793e28747005c084810701b602ba1cac73b0eaa1ce21c8c30307610da628b93cc869f0eb41d4863b1b750d2e38287070ef10c569e68b3726190c4e11c8824858f1bb430942818abe15a42b28d5e848b07cc0f88723076108ee20e84231f85072e0b691c8838f108c8dd41c3883643d20d8c663069d068e21484232299067e15983a2833710747da4173ab323efa0a1c5b508b103de2b2925a802f3bec00b40d58952119205cc8130fb100a63c09350803f0df43c783cf07d5005e00f8016804b56f43b393a2803f007c07b80b907f60ffcade876702861c6c05c85dd0b961b641e7874c803f06c40a180f701aa15dc51c401781ee02e429a80f7028602e42ee85cb004a17641fd83fd07fe51240a7851f0ece1dcc3b68173002e12bc7f784810832074400f828307a6066a00fc5dd0052366a00bc19f003e005c1fd8d0c833f0fec1ff814f0489066e36c874c82e70fec1ff814f28f6147a07bc529028612ac1898143034602e407b84a7033e461207bc0f702e6101c253839482e70ffc1fd85b52436050c0d180f70172129c032862114de2a4c2af894c828703dc0b9814315420d2c25386211551050e0b981cb01aa0ff41ff81430aba3a0c0a18555039615742b480f701aa481c2c883fd07fe27fc2bc89348287050c2ee85cb01721b4c14081cb01ee1aec0cd823b0a52071c38981c2838f071c06a840707fa0ffc4dc41c3833617742e580b90da60a040e580f70d760c540e181c7047611843be859f0e6a230c1638892862b3cc42da8f1e858f072c14085dd0b9602e436980f70052005c1ff8065117a05044a0932f025a16d485f423b87f648842da92188337072c07b86bb0efa05cc0e3859f01aa0ff41ff8a391e7a1b9c4ff8a8f0e261cd446189cd0cc63b2a0a1c19b076605cc1ff80f70dce3cf43be81c70b3e072c05c83fb0286275433189cd11664d8c1b583eb0ece56f20cdc5dd0b9602e436981cb03360ecc014801f0ba60ffc0a1822f25b6400c1c3816b061e418c50284a0833714441d993d682e7050c18a80f70502072c1b48563226e221445b8173117a4d8a0b9c3ff062a072c11d85dd0b9602e436981732696258c129823f1f2205a48314173862a066c1188a0302e5066e45e80f682e7066c1a1831506ea03dc3c2828103960da42b191370476071c22e85b303360d0c440884b0fea22242cf85dd0b9602e436983fd07fe204440987e310660e444ff83f1227e225c06b93c302e61c4ca578633058d0fc61ff83e31e56274425990768723035407b83f111c2265c51e88970c361854388870f111d066e18a80d513ce0c5407b828103960da42b19137110a22dc4448785038e167c1c883e10dca4d8c1b881430336263c44b419b8cc617840cd439187fe0ff44ff8a1b028602e407b878506d2072c1408563226e1c4c44485a9038e167c1fd83ff0cbe270433184f3112d0c5607b828103960da42b19137110a22dc11d80d50bba00a41fe83ff07220c3c1cb8a0d13fe286ca3c831512610e5e372836f26c50e462ee802907fa0ffc1c889ff074d0e4607b828103960da42b191370286220c4568885116e2224440823b0f0a071c2cf83910eb61d743b08713227e0e5c9b1837312e50e5e1be8a0313262a4c16f89a487230df439a83b307860fac3cc84a513150da611d85a903960a042ee85cb01721b4c06a80f707f60ff41ff8a4313fe2a642ab9137110a22dc7348a0906de0dcc513898728924d2454583cd0966165491641c7839603dc0e386bb08aa29720e3c369038e3fbc1c889d503620e5c48982e515390e460e3839108ab3fbc4f081b1072e247c1728aa8872303dc0e38fef07fa0ffc1c881b1072e10644ff85908833035451e89c505ca23fa1c8c0f70502072c2b19137110622b444288b70f0a) (ReplayFast.packedGroup 6 0x198c4db898d277a1e04a238713270e51e4440853d2e0e18bc44986c1025110ce16e80ce81af078c425802702ce0ecc06783e311d2240446d891111fa077c2cf80d70cc6091448681770ab6208c47883cf123a23d49de8781288e1c4c9c39479110214f4b8386490c86224c094c6b90bba10cc09581290c0a49ea411c3cb02cd078e425881b004e033c42882e11046078c50189749047280c49041e3819e214417088230512206c1d181e30f92280c4c241e383c6281c46f936c90a3208c425802711d224441d188f50f922472411c8231035212e40d816707aa208e3cc92cb0785206e0b380cf122a206c4a582dd07aa26b240dc027153624540b380cf05ba26b41eb83cb154e27e43e48a3a804f033c013891510462a9c17092fb103625e41c4837b14762a8c50f93e513f1206e0b380cf0796206a411c027122a033c1d1881b85ba26b2013ccb900ca009c50196730572257a013c5cd0bbe009c29986d4804f07cc0f68027094e4cb2013c027002a14bc0a04819891229520c0c58303024d7a034c06923e5204e2b08f8e901f03042c7880d8ec606e2141c09b0c7a0a0a403d327036d1fee073802a8ff3078481243e18e2a0f823faca0108fa45da29ec17703be14f2247c48f2c390bce14782f32a5d1fae3b5876903b648dc0a6865b29f608ba3ecc6090ff5005e00b96f48f43005c3d047cd802e50223e0c0170ff11ef600b928e8313005c0c447b1802e4cea3c9c0172cfd1d8e00b93d082fb005c0be4761802e2da23abc01728491d5600b8eee8e77005cabc4739802e4f4a39bc01724d91cc600b8f088e37005ca494717802e4f2a381c01728e11bce00b94728ddb005c43646e9802e50b2373c01725011b7e00b92fe8d53005c6444683802e4cd233ac017260119be00b92bc8cbf005c953465d802e491232dc0172485196600b92468057005c01545e3802e178a32bd6212c4d191600b94fb0f8250aa31dc6852a4d186e39485bc8bc3170446245dd83e607b40f7833b2bf9176e11c904c856f0adc22b45d983be223207bc1df01ed174e26f896e8b971c64a8441558bbe05521c8c183072116ce020880c8b631aa49d24591807254522bec5f52cdd15e61be96608aef17b4b58455f84ae5a822a8c1852d09067e047819e8a7704747024515823a3b62289c11d1b39144608e8f188a1f047472944f3823a3a42274c11d1d5512ae08e8e6e894b047471544a1823a374a245c11d1e35119608e8f0488c3047478a4455823a3c8220cc11d1de1101e00b82c1019e4d3a1ffc77d2ced0ff60ef933e82ab1bd40aa43bb8f020eea1f8c289101d0f7e3c09456876b553c9c443ab8566583a0fdc6a103f50ade22d85830891084e06f925882cf4b440b341f1823a3b0a0b3c1f303e20f7c15b934907fa255410983ab0eca059a109c3df056e0ff406783f12692255410981f303de26541da898d05f244f21f8c3df277e0adc1e083f087fb0fec9a483df277e0adc067897905b626b21fdc2df019d0fc60678a1f05be26421efd34907bd0f860ba86b687bf57bc1e1d53b019d0f060f981ef0fd5059e06785df03e607b42e681ef136e16141f589b30daa26341be86bd1322084c8a0914b063a435a067c16703de07c4adb80ce877b4ccc4b243b5876a26344f283bd140d0ed61da83b9078626521dac9b7076a290215cc1ed03de47420bcd05b063243ea067c16702f2033c15c83e1095d0ae60b383fb07822f5c15c83fd091a0f8448a43c187be059c1e08bd7290a19f447643c187f60f7c0b381f303de07c4a4292bb05a21da43b781d107620fc44bc896907da257c1e0946907ae24843e4898487e30fc40b343fd82f207bc0f892bb14a90fee067816707be25d41f8c67d29090f860f781f125750f7e0b381ef03e24aec0b3817917ae0f7c1f082b9122a123452a43e183da07bc80d43df82ce2f5c0678a9b05da244215cc0cf02ce05e41ef82b912210f7e067816702f2125c2478a5085b343dc882831920a90ae6245890082f303a433a82d8819f01940b3948503e207bc16881d10ede500c2ef80270046176c29780cf089215d42a78529261d033e0b38bd7290a07bca0181f125760b44067877310c614bc0ea81d10ede177c013801d02f2154426c83f10572240448a88f90cb2242215cc167290a1da40f881ef05a205e42dc801d28061dbc0e895a50aa2033c3b988630a5e07cc1d88657057216741ef81dd07f6283c5228a29149a0f84375814702ea157c38b875726490fee2ef802709b2460450c8a130abe59a21efc937230224ba1e0c2eb01550ae60b3948503de500c0f882d10a5e05e43b781d1003a07542ef80270aa213641f88a5f08b224fc0ee816703de07c495d8a8311c607cc16881d1290a1dbc1d88a31280629245eb8023002a027c06682890c8a4cf4544417982ce2f5ca4281ef280607c495d82d10ee6218c29781f303a21dbc1d881d50cae177c013801d03da008c00a85550b6a4d642ba84d907e20ff420c83fb013e033414482b9076605e452f8a891462238c49f8455150505e60b3948503de07c495d82d10ee6218c29781f303a21dbc1d8865702f228d4203893282f30a242cf8167290a07bc0f892bb05a2033c3b988630a5e195c1ef817912a22a9c5128a9703ba05d41ff86eb028e1c5c341932482f30f7c2cf8167290a1dcc43181f103de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14e411f8089018e0a5ca1b40c785020154108877503ae0d9c29c823f01120f6c0fb85a10aaa1dc43b585a52646564c03e85350d9a1b2c063874f065e0c6499e83cf249a0c3470c45399d4214e42148d8a8a733a84ab3841d1d4902261ed80890b42168c29c45578422376c1208d7a8a732cec5fa855b17e50f6e1ed84df09c60a040eb87751bf605ac75081691b26015410a8241042238841b3826324763a241a2831717790f6e14095371dbe13b4704816907b310a46d1428183ee15543b8876b0e9507de044828103ee5582140c5a10b460a041ec85570aba2e2a1ecc5a30b420a045c2856316fd07de04485a10b4607dc5ba8b7683ef16842d185670ac234ea063c0890b42168c6658cc90ab62d82044c08903ee031c78988230aaa1ddc3b8876b0e963c3c34587290d02352a063c1f710460224428855503a620640dc80c707b60a240c7955d0c9a171c2eb924d26360f6429c85e5021e39c414a8f288a7315540e988190372031c1ed82890c9a171c92681f70ed61dc43a5844d1046030471c8e2d1c7a1ca436085388bcb00fc2fc958910621f1409a833b1afe0a5479c43d99dd63b7c7738e210e5239620fbc8512a6e07dc27184ed1dbd07de2aa81d3103206e46e7953707b607dc42585e5053e383432683d92d5517962aa81d3103206e46e79571011238a42268e2d084a388229ccdcf0b42219a0fbc55503a620640dc8dcf2ae202241ed82890766168439396ab0c9a38a47878863052a332c73695ff0d710226428855503a620640dc80c1018e373c0fb881b0a7255c43f7884b0e4e5aac7108e39075600fc2f884030112385a29cc86903ee206c2aa81d3103206e46e787710ed6168c29c8643199215643a58cd08a7307dc40d842f1b9e14e471e864910961ca471c453983ee206c2aa81d3103206e406083db0eee168c2f2853916260bac74b8d3c8bcb15540e988190372373c97685bb19ae08c42f2876b0ee21d2c0fb881b07ee214406083db1e5a3ca476f87290c5e49dc5398cd1163620a441787d10f461ad4175862890d307dc40d842f0aaa074c40c81b91b9e1dc43b585a10b46332c69d85390fde190c7968e0d0e961ca46a346438b4a168c26994270c85206e428855503a620640dc8dcf09c6208ca9b95711c611fbe0fb842f0aaa074c40c81b91b9e54dcab8864883ef21441ed85a10b461fbc40d85630aba336c19781f7180a21442718868903721443f784e307b6373c2d0881b07b2339c19781f710d2304240dc7ef0aae21441ed8dcf0b46206c19781f710a2138c6e785a307b2302c434c38710d2208a40dc3d919c11fbe3f788510aaa074c40c81b901820f6c6e785a10b4a219c1ec8cd1163634e4360833b065e07dc0f0928510362fea434d5371d5d219e1ec8d468fdf21442aa81d3103206e406380b507b6373c2d085a310c6332c69d832f03ee14e45fa85a50b4234d42d18d3b079a34243f78cf306f6055498d8eae90c71c9c428855503a620640dc80c107b6168c2ac86c11aa63324589833b065e07dc0f0928517e6206ea31881a90a32064ac9484b8b460f646a0481b8b42168c40d48239032208c27784ed1dd5208e70984eb1bf5206e6a28d3f0ab2353240ccdcf07b60a5c0d78127000636dc2aa84591b7a377a1edc3db1046218c2ae884b1b9e15542d081d30372032c1ec8c7887b7212c6e78127035e54e440c83db1036214240cd5391b9e06bc093882310c61574425881910a1218e4258dcf0b42168c1ea8c6e90a3000c6eb484b9046373c2d185630aae0f641ea8c729047373c2d1882307aa3172411cdcf1046212c1ea8c6490970f646e748239b9e16842ac83d518bd206e2d085a50b46319c63784b318bd20662d085a50b4635646af84b31a8d1b062d386c10aae156468f848d16351b062d185a70d82123469446c19626158c59146b99d823a3c0d783231c05192671485391c61190e2d285a32a72554456793f28c0b0c9470d45dd8bba384c6f383251bdd17766538e9b064638f229ec5e90bda38f2219cedf07f7554474443c38d8615a439a43bd821e139c25f401d96ca158466d4015803a033c00a82e111e9007600e80cf077a0b9400a8a0313f10ef600a88f487473bec077401d92be005600a801d0cd254a43cc801c848b07cc0f783812665078e8049029064a40720e1d505108e4a32094c33b20e9035e38c9126804f07cc0f783bc803b007448a8efb0c42246200ec01d019e0b941e08a1e803b3bec0b380cf05ca0b7455189ad07ae0f2c55393e51475005606782c1003a008c075802701ae04a40f18819048a168424181670bbe07cc00e81ed0b9a175400a841527d632e49ae86db03864e12122c4890489078e09481e3004d09162498a5083c712244f4412991ea035c48a8a03025224740b381e311fa0f2c1e141e383c60f0447c41e3a7ca3bec48c4129804e24040948485122104a662b802681af009c24a84871201009e01380d7025223f41fd81e3123a033c47a83c111f24f9448c946305c623b20f1c3a311e104a606782e5004d035e01380cf10460b9406782df11e1009e40d81e301ae009c06781670796280c1708968804f035c01380cf02520b744d341299096033c06b81e302520b744924129819e04a416e8995048a268a094c1e10b32033c069816707660f8c0bb855b086626544cc88dd079e) (ReplayFast.packedGroup 6 0xc400281d90eee084416b876b0d1655241c383131b9e552496081d919ae0404afa4031aa9205b419a845306260a5c01880051b9e0abc15a9593011209b46c984331b96399c1fc810f03a509b600283f30bce16ec6e78313055e0ad41368089085236bc18e8d731b061a5caf9433587f60cd43bb876b0d12108c2ae43fbaa921ddc3b5868b02da0ebe0068da703b216842d395b9095d0c762d285a31b0e54cc6d14313aa9205ac189831d083a388218ec3132a9205b4211831c866b05b4aa44313875e0cd4ab3831d08520c4a1d7ce252ace190a19ac26d1bfe0cec781431d84da36bc19d8d76862709b4775833b1bf50c3e0018dca84db373caa4800d29ee369a11cc00d1b4e1144acd41e582d655220ebc5eb29bd074e04281e900a60792044c08903a60c7c18e8f35042a386a0e9c08903a60c9c0eb8e9d1d9e00346d385032ad1075e0e981d701120c9c75b83231c360224ab88dc3006e00346d3838d1d5e17ec3a485a10b46140c2ca818f0472011c9268ea105120abc75a84e726a6398a11cc08903ef1b2c6c541d783a6049c17b800d1b4e075ca7b85dc83af074c2dd8327021a07ac3bb81d903ae096cb7396b9272a335c16a8e7d1dd617146f1855f010a0fcc01f956d1cc23c0c161823d00ae085a0ebc1d3001a369ca7b83271b5e0c9c31441d383a6075cac941e58fe258ba0ebc00d1b4e5674044829702d6181475b41d381123a740b58df681130dacaa44017801a369c28185fb0eea075c1b381ed0eee1dc40e986a32d220c3c186874900260ebc926820d04f6005c1329567058d00360fb84db011213743a583fb00aa08e432988251d02049c0fa85ed0b461694a998eaf021e525c19a877503ae08441b386a3061a0e7473183f9007a0c4c6c581e51d425624ab3882710623a943f187e100ae1ccc0fe826d0019194e26d81f70eea075c1fd805504220d9c3a585ed03ca16ec04484dd0b4a564c00194c32476370c7508eaf1d020fccac485d30d36209c7258ea889b70fec044865303ee1dd40eb83fb00aa08441b3874b047217b404484dd1caa0cbca4b87df02161f0c26d88c70d461b021fdc74b0bda022426e85550e9e092c3df8127065e209428584b507f51efe3a7874b0626564c3df833102d236ba3dfc74b0e9e092c3ba81f70ed61c2c2f6808909ba12d4a638eea8e9f0c4c0fb8d8b0e9e05a4ac9474f8e9617b404484dd03ee3a84ac488310f8a01042aa81271036142caa88e808e9707dc0eb8823052e05bc425805503ee2064411821510a20654750823f011213743ba81d704220d9c01b874f0f7e1f8cab387ef1da61d2c744485183ee212c41188190ed6372cab883ea9097208c10a881903ee1dac3ba870b1d421b1c77548239c4220661898819007e0854411481986262064411cd7b2ace1074712481999aa085414b85eb0112137420188310f8a07dc2aa82111032142caa893232ace206c20e8e8a903707dc04484dd021a04cc18c83271d6d20660fb877503ae0d9c10a85eb0112137420188310f8a0c4c3a78195032e1fbc40c810d0266107418c8d8b2ace3a9240cce852ae236fa3f7c5fb03ee1dd40eb836703da02243bb85a503a6169c351830f061a004c00d820f0826184c2f1827b261614c43e7474f8262042c086810f09b64384749474b868a18ca189c1f706261b2e2148ea086271b2cac9874b042a1d3c3f7881906620c4a40cc6cb2b261d3c31447ef81de1c04314474f8a0e02223a5c1f701121dac3ba85070e151b2e0eb806f03ee049c0b7401d803a159c2ac8b62806300c401f80351aed00c66fd80311b251b06721810b061e231a35cc29529e10cd635c83351be60ca46fb4335865e0cd474e46b99c36379c1958e1c8d6b003c1164281aac611220fbc16d03ee08446f4800483ef05b40fb82810c8735ec189c4291c4107de35a85ed03ee015411c8281011213742d285a709f21c240b683130d723b7c3218d93021e1a8c21194971da60cd420884131d76171400d95e30da91ae62f68055047216ec04484dd0b4a169c20e95890852209c6cb8d870fc6104c35180510036236235ac1f70112194e28395928c9b156459e46498d023b9a321ce2106263a222f2ced72aba399a29ec6c90b82495225ad58919ca25b20fbc2810a7a35b404485550c8607dc11e84b51c4236dc00181271162142caa88e18896b12d43248dca896b022426e9589008220c43f084b503fa0a7c6ef41f7aa8635b411e82810c8615543b8876b0e9607dc71c86810e5230540b6826083ef35b432181f7047a16842d384af0186030407f82611ca20a7c229c5e51b5507de2aa85a10b4e114caae81f716221a1c06180c118e2193471c828b1cf119363b587710aaa1d2c2d085a3053e1ca46f5864c8c930a74324464d8aaa1dc43b5874b1c721a043948b8e8c93022426e80030072065425a833b0fbe194c3dc958c8c8714f471e8eeb048e022426e958910621f842d9829f1e7118a62148eea85030e1c14045e588523b9a2aec1d90b42169c0838b111b3d155e3108625168514e62f5803f08050f6eaf3927685030f6c0b6828087b715542d185a728650a060ec85a10b4e550c06384af162207deacd8eda818f030c08040898aaa1dc40fb8281011217ec063933d0411031e1c380c681130a04063816d00aa08442ab82610111031e14080550422)) (q (ReplayFast.packedGroup 6 0x44ba3dfcf77084a10ac7b943a983a61efc1d447cd83a6416c151904e8ec71dac82a429d80c245dc2a3429ba016074e14f829b053a40b43b1807703a6500c14d829f051645d414e902d011e0a243e691dd083a10a48f18fcf226a4d14a1582d702f606ee22881ba8f9b479c346842108562c448f18fcf0a521a720e9c29b053e0a7481681d30ec74774212842923ce03fc7e743e98086017c1f441d3853e0a6c145917500ee0b2414e902d011e059c14491dd083a10a48f18fcf00d64f34021942b0ec6226a033c08f03a6019c0ed47c388523f12243c48723d106ee0218407026e06ea146c30f0bc501de03b828d0f860a8cac747c380ee0a34153cf710852442a146c07720160a243e1828d054643ac14195df1b76173c74b82a701fe084c89795ab084244aa3e1c07720160a2488b829121ba0a0caef8dbb0b9e3a5c15380ff04264444ad5842122191efe14682a321d50d3e2148f7080ef0a7c14d8077103e0d3c07f8fcf08bf10a48ee434f903e0a7c145829b051245d4aef8e97054f4d24ae24077853e0a6c8f3807708563f3a03bc29b053e207c14592d708be4efc968917523ce0fb43b482890506084c6dd8795069e03e403b81db298a2fa4153445fa6921a34ae2434f853e0a6c14481490f7e4efc07c83ed0ed211fc3e18283069e47948f391e321aa117c3438bec8f870a7c145829b22e91efe9df95c48f53141c36b44b589da12d21a7c04300be36ec04785cf069e09fa3cec16300610d3e0b3802b045e060c181834e8ef31d8c0184777822e00aa3bac1770e2629f23a6d303298107e62eb830c80b301640fc46638cc6118a265c4cb0e991dc60c4854e8c8b191459a476b865e0ccc898474f85760e8415f44cb89961224629474d95aa2b723a5c5f7007a54c235ccb9b173e06c45c9462b8512401435c93068983170431584c10a6e1122399c0392a15005e1558016838318bc0e046e780421f32365c79927451b06a5e86b9a8ea556a243c33b21310a9e35c8487054d1ae6662849119851aa631c8448888b31b462c8c2718f206c46224017810e005a04ec189088a0272352c6a5065e0c5c83e46a5a1160c8c8ca464597562f045e68645178d1a7e08295650d130494379467f830e194e0c1802a8c932b04244849317d5191642793bc8c870534018462986f60992302c0e301b212ba2f2c14f02fa226c0b7807d0ec5177606e8030890b12142488487158a21545f54485981a2b1c242885517d916ee1ce92868b4f022400195a48b4b019c03180308b470ac4aa945a189fe54d22aec6970779136e26d855d218613ac852455d89be138485544dba182431225cc0970061114e38a83bf1aad10ce0bf83cd036d10c6165904880d3053417d80dd272e00c404b811f0e2d000e001806887f7000c3ec434b80060d2a1fcc0032d3d0fa6001864487b3000c1f443af80064d721c6c00318c50cd600192e682fb000c0be431d8006409a189c0030d490c3e001869e852f000c9bf426d8006446a11cc00327050856001923483ef000ca6c415b8006056a0f2c0032881076e00186e683b3000ca2141d780061aa20e9c0031fe504be00193188227000c46840a98006044a044c0030ef100c600181da801b05d438a8a7c800b000c0348414800707942d385a5006254b40018005001a369c3b587752b2600fc20e8089266e05b4385838d1dee139c08794e903ad022600185a70b4a00c4a96841d03ca564c002800d1b4e137428184f71e06074c77b4055892e2faa00bd29100725272001c03100063bac0b68ea1000a1dac3ba94c88007000c6e580312ace3b4c11c84211db5000e0068da70a0601540018037002d015604380850bc9005e0068da7071a3b7c08780312ace3b4c02a805702da3a8411f81e704220fe43ce87a90fae1fa42bb86331c420d142fd8e890d46005c36c4031811200c41b593231b26049c001959b047235ca044c00d1b4e02242288429042a3b6a044c089024e10a4187408980620dac99140318112190c018842903b100c60fb8f3503b200c46e58ee70066001494882ab0fbe1f0c3dc826d031e02a4005812e84db001494887df0f8600cc0068da70b42168c13687270b2a137427b94cf1dbd09b600292910fb622842f986b92752399c317955d1dad07666c981d9006235cc002826d27b220c43f0829d2a0107660fb816b1aed00c60068da703b200c42288d9e84db00346d384f109ce36bc1c68da2806307640188239801a11446d341d989061ddc3b585a10b4e07643488b10842b10ac6c941d989061fb2044c089052e4c8a044c0890eee1dacacd868b075d04ce15783ec811302240ec877704aa0b5c6b680050ed608543458649190e0b0c73382b11b76171c9714089811204cc10acd931b9600143bb81d90ed60404345864901e22bf2044c133001a369c3bb87710ed6169c0258cd729123b9c75d8d930e9a3bac3958451089e1a2476d8ed70cfe30540448d30826708e4099413585624b92099c215026610a46b985eb007e00140068da70b42168c136810f09ce075c41887c5026a063c0c985951b1e1c9c3a488af1b5d09b66d184b9083a365a099c133085235ca099c4dd04da20c43e2813284db10a49788daa8267085426e826d021e00fc002813284db00346d384f707b1074e08783da8113090422f8430806310a476d4005866a) (q (ReplayFast.packedGroup 6 0xea470a808100864012149c01d02fa01a414486731df601741d482d301023854021866d052519ce9cb95b702c2017433992b31c210a3e22f828f0fd905f60349367003a0a243a982d305a201743398f79256605f462d475380d24d9c8bb82ca854b019c14490051b8e214213ec351011105f610482070b8a0514007822d05a501a600e82c1019e0a240be81491df6017474b827d05d20df417d8069260e4bec1f78767261a0b243218753012e047c3c98043008e215213ec17d05123bec02e83a9003a052413e80810086011c152427d85123bec02e817d003a019c06e807b04fa0b5c98e85cf050a0fc604b879c875300641d4419fa21243bc193904c82fb0b04067806705123bec02e819f05d20df42bc814d285e0fbc0be8898833f067c95482891df6017474b801d07e2207c10382092482003c2e2940308290fc600e80670512195492094032bd6215400185290825067e1448efb00ba3a5c00e82c1019e019c047886319ae371c1f8819f0ca20eac32d9615079a4b4c2e785d7298a05bc018830d2d2e03a47bc419f90c600741448efb00ba019c0478dc719ae067c00788252482500c16b86f507ca331a431c01d05123bec02e80dd05ae49049f88824903f22bc3f6c7ed08523d221a6c00308250a9660e82a5053e0d3232ac81f0ca9213e883884f2121207e45784231e9a0a7c807481b81fe20922fcc517060d12d62fc84b48ff3077c0ee8ac4869b0d3480647eda05e108c7a3401d940600723add5b50522437a373c81b2461179627684da898f136c278932e8753003c3f643898dca0dbca8d434d883a403a0edc1e10ff21d6ca9141d396362bdc58c8b0327ca2c2200ec289069a00740ed81d30712518c132805d043a0b54663828900ba0ea416a43e9a2e60a448eb43a981c20b0406786ec8597117c148854683b7011c12b82d3028a49320e9c01d069a0a249f7838904ca0874a3192fb05124d9c16080cf00ce017416a81d101c20fbc3b387650f1e0f741d892ab22ee331c37495bc82c3574c9cb401d869a019c144801d079a058402382570dcd0586144834d003a518c03383cd103e4c1c02e82c1019e4aa40b092fb04ca087416485e507524f3443141618512019c1a6801d079a207c954946325a60954a0195eb0dce3084008804d050a06e42e794c5082a151c152858f03a6225a00ec34d05120e1c97d801d2806099402383e9249a037407285c50bf6518c20a84af162205a48e490ad0d8e0d4a00ec38725f60a241a6806704ae087c10e81db169e0b2c35893bb25963bec993816f2b2a1dec3c792e12bf2058497484c7111a151c152888f003a0c647a08429203d007603383b301de007444a8b6728a23372165c289069a0e1c12b821d03b62d3c10f82cb1df605bcafc8877115f0a942a34877911a223c44b833310ee03ba165c289069a0b24033804d115d076e16582c90582033c95481db009653ec3aa48afa59609f444cc78f07b9225e81e9037083e3d3a44ac2eb0c8e2c02447cf3b08523ff243bc701111e0a9443b84291fe9223e81b84291e9d2236b0582a52bb9222627c87d28dcf0b04067924d0b8e0514373828490ff14fcaad481f903e4bb21f4c04704ae0fa492648778e02483a438c4e709e2410a436c1d9261d21a67fe900109ca3ffa3a3c74701111fae2c68458836b06d432846f9a87e556a1c4c2550712017416946f587f6105234ec69d085210747ae469d9eb6108c84f43518df21bd42f1434d8582033c0338289069a0e1c12f826725f6087c10e83510fd64bec42a90050582033c0338289259601f43c7827d07ba4c1c2f2869d0ea509f616080cf04fa0e84433c65b00611fae02196150fd64b2a431c753095d21562578b112b2d00765b28ce715f6336c0ee877d003a1dd2428cad118650d4607482c9095e2c441a846398c720222427c323232d212e2149384904b3dd414f854690470e1c133481f8b8e3c9240dc4f109de482a40cd101083a440a3f8d039083a40c2251d3850852128a149d367162212bc14947d9824a101a0e9c1d30fb22c641758d488fb31f641758f1719991f669b98af683a759b40e98b2f05d635aa0e9c6bf2cda33ac1758b0080cf019c144934925f2074a151c35f0475074e151806705124d2497281d287d3051416b42a3a692019c14492f900ce0a249a492e505460a843ec41d387d2074a3f7c49d08291f66ad490348f9b033400c926308291f0e04980ea8e3f476c212841d23c1197632c948c8a8f47e47ed841d1fc9117e7cc841d08523e6a1f4c45f054a40aa1ddc15f006108ee11d87c323b10ea692c91771fa90d3e5f18bb7168230341dd8c14854f56b40db429b8e3e49320e9cfcf054a3d120ddc0310cba09b203bc1830061019e144807703a60a6c1d4808f0fb20a9c03383e90546442ca01834f083a06ec886913505ad0fa6144807703a60a6c1d4808f0fb20a9c033958f2b6a06ec0308546837707440dd942a80cf0a2414d87d907520a9c0e9807702ce0b2416580670f9a1fbc88b910b007e0fa47b8841f221a0da48cf91772226443c22e84e71172209c419956b22291fbe15181d305120a6c1d482a700ee0b2c164816707d2563a153c7d90536074c07f87ef05460a9a3f7c29b0fb203fc0e9958e8fdb006c3c947d98fb2074c3f682a3084a442a3f6c42522451f660e991110546) (ReplayFast.packedGroup 6 0x15ec22d466b8d4619aa3a3c24704a23dc23a0c2bb0e760a1a2f2c4e30bca482239dc2bb073a0afa1b1c3630ec11c96a8593c725191bde29f924e8dcf059c379469f84a23ec2349cbd318222f1c60793e517c1068e0d18f8485e70b0c17944cf8616133c1864691995e322c6568c8527ca3242263d32f098e4d1c26d468b81fa00c2339c05f17961692055c799015519ae3508124845319ac114466f8b4a08aa336c39f07b902ae00e80ab0d2119760ec84d88307060c38b46578c864ac499946558c86026438b4653940256fa314d48d140251b42084077808601dc015460b8cfe1e722ecd4591675158eb2a869e8a8b15942b18b4489a300fc7fb43e98dee184a1edc4d10d250ec627686e6875f45e421584251f650e962e285d10da50e86224854508b50c0e04c818908910bd690b841d24050bbe7a18f6f05563efa16fc2ab23890b765e28bbd17562f1c0d88bc085b71d8c3b58331217d0a4618e8dc682fb0d4483241458aea4d9205ec4f107b502c66638100815b2f8438a8c1080d302f4058875480cf39d42b38559170100760338289028a01a400e8043015a585411c40ad828a05b40a2801d00d2182c0be80ad01f20a24021806711f60f74058871700ef196c03b40ad81f2010c38180ad10cd0076034801d05120a44afa82a58f320a7e77d805d0d150a461448069003a4e7477d805d0522401407681450292019c0b6829f15b64bec07e824f090a565a14fc1630f3a0e841c64291828a01a414492f8851746fc380920480d3280c034427fa53249320ddc16d04bd01a677d8145003a0a2413f807f0cae0e1c96587670f1e06ec03482572a3e0b7417a957d06de1af42fd962280d30e1c0a2801d00ce0a24802825f02c60e3417483a100d200c213fc145003a019c144804300fe195c13f838725961d9c3c781bb05ea1af4145836f05ba547c0a6855f063a0a9419782910dae14949e6875a85230a4489c428b80ce0a2413f83e92ae20a7c8b8828b220d0a7e14f962884ff194404783cd04fd0a4614f829121b61c04876417d819e0b7c16d8978828b05f4181801500ce0a2417783a50f221e8434581450cd24bb4926800f082a207a177c17d0d1a0c0c00a801d00ce0a241d287910f421a2c33483af200a316cad2800f0032585417787cc875f00740be868d0512577c6518655003256921d2c28902fa017474b437ba4fe4f321a7c44324b10c0e9ce817c85bb575c16e41bbac360bac16f8af282fb00740338289037657140be83cd06060e942bc82fb275e1724ac2417d803a06ecae296c702f90bd6b1e960682fb00740dd95c5002a05f4033828907ba0c0c1bd83a504ca08841bd92fb0af24b2c17d804d022e1d9c1cf802b05ea190c302845a860700740dd95c502fa0c0c13294b7103d0c0e0dd801d070e571216ecb0705ba323214dc30f25d106ee0be801d00ce0a2408495d92b5a127c14d83cd071a06ec1d79004837700740be95d90512019c14d83cd071a042424f81bb0c5245dc14741bb8512518c02e801d02fa5764033829b079a0e349698109093e04040dd828f296e3de413285c50b9e174430683e5275e02240c08724853705f4084849f2b5a576400e806705120a6c18183af0bb20d3a1d7c17d05120ec21a7c17d0212127c14d828900ce0f74181810101b2036c8028655075e0e74a2e8412860705f408095d900ce0a241bd83a5060601342bc429b82fa0424254849f2b5a0a241a7829b076308242e28005103d0a6eb63817d021212a41a7810101b656b400e806705120f741c383ef04ca1d9411780690b8a174414d83b0869f05f408080db0212120caec801d00ce0a240dd822723a20d3c2ecc3cf071a40121a7c741069e0daca2a874717aa0dbc609434f8e823bec03383b30e8e30345a08c13182a077c2b38c3a83770404ad6828904c201a4802417d82fa019c0dd81af0af106ee144817d00ce00740dd95c5074a012cb0a837b04ca1944b6b834f11f60f721a7c3ef0eca0c7446983b0837705f400e8067051202c406080bd069e07b4972873b06f6502c314822306061e3c11081bb0ca60f721a7c0c1051205f4959805d013e007403383a50bb203ec24f8451089a12a440d91770726474439d834f00621e3c1e792ef05f517660be80bd0182019c144965b020e0df418143af803a0a24a878df518b50c0e1f787670f1e0d8c1b283dd06061bca1d2c37b04cd0d3e3a0806707660a241ee93a1069e30345a08c131c8a301a1a7c2df0e8e12445da42ef8006105c075866e8597000c20b417d82fa0074033828925ca4bb42e38dbb070e0994a5b82ca852f0e1c132417d803a05f441195c482fb05f403383cf1046007414480b1017a19b413f91d10e82209433980fb093e0bbc1c9865d1df61e3c1f78067079e0a2402e83f902d6212c39f83af052d05f6411809f003a019c1d980b1018202f433691d1104a19cc24180fb0952127c1c9865d02fa05c41d2834f05be2ccc5da85d917750e961c9865d003a019c1d2818b1df61d0403383b3051201741d782970ef6592c3a3c2df17722ccc5da936f17751d065d582df17910ebe28d852501120ebc1f2816e8ce7209400e82890f7e572414585cf1b763e72336c823003a280441242ef85de0a7c7b542938e821d1a0bec0fb006101a6b3885cf04d9007600e806902fa0a4c33592bb271a)))) (q (q (ReplayFast.packedGroup 6 0x3741be822723a226122a4cc2d186230a47718c18850302642a48280931359ec4c3c24f048e067a390c3dd019e060a305c0cf0c150a16a3a9307050a1c842a541f98e7607e43a04985803a56ca4a9cbb517fa2f4c7718bea8ae706542b9418796a2254a0c1c1870305260e5f18baf05ca2afa4bdd1df23360c9c84a4979809608324bbc251047a3e324bac01d185d25ce570801d280231ea4b8cc4918ed25be65b8cc119a525ae65d8cc119b125a6ae88f6092cf2e645d48b9727ca2e9a4b2c6bf1ad1258e5b68cfd19de1f2468149618b3216742cf8d2292bb091c884495b8ee60b5247fc54511fe3042309c7670c25056e0ad86e88f870b243e14007847a001a1edc2af27b906160c283da9287018c4a14959879a4c22489c671122514262848bb08f831e843e0477783e61dda3bac015273a25e21f8c5610ee9024e04983f092a731e4637856116a523be4778b89172215645c14951803a309c57182e518f909be04294a125ee09ba477c8ef0ace156c6b1494f803a2d1c1728b54929b0074ae78c34923324645f383b71689252e7e08fb309ca3eea4a4c04d03ed251608d830a92870b24113475b9f3e1d6c18547e58026540c2e887e4921f243c2f592c492830784942493f83a211fc181493d81c611fa49dc93b15fa124c671493b892a124457d47bd83121ef21a6d2cd069924e637e94b6926f10747d4493590c62eec60a82e5159518a6a2e862892672af455f93e51595246e7f6842512351bf69b386fc8ceb5a2407280e908250c2633a830905a124c685184291ebd1bf637e91770b8a58aa497d51d05a501b6036802a888f111c5a1492d9fba03c481b4929964e24a457d476396722cec5a28763167d15162a285d885a3101c1684807900e0edca2748ef91de35a2493c2ed124d24ae11e82511f21219e4338bd492532ca458293e51615249e5ae82e11681249617682e11955248e12882471ee521a67b080f110d1248607890148dfb4d9c8bb86750dfa0b423ecc2d103a207543ec41b783a206da3b7c2d30cea0b443b9876f080e045ca9f491f8de6040248ec4291ef524661e28918923710ac7ee491987722ce248bc49309222b1a3fdc58f280904be097808881c7038c3fd491581b2036c37446138ed2184a489c40d07d119de0d48030825f04bc33b491196f21254559490f8bd64b1a293c5270825243618993169217513460a45d98bb22fd2484c1930aad201e5c583b916dd121e01d9010866f121c19b913106724152059c0b3100d241e19989059fce10a421191fa92032ddc0518b148417004c010956f04151ef63de855290e359f45e180ee90d321a44389033206d23fe2b48b3e91fb022c1dd48f981e25a1a471c03f006a3d62036c65b00d90d461a8930c818b49f42de40b3818a02cc3aa44b9812612e2470c0132b95237e22d88df08ad0dc647188e101de0dc461448f782be071e18e93e88337071c214819a881f1cfc1a54157979a2efc5e3895d12c2198459a40e782ae039a014c1e10051039e073840e838f071c7d948f580765392479c03b11e318c4a7248ef8ac23572476c03500823dba331c0ef17822eac5e38abb0f0a198a326c5670c9923ae7e0833b1ead23a6474833106363db2474cfaf062e3dea473c27b0bc523965e38bcd166a4a6c5df48df887e16521bcc01b11bd02e61bc80b903fd18368bb860c85d70bac56448e3974e2e5c1b78b9491c30dcc1b68c428cc3198438e436786a20d9a306d5170822523430683668fdf4e74aaa87ee91bf00640c685a491bb00d401f8f569027191c3bf881291b73ef43948fbe91b346a420e91a291ab163422d4337866e50c2243c4872221234e82b911e8bcb171498e4201807a08020d6c1ad0061033e00e80ce89b717149ad40cf819e255417189ac898f131c26d84ef0bc9212e42595b691a34e84943411b823e046c01848cf855e0f9a385c7890e15232615d82bf07a652f231cc6a30db50a0e14183cb297918d631a8638837b0f540de48c7832a506a462cabb1792125c5e348bf8b8e4e5245ecbf517ee125c561488d85122232354c6a928d6085226ac53f09a91d36318874c916722cc45acbc915760b945d548b391660b841768c8691672bf41718ae491631cec18848af8e76555a01ec041007922ae8e3943e913313c4a754897a6ce4c1caf0448589061212268c03b09a100f601c803d1ff9225603095a4911f556c22c488d8506401243fc45710fe116a0a2c14508b50cf65ef8bdb067a2eba43bcba117cd155e2ab8b8d0c4e2d02247c851091d219e1728bac90c7218c17182ed15e5218e59682e1196521565a18c0f182e4a6c5f2485190a20b8c1768af090a332c41708b2a891f5bbc6094055ac3e53ccb0f848f00a9212e02f931f01ba2352412c35106c5207e4559253295d019e2d48066903715a49a043e187720f821e1c3c5078518ee00e863a8f63059c3d842f1803a0bc20dac2b303691f062e387c08fe700ecabd47e7803a529233ac7a10ce91f361588b4e8e3b077c97545518e3a15423d0cbd700291e4e1ce85c9055e171c78e8284842f079c10b46b7878a1ada1ffc6bd07fd0a8600e87e6814f0a8405347918efa5b623b5c2ab25e50fde1fb87f28ec70ee4a06473983e61ce23b0c4f9294d056e049809702b51d6e009823885b70b6ca4043a18742115a3a9c4570892) (ReplayFast.packedGroup 6 0x514caca804d123d01d607d833d018e030c24f802d095214d40138017029e035403a807b01fa4c7c86581ed24e64e5434587310b8e1654181845881ab0cf4063802d0a6a053ca2981012b2a013492592c90b8a0fbc7bc82e6804f053c01692a901ba1e84398829d0416212c13a871703b2147c3b3876d0ee6044cb724017805a12a429a814f018e0cf400b80fd01aa0d0c32980270e62082a06ac01701fa05a401684a90a6a053c07d80c3018e0cf406a866524e61cc42ca40d589524e74241927307ce1a2c36b83cb1f3e1a4c2a2967b057259f486283192369005e01684a90a6a03ec061833d018e56b4080959501b2036c00b810724fe19bc3bb85cf009a1d0200bc0fb018600b425480c72b2a56b429a849f067a120c07680d5089649cc1f783e7254a16543b285530232145ca9587ed1eea151c1a680170c89035619e80fb0186040406d8227005a12a40639595024e14d424f8483273a49cc1f783e70ef61b5c1d983cb099e1a4c2a2967b0ec659f41fe91d522b246d40ba8345179d031e1c580c701f600b493986d6818f00b40b680fb0186042424180d5018e05ac1b5833d273a08b41b0927306fa0fb4b3d82b90eca0eb495584c700d216521b0c36b067a03ec9ce837d24e60f2c15c967a850718c414140c783a205b406380fa867b518c19e80df01ba036c06c81d501f601fc016838702de035429a8267009a1ddc925927f04ca08bc8bb860f2b790cf6aa080fa845b5824b22416180fe01ec0f7822d01ba1bcc6fa931f186e0582116c07f03de01d43988361045a49042e8860f067a147a1b0c07f03de00b493f820b023619543fa433d805a1cc432e40fb9df603ec9ce807f0361082e9c8927e81f73bec00e939d193a0e1c13280fb0a524f347ea84a901f70e1c132820b04ce012c01685352b2a053c18e80fb256a2f2c3398777067a4b8a07dc20b070e099c025802d2b2a03ec0fb420b9df60074105939d1939082e08484a90202037406d80d92bb256b4105838702de208c02693af04ca1ddc19ec5c524fe09b218ad66d2b5e30e2105c02d0a6904f60f7806b0055041ea8b83850a6903e62e29652817f1a74195823a80d31c8c034407798ea188463b4069a7b651d202cd68101dd00b602c802d00d201d409e807b017e0f543d8406980b201fc9ce80cf00b201d4016813d00f6203a02cc059018200b202cc02d2b5a3d92016c02d00d2053418e810700ea01ec03f80f901fe01640f6802b00ee046c105816d06ca256c0b0420b8562082a02cc10702da01a4292831502d214bc01680ff01f201fc03d8075029a0c741a184dd273a03b41da91c9003a090c013802b0216046c1b28773090a42b43528058820f00b40618107273a033c19e8139027e01a4379864306fa0bec47d866d07cd0d761be9333261a1d9c353865707d50cf62bc8068820f01a40a6802d063a0e0490682450dd208841324069820e0f9c0b6802d018601a216cc5eb0bce17a490742838bde538a119c96717290876367963680d301a40b5810707cd077e1c392e48307007407786211869041e0c18169005a030c2988107273a06c2083c02d030604fc0af831d0a0e141429781df0a4a04e411988fb04ca1bcc37493cd0776041c10e8f9f0906127c48285470336007422285490e520c6c7d584292349060e01680c303be00b40c188fb00fe03e403d8075273a182c1ee4183805a030c034c1df005a0b640ef852f198e14940168283020e514c2418069093e1e840c142d983da01a2141c1df005a08cc03441df805a030c9ce8387071606c600e8c9c830700744a986b9172d02c630985e2805b02c401683e682c30d841b2860f21a5056e35282d88163056c05881630bba01fc0b0879d0d164b3406c954b0ea60a0c2e396fe82c302c403f807b00ea056c016939d0a62058c3ce85dd0d164b3406c88fb07de1d9c3b2816101b20f0498686f32a1e0e441ee4161844e115c3a985c7272a432c44695b28163058401680b1027e04e414792a90a0a116414182ba82c3571c0b0802d02b6060c09f81392b221414925845907761bcca29862b12a9060e01680b082c300b466f8101046624520adc52f02b656b403f92f92aca120c9ca85c925620abc2e381ed030601ec03a802d273a127c18187eb1df60fbc0b082fb0ef614940d8967b05720dcc1b6896283631a4c16e844703be0cf43e48bf117b22eec0d88c0282b756b403f807503a2073c016939d2aca3bec47d849f0992199415d874f0e6209a40ad80972ab61c5c22c85250a06046ca9682fb13121a4c1ad8bcd166a0d745df44c980fe4e74390434d83363dd41988904805b05b401642b98aae0ae431286271ad634543e48d6485731a4c48587c925ba2f92016c02d027204fc1c58387123e0ae44bf86210ee90a3e0f6891e84c309840f7891e805b05942988525273a00b41c395ad069a1fb411d89090d39049600e828e805b0594292812501da00b414482af2b5a0d34147c45f0fda1a742a380370c6207e6a6087bb114e1f9a016c1650a4a049407681f907ba56b41c392a9071e0d3410393dd005a0a3c22f87ed0e9a151a0fcc125070e082410393df0b8e00441f281010b96037c22487ea824b26149548165009e0df40808ef32b5a199415d891f01b213240fc8124899313dc264888e8503048414049858a624e741c3810101b6)) (q (ReplayFast.packedGroup 6 0x17ac88e413195f2330457a411b8a8a5412055c67108f21844109847d023602ac098838704bd04c62e2957d052e02aa08dc67124b2075423c840d042611f4098811b0d1a17142e785d50c2205248e881bb080a3bec247833707da0f5c1e58935130622cc9f2837d07e90cde1be848f07ea1b943cd888b0f1e24d41f2836b0ba2171445986d52bda05ac45d833710d612446608bfe83770d9c34683f507de0f9ca1a8795079624d4247898327ca22ca098c67108f20e1c308825f26920ad422b411b8b8a25e422b40ab815657d207dc00b026101d603a90bf084a42aa03ac0750a6101de155890280eb01d4800835f00ea400407f8043002a06ec22890c500ee417485580fb216601840b1831d0056154c23781d90236430c2e981f880eb01dc82e90ab218e17c42a490c50aae01d426390b88aaf01dc82e824b02da424a263c549218e01dc82e82ab2156240c20e84c72166145c233952c8a9316d42a4844b21711526863807720ba0aac85580410be206ec2a2950508ba12bc07686810e49086623395aa8383005c5664075810e53740e0862f055608642b080748a8b17b442488330fc2227cacf8625251906ee0dd85319ece10a4855435f889a42e20ddc545215606ec21290be837705241af81bb00ef431c03b854904b60f9c15a82af0a61154e00b84af0a5254b42a245498292151685980fb883a42aa03bd2f90a8a007412d8257002e3bec97d92cb00ee1d9c3c7951f0a92500c4a880fb0aa618844b9455398f62b7c62081e1071230d207dc01d0d0e03ea2a4c4cb095e42fa2a2ca0325f114c680086810bce007483994e7113e495ca97962f0582157c83444d188965782264c31703f112160df80ae80cf019cb0b41a582d605a424281a507d24b9400a82650b4a23f4376448587d20b7a222c2b5269110cea148d4287eb219c55e43e982d60ad41f3429d8ece1db43b9829c87830464a4d42c7858e178a1d6d4bf050d05fe0e8817f12910d462f1822384460d421c9c03b0f490e4633a943e871b05b47ea436d9f820c947d143618bea1b22124c24f0d3d034634b80d083ff0ccc05e40338bee00cc198824903fd07e68d3836103f210a420e8faf235a06ec0a44361ac6646dc0fc90fd048e17b400e91a70b661f6c450928d083a46c48d68425233e46ca19ec05f05ff010c04042df802e23da0fcc2ff05be0a2415a82af236e40848b38631067a3ebc01780f103f10cf617f82df236e0abc8b38631056a4084b6e87e72282227c2af92572db50b9e237879c85bf0b9c8cc8efb05be3ebc97c8257236e4ccc00e82cf0d023a5c6208c3506de31ea17fc3e705cf05b47d782df8852469a15cc5bf2999026604c879c838f18c4317918282bb06bc0ae81c68387241411882b91256280437e8231026a2414495917708ba246c8cf801d04a2187c3128ff51fd2070c7a742b9848e247449142a7807e00ec800429d81120d2c9f0865e851b03e42fd828c851f126caad426190f6100a119c0e30775086601c94a90201085e384943883df17242e29282815f02bc5a981ef16aa1e5c167969283df02bc5a98679002e4e6440440af8b5202bc10b8b4b043207ba10bc21721362d5210cc21716aa1e2c14f421784325b1c10b4219802e570210bc0170cf207bc5a5821727de202210bc017155e19e44a7420b904e100a0f7cb591df62d5c00b8aaf03c20e245a440af96a602bc249939d155d06060c087872c6106066068783181d058688082df2045049601e84d080af181c02b411391fe176202ed39d00ba041c565405d8e4e3a5c9ce93bf1df6426c55d8ac912660f2c02e41079d2e49cc1674081802e0202082c1af0092023c15980170199040e26f94fc820300e40fe40fd864e0bfa07dc49315bd03ae009801b0101037e02d80ea81bb145c1f440db84a208f47c140d98c4a35aa06aca010c51033e7e8842923bd030e3b386ae81831e143c38c7a815f12445aa407fa26248ac155904080af0b0c02b914e80f70fd41618057042d00b63018218802f005c06080af02d202bc03f80d525f2005c067956501865954082807b005a3a642198efb25f6036429a801d02c253e4865823281b3037c06e952d0ca60e4c28b84cf0d11033e057801701fa01fc9ce80d5019e1c0c3ce40d5802e5814061c16d015f005c0608109018602bc00b80d5026e04ec0af80d9002e00b49ce8101123e037406f90ff0b9a177c8bd86db081e1b62057c01701aa04dc09d816b0206040437980af03de07b41c990cb069a257a06cc1b30dce19da06acefb002e00b406a93272b2a16d40dc40d5802e0a9c06c8165002e00b408095ad01ba037c0dc85b507ca06042c9853508660e3406d80050a36035206dc0ed024903661ea801681ab4b7c2d340c7873a2512061c0c1002d02be147826080eb17cc9d394dc804f0fec20b40258d02482a00bc01701f6030c96a8efb004a03ec06180172caa559496680c725f60cf407d80c3002e041406c810902d201ecb2a80c7005a14d40b09517219607b40578027099a158c1f383cb099d009607d80c3002e5954ab292cd1df64e7419e90f1018e4bec00b80fb015e00b419e80c3021204140a480d90a6a009c2668024804f200c22b88c9117e112200bcefb01f60cf406380c3093e00b42548535004e053c00b8075020e183493f944903de082c09188c10e2e) (q (ReplayFast.packedGroup 6 0x11562cd85990afa13ac8724295ad5a20fcaa3428582d23642129c1691b4906d612582531af104ce27584f11c1501460288f368237007447c405188aa0144774801d0d0206d404cc2952d6501466f08051013236b2028c11b00a238ec0f684550b3e011c030808104ae397c00e86812dba39ec77484351e22119c225809b0c7a54b422483030a2e153c1428765026510d6a828295908e028208dcf01083a3ba2028c051013310a477440519b5a3ba40288de100720aac22a859f01323ccc225811b1e2102660288de101321f7c41792f102d20c2204cc0512d5d025604a809880a33ba422a8051036b113478840518086115407f81b50b3e166c2ce862f086a212442087e1106a16cc118964905fe3c04028805f0816181c72f41b588aa167c2cd859905120a54154844d1cf63b347888651035e06d4317818f1dd23ccc21a83092da513ee00b801500fa01e43bc44cf802e005423780610ef1131e33e868e833f131c0028017033e2baa263d3991766001400b8aeb05da326a0cfcc9b033e32641c3801715d6124c1f3801d183e49cc1e596051906327c64787c916b5067e1768bb28253067c0948075064607e2094c325025111d623a879c896f1e5c25385750b710c26276830889130c5c1979079083a41ea215c317065e41e20c2c02127c21b640c28448881f0cc403a440da5ae14cc65c83d70f364b2c0d843e983aa4e7a1c5c3e907161c2a1ffc917158a125460643e9859e103c2c2423d887e578211cc23303f20ce483c84291ea908ce18f832100e906a609b813b035208ca106c7cf12b907ee28b81fa8413005c11c4135846222cc42886bd10c503f600b80051165036e08581fe814f08f41278231014e05240b69145083a450a053c23123a200741ff813500760834128823d014e4bd434092f12a4e209c4788f870ffa3df4157959127be08249838f5312561e4c1c780fd1efd029e11e83ff0bd609441068135007600748e8823101b64bd434092f12a4e20c4416882b1f0e1eec45488a107d216f4495872f26d225dc7a980a708963e22106c25107fe4744127823d202608340b58f52841b13c4273892b07c63e2a09ac3ff23a208c409a8251047a083479f84f10096522449543ff84a208f47c2413584a204d4106d1d1046208f479f820d1ea504d6128801d23a208c42f5823d0a723cfc41588a1026a4bd425b8f7c87d31cac92a85bd0b82188c36243e38d42222213cc2ad24a908361f4959083df09540f7820c82b743840ad42218e72088413c43db803a4a721b3c36721290e6692b87e3000d0d9e2148f59083a425c9a4814886bf0a54a73430989d601d20e6d4bb15bd05de03c816e823b09cc18440d3a766120c9f580d305820d9c294849509120d7a069c36709064d6403293eb002e12542448911193634741f180d324d614cc6a485291a9634f42b08713023a05dc4658ccd078a4c120bbcd370f3634f40bb81dd039a051c3558cf486cf120c9f58017162e14cc3108b1886bf326c68e86752d050d065a080a3174909ee00b8b1084f309ec13c8824866f114415e430780f201f433f42dd802e12ba14fc3450632320214bc07900fa00aa138c6a109f508a628b94d08427176c83041d3863652420e1c017034906f622d8459093a556a0b2c72b0bde14f20abc9310856084a095c72b0bde18c4a78889f24ae1ff434c8270820f08ec48283390d39035e1a0833f06d64f9a052c0171c2901c600d80130101008e0118070814317c494640578f1a015a04ec3cf25b1018e03187c280e3006404e405d8462249a02cc583019606f202bc7192755001636580052136280c74b82290cd21a343cc93571df64efc33c805723a2335c1ed82a505120c1c253853509ba151c22f80590fd9015e34684a70f320a7c0028efb21364efc5018fdf00e214d426e8e970cd21e649ab82dd060e0f6c66b805d02d608a433c828907320f2c6a884470a8e1a743f6845f025603c4050863129ca068c02b8fd280e35bdc7ef816b02ca001474b86690f324d5c9df8679060e0a9414483cb0c6e151c34e845f1eea539c94f944a80b318c447a823d034500163cc800528d20a7a002d3bf000a0f2c15240058a4a3a5c0a7879926ae18dc294909b0cd23f7c267816d02d60014038805914063bec9df867907ba1b5c144964119ae0294b3e8904814b1fb42a3845f0d3a00dc2f3928b010a227c45292570f7254bc17080a480e3280c77d93bf0cf203bc083815680b349cc14f40059fbe05ac3468a031d2e19a433387991df64efc9fb80050bf2006400d818d00e2070c93980d727be1fbc8028058838703bc33c815787ba0a24313815680e33a5c33493f70032006c3338005031a10347ef836b14063bec9df909b06ce1b5c0388cd70bf901c61ee82890dae3a5c11483b3273a19e41ff896903a601c40e18297066e0d7c11e8f5287ff1b5c346848300ba1a4c08981e110d216b45fc83ff17f50d9e3468e970cd2199c00281712136280c11493bf07663bec3cc927301ae4f7c3f791d1200a0d9a206ce970cd2199c002817127ee003c84d8a0304521a34b1a879926ae4efc1d98efb1fbe4e7400a871b041a53b45d891d124e6152c3f7842f111a198c1b3cb31174e2e8ca088b9c86bf0c9c2788f9311e63eb219bcf3b1e820c9c7a742979f4e24b41938f5a842710947ad41bb8bda) (ReplayFast.packedGroup 6 0x3c9c418882d087a0da43f0887d1cee396c2b6818f0f9a38dc11b874a8417094c06d803500a217d4105446580a23be40488efc88ab014471980911c6d0c760288e0b0122383a129c12b0236015c0288dc91dca0c7477040db8256046c02b805101b637247728ee104a60c76b53844d1da9094e06d8d9102563b8402884ef2d79036e095805101b613ac129813281b7119400b812b0236036c79784551c1606947198041063911560958f2f023600fc18ec1f108a9036e232801700a211c401f80911b52010c028803f0122005420e8efd00c2058c0b6831d1d66036c015447188ca005c08d805108e20104b6181a51c1e5adc42c88791c0e20cc20e96b31bfa000c700447180a2024470781691b51119602880170256015c6ee8dd91ae213ac42c96b704c221e401f80410f3e36d470a8db906265afa22ac44d1e1502462fa8090886701442fa8403105a21f408d81f12d6e3c8c1c7cf0b00063be2130c0510bea015c6ee8dd901230984b5b408f8122023c28c4285806a00fc6ba41f1aaea5aca095c11b00ae0144228844b1bba37246e8862f2d66212442288330fc2216c413889f24ee36c409594fd2d8236d46ea84ff050207c2095c0571bba014426e84e51baa04640958db52a5607c66e2801d24a904ae02b805102d637040b480331ae1046e02b80510916128408d812b0a2a13c429d8169002e05ac28981a5089e13a425284652d6649e4019412b8a2a046c028848b0bde015c250812b094a01040f884028257015c250811b00a2122c095853b24ee07c641388332d66113c232412b80ae070c250411b80a2122c02b84a10a22046c28a96b710fa20b4a7e9277094a070c29d411b80a213ac28a405780a2015c245811b0a221ca422a85148237015c028848b0236118427b812b094a14540f8853b02320a1423284d50a2e106420f8548850b17bc2cf81a9052904ae02b8051091604ac28a81f18236118427b809f0b3616742cc84f10a7a14fc3258d32825707b402b80510916046c23084f70bde027c2cf859b0a760464140804d03e20ab4395925108ca14fc9ff84d509e6145c190812b095621fc49e943f0cd22b4c65480171ac20b945914281823254aa08dc51500764dea02bc051050217bc08d805700764dec2018295105a21f4b5b82851e0e112c79142858236015c02882810bde0a542ce8599050a0e3c2258e0109fe16d469a851702d23bb420f8d98871f00ec2f78403105a21f4b5b88310fc2209c3cf9257052a3c2c23892910b220c947638e95250e16ec1c792fd1ce50a1602882810236015c01d85ef080620b443e96b710621f84413879f052a21d414284711e150a1602882810236015c142872b007617bc20188310fc221d414a844b1c4e3afc21985b50b36166427b8d3a886716642ba857b0b06154c5bb849d093e14c458a843318bd0a1601d85ef080620c43f08875105a21f4b5b88270f3e0a14238c00308963be4719841f062636940528e56850b00ec2f78403105a21f4b5b82950b36166478584f70b6a34ec2c08d4680af11c402882811daa13842388ed502360a04028859f0b3a0a1477087292d6e21f445194db1cca153c1478057087e34942628d1e8a9f153c21f85538b3e16644b084c51a35153e2cd859d0b3234ec2a0c5251a9d0a16238828489c33b7442c854088e3014414085ef0b3e18bca82884910661eec3f0889f08e2387c155873329ba0bb4327447182360144140859f2a0a211443e96b71dc210bc04f859b0b3211c43f5858f0af6161c6af8b7f1a4e1cac24e849f1d72356c2988b1f18de0abc9b38ca488e3167c2cd84710aea126c68c44718b3e166c2cc8d1b1a76127424f85811a862c546a386470e56317c75c8433855e0b2e9b38432850b112c76a41a9aa0a21243f085ef05565b2208dc051050217bc270811b0352167c22582cb1da906a6270811b0b6a0a1426e8051050217bc2cf803b26f613c4238854f0aa6112c0d482cb1c01154e77a8e07083e05a46d0454f8b3e112c28b846f0a3a3c1c703867724a20aac4a48e2e88e3166c2ce85991ab216046a743138b3e16749cd41a989c2046c2da828509ba01440b481a90b6a16742cc854e83530c4c23684710351153e2a7852b0f1235622a7c5990a9e16044b28ce68a9f166c2cc889c8353046400b801503520504026816b0b3616641dd8543069a336a142c59f0b3616642cb8d2c82370a1402882811dc204cc01d937b1e46094c01d859f083e3be4001811b1e15138614280510502027c2708ee1026600ec9bd8f231dc211640018ef902d2107c6d244e189c20142298c64701462c92270c4e10a5659b2270c5b50d865b2a142c05109d613842778edd0aaa027c1428ed100061162142cdf908460a12165c01d24a10a0677280510bea153c77e85531e4e145c0018f0d052a14c426e84eb1c1e4c5c79785a10ba2150c16540038a2e119c20982810005154e02885f509ca0a54b608f0d10b6112c416857d1e5d153e01d80510bea153c79384e529fe5b022a7c41f1b5201442fa854f1e5e16d427b855309e25b322a9c59b0b320a5469d853f1e19153e028859b0b3215f4275882d10fa15b40ca96cc8a83112c77045199cca10f476a43138a0a0c4c48693210a321504044454b884636422a4c1690a25151641681952da114f625084650a2a17d4298c4f10529))))) (q (q (q (ReplayFast.packedGroup 6 0x112c01780350b3e16640bf8961033a005c58784af014619e421a8517083a3bb20bfc02f025a100406a80330d4216042bd80910896075c00e81c502fd075eb488032838b150c0a98091005e00d410087d710665ab408d84291dda0b9c6cc417f806a00bc2cf8e271c6e1a0421a4159805e00d40ca81d681ab09049ce867902f6054c048802f006a167c2cd859d0b3212745b98b0f014605fc06a815925e223d441385c110ae12ec70381951e45056606a859f0b3205ec1208091093a2dcc01a939d161e028c0bf82530cf2054c01780330d621d7c0e481c50eb20564696964f0ad2075e2738f2282b351d42cf859900661c9c2de8cc3247a227c0968ded10ae015c70340d5805e09042cf8091093a16640bd8b73006a4e7458780a318a6094c4b081530aa633dc0eb8d2d0f160f4c66192871a0e04b46f6935705f2046c2148cf11bfa35d437d815904b203520ebc59f0b3205ec5b9875f039207143ac81d68483005c120425382a600d40c981991c1505fe0a9817f006909060488459087e12ba0bfce0f032a3cba0bdc17f012212740c7802f0b3616742cc817b0896160c2c9858f1a9e356c6af8d3b0416139c11083d1083a145c77e4221806a00bc01d864701b63c1c08d96c48417054c01a802f00763804707864701b505ee22c859b012205fc2cc843f093a356c105846708d611a40a98d2b0066226c0bd96e30dde1c1c29183d90a3d06760a9802f0066383c1e884cd0452107477e417f82fe166c2cc859f1a4e054c048844b069105fe2cd85990b3e349c2c1845882a7054c22c803302fe1a841109317033a14ac95241d78d6e330a0cec1d702a6160422c417f82a611640eb815313fe08840bf8091006a00bc01d859f0b3216042c1819d16ee251c5b98b8b093a2e1c129802f080200cc0eb815313fe561c1f98f071e1a3a3402b869b0c82217430b87d0833b075c2c08555044205fc0a98127012200d401986b10ebe167c0e481c50eb21664120819d0f8e1f2c40b88cb0e6a34b4689849f07362ca413480a318f2160415d83372d221544a95424183ae160c2c0817f0b32201c65e817f03ae160c2cc8581100e0efc673422182a6207401941d782fe166c2cc859f1a4e16746a780910a56357424e96e082ff167c2cd859d03ae05fc2948d2082ff00cc297817f0d4214a498b417f82a614bc0eb81270aea27fc03295130a5205fa0ebc49b012105fe01986b10ebe167c0e481c50eb2167468b8b711a4a05fc682415382a608840198533081a1b5a0a9c153012205ac0e7c0171fbe12ba0a9c03302a610fca474153887e0244233820b0b361664546849f093a110c0b58b1f1ab60bb460282410a3e073c0a9865903ae098602682668483166c2cc86ef2dc5088628380328417166c2ce859912c210fc6a7417f877e593a0aed5870d4648ec0f985fb26d24eec026969102fe50e41c182212615024601780910a7610a42a44091806a00bc01d859b0b32122c048851109da151445c409182361064019809108c213f435085172996115a08dc41d005d009e2d88026812300d401784e72d52216c41692f1091501ce0ae96ac805f3b9404884dd02363b8401a80330b361664017887d0ada06542838df8805f00d43ee802f1c3e58940398d90805f00d42cf88452a0a3b5445185e702363b8401985fb003a1a0494585bd1cca1cbc75c82af2afa00bc6c8409182363b8401a8ee504163ae439782ad012221f445186810b79082e1308ed51dca00d4019820b0fba00bc6c8838f00e7537412596ce805f14542118ed1233e39240298241005e1ecc07880728417098476a8ee50236145401a86810416364421180f104a23b44233919f00063924029860305e60a8473282c10d81082e43e8ee502363b8401a803304163b4418e838f9c3e55fc94a82af1c925b74732431d82da3a7c300859f0b3a00e4155824b2b3e1f5c3ef879f0f7205a420588c71bf1098608d938e84a7007406d423789c65aa2105c11b1dc2145401a80331dca024475c82370432082c39f874507f508de08d84588417145401993ed0431046e77280350b3e046c76a950502bb18bc419812b913e1f9a08dc44b0a2904462cf95051066227c42487e10f7617cc15594dd0e660bb494640dbad5a499ca5640918b3616640cc872f0add00d601a8dc880af1a6c0888956806b00d46d8842902d235c201acddd1b9200fc01a84dd006622e441388572d5213e46ea4035806a373420e8dc880a320dc42196b2806b00d46b884291b9100d625080351bb216742cc8dc909da14e441388572d52375428b952d093634d201acdc9006a139c6ea84a10b6a00cc214841d1ae2373444a85170b620d2c29a40359b9200fc250844b1ba207c46ee40338236015c028812b002e036c01a80911b923b9477084ef1bf2069470f815d0fae00cc0b58e9e82bb20cc2268133ad663b52048c03501b6005c095811b00ae014427584e502663cbc6ec8f23034a38cc04887d71066107cb59838e812300cc0b58eb0806b04ac12980db006a098400b820b034a115402885f50236113420188310fc200cc0488f2f03e23c2a048c0510bea100c416887d104e20cc2cd8599012215ac7868eb30e5a10f47648e7705660572105c12b04a6036c01a8261002e046c028859b0b320c74105841f1066215c23296c1089a10cc93b8f0d1e5e) (ReplayFast.packedGroup 6 0x3f7c088411b879e528a088c40d095d036e1e780da820714bc25740db8d464b4c18883d711c1035601084490d52171c0c240ab8e6e110413e4091876a3974856408f88da1042001c003290d0236001889280e71d1439f808880af05ac0b4826680a706e469581d109f64c9a028c1cd0926125463a403f8a0e07b42fd829d02ba4da49dd81d5009a05ac1b28169007e49c40a08021057a09940e882c9045e0eb498a93ec807f05a400b81ed02d64da49dd804d026e038c15e806304c900d65ea8c1306de2f22019c681207d000e028800300e63b42001c03f000610a428a402f89f208a2001c073000600fc03780530066167401a8e1f1d3e3b84126802f1dba13e428b822906d2135c1318e4902a23a1c1a28bd0805f00fc0298e1f049a17b40018e9f011a37e401781171d0e0c5c02b94b91add00be0198df90a0e000c74f80531c3e00bc04783291a5e3ae2047c0331bf2141c0178049007e014c70f824d000601bc2cc8d6f0fae20cc42b808f00ae04f47438263032201945e3408d865e043c2719496800700fc029803300e61c2428a8e1f006a05ac7708df900063b7411b885f0fc20f6a001c03500661a8427c85170452000c269801b02424dd41d2841680e710a401fc0530066166c2cc8073007e05b42898d79006a05ac6d28d7509da53f4413882d10ae21f4088856b1b421c9c27c94ec807f01cc028802f0066166c01f8d8909d23a8c01a844d1d6205a47538df102b213b47598ead2ae65aa201fc0730bd6014c0288033007e36542898d79036a00d46d2808d0fbe20bca7e810309ba13b46d08d750d425252046c02f006625b472a8317065235d46c283471b1900fe039805300a200cc01f8419094a05a429d85770fae215c088846109f252cc28b82292a5a048423a80aa807f01cc0298051007e5ad4029805100e600fc711802f0aee1f7c417808d09da036a046c53900e500fe01780ff011600540218033006a0184226964902d200ac118810b02b2024401f808d2266389c0f88e36812300bc07f80150086382c6f28e0709be0242046c5eb0aee0cbc3eb9497106613b478596b31e5d01ce0298d911c3e02340b4816d109237e474f87e10aed014e01780332ae2014c03985151d723a7c0a9803506563b840cb808d1092007441083c91dc901ce214807281330dec49c407380a2046c04c8d950a2635f41b480731b42467c1428d7509ce035204cc11b005e026402f825705fd0266017850f1cb6113404c8e4e823700cc01785a30235026600e86810131046e017801d023612ac73b844d0d020264735411b803a00bc2cd82c30236122c226881f1e19046e00e85eb07321a044294053806600bc02596e72912393411885a300a6046c6be8d811b521fdc34082f080a705ec01780330b46012c72685fb2ae2166c2ce813309ba10a41f187d3042e1a5476e810f0986217c3d7880100a6390471f8e47063e527a029c02f0066168c02594890462014c301953d1cc904ce099817b8852054e0398df8826710a401780330b46012c7268e491cca0f8c5908edd0fd22174b54411b805e00cc0258e4d0b4635f46c083991b510236046851481b7114477c40d59b3207c46d4409180a200bc2cf859b0b3a1134a7e88271066215c25e800b021610dc01580611dd901ce0e1802e80a30354039802f01b603fc048841d1daa01441898e4902da3a7c70a8e1f02d237e42bb87d71066023206dc41d0a95035620e8ee4812300bc2268072811b00bc22681331dc9022e045808d0f3901ce20e8514806b1144017c0d50122112c06d8035005e166c2cc817b023601cc0ca856d10f221f442b882d046e4bc406a80911dfa000c793407382a600bc6fe8073085235d20bdc0db005e05ec039841d1df101ce04880730b6e0354019846700c25694a9692990a4e1bd418785210bfe1c64369417b9b4a10a401740db805e036c27684e71e4605ec08d8ef881b7054c0178e0b09be381c06d817b81aa000c04840d581aa11620acc5172a5a11bc0fd411189ce5aa206ac0910b6a01ce0a98091005e00d4019859f0b3616640bd80731a4e2dfc06a840109ba127c58f80a302220564aac85950e4e05fc0c98e0124a2383a0bfc59f1d92494475f415988b20446039859b0b3200bc06a84dd02f62dfc2cf8d27012200d4019846b08ce112c088819502b23be435084d9083e04843ce8da4822301cc2cd8599005e02440a9859f1a4e119c20e8dfc81ab166c2cc807301aa34ea06dc11b1bf90356039859b0b3216742a04073812200d401986b10ebe167c0e487590b3203542aa844b0af6160408889ff01b601cc68d8d4702fe342424f849d03262c5439a88c3102e0e6c13482ca80e70354048844b02a600d40ce8e0100e6383a0cec0db01aa1604019859d0b3204b4952852b19a5036e08880d50b0215ec048844b02f600d4017803b0b3e16742cc8b7d16e62ddc5c5819d093a2e1c323820b01b6139c783411181aa16042bd8091089605ec2cf859d0b3212c40888b7d16e62ddc5c5819d093a08845c3411180661a8406a857b0122112c0bd8035005e16640888553093e127458a89011a860bb4481817f032607142f58294838b00cc75f96e91c4d05fe0a98035005e00ec70081f11c1d044606a80330d4216042bd80910896054c01a817f1c02383c08896911bc905fe06a857b0122)) (q (ReplayFast.packedGroup 6 0x1efc970833100fd00c61ff93d50c91004e026804528a64bec10094352c0a082c02780490026003c24180312a2e4ccc15d88b1115e1cec13485d111ca105c1a64031809e05340098049009a0804027820b008a514c24182bb00220afc1e5843125660fbc3b392fb286a581413488551d2e060447283b3001e049c1b29585115e17441a6822b0c1a11bc23392a9006211640b885550a0a1d8c56c87f907fa2fd460880ad2c9d013e0ba8387009d04fe076813e82eb082c027413f91d203c449080558636401a027c13f009e0124022804d02d63f7c0098201057e0f2c18582bb04d20ecca1a945325f658140938113002e3bec0c281810dae500c02a88e510aa084c223893302ea05fc1b78bce809f003c0248045009a05ac7ef8201057609a415f83cb076650d4a2992fb2c0a049c113894325520fbc3bd8795027e013c08981710426120c455805484271a4c47283fd088d06160c280fc841b49041a6420b808a0982100c153009a01144114041803a25ca01cc201008200e48184201890e447201ec03d201a00dc828408d811a1f520fdc38702a507ce0ba941683e30c54ae641d7824e15540ca8484839b05b41f341c980ce188447741c5802e01420cec017033900b638387430ec100263fe87e3068a08fc17e8009005906e62578443090106d62a688cc83630294053412182321a84090419d803a0142046c6e10e1e1acc3be808d2b05065e11e84ae82ff05eca9080f1203a0c94804417b86da3dba0adc2af2775056667589f7197e27ec33040ff80364c3a076c331099101fe0fa964700fe481448d8353120605240b4920503ea01d407684e704be0da491440ed82da246a06ec6810c35001e842800702fe422c06e84511ff503760bf908b01ba10a40ac8f5681bb10a407f8f56800f42140038ffb01ba05fc84584291eae03b407fc149083a421a06ec007003a4214214841d1eae421c22c904d02fe422c06e919f0426240a06ed19f01b9001e8429091032e4134025817f211610a40ad8f57113e03fc70a92570fc6418420e8007210e41b43e682b102f6058c03284cf095d065e00e90850082056c123929f2b3d056e0bf908b003a1a040ad4193802e00520bfc425210905ee33c9091003a054c118868d093a05647fd8043089a422484280a1114e1f842d9841d209a09fc843415d802e00542e285cf0445056e050844d21110566118908500764244076904d0556567c20e87db210e22840ac919f2c3242220acc0ed04bd037644a80610896119c10c908f0826037426f908c81db421401d909103da095c023801d0d0210748438061112a03b422584670432423c20980dd0a1a423426f809525e2539401588270b82042c54040eda10a424401d868104ae1074843889500c2007404f85e72112116421a95270e4a16d422e84dd01da12bcad58413278a4f0406e83a51fe1054e77d81530cf206c20a9c01d02a200145d24151800a005c77d8627095904be09780d511d504be7b794ab1ea1022639e874301110486026969125a6050208dc3ef0f1e3bec1f38005002e4bec08d81212916136c98e80a7025e04ca09ac01707fd04ceafa83cb030904be00b940300aa03ac257815a8243046c77d83e7000a005c97d817b02420f2c099839d026904860bd811b1df60f9c097813302420564292815d26ce500c15793cd06b504ce97c8152825f054408dc3ef0ece3bec002801725f64c34832813302f604bc1ff811a82f70fbc3b383e7000a005c0bd83cb02fe4c3483293b10ba203ac188417f87ce00140bd83cb07de1e3c77d801702fe05640c2c3f5091e24d49f2898282f7005cafa412187ce58141e5812082bb001400b92fb00aa0fbc3c78efb023605ecb3e815d00ea07e418c84af239905ee002801725f6015408d83ef0ed20ea41f3852502f60f2c0bf80810cea011c1ad417f802e1d6a0bdc01725f212bc16d415d87de1e3c77d83e7000a005cb3e807502a20f2c1e6801d2c7220220a8c0170eb60f9a08dc3ef0ece001497d815d02360542099c05f002e522c07582ff115e06c2097c3ef0ece4194986878f1df6001400b92fb0266057409785250236120c1c88b1082bb0f9c002801725f60f2c1748135a5f24d9c257801d09960b6a099c0172762157c2e2813510a20dcc106412187ce0fbc3c78efb0dae1dec97d8005002e04cc0904159930e4e542f280a6824359f422380750ff204b45fd88bd0241054677d92fb02a256520a9c129003a0dc20a8c3ef0f1e3bec36b92fb000a005c0a8960525f20b6c2578149112e57d20a8c3ef0f1e3bec36b877b25f60f9c00b812f026659f43b180750ff204b45fd812182422f72099c75b014e38544c3412f87de1d9c832928707de3bec3b392fb029256f2090c7c907c22fd208dd065250e4c3400b8525279a03ac70a83112aae174416d850b27621344257411181561f3a081c3091205036e28f846f07d10356197840e809f0eec3ce804e8157005c08d80ab0da21b3406d874908b6116435192b101aa2bfc24d84670d5a162a06ac0ab0da2036c3a48459079e1d243a286a3062248f406a40ab81b61d2422c87450e7e1a8c0f9811b0156040c37882150c6a1b7c341812f0709040e0f986a30e7e1d143a480db08b2046c055845b0db20444341810282231a8c3a480db08b207cc39f8745023602ac22d807306b2) (q (ReplayFast.packedGroup 6 0x5b401183530a064a949f696ab01621c14a10874120c9008e7ea801708ae025403e816d0d62213407f815102aa4cac01182bb057a110405280df0cad03fe00b80151faa01f403c8457012a00ac085868d02da47240b492fb1df64d241e581e301fe047435e8333215a42f42498b2a823b1ac47ea816d239205a400b80ef12760a2c0ff90ac81ff1b1c00b90ad217a124c59640b1802e00547ea804700f2115c04a802b08b6058c8e480b106a6038c07f843f286a4becb02859481ff037c27d8eff286a4bec2ca40e3802e00547ea804700f2115c04a802b0216116c3468205014a05a4144943f0f82047422482b7028a160458890ad066607fc6b38ce302b22d9a058c017002a3f54023807908ae0254015845b040a02940b48163053a0d8c058943f0f82047422494a30ded02c600b8015040a0a7422d80b1286a4a92058c017002a3f54023807908ae025401580a502d2058c38385330c6a02c43ce84fb060624fc3ab88de816300540e880df0cd611dc1634091876a06ec856832f0121021609b819080bf175c18282868023021407f825b07ce021405282af056a017c0a6842500be021405280ff04b60ad415782892c0a4beca1a8efb2596011c03c81ed002200ac0a6865b002e081407184af0162137437481290896071c0f2414da2a245f4b6e903682531164285846b03b102c63b38017095e02c422c846708d60764ade40b18ed21d9422585950c7e3bfc2a8846f016100460528085055e03fc965876905a61d9ca8f877b1df6005c1e582b504b650d497d96050512017c0948405029a061c24184af08ce00440e384590aaa165426e801703c601bc0b485ab110a20ec21681e58d020a9ca7241e392521a441728cfa830f0534071834f162104a6094814d8c0a51da094c05f037211fc13d80e281ff029405380471df6020400b92730036016c1ae816d07ce0abc1e582d10309038e8aa81b7230d030600e8002810b017c03dc01d0d02000a02fc05f22720294023915b014e007400b816902da01d48eb83e725f63bec00293a301821d9ca01930d00f6000c310804080f707b415a82af0796411c8c68037058601ec4a2829f03f101ee823808501c6042c03d965d2445030600b84af04f648aa02fc1f5121e483c02f904702d205b403a91d701aa030472a962d0fbe48bc4178425083a48ac91194b30a2e1744a96846f10da1374aa340c182da090c8eb405f80be0bfc1188043241e07d4487801702d205b400a808b00ea475c01580d52d4a0ec422884252455017e0b4805f22b60184911816d23ae035411a807503ea243c9078e552c5a1f5c91787e30c660d0c1a292ab03f102ee20884130ba203fa056c69906421cac1b0400f83de003c3f24003800631d49cc8152800707ec05d80af25a631f43c080ad0b52054c61a801715be014429281e128ce31a4440881728c60f9c9658c7b07660f343b383890dc6312c620800305f6570c17b8c23058a599205dc153135e26ac77d838707ce4b2c63d83b30f1e31f438e8567110622b461a8791260a18b438786190c3a061c44840ad9df6054c1c38c6118f60304056814d02a626bc4d5801707ce4b2c56f83b30f1e078463e94670d764094932888511061c3c3888715100a22dc95b8c4b0c3218741e687d50b8630d405787d70ffe0e5c09680bb03425374180833e815b159464b407f825201fc19880ac83af0df497d40a38ace198405196ba816704dc05941b78c621f9c1cc889e835f4b4c36b41a7a88a4cc42d740d983ca2512067d60502da0f549df837d070e1eb409b80cb26aa06dc4a292d301b21fec06740d987aa0e1c3d693bf2cf5033e36b822d019e07e443886bf0d860362067c23306ce0c9c0674137826e05acb024137826e054a09dd41d261904de1c38137027658140d3840726920fbc0d981af079a1da4b3c82d4834f4d240d381372c0a0f3402b93af0b920e9a0d3d605034e05a402b93af0b8a09b4132418b88ce11620c3c8a10fcd05de00b804082eb0edc0f94009863600220a5c09f03ad04962f9835e8213052c0bb4023848a0422008c011004500f6092803c811f1824047415d89fe0a02090c501024105461c0815c829b08c40a8412783da0a32034c18b00d101ee303807a82130e041a840ed87ba51d40c340ad86360ccc825407f80ea07e418c812880ab14bc29986d6809f078c07680552029011603f8c0f008a01945a1404580fe303c0c78045009e304a022c07f181e02b45d3804509520baa022c07f181e103460b80ad174e4fd42ba8c0910260112056c0ad182e01fc607801700ca00145648b43182607743bf80ef02122fe41f0951917c9042603f852f181d02b603f852d181d01fe056807f024e305c5a1814d17ca042460980451a2203ba084c07f168605345f28127182e0a244c0897d0cf21e6408496fa829b4e2c5dc801715920b940028c12824f49cc056cba7000a02b46094109a73a2b24241848d24c22fba056c01705d501fe0a98d51002e123c07783d51aa2304c9698c1727162f9438a83b9002e2b243fd8c1717f259f4a09404f989a2fe45a184a7096e4d646048c170a5230049c084b310e6218440d80ee808b005c564403186660cc482d401380260df40274013809e080402680450092082cb02943525f6514c009810900620afc15d845b079609a447292b3075e) (ReplayFast.packedGroup 6 0x17843db41ad801204047b8804d0a0a0212004c1531f9e3f241188009054601ea004c1011ee24eec7e88fb11f4a0c6c3808f8300120d144088376833f06947a28fc908ba119c0d64101803a07d40cf81a51e8a3f2408087df0fc220bc481823b038e3f3422585b51f9e05647e341c7834a3d142be958b09da071a0d2cfc3034a3dc4123801d1f9e3f242d987db11421134b0c8fc6838f3f441b382711f9506967e7801d0d0206947cb82b103770a9400141a5802e06947e78681003a0d9c7e484511f9a3f0c27688e311e106b6a828fc68343005ca6a419f848e3dc2080c5ed253a04047a24039807246842118fa6811b19ec046419d856a077c02540cd80f6475a025c8fb009502d603d908080970ad497280b504ae4b8c2e382a5009655c400b80cd00220eac0518951129a1af402040cd856a518c97240b5856a4b8c2e292e5002e012c0d281ed04ca033405a8754819b0b3c066955529f615e4117408d8c8202320c8c6b10e521d445bd418789ce0f8c7e5418582d60d9a0acc5f11092229c0ac4143828612ba0bcd3ff08ad047e08f879c82eb1e4c92641558a4a0552093c50308f64f84093400f84aa003a0b7c62f0871058613584292c19057e24c8c4e82b3005c92e4155852606b42ca415185de109c0b040a19f7e3ecc0508f42829f14dcafb864d0ab62d120a6c68123a505163108625008904b6133804482531a0400f405f80be239c188411d80261dda07fc2f107321fda07bd145239606dc8b540e3a28e473c0db916c81bf474c8a481b722dd036631787e680a3014489240d7997e333c66e40d3a32e45741cc913a81771a048d74053826e014a05cc179220d02de1978317210102c64bd823303f20ce483c40a3aba60b4a050c7f31f29020677d80c11a9233340508b7924e6352c051938b0102342c3e493e51a86075c67a40a38146007c00b8b1705c2067a051c0c1014649cc6a540a3810202845bc8a6914da4e649a48d430796024468540a1819e0302040c0d3010102761c3829702dd024600e96fa8103350c00b8493162d01f628b80ba80eb188457e40658a5649c420b405b802e24ea028c41d2259010e25c8296807310a449b40358bf618e200fc05100722fdc00b8ac703ba3bec022801f17c600d460685650b5e220c95b80f71791007e01a8efb008a00e45fb8bc90d7e04b40218bff002e2b1c0ee8c0d030215942d781a7110a220c1b78861115a2f5427a801f096212cc60a8c07078627fc3ae842f087e118c5f6405983ba1c7495c80a2808700d400b8ac703ba00e45fb8c0d0aca010c60a8bc90a5601140c085af0d7e221444188b7256e1e3c92d8be3079e007c1f58bd506d65792021cbc9181a053c021852b0089010e01c8bf70d8604b41e28565002e2b1c0ee81db0b5e40941b7888511061c449328bd5100a4adc37d80d70ed6068201cc039182a14bc60680510086011402c836b17921af42298be307ce0f2c06040598a5e303401c8c1500a2010c02292dd179101460a980cf1681010e01c8c150a5e30340a980431682163c02c80cb07aa25648dc90ff180e2f241bf8be301b215645ea83b92339010e0a98039182a14bc606804317921f245f183cb0b09010e2978134807300e40a983d7043900e696980170a5e30345e48ac70302519c44088171682054c2c693fb286a0274386837d17c605d45ea40358a5e00d40018039078e103460a403997ee14cc022818f002e2b1c01a834103ba103460a877d0ad21aec1f88c0717921b5c09680750aea057c8f78291208900d696b8017158e07741eb83cb182a2f245f18efb008a1df41f0852f17ed00ce7f580f1006500ae01587f080473f541c6802302d2046c1c691c9008601f4011838d2392010c17a802b076a06ec01c805b2b4e1f7440a8375068602e43468efb00a2359c01a4051876a00ac1c691c9008600e47ea802305ea016cad387db1142005c0b4805101d658b425a86210e0210741a99039242a484c15585030d424274050921080b70ed41c6824b2391008e77d801d00b63f540b4805100ca03bc0118621000501f605b83e680cb0e348e48043065e0ccc0588319076a0d4c38f88d90bf6044202dc799098d010e346836b002e3f5402180a525f60674053802307fd010e1da836b002e3f5497d816900a20cbc49d402b8056005c7ea838d004650d4021833d01023bec00283e72746029c02d835d05660f2c3b482d5030900ae7ea81690056014603e90ac805700ac34680171faa022c02180cd003a0194028402b82a608c41c691c91faa005c0b4808b008603340c7801500f200ac08580911faa005c00a808b0086054c03c802b02164724346801d0006359c0ff957f06a501f6212807c816f02dc1578fd5014a011c00b802301d60b4407e40b78d1a01ec17a40b19faa0cac0e5407da15a108484f40239faa05b48e4807d016202dc06f802301c60d4a05bcfd502da097c03e80b108ae008c15d8095287e09dc16483a10f3902c67ea816d11aa115c22d80b10b020aec37c88c880fb3f540b69435002e00547ea807d00f202dc015810b01961a34118816d239205a414480ff056a0ed497d8efb25961d94094835301aa0472094c017002a4a9436b84dd09f2240c3b88d6700ce480421091f681ff07347ea40df9faa05b422d850301620afc77d92e080473f5422b809508b6)))) (q (q (ReplayFast.packedGroup 6 0x2a60c9865a814b005c574409d802e2ae2046c0171559021600b8ad68107005c5864079802e2afa03ac0171561016600b8ae68097005c5764047802e2c92021c017158900fe00b8aca806b005c55a402f802e2c1a014c01715dd00960a78c0b0c9a301200ac84f016e02e2008c16d014a00fc9658767261a1e3c3b2877b2732518c501934900f205a40238017002a012c00886b10bf64a943b0820f2dd6044436b84db101a1dc43ec83cb0a4a52c422d845903c6120c21780290392037c017805901760092017c62106de340467c947916d500a607781c90b562204437862101ad0046023803f269205b405292cb0ece4c343c7939928c6280c0b4801700520044017803506660c6c02180a3003a280c1188083008258141e5830d0616078c34a9659066617a438080590d02185c85e907120ce11ac16183f7216d01665c68b2b1ad6345424987c880870abc0ba80b4806b05b40b4803f1406011c9a48011014a08c401a802f25961d9c986878f28c6010c051800724ee209c42b80170106107495580e30aba143402083cb061a1744a5880f68083010435e89508087001c19382af02ea01ec8cb4035a286471434080ff00f60abc8b4402f807e4d240b680a525961d9c9868169005e00d415783cb0616042c0218007017a450c8e281b722d1010e01f9463298d00d60b680a5007e280c00b8047269205d4051894c805f00fca3180ef0e0200fca3180ef02da4d2402592cb0f1e4e645018169014a005c003802f228647140f3807b0d0258141e58b6715fa27ec02c402f82c605b400b801509e202f4085810d008600ba014c03f140605b40b184fb26924b2c3c78017002a1e7418383dd00220abc0528767261a3e7ca31823102d2020c0778701007e280c9cc8017014a05a40b6823126924b2c3b3930d0f3a3e7c0b184fb0f1e005418383dd055e0044041946301de1da416b81e300520764025800700ea3f5c01781eb0c422d9c4fd8034805f39fc8cb901d22ba00bc8c84083810a001c193919722ba020c89d408586660c6c840905f20d6020e34080fe8053029401f92cb2692058c27d878f002e00543ce830707ba0abc0b687650ed205a404e80950c7e081404285e30c261014a318767261a280c9cc82d71f3e004401481e301060a240238079031205c4025877b076601bc16c8457090611642aa859509ba16ac442888310764adc216808d000e49dc19380d3104d0236199831b1d8a0e4c7fc4085807e4d240b680a525961d9c986879d1f3e1da49cc8a03002e17440424029807e4d240b184fb25961e3c00b80150f3a0c1c1ee82af02da1d943b480950c7e08140528767261a3e7c9cc8a030052178c042c0c3296606e40114029807e4e64965878f02c613ec0528017002a01e43ce8a031276518c077816d26920c1c0258767261a01bc3098405005210b41f9862116ce2bf44fb805999c600d665f805919d500a622b883d110e20e44328405006a1164489855512de04c4014896a807f05b40b48047014a005c0758207000a06c41f382af02360b4445a4035882614a42574027a79a097a004cfc3034a3d147e7800925e2209c419823b033e45dc7c18603034a3d147e7800925e220a43d180270bd6029ca6940098012061400481011ee213c40c38fd0804f00240b580351f9a009c0d28f4500123f3c978882d10fa209c42b86ff02023dc41b58fc9002e120c1b381bf1e9606445598fd10bf61b5c1f186d90e4e3f2c34a857312820ef201ac1a51e8a3f3c978882b11423f2422580d91f8d00be9788827007617ac1f981e9053223c414186150119009e0d28f451f9e4bc441780270a0a140c27b83671fa23f2c34b80091f9e04047b885eb07e63f2444c8fa5001e3e0c0f386030fa218bc0424027834a3d140048fcf25e220b443e86ff02023dc47e6802702d60f8c1b381bf1e963f443a887f30e523e5c2b985710b5214dc0de81c8804f3f340d28f451f9e4bc441588a11f96009c7e8801d01b9009e0d28f451f9e141c1b38f4b0f4d00260d28f4500763ec400484dd004e1c047e885070a0600bc27c83671e9620c47e5810f2969009e00484dd003a06947a2803b0bd609240138fcf25e2539415c8828804f1a047e74009803a3f2400480b30b6a009c01a802e804f04047b8803f06ce13c42738fd11f9617ec013403f82023dc40d2804d249605047e580a909ca00fc7e840b380123ec40808f711f9a02cc7e880d109da137c1b381211f9503467d8800901663f440808f71034a0344026803f03ed03460d28f450bd6551c41887c5003a00ec1b38f4b01f60e4a059cfcd02023dc42f581a51e8a1c04275857d105a22a40e98fa5005a0d9c7a5833316c100d601a808588963f1a01ac1a51e8a021c0e38fce805f17ac0d295471e8900b602680848013059c059801d1f6200241b380d1005a3f442788333185d00b6068800906ce00747d881011ee2059c2fd802d035a0c6414e8fa50d4600d41c586d8805b04047b885fb034a3d140a58fcd09ce3f2c013c02d047600bc28b801b004d071e3178827105620cc450843b24be14dcad041ad92ea03467e784dd034a3d1400e800906ce052c7e685eb25e220b445485031f623f44380833301a213dc7e54009803a3ec40808f71034a3d1402693bb1fa21c047e78009010a1374978882d105622a445081ad1f9a) (ReplayFast.packedGroup 6 0x20c03b84ff00a6002c7db80651f8201a47dc8f431ede06a47ef845d01fd014e0348fb9010601947e08f4300ee13fc9788827106220ac22588330fc222847db80870c5e5a8c13c853700121ab40ae8f6f00a64a42034c08300ca3f047a1807709fe120c03492f102f220b47d188a9015a00240ae81511ede014c919408380ee070c2278fb708a23ee404f806980ee0f0426e800b08ad019603b8121014201ea026c4dd0016115c4a584dd00163edc7a1803b00ee17c41f985b50336013400482ad02b21eeca56818f00ca1c9c928845d039d01967dd862f010e165403485372b0e5a8c7d188330f5607ac34d889f0fa2185c946404d8e9206cc28493ed00c9002e225808d013601dc7dc807b009a025c0058119027a106c7da407b9ede02147a18f6f1fbe3da412e94dd003e1f5c1d78145033620cc04e81a080ef001c04b80771e86023c9788083104d01de03b80071f6602bc7e084f124ee20b441588a9114202c400482b5054a01ea058c339003a0592057c0771f66237400380a12ae23ef400484ed003a1a0439780c480ef00747b780071f6602bc7a1808f010a3da403b40af9ede3ecc00380a11f7a13b4054d453120501767d9805d01423ef202ec4ed00ba001a050cfb308a210947dc409f91da18ea04bcfdf012d027622e84672a0a3eda04bc0a704ca04a2047cfb309ba13c427384ed1f823eec7de83af033616d428b85350b62023c1a5408d9e863e54318808d2a5e495c095408d9f663d0c7ca8299007617c404687b5113e4ab2046cf951e86495c41980792c5e3e02042c1f51e863dbc1778fb30076514cacf87d7010720cc03cc19b075e467c8bb950d1f6d002e7a18fb3007600743408079001623c47ca400b803a3d0c7d9803b1f7601e49789527010203144158fb71142002c7e088db2512112c00480f5055e0212005c00b0d1a112c7de40799f663eec26f8fbd075e00747d9844b1f6e10d422e91770335002e7a18fb3007617ec26f800b033206540048007275e056c1448f950d0223c2005cfb31e86137c978882b1142209c42b855508b611642f380a10136007434087e707260204005849d0981017609b82de80b319f4017400d877e0032029c8e902f5011e0ea80da8083246c0ab83391f9100ae11c80410161000e0a9838702a6518c00288fb03060f9c97d801d0006011c0a9802b18f231dc9f786bd187e25c41b783cd019a1b5c97084f901da0532015c053005600740018787008e054c01981c50422086c2d588851106202c4568621188601640f8852518d61bac0a3946506360d5202cc3b300f60e52029c01d0006188463f402b8aaa011c0a9801d0ace02bc09b80530212027c0ce81ab04ce097c3ce821f01d2071420a82dd0055011e00e800500063bec3108176808b004c09b83bb012e045405a80eb0319010e1998156807f0354868833320a100ce12f801104c90096017815300ba09a413980250566027400f80bd1232454c228844d0d02020c8f64025804a1a3400f813500ba00fc0128153005e09cc134804711ca24640a9802f04e600cc8a980a90192046a012c153005e017413982690906239448c82f7013a007c01f80b90176007c0a9802f00ba09cc134848311ca3bec022802517c2016459c40259df6011402e826902a600bc139848311ca1af40a4818112320bdc38a9665102e230c39a80f7004900fe0a9802f04e609a4021808d007e057c03c40b980ba120c04e8153005e09cc00f826911ca246402380b9015203442bc8cc7018d03460a9802f00ba09cc064c3e506fa040205dcb4510ee3042054c02f00261ddc08b9415015208941be813a8173002434080f1205902769dc802e80bb011c017815300ba4df495d80e5023a027415d800f0022331a04ec05d0d1a00bc02e937d03a2054c0648451089a1bf410481610107044c01288d10369017600f8efb0289012e9c5892f163a0f9a01ac035005d011e01780e102a609d49be8035a6ce1bf4085402f800a00bc96b8efb0172011c0a980cf24e6034c05d8035003e0344172808d0d0e016201ac153017649cc069804b06fa033c023802f05c60b840538035263e455c1e28746809700bc1f34047800a011c01792d700ba2494025405d9df602e4023805d0c4600a202ec02f02a602ec93980d307ce0dac0678efb0172011c96e805c808f3bec0a98045013a011c5da8005003e125c05d80cf24e62ccc06980598d02590a023d2d7005f03f400280df02a60f541eb83cb01a603bc017807505c600d2017cefb01721af402c82e301064f94017837d01064bec229804680b31af405293e500b20df497d8453009503be77d80b90efa1af41b982ed05c201740ee8c9327ca0f84646808103ba0b841768efb01721df41be852525f632844928567034d037e0a980df000a007c1ea810c81bf001477d815307ae0f2c07780d306fa3bec02286bd01be4bec22980d0821b2ccc172808c82170b74011401b86160c3400d95108203251416683f8817b02f447240418852002200bc017008103fe00b814280bf064c02f40fb83260a5a036c19300d903de00b819681df005c09940eb832619fa071c1930539037e00b898280c7005c03140d9802e24ca06bc1930f79034e00b893481a3005c44540bd802e231205dc017116502e600b848e816f064c0be40b583260622059c1930cbd)) (q (ReplayFast.packedGroup 6 0x15343408066803b00b420e801c801b3bec013889507ce146c29280730dad002e005808f0246019428586810101000615f80331df600049708459233e014402483cb00b60afc77d92e10576009400694a30d02021c02a80cf07ae0164033400180b600cc77d867d0576099c426808f0e7600f40288001007e1b1c010403d812618448bb846f023e0cd4185805f0079018e3f981a280a3018c008819a802f004c00b4021883a0082017c2c1005d0006000805080bf0b0402f400dac760032036c7d9001901a637e800c80cb0004469406380022062030c67500190176a01800c80af00047ba40538582025a027c0010f7d012600095b4808b0004af8403da79e003201dc001262500e60008f6c805b000489440218002414a00ec001224100560ca826e8003091c003800103ea208a003cefb003d00060b683e702da004c000805b048e07d400a80031df61a0400f80330042107400e82b30132001a00ec02103ea016c00a85f300fe0074123803d03fa1f6c450801d048e16f448187272b45008602d806f085600ea003c489000e0c8c8c940018026007412380390156008400182b31df61b5c26e852f120600b4017803300b601bc01d832f20de42a4340801d048e049444f88a7009220cc3f080232b3e1134026800102de4282010c039015607d477d94c5000622bc39d82bb004201c4a51963b050d00e600e805b048e01bc0fa890f01aa002c003803b0006040c19d944b23aa1f7c3ed882f114200e4159845122e60b6c342812480731cec81492871fae4bc2016d3670dfa0242014d38b0019005e05f819a801b3bec00b802d00520032016c02f273201ec3108cac801b003465a4029801a005c3108062802f1e3c965802e801b003400b801d0381005e0068029005e033c03a806900b6029424887c8801b003400b80cf003a309200bc00d0c42033c04e400d801a2d7c3108078801b159c0f08781005e016c00b809d010a1af49a483cb01061f24079800c802f016c24b8d110e4e00bc01c80170d7a00b201cc68107bd00b60348c94804b0b04a5e40138006009401692731df61ea40b583e7020a4bec0b4805b0026015c02985fd005e0194106876e804b49cc77d87a902d60f9c1e583ef25f6004c09b924b02d2016c016805728a60174012806501b2013c061806102fd00b6016852f0072070c016850508b6025422c801100260134221846b027201b201cc1c3005a141422d809508b204dc0b5805b013e0044009804d00b2066c4828039088611ac1968777077608ec1cf8378805b0044016816b008a0224132802e808b00441329590805b05ac016805b013e004401c809900d64f3430895f90a36011446b409f802205ac2fd850726d20484016826500aa3bec28380e302d6004c0d793e1016e56f449c94b7059207da04dc6ff013d00e60cd8905063600e204ac18b0099010e021891a80fb01f40cd4091809a008a018c69d03360c6401c400b8062441c00591d680ab103402a408f80fe016a043c08706320cbc87c4087a0fe0c5c82c407d920e1a7202dc05b01424e6404d4065819e019202dc05b074501a61e5934880cb009417d405b8c42016c00e81bb010e028c03e80a900d201941e583d5011e024404a40a9810e00740dd80a300fa4d240348065005e4e2c0478091019e0252051c01d24e606ea043cefb1f42021a050c79b2a49027e313801e8113233c051406181e204fc36e812e80b310fc02640359df6006423e853500b200d200fc145003d00d600c84790a36022200cc58d1df64f8407c8581006a027c04480190a36105a00cc7430e7a16042c68efb27c200d400c858900c201ac07385348033112400c86f4813f11ccaa693f6806b112c0114005800a00d200bc005002d02060028080803f001400f409d800a0302033c00500cd016e002805a81370014b3d4097800a584a04ac00516cd023e0028cbe811b001468a4087800a338a042c005196100a6002802881070014649407d800a33aa03dc005195501e60028b5c80ef001467f4069800a27da032c00513f5018e0028cb280bb514c096401b86ae006a026c00505b9012e222802f05620ad44bc85c50b9224bc02583ed05f61da4b4c404585920112018c0d5006244e2024c525279900ee004803b2202091c8e2868100921a3400f825f003a17b4011816906d2009c003850d28961f6c45087d710ae001c8e0810f238a1a04880801d0fce16f4a4c85c10e4e1bfc25f84dd0dae3fc2024d1c50d024404123801d0bda05a4003944b0fb62284b0c85bd024a46f43939169089602548e18005003e097c024849b051e018c0b18eff01f50126225844d05ba11ac21f80671a5613ea01dc0110011002e19d800680133ecc7df807700163ef40048f430076012402e8fc1024201347dd883309be209c45c405d803a002c7de84eb00b90136004804d1e8501760048f430076002c7de88b91056228406e404980f6002603b81c31ede019400482a9015201dc024800b1f7a137426f805d1f760464065814080cb01dc0e18f6f00163ef40828173012e014c48184df03360da47dd40538386514a005c0a100163d0c97888271066013603c80968017002c050804c801701dc2f883f309fe04640418f4300ca3f040058fb70c5e014c016952b1f4600240f58699055a1cac928929308ba102403e8fb480a7) (q (ReplayFast.packedGroup 4 0x1ad2006c00b0002026c77d8145005e00a40468007014e094402d945300360df401c82f900ed002e0028efb000249cc26d8007014e093c0a4931d06fa0142002c0130002002c00c8011000a016c01581070082003c00b400580260064157800100960034144802f000a01a4011845f0fda1a742a385b50c6200dc00a81608033004c006805b0016000402b804f09464afc00bc02f00ba0184294804c801b05b4005c01300b6002c008800100fa00bc46780688017004c02d8efb0002002ca29801e8017046c000c0132692002c000801707c6095410182050096004477d82af02224b84036845b0032151c006845f0d3a1fb40b084dd0586065403140199df64b8404a840d0b6e5314029829a802f002c000805b0096004477d8265003a005c010845b08ae006495240219df615fc8cf812708b1007600580010022099402d82051df60abc08880990061003677d86d727c21b64059840d0d4256f2005c3870002016c008800b00860eba005c00100b60044132807d06d2012c8cf820500d6080c30880d72692004403e919f08b216d49e6851d06d2184428d80470afe0552000c387006600040228efb0046009c8bb83690a4a14a40408065007600d436b4001870e099c000805b1df6022c22880fb00160154065844d001a012400e94350dae) (ReplayFast.packedGroup 0 0x180051df600040038251049e029c93984db00160034004948906fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35048 : (runProg 6 (evenMask 217) (s35048,get4 s35048 0) p35048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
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
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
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
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [24, 27] [30] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h52 h76 h88 h90 h96 h98 h100 h102 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s35048 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3561,Z6900,(R u1 Z4 1)⟩,⟨Z889,(R Z4414 u90 90),(R Z7750 u98 98),Z889⟩,⟨(R u36 Z1726 36),Z5301,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u52 (R u49 Z2597 49) 52),Z6139,(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩⟩,⟨⟨(R Z190 u100 100),Z3758,(R Z7105 u118 118),(R Z190 u100 100)⟩,⟨Z1071,Z4681,Z1071,Z1071⟩,⟨Z2029,(R Z5418 u90 90),Z2029,Z2029⟩,⟨(R u52 (R u24 Z2872 24) 52),Z6404,(R u52 (R u24 Z2872 24) 52),(R u52 (R u24 Z2872 24) 52)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4018,(R Z7228 u98 98),(R (R Z400 u80 80) u88 88)⟩,⟨Z1261,(R Z4825 u90 90),Z1261,Z1261⟩,⟨Z2172,Z5651,Z2172,Z2172⟩,⟨(R u52 Z3086 52),Z6599,(R u52 Z3086 52),(R u52 Z3086 52)⟩⟩,⟨⟨(R u79 Z648 79),Z4247,Z7460,(R u79 Z648 79)⟩,⟨(R u76 Z1428 76),Z5184,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u102 Z2382 102),Z5971,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3267 63),Z6767,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3604,Z6970,(R u65 Z28 65)⟩,⟨Z951,Z4460,Z7793,Z951⟩,⟨(R u52 (R u36 Z1824 36) 52),Z5323,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R u52 (R u36 Z2664 36) 52),(R Z6196 u98 98),(R u52 (R u36 Z2664 36) 52),(R u52 (R u36 Z2664 36) 52)⟩⟩,⟨⟨Z249,Z3813,(R Z7129 u98 98),Z249⟩,⟨(R u24 Z1090 24),Z4720,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2064,Z5496,Z2064,Z2064⟩,⟨(R u113 Z2946 113),(R Z6456 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4122,(R Z7253 u98 98),(R u65 Z450 65)⟩,⟨Z1295,Z4895,Z1295,Z1295⟩,⟨(R u108 Z2269 108),Z5823,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3164 127),Z6651,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z696,Z4292,(R Z7588 u98 98),Z696⟩,⟨Z1481,Z5203,Z1481,Z1481⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6007,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3319,Z6792,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3663,Z7021,(R u1 Z45 1)⟩,⟨(R u52 Z980 52),Z4510,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u102 Z1900 102),Z5349,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2755,Z6243,Z2755,Z2755⟩⟩,⟨⟨(R u102 Z288 102),Z3868,Z7159,(R u102 Z288 102)⟩,⟨Z1129,Z4776,Z1129,Z1129⟩,⟨Z2108,(R Z5530 u90 90),Z2108,Z2108⟩,⟨Z2983,Z6504,Z2983,Z2983⟩⟩,⟨⟨(R Z510 u90 90),Z4168,Z7331,(R Z510 u90 90)⟩,⟨Z1314,Z5070,Z1314,Z1314⟩,⟨Z2327,Z5846,Z2327,Z2327⟩,⟨Z3213,Z6718,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z726 15),Z4320,(R Z7646 u98 98),(R u15 Z726 15)⟩,⟨Z1517,(R Z5227 u90 90),Z1517,Z1517⟩,⟨(R u49 Z2518 49),Z6055,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3417,Z6828,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3710,Z7056,(R u65 Z118 65)⟩,⟨(R (R Z1019 u88 88) u116 116),Z4652,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z1989,Z5400,Z1989,Z1989⟩,⟨(R u63 Z2824 63),Z6292,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3926,Z7193,(R u79 Z340 79)⟩,⟨(R u24 Z1188 24),Z4797,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2142,(R Z5580 u90 90),Z2142,Z2142⟩,⟨(R u63 Z3019 63),(R Z6555 u98 98),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4199 u90 90),Z7417,(R u76 Z599 76)⟩,⟨(R Z1388 u95 95),(R Z5108 u90 90),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2358,Z5867,Z2358,Z2358⟩,⟨(R u63 Z3240 63),Z6742,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4368,Z7698,(R u15 Z767 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5254,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2539 113),Z6099,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3496,Z6850,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3574,Z6905,(R u1 Z9 1)⟩,⟨(R Z912 u90 90),(R Z4420 u90 90),(R Z7758 u98 98),(R Z912 u90 90)⟩,⟨(R u36 Z1771 36),Z5305,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2632 113),Z6148,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3762,Z7110,(R u1 Z213 1)⟩,⟨Z1076,Z4690,Z1076,Z1076⟩,⟨(R u36 Z2037 36),(R Z5429 u90 90),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z6412 u98 98),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4026,Z7237,(R (R Z405 u80 80) u88 88)⟩,⟨Z1280,Z4842,Z1280,Z1280⟩,⟨Z2181,Z5689,Z2181,Z2181⟩,⟨(R u108 Z3113 108),Z6608,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z659 79),Z4254,Z7478,(R u79 Z659 79)⟩,⟨(R u96 Z1438 96),Z5188,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u102 Z2388 102),Z5983,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3291 127),Z6772,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,Z6981,(R u65 Z32 65)⟩,⟨Z965,Z4482,Z7822,Z965⟩,⟨(R u52 (R u36 Z1834 36) 52),(R Z5327 u90 90),(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R u52 Z2669 52),Z6204,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R Z272 u38 38),Z3823,(R (R Z7135 u98 98) u118 118),(R Z272 u38 38)⟩,⟨Z1094,Z4728,Z1094,Z1094⟩,⟨(R u102 Z2071 102),Z5502,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u113 Z2955 113),Z6464,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z465,Z4130,Z7261,Z465⟩,⟨Z1299,Z4900,Z1299,Z1299⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5831,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3194,(R Z6668 u118 118),Z3194,Z3194⟩⟩,⟨⟨Z704,Z4300,Z7598,Z704⟩,⟨(R Z1494 u95 95),Z5207,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2454,(R Z6023 u118 118),Z2454,Z2454⟩,⟨Z3325,Z6809,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3670,Z7038,(R u65 Z66 65)⟩,⟨Z984,Z4626,Z984,Z984⟩,⟨Z1923,Z5359,Z1923,Z1923⟩,⟨Z2771,(R Z6255 u98 98),Z2771,Z2771⟩⟩,⟨⟨(R u102 Z292 102),Z3876,Z7175,(R u102 Z292 102)⟩,⟨Z1167,Z4782,Z1167,Z1167⟩,⟨Z2116,(R Z5567 u90 90),Z2116,Z2116⟩,⟨Z2990,(R Z6527 u118 118),Z2990,Z2990⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4176,Z7339,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1355,(R Z5074 u90 90),Z1355,Z1355⟩,⟨Z2339,Z5850,Z2339,Z2339⟩,⟨Z3222,Z6722,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z734 15),Z4342,Z7653,(R u15 Z734 15)⟩,⟨(R Z1526 u32 32),(R Z5232 u90 90),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u113 Z2527 113),(R Z6063 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3452,Z6832,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3719,Z7067,(R u65 Z129 65)⟩,⟨Z1023,Z4661,Z1023,Z1023⟩,⟨Z2006,Z5405,Z2006,Z2006⟩,⟨(R u127 Z2840 127),Z6316,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3978,Z7198,(R u79 Z346 79)⟩,⟨(R u24 Z1195 24),Z4801,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2146,(R Z5584 u90 90),Z2146,Z2146⟩,⟨(R u63 Z3036 63),(R Z6567 u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4206,(R Z7424 u98 98),(R u108 (R u76 Z606 76) 108)⟩,⟨(R Z1393 u95 95),(R Z5113 u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2367,Z5871,Z2367,Z2367⟩,⟨(R u127 Z3250 127),Z6748,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4390 u90 90),Z7717,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),Z5285,(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u52 (R u49 Z2543 49) 52),Z6108,(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,⟨Z3505,Z6862,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3581,Z6910,(R u65 Z20 65)⟩,⟨Z917,Z4440,Z7769,Z917⟩,⟨(R Z1812 u100 100),Z5309,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2636 113),(R Z6164 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3767,(R Z7116 u118 118),(R u65 Z227 65)⟩,⟨(R u24 Z1080 24),Z4698,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u36 Z2047 36),Z5450,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R Z2910 u88 88) u116 116),Z6423,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u1 Z426 1),Z4034,Z7241,(R u1 Z426 1)⟩,⟨(R Z1286 u90 90),Z4880,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2211 u44 44),Z5702,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3126 63),Z6627,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z682,Z4262,(R Z7568 u98 98),Z682⟩,⟨Z1452,Z5192,Z1452,Z1452⟩,⟨Z2393,(R Z5991 u98 98),Z2393,Z2393⟩,⟨(R u127 Z3295 127),Z6778,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R Z6994 u98 98),(R u1 Z37 1)⟩,⟨Z970,Z4490,(R Z7851 u118 118),Z970⟩,⟨Z1885,(R Z5334 u90 90),Z1885,Z1885⟩,⟨(R u49 Z2707 49),Z6212,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3854,Z7141,(R u102 Z277 102)⟩,⟨Z1108,Z4753,Z1108,Z1108⟩,⟨Z2083,Z5506,Z2083,Z2083⟩,⟨Z2965,Z6479,Z2965,Z2965⟩⟩,⟨⟨(R Z481 u12 12),Z4140,Z7277,(R Z481 u12 12)⟩,⟨Z1303,Z5057,Z1303,Z1303⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5836,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3198,Z6697,Z3198,Z3198⟩⟩,⟨⟨Z715,Z4304,Z7611,Z715⟩,⟨(R Z1499 u95 95),Z5214,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2478,Z6031,Z2478,Z2478⟩,⟨Z3345,Z6818,Z3345,Z3345⟩⟩⟩,⟨⟨⟨Z88,Z3686,(R Z7043 u98 98),Z88⟩,⟨(R u52 (R u24 Z989 24) 52),Z4634,(R u52 (R u24 Z989 24) 52),(R u52 (R u24 Z989 24) 52)⟩,⟨(R u102 Z1965 102),Z5390,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R Z2777 u38 38),Z6264,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u15 Z305 15),Z3881,Z7180,(R u15 Z305 15)⟩,⟨(R (R Z1176 u88 88) u95 95),Z4786,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2128,(R Z5571 u90 90),Z2128,Z2128⟩,⟨Z3008,(R Z6535 u98 98),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z550 79),Z4186,(R Z7361 u98 98),(R u79 Z550 79)⟩,⟨Z1364,Z5083,Z1364,Z1364⟩,⟨Z2345,Z5855,Z2345,Z2345⟩,⟨(R Z3228 u118 118),Z6731,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z748 79),Z4352,Z7677,(R u79 Z748 79)⟩,⟨Z1534,Z5241,Z1534,Z1534⟩,⟨(R u113 Z2531 113),Z6071,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3464,Z6838,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3735,(R Z7080 u118 118),(R u36 Z160 36)⟩,⟨Z1048,Z4668,Z1048,Z1048⟩,⟨Z2013,Z5409,Z2013,Z2013⟩,⟨(R u127 Z2849 127),Z6328,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u24 Z365 24),Z3986,Z7216,(R u24 Z365 24)⟩,⟨(R (R u24 Z1204 24) u32 32),Z4811,(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨Z2156,Z5628,Z2156,Z2156⟩,⟨(R u127 Z3051 127),Z6575,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z618,Z4232,(R Z7432 u118 118),Z618⟩,⟨Z1403,Z5166,Z1403,Z1403⟩,⟨(R Z2373 u38 38),Z5955,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3255 127),Z6753,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4400 u90 90),(R Z7732 u118 118),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1659,Z5291,Z1659,Z1659⟩,⟨(R u49 Z2547 49),Z6123,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3524,Z6873,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,Z6939,(R u65 Z24 65)⟩,⟨Z941,Z4450,Z7781,Z941⟩,⟨Z1817,(R Z5313 u90 90),Z1817,Z1817⟩,⟨(R u52 (R u36 Z2655 36) 52),Z6184,(R u52 (R u36 Z2655 36) 52),(R u52 (R u36 Z2655 36) 52)⟩⟩,⟨⟨(R u65 Z238 65),Z3774,Z7121,(R u65 Z238 65)⟩,⟨Z1086,Z4708,Z1086,Z1086⟩,⟨(R Z2054 u38 38),Z5490,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u49 Z2921 49),(R Z6444 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4042,Z7247,(R u65 Z441 65)⟩,⟨Z1291,Z4887,Z1291,Z1291⟩,⟨(R u108 Z2218 108),Z5818,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3153 127),Z6639,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z691,Z4282,Z7577,Z691⟩,⟨Z1470,Z5196,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5999,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z6783 u98 98),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3652,Z7002,(R u1 Z41 1)⟩,⟨(R u52 Z974 52),Z4500,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R Z1894 u38 38),(R Z5339 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2743 113),(R Z6228 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z284,Z3861,Z7151,Z284⟩,⟨(R (R Z1124 u88 88) u118 118),Z4769,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2095,(R Z5519 u90 90),Z2095,Z2095⟩,⟨Z2972,(R Z6495 u98 98),Z2972,Z2972⟩⟩,⟨⟨(R u76 Z489 76),Z4160,(R Z7292 u118 118),(R u76 Z489 76)⟩,⟨Z1307,Z5061,Z1307,Z1307⟩,⟨Z2300,Z5842,Z2300,Z2300⟩,⟨Z3202,(R Z6712 u118 118),Z3202,Z3202⟩⟩,⟨⟨(R Z719 u80 80),Z4312,Z7642,(R Z719 u80 80)⟩,⟨Z1507,Z5220,Z1507,Z1507⟩,⟨(R Z2504 u80 80),Z6039,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3378,Z6822,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z113,Z3701,Z7049,Z113⟩,⟨Z1004,Z4644,Z1004,Z1004⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u118 118),Z5396,(R (R u102 (R Z1975 u98 98) 102) u118 118),(R (R u102 (R Z1975 u98 98) 102) u118 118)⟩,⟨(R u63 Z2811 63),Z6280,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3886,Z7189,(R u79 Z328 79)⟩,⟨(R Z1181 u95 95),Z4793,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2134,(R Z5576 u90 90),Z2134,Z2134⟩,⟨(R Z3015 u90 90),(R Z6543 u98 98),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z557 79),Z4194,Z7394,(R u79 Z557 79)⟩,⟨Z1371,Z5087,Z1371,Z1371⟩,⟨Z2351,Z5859,Z2351,Z2351⟩,⟨(R u63 Z3235 63),Z6737,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4360,(R Z7688 u98 98),(R u79 Z755 79)⟩,⟨(R u96 Z1542 96),Z5246,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2535 113),Z6087,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3489,(R Z6844 u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3742,(R Z7097 u98 98),(R u76 Z175 76)⟩,⟨Z1057,Z4674,Z1057,Z1057⟩,⟨Z2024,Z5414,Z2024,Z2024⟩,⟨Z2859,(R Z6344 u118 118),Z2859,Z2859⟩⟩,⟨⟨Z380,Z3998,Z7223,Z380⟩,⟨Z1236,(R Z4820 u90 90),Z1236,Z1236⟩,⟨(R u108 Z2165 108),Z5644,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3062 127),Z6587,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4242,(R Z7446 u98 98),(R u15 Z634 15)⟩,⟨(R (R Z1420 u12 12) u32 32),Z5175,(R (R Z1420 u12 12) u32 32),(R (R Z1420 u12 12) u32 32)⟩,⟨Z2378,Z5963,Z2378,Z2378⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z6762 u118 118),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z885,(R Z4410 u90 90),(R (R Z7739 u98 98) u118 118),Z885⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5296,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2551 49),(R Z6131 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3546,Z6888,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3564,Z6901,(R u1 Z6 1)⟩,⟨Z902,(R Z4415 u90 90),(R (R Z7752 u98 98) u118 118),Z902⟩,⟨(R Z1737 u38 38),Z5302,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u52 (R u49 Z2598 49) 52),Z6140,(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩⟩,⟨⟨Z194,Z3759,Z7106,Z194⟩,⟨Z1072,Z4682,Z1072,Z1072⟩,⟨Z2030,(R Z5424 u90 90),Z2030,Z2030⟩,⟨(R u24 Z2874 24),Z6407,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R Z401 u80 80),Z4020,Z7229,(R Z401 u80 80)⟩,⟨Z1273,Z4831,Z1273,Z1273⟩,⟨(R u108 Z2174 108),Z5652,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3094 u44 44),Z6600,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z656 79),Z4248,Z7467,(R u79 Z656 79)⟩,⟨Z1429,Z5185,Z1429,Z1429⟩,⟨(R u102 Z2383 102),Z5972,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3269 63),Z6768,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,(R Z6972 u98 98),(R u65 Z29 65)⟩,⟨Z952,Z4464,(R Z7796 u118 118),Z952⟩,⟨(R u52 (R u36 Z1828 36) 52),Z5324,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R u52 Z2665 52),Z6199,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨Z261,Z3814,(R Z7130 u98 98),Z261⟩,⟨(R u24 Z1091 24),Z4722,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2065,Z5497,Z2065,Z2065⟩,⟨(R u113 Z2947 113),Z6459,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4124,(R (R Z7255 u98 98) u118 118),(R u65 Z452 65)⟩,⟨Z1296,Z4897,Z1296,Z1296⟩,⟨(R u108 Z2271 108),Z5824,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3166 127),Z6659,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z697,Z4294,(R Z7590 u98 98),Z697⟩,⟨Z1482,Z5204,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6008,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,Z6806,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3665,Z7026,(R u65 Z62 65)⟩,⟨(R u24 Z981 24),Z4512,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u102 Z1901 102),Z5350,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2762,Z6244,Z2762,Z2762⟩⟩,⟨⟨(R u102 Z289 102),Z3873,Z7162,(R u102 Z289 102)⟩,⟨(R u24 Z1130 24),Z4777,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2109,(R Z5562 u90 90),Z2109,Z2109⟩,⟨Z2984,Z6507,Z2984,Z2984⟩⟩,⟨⟨Z512,Z4170,(R Z7333 u98 98),Z512⟩,⟨Z1341,Z5071,Z1341,Z1341⟩,⟨Z2328,Z5847,Z2328,Z2328⟩,⟨Z3215,Z6719,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z727 15),Z4322,(R Z7648 u98 98),(R u15 Z727 15)⟩,⟨Z1518,(R Z5228 u90 90),Z1518,Z1518⟩,⟨(R u49 Z2524 49),Z6056,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3418,(R Z6829 u98 98),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3713,(R Z7058 u98 98),(R u65 Z126 65)⟩,⟨(R Z1020 u116 116),Z4654,(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z2001,Z5401,Z2001,Z2001⟩,⟨(R u63 Z2826 63),Z6304,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3951,Z7194,(R u79 Z341 79)⟩,⟨(R u24 Z1189 24),Z4798,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2143,(R Z5581 u90 90),Z2143,Z2143⟩,⟨(R u63 Z3024 63),(R Z6556 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z4200 u90 90),Z7419,(R u108 (R u76 Z600 76) 108)⟩,⟨(R Z1389 u95 95),(R Z5110 u90 90),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2360,Z5868,Z2360,Z2360⟩,⟨(R u63 Z3247 63),Z6744,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z811,(R Z4372 u90 90),(R Z7703 u118 118),Z811⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5255,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2540 113),Z6100,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3498,Z6852,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3575,Z6906,(R u1 Z12 1)⟩,⟨Z913,Z4422,(R (R Z7764 u98 98) u118 118),Z913⟩,⟨Z1791,Z5306,Z1791,Z1791⟩,⟨(R u113 Z2633 113),Z6155,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3763,Z7111,(R u65 Z221 65)⟩,⟨(R u24 Z1077 24),Z4692,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2038,Z5439,Z2038,Z2038⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z6416,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z406,Z4028,(R Z7238 u98 98),Z406⟩,⟨(R Z1282 u90 90),Z4845,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2187 u98 98),Z5690,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z3119 u116 116),Z6615,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z660 79),Z4256,Z7485,(R u79 Z660 79)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z5189,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R u102 Z2389 102),Z5984,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3292 127),Z6773,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R Z6982 u98 98),(R u65 Z34 65)⟩,⟨Z966,Z4484,(R Z7832 u118 118),Z966⟩,⟨(R u52 (R u36 Z1837 36) 52),(R Z5328 u90 90),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨Z2700,Z6207,Z2700,Z2700⟩⟩,⟨⟨(R Z273 u38 38),Z3830,(R Z7136 u98 98),(R Z273 u38 38)⟩,⟨Z1095,Z4732,Z1095,Z1095⟩,⟨(R u102 Z2072 102),Z5503,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u113 Z2956 113),Z6467,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z476,Z4132,(R Z7263 u118 118),Z476⟩,⟨Z1300,Z4901,Z1300,Z1300⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5832,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3195,Z6669,Z3195,Z3195⟩⟩,⟨⟨Z705,Z4301,Z7601,Z705⟩,⟨(R Z1495 u95 95),(R Z5208 u90 90),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R Z2475 u44 44),(R Z6024 u118 118),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3326,Z6814,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3680,Z7040,(R u65 Z67 65)⟩,⟨(R u52 Z985 52),Z4628,(R u52 Z985 52),(R u52 Z985 52)⟩,⟨(R u102 Z1952 102),Z5360,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R Z2774 u38 38),(R Z6256 u98 98),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u102 Z293 102),Z3878,Z7176,(R u102 Z293 102)⟩,⟨Z1168,Z4783,Z1168,Z1168⟩,⟨Z2121,(R Z5568 u90 90),Z2121,Z2121⟩,⟨Z2992,(R Z6528 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4178,Z7352,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1357,Z5075,Z1357,Z1357⟩,⟨Z2342,Z5851,Z2342,Z2342⟩,⟨(R Z3224 u118 118),Z6727,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z735 15),Z4344,(R Z7658 u118 118),(R u15 Z735 15)⟩,⟨(R u96 Z1528 96),(R Z5233 u90 90),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u113 Z2528 113),(R Z6064 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3456,Z6833,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3722,Z7069,(R u65 Z130 65)⟩,⟨Z1025,Z4662,Z1025,Z1025⟩,⟨Z2007,Z5406,Z2007,Z2007⟩,⟨(R u127 Z2841 127),Z6319,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z349,Z3980,(R Z7200 u118 118),Z349⟩,⟨(R u24 Z1198 24),Z4806,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2153,(R Z5585 u90 90),Z2153,Z2153⟩,⟨(R u63 Z3037 63),(R Z6568 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4208,Z7425,(R u108 (R u76 Z607 76) 108)⟩,⟨Z1394,Z5124,Z1394,Z1394⟩,⟨(R Z2369 u38 38),Z5872,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3251 127),Z6749,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4392 u90 90),Z7722,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),Z5288,(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R u52 (R u49 Z2544 49) 52),Z6112,(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,⟨Z3506,(R Z6867 u118 118),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3582,(R Z6915 u118 118),(R u65 Z21 65)⟩,⟨Z922,Z4442,Z7776,Z922⟩,⟨(R Z1813 u100 100),Z5310,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2645 u116 116),Z6168,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u65 Z232 65),Z3769,Z7117,(R u65 Z232 65)⟩,⟨Z1082,Z4700,Z1082,Z1082⟩,⟨(R u36 Z2048 36),Z5451,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z6428,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z434 65),Z4036,Z7242,(R u65 Z434 65)⟩,⟨Z1287,Z4884,Z1287,Z1287⟩,⟨(R Z2212 u44 44),Z5704,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3127 63),Z6628,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z688,Z4264,Z7569,Z688⟩,⟨Z1465,Z5193,Z1465,Z1465⟩,⟨(R u102 Z2394 102),(R Z5992 u98 98),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3296 127),Z6780,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,(R Z6995 u98 98),(R u1 Z38 1)⟩,⟨(R u24 Z971 24),Z4492,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1886,(R Z5336 u90 90),Z1886,Z1886⟩,⟨(R u49 Z2719 49),Z6219,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z281,Z3858,Z7144,Z281⟩,⟨Z1110,Z4761,Z1110,Z1110⟩,⟨Z2084,Z5507,Z2084,Z2084⟩,⟨Z2966,(R Z6487 u118 118),Z2966,Z2966⟩⟩,⟨⟨(R Z483 u12 12),Z4142,Z7279,(R Z483 u12 12)⟩,⟨Z1304,Z5058,Z1304,Z1304⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5838,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3199,Z6699,Z3199,Z3199⟩⟩,⟨⟨Z716,Z4306,Z7617,Z716⟩,⟨Z1500,Z5215,Z1500,Z1500⟩,⟨(R Z2479 u44 44),Z6032,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3355,(R Z6819 u98 98),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3690,Z7044,(R u1 Z91 1)⟩,⟨(R u52 Z990 52),Z4636,(R u52 Z990 52),(R u52 Z990 52)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u118 118),Z5393,(R (R u102 (R Z1971 u98 98) 102) u118 118),(R (R u102 (R Z1971 u98 98) 102) u118 118)⟩,⟨(R Z2778 u38 38),Z6267,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u15 Z308 15),Z3882,Z7181,(R u15 Z308 15)⟩,⟨(R (R Z1177 u88 88) u95 95),Z4787,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2130,(R Z5573 u90 90),Z2130,Z2130⟩,⟨Z3012,(R Z6536 u98 98),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z551 79),Z4188,Z7369,(R u79 Z551 79)⟩,⟨Z1366,Z5084,Z1366,Z1366⟩,⟨Z2347,Z5856,Z2347,Z2347⟩,⟨(R Z3229 u118 118),Z6732,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z750 79),Z4354,(R Z7683 u118 118),(R u79 Z750 79)⟩,⟨Z1535,Z5243,Z1535,Z1535⟩,⟨(R u113 Z2532 113),Z6075,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3465,(R Z6839 u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3737,Z7081,(R Z162 u12 12)⟩,⟨Z1051,Z4669,Z1051,Z1051⟩,⟨Z2015,Z5411,Z2015,Z2015⟩,⟨(R u127 Z2850 127),Z6335,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u24 Z369 24),Z3988,(R Z7217 u98 98),(R u24 Z369 24)⟩,⟨(R u24 Z1205 24),Z4812,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2158 u44 44),Z5634,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3056 127),Z6576,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4236,Z7433,(R u15 Z619 15)⟩,⟨Z1409,Z5168,Z1409,Z1409⟩,⟨(R Z2374 u38 38),Z5956,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3257 127),(R Z6754 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4404 u90 90),(R Z7734 u98 98),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5293,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2548 49),Z6124,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3525,Z6880,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R Z6944 u118 118),(R u65 Z25 65)⟩,⟨Z948,Z4452,Z7783,Z948⟩,⟨(R u36 Z1819 36),Z5314,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u52 Z2658 52),Z6188,(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨(R u65 Z239 65),Z3794,(R Z7126 u118 118),(R u65 Z239 65)⟩,⟨(R u24 Z1087 24),Z4710,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u102 Z2058 102),Z5491,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u49 Z2932 49),Z6448,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4044,(R Z7248 u98 98),(R u65 Z446 65)⟩,⟨Z1292,Z4888,Z1292,Z1292⟩,⟨(R u108 Z2223 108),Z5819,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3154 127),(R Z6647 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z693,Z4284,(R Z7578 u98 98),Z693⟩,⟨Z1471,Z5200,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6000,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z6784,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3654,(R Z7007 u118 118),(R u1 Z42 1)⟩,⟨(R u24 Z976 24),Z4502,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z1896 u38 38),Z5340,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2744 113),Z6231,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z285,Z3863,Z7152,Z285⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z4770 u90 90),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2104,(R Z5520 u90 90),Z2104,Z2104⟩,⟨Z2977,(R Z6496 u98 98),Z2977,Z2977⟩⟩,⟨⟨(R u76 Z496 76),Z4162,Z7320,(R u76 Z496 76)⟩,⟨Z1308,Z5066,Z1308,Z1308⟩,⟨Z2318,Z5843,Z2318,Z2318⟩,⟨Z3203,Z6713,Z3203,Z3203⟩⟩,⟨⟨(R Z720 u80 80),(R Z4314 u90 90),(R Z7643 u98 98),(R Z720 u80 80)⟩,⟨Z1508,Z5221,Z1508,Z1508⟩,⟨(R u49 Z2509 49),Z6040,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3380,Z6823,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3703,(R Z7051 u118 118),(R u65 Z115 65)⟩,⟨Z1010,Z4646,Z1010,Z1010⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u118 118),Z5397,(R (R u102 (R Z1976 u98 98) 102) u118 118),(R (R u102 (R Z1976 u98 98) 102) u118 118)⟩,⟨(R u63 Z2814 63),(R Z6287 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3895,Z7190,(R u79 Z331 79)⟩,⟨(R u24 Z1183 24),Z4794,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2135,(R Z5577 u90 90),Z2135,Z2135⟩,⟨(R Z3016 u90 90),(R Z6544 u98 98),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u76 Z593 76),Z4196,(R Z7397 u118 118),(R u76 Z593 76)⟩,⟨Z1375,Z5095,Z1375,Z1375⟩,⟨Z2352,Z5863,Z2352,Z2352⟩,⟨(R u63 Z3237 63),(R Z6738 u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),Z4362,(R Z7690 u98 98),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z1546,Z5250,Z1546,Z1546⟩,⟨(R u113 Z2536 113),Z6088,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3491,(R (R Z6846 u98 98) u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3745,Z7098,(R u76 Z178 76)⟩,⟨Z1058,Z4676,Z1058,Z1058⟩,⟨Z2025,Z5415,Z2025,Z2025⟩,⟨(R u52 Z2860 52),Z6347,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z383,Z4000,(R Z7225 u118 118),Z383⟩,⟨Z1248,(R Z4822 u90 90),Z1248,Z1248⟩,⟨(R u108 Z2166 108),Z5647,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3063 127),Z6588,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4244,(R (R Z7451 u98 98) u118 118),(R u79 Z645 79)⟩,⟨(R u96 Z1425 96),Z5177,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u102 Z2379 102),Z5964,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3264,Z6763,Z3264,Z3264⟩⟩,⟨⟨Z886,(R Z4411 u90 90),(R Z7740 u98 98),Z886⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5297,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2576 113),(R Z6132 u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3547,Z6889,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3566,Z6902,(R u1 Z7 1)⟩,⟨Z903,(R Z4416 u90 90),(R Z7753 u98 98),Z903⟩,⟨Z1765,Z5303,Z1765,Z1765⟩,⟨(R u49 Z2608 49),Z6143,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3760,(R Z7108 u98 98),(R u1 Z200 1)⟩,⟨Z1074,Z4684,Z1074,Z1074⟩,⟨(R u36 Z2035 36),(R Z5427 u90 90),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u24 Z2875 24),Z6408,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4022,Z7231,(R (R Z403 u80 80) u88 88)⟩,⟨Z1274,Z4834,Z1274,Z1274⟩,⟨(R u108 Z2175 108),Z5681,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u108 Z3100 108),Z6603,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4250,(R Z7472 u118 118),(R u79 Z657 79)⟩,⟨(R u76 Z1430 76),Z5186,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2384,Z5979,Z2384,Z2384⟩,⟨(R u63 Z3270 63),(R Z6769 u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,Z6975,(R u65 Z30 65)⟩,⟨Z960,Z4466,Z7802,Z960⟩,⟨(R u52 (R u36 Z1830 36) 52),Z5325,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R u52 (R u36 Z2666 36) 52),Z6200,(R u52 (R u36 Z2666 36) 52),(R u52 (R u36 Z2666 36) 52)⟩⟩,⟨⟨(R Z270 u38 38),Z3816,(R Z7131 u98 98),(R Z270 u38 38)⟩,⟨(R u24 Z1092 24),Z4724,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2066,Z5499,Z2066,Z2066⟩,⟨(R u113 Z2952 113),Z6460,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z455,Z4126,(R Z7256 u98 98),Z455⟩,⟨Z1297,Z4898,Z1297,Z1297⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5827,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3175,Z6660,Z3175,Z3175⟩⟩,⟨⟨Z702,Z4296,(R Z7593 u98 98),Z702⟩,⟨Z1483,Z5205,Z1483,Z1483⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6015,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3321,Z6807,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3666,Z7033,(R u65 Z63 65)⟩,⟨(R u24 Z982 24),Z4622,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u102 Z1906 102),Z5351,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2764,Z6248,Z2764,Z2764⟩⟩,⟨⟨Z290,Z3874,Z7169,Z290⟩,⟨(R u24 Z1133 24),Z4780,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2110,(R Z5563 u90 90),Z2110,Z2110⟩,⟨Z2986,Z6512,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z529 15),Z4172,Z7334,(R u15 Z529 15)⟩,⟨Z1343,Z5072,Z1343,Z1343⟩,⟨Z2330,Z5848,Z2330,Z2330⟩,⟨Z3216,Z6720,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z730 15),Z4324,(R (R Z7650 u98 98) u118 118),(R u15 Z730 15)⟩,⟨Z1519,(R Z5229 u90 90),Z1519,Z1519⟩,⟨(R u113 Z2525 113),Z6059,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3420,Z6830,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,Z7062,(R u65 Z127 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z4656,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2002,Z5402,Z2002,Z2002⟩,⟨(R u127 Z2834 127),(R Z6311 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3955,Z7195,(R u79 Z343 79)⟩,⟨(R u24 Z1192 24),(R Z4799 u90 90),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2144,(R Z5582 u90 90),Z2144,Z2144⟩,⟨(R u63 Z3025 63),(R (R Z6563 u98 98) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4202,(R Z7421 u118 118),(R u108 (R u76 Z601 76) 108)⟩,⟨(R Z1390 u95 95),(R Z5111 u90 90),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2361,Z5869,Z2361,Z2361⟩,⟨(R u127 Z3248 127),(R Z6746 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4374 u90 90),(R Z7710 u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u96 Z1645 96),Z5256,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2541,Z6103,Z2541,Z2541⟩,⟨Z3500,(R Z6854 u118 118),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3578,(R Z6907 u98 98),(R u1 Z18 1)⟩,⟨(R Z914 u90 90),Z4424,(R Z7765 u98 98),(R Z914 u90 90)⟩,⟨Z1808,Z5307,Z1808,Z1808⟩,⟨(R u113 Z2634 113),Z6156,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3764,Z7112,(R u65 Z225 65)⟩,⟨(R u24 Z1078 24),Z4694,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2039,Z5440,Z2039,Z2039⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z6419,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u1 Z414 1),Z4030,Z7239,(R u1 Z414 1)⟩,⟨(R Z1283 u90 90),Z4846,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2189,Z5694,Z2189,Z2189⟩,⟨Z3124,(R Z6623 u118 118),Z3124,Z3124⟩⟩,⟨⟨Z669,(R Z4258 u90 90),(R Z7488 u118 118),Z669⟩,⟨(R u76 Z1440 76),Z5190,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u102 Z2391 102),Z5987,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3293 127),Z6775,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z35,Z3637,(R Z6990 u118 118),Z35⟩,⟨Z967,Z4486,Z7839,Z967⟩,⟨(R (R u36 Z1840 36) u44 44),(R Z5332 u90 90),(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u49 Z2705 49),Z6208,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z275,Z3847,Z7138,Z275⟩,⟨Z1096,Z4751,Z1096,Z1096⟩,⟨Z2076,Z5504,Z2076,Z2076⟩,⟨(R u113 Z2958 113),Z6471,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z478,(R Z4136 u90 90),Z7264,Z478⟩,⟨Z1301,Z4902,Z1301,Z1301⟩,⟨(R u108 Z2280 108),Z5834,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3196,Z6672,Z3196,Z3196⟩⟩,⟨⟨Z707,Z4302,Z7604,Z707⟩,⟨(R Z1496 u95 95),Z5209,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2476 u44 44),Z6027,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3327,(R Z6816 u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3683,Z7041,(R u65 Z69 65)⟩,⟨(R u52 Z986 52),Z4630,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u102 Z1954 102),Z5361,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2775,Z6260,Z2775,Z2775⟩⟩,⟨⟨Z294,Z3879,Z7177,Z294⟩,⟨Z1171,Z4784,Z1171,Z1171⟩,⟨Z2122,(R Z5569 u90 90),Z2122,Z2122⟩,⟨Z3002,Z6531,Z3002,Z3002⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4180,(R Z7353 u98 98),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1362,Z5076,Z1362,Z1362⟩,⟨Z2343,Z5852,Z2343,Z2343⟩,⟨(R Z3225 u118 118),(R Z6729 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z741 15),Z4348,Z7672,(R u15 Z741 15)⟩,⟨(R u96 Z1529 96),(R Z5234 u90 90),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2529 113),Z6067,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3458,Z6835,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z139,Z3724,Z7070,Z139⟩,⟨Z1026,Z4663,Z1026,Z1026⟩,⟨Z2009,Z5407,Z2009,Z2009⟩,⟨(R u127 Z2846 127),Z6320,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z353,Z3982,Z7201,Z353⟩,⟨(R u24 Z1201 24),Z4809,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2154,(R Z5586 u90 90),Z2154,Z2154⟩,⟨(R u127 Z3049 127),Z6571,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4224,Z7428,(R u108 (R u76 Z611 76) 108)⟩,⟨Z1396,Z5125,Z1396,Z1396⟩,⟨(R Z2370 u38 38),Z5890,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3253 127),Z6751,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4396 u90 90),(R Z7728 u118 118),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),Z5289,(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96)⟩,⟨(R u52 (R u49 Z2545 49) 52),Z6119,(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩,⟨Z3517,Z6868,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,Z6916,(R u65 Z22 65)⟩,⟨Z939,Z4444,Z7778,Z939⟩,⟨(R Z1814 u100 100),Z5311,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u52 Z2652 52),Z6172,(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨(R u65 Z233 65),Z3771,(R Z7118 u98 98),(R u65 Z233 65)⟩,⟨Z1083,Z4704,Z1083,Z1083⟩,⟨(R u36 Z2049 36),Z5452,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2912,Z6435,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z437 65),Z4038,Z7244,(R u65 Z437 65)⟩,⟨Z1289,Z4885,Z1289,Z1289⟩,⟨(R Z2214 u44 44),Z5705,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3128 63),Z6631,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z689,Z4266,Z7571,Z689⟩,⟨Z1468,(R Z5194 u90 90),Z1468,Z1468⟩,⟨Z2397,Z5995,Z2397,Z2397⟩,⟨(R u127 (R u96 Z3297 96) 127),Z6781,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,(R (R Z6999 u98 98) u118 118),(R u1 Z39 1)⟩,⟨Z972,Z4494,Z972,Z972⟩,⟨(R Z1892 u38 38),(R Z5337 u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2738 113),Z6220,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3859,Z7146,(R u102 Z282 102)⟩,⟨Z1119,Z4765,Z1119,Z1119⟩,⟨Z2089,Z5508,Z2089,Z2089⟩,⟨Z2969,(R Z6488 u118 118),Z2969,Z2969⟩⟩,⟨⟨Z484,Z4144,Z7282,Z484⟩,⟨Z1305,(R Z5059 u90 90),Z1305,Z1305⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5839,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3200,Z6700,Z3200,Z3200⟩⟩,⟨⟨Z717,Z4308,Z7629,Z717⟩,⟨Z1505,Z5218,Z1505,Z1505⟩,⟨(R u108 Z2491 108),Z6035,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3372,Z6820,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3694,Z7046,(R u1 Z92 1)⟩,⟨Z998,Z4638,Z998,Z998⟩,⟨(R u102 (R Z1972 u98 98) 102),Z5394,(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,⟨(R Z2779 u38 38),Z6272,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u15 Z309 15),Z3883,(R Z7186 u118 118),(R u15 Z309 15)⟩,⟨(R (R Z1179 u88 88) u95 95),Z4791,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2131,(R Z5574 u90 90),Z2131,Z2131⟩,⟨(R Z3013 u90 90),(R Z6539 u98 98),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z555 79),Z4190,Z7382,(R u79 Z555 79)⟩,⟨Z1367,Z5085,Z1367,Z1367⟩,⟨Z2348,Z5857,Z2348,Z2348⟩,⟨(R u63 Z3232 63),Z6735,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4356,Z7684,(R u79 Z751 79)⟩,⟨(R u96 Z1540 96),Z5244,(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨(R u113 Z2533 113),Z6079,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3467,(R Z6841 u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3739,Z7095,(R u76 Z172 76)⟩,⟨Z1052,Z4670,Z1052,Z1052⟩,⟨Z2016,Z5412,Z2016,Z2016⟩,⟨(R u127 Z2852 127),Z6336,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u24 Z372 24),(R Z3994 u90 90),Z7218,(R u24 Z372 24)⟩,⟨(R (R u24 Z1207 24) u32 32),(R Z4813 u90 90),(R (R u24 Z1207 24) u32 32),(R (R u24 Z1207 24) u32 32)⟩,⟨(R Z2159 u44 44),Z5635,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3057 127),Z6579,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4238,(R Z7442 u118 118),(R u15 Z621 15)⟩,⟨(R (R Z1415 u12 12) u32 32),Z5173,(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨(R u102 Z2376 102),Z5959,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3258 127),Z6755,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z864,(R Z4408 u90 90),(R Z7735 u98 98),Z864⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5294,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),Z6127,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3536,(R Z6883 u118 118),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,Z6959,(R u65 Z26 65)⟩,⟨Z949,Z4456,Z7786,Z949⟩,⟨(R u52 (R u36 Z1821 36) 52),Z5315,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R u52 (R u36 Z2661 36) 52),Z6192,(R u52 (R u36 Z2661 36) 52),(R u52 (R u36 Z2661 36) 52)⟩⟩,⟨⟨Z244,Z3799,Z7127,Z244⟩,⟨(R u24 Z1088 24),Z4712,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u102 Z2059 102),Z5492,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u113 Z2940 113),Z6452,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4046,(R Z7250 u98 98),(R u65 Z447 65)⟩,⟨Z1293,Z4891,Z1293,Z1293⟩,⟨(R u108 Z2224 108),Z5820,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3162 127),(R Z6648 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z694,Z4286,Z7584,Z694⟩,⟨Z1478,Z5201,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6003,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3317,Z6786,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3656,Z7008,(R u1 Z43 1)⟩,⟨(R u52 (R u24 Z977 24) 52),Z4504,(R u52 (R u24 Z977 24) 52),(R u52 (R u24 Z977 24) 52)⟩,⟨Z1897,Z5345,Z1897,Z1897⟩,⟨(R u113 Z2745 113),Z6232,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3864,(R Z7156 u118 118),(R u102 Z286 102)⟩,⟨(R (R Z1126 u88 88) u118 118),Z4771,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2105,(R Z5528 u90 90),Z2105,Z2105⟩,⟨Z2978,Z6500,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z498 76),Z4164,Z7321,(R u76 Z498 76)⟩,⟨Z1311,Z5068,Z1311,Z1311⟩,⟨Z2319,Z5844,Z2319,Z2319⟩,⟨Z3209,Z6714,Z3209,Z3209⟩⟩,⟨⟨(R Z721 u80 80),(R Z4316 u90 90),(R Z7644 u98 98),(R Z721 u80 80)⟩,⟨Z1509,(R Z5222 u90 90),Z1509,Z1509⟩,⟨(R u49 Z2510 49),Z6044,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3395,Z6825,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3704,Z7052,(R u65 Z116 65)⟩,⟨(R Z1017 u88 88),Z4648,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1977,Z5398,Z1977,Z1977⟩,⟨(R u63 Z2815 63),(R Z6288 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3911,Z7191,(R u79 Z334 79)⟩,⟨(R u24 Z1185 24),Z4795,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2136,(R Z5578 u90 90),Z2136,Z2136⟩,⟨(R Z3017 u90 90),(R Z6547 u98 98),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4197 u90 90),Z7411,(R u76 Z594 76)⟩,⟨Z1376,Z5099,Z1376,Z1376⟩,⟨Z2354,Z5864,Z2354,Z2354⟩,⟨(R u63 Z3238 63),Z6739,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4364,(R (R Z7695 u98 98) u118 118),(R u15 Z760 15)⟩,⟨(R Z1551 u90 90),Z5251,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2537 113),(R Z6095 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3493,(R Z6847 u98 98),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3746,Z7100,(R u76 Z181 76)⟩,⟨Z1063,Z4678,Z1063,Z1063⟩,⟨Z2027,Z5416,Z2027,Z2027⟩,⟨(R u24 Z2863 24),Z6348,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z386,Z4002,Z7226,Z386⟩,⟨Z1259,(R Z4823 u90 90),Z1259,Z1259⟩,⟨Z2168,Z5648,Z2168,Z2168⟩,⟨Z3068,(R Z6595 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z646 79),Z4245,(R Z7452 u98 98),(R u79 Z646 79)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z5179,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2380,Z5967,Z2380,Z2380⟩,⟨(R u63 Z3265 63),Z6764,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z887,(R Z4412 u90 90),(R Z7747 u98 98),Z887⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5299,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2593 u98 98) u116 116) u118 118),Z6135,(R (R (R Z2593 u98 98) u116 116) u118 118),(R (R (R Z2593 u98 98) u116 116) u118 118)⟩,⟨Z3553,(R Z6891 u98 98),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3572,Z6904,(R u1 Z8 1)⟩,⟨(R Z911 u90 90),(R Z4418 u90 90),(R Z7755 u98 98),(R Z911 u90 90)⟩,⟨(R u36 Z1770 36),Z5304,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2610 49),Z6147,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3761,Z7109,(R u1 Z201 1)⟩,⟨Z1075,Z4688,Z1075,Z1075⟩,⟨(R u36 Z2036 36),(R Z5428 u90 90),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u52 (R u24 Z2878 24) 52),(R Z6411 u98 98),(R u52 (R u24 Z2878 24) 52),(R u52 (R u24 Z2878 24) 52)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4024,(R Z7236 u118 118),(R (R Z404 u80 80) u88 88)⟩,⟨Z1277,Z4835,Z1277,Z1277⟩,⟨(R u108 Z2178 108),Z5683,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u108 Z3109 108),Z6607,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4252,Z7473,(R u79 Z658 79)⟩,⟨(R u96 (R u76 Z1437 76) 96),Z5187,(R u96 (R u76 Z1437 76) 96),(R u96 (R u76 Z1437 76) 96)⟩,⟨(R u102 Z2385 102),Z5980,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u63 Z3272 63),Z6771,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R Z6980 u118 118),(R u65 Z31 65)⟩,⟨Z964,Z4468,Z7814,Z964⟩,⟨(R u36 Z1831 36),Z5326,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u52 (R u36 Z2667 36) 52),Z6203,(R u52 (R u36 Z2667 36) 52),(R u52 (R u36 Z2667 36) 52)⟩⟩,⟨⟨(R Z271 u38 38),Z3817,(R Z7133 u98 98),(R Z271 u38 38)⟩,⟨Z1093,Z4726,Z1093,Z1093⟩,⟨(R u102 Z2070 102),Z5500,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u113 Z2953 113),Z6463,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z459,Z4128,Z7258,Z459⟩,⟨Z1298,Z4899,Z1298,Z1298⟩,⟨(R u108 Z2274 108),Z5828,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3177,(R Z6667 u118 118),Z3177,Z3177⟩⟩,⟨⟨Z703,Z4298,(R Z7596 u98 98),Z703⟩,⟨Z1490,Z5206,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6016,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3324,(R Z6808 u98 98),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3668,(R Z7036 u118 118),(R u65 Z64 65)⟩,⟨(R u52 (R u24 Z983 24) 52),Z4624,(R u52 (R u24 Z983 24) 52),(R u52 (R u24 Z983 24) 52)⟩,⟨Z1911,Z5356,Z1911,Z1911⟩,⟨Z2768,Z6251,Z2768,Z2768⟩⟩,⟨⟨(R u102 Z291 102),Z3875,(R Z7172 u118 118),(R u102 Z291 102)⟩,⟨Z1155,Z4781,Z1155,Z1155⟩,⟨Z2115,(R Z5564 u90 90),Z2115,Z2115⟩,⟨Z2989,Z6519,Z2989,Z2989⟩⟩,⟨⟨(R u15 Z531 15),Z4173,Z7337,(R u15 Z531 15)⟩,⟨Z1344,Z5073,Z1344,Z1344⟩,⟨Z2338,Z5849,Z2338,Z2338⟩,⟨Z3219,(R Z6721 u98 98),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z731 15),Z4340,(R Z7651 u98 98),(R u15 Z731 15)⟩,⟨Z1520,(R Z5231 u90 90),Z1520,Z1520⟩,⟨(R u113 Z2526 113),Z6060,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3451,Z6831,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3718,(R Z7066 u118 118),(R u65 Z128 65)⟩,⟨(R (R Z1022 u88 88) u116 116),Z4660,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2004,Z5404,Z2004,Z2004⟩,⟨(R u127 Z2837 127),(R Z6312 u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3966,Z7196,(R u79 Z344 79)⟩,⟨(R u24 Z1194 24),Z4800,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2145,(R Z5583 u90 90),Z2145,Z2145⟩,⟨(R u63 Z3031 63),(R (R Z6564 u98 98) u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u76 Z605 76),Z4204,Z7422,(R u76 Z605 76)⟩,⟨(R Z1392 u95 95),(R Z5112 u90 90),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2364,Z5870,Z2364,Z2364⟩,⟨(R u127 Z3249 127),Z6747,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4376 u90 90),(R Z7716 u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),Z5257,(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96)⟩,⟨(R u52 (R u49 Z2542 49) 52),Z6104,(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,⟨Z3501,Z6855,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,Z6908,(R u65 Z19 65)⟩,⟨(R Z915 u90 90),Z4438,(R (R Z7768 u98 98) u118 118),(R Z915 u90 90)⟩,⟨Z1809,Z5308,Z1809,Z1809⟩,⟨(R u113 Z2635 113),(R Z6163 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3765,Z7114,(R u65 Z226 65)⟩,⟨(R u24 Z1079 24),Z4696,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2040,Z5447,Z2040,Z2040⟩,⟨(R (R Z2909 u88 88) u118 118),Z6420,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z415 1),Z4032,Z7240,(R u1 Z415 1)⟩,⟨(R Z1285 u90 90),Z4879,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2209,Z5700,Z2209,Z2209⟩,⟨(R u63 Z3125 63),(R Z6624 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z671,(R Z4260 u90 90),Z7567,Z671⟩,⟨Z1447,Z5191,Z1447,Z1447⟩,⟨(R u102 Z2392 102),Z5988,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z6777 u118 118),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R Z6992 u98 98),(R u1 Z36 1)⟩,⟨Z969,Z4488,(R Z7842 u118 118),Z969⟩,⟨Z1871,(R Z5333 u90 90),Z1871,Z1871⟩,⟨(R u49 Z2706 49),Z6211,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z276,Z3848,Z7139,Z276⟩,⟨Z1107,Z4752,Z1107,Z1107⟩,⟨(R Z2081 u100 100),Z5505,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2961,Z6472,Z2961,Z2961⟩⟩,⟨⟨(R Z480 u12 12),Z4138,(R Z7276 u118 118),(R Z480 u12 12)⟩,⟨Z1302,Z4903,Z1302,Z1302⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5835,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3197,(R Z6695 u118 118),Z3197,Z3197⟩⟩,⟨⟨Z714,Z4303,Z7608,Z714⟩,⟨(R Z1497 u95 95),Z5210,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2477 u44 44),Z6028,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3328,Z6817,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3684,Z7042,(R Z87 u98 98)⟩,⟨(R u52 (R u24 Z988 24) 52),Z4632,(R u52 (R u24 Z988 24) 52),(R u52 (R u24 Z988 24) 52)⟩,⟨(R u102 Z1959 102),Z5362,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2776 u38 38),Z6263,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z300,Z3880,Z7179,Z300⟩,⟨Z1174,(R Z4785 u90 90),Z1174,Z1174⟩,⟨Z2125,(R Z5570 u90 90),Z2125,Z2125⟩,⟨Z3003,Z6532,Z3003,Z3003⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4184,(R Z7356 u98 98),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1363,Z5081,Z1363,Z1363⟩,⟨Z2344,Z5853,Z2344,Z2344⟩,⟨(R Z3227 u118 118),Z6730,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z747 79),Z4350,(R Z7676 u118 118),(R u79 Z747 79)⟩,⟨(R u96 Z1530 96),Z5235,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2530 113),Z6068,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3460,(R Z6837 u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z141,Z3733,(R Z7072 u98 98),Z141⟩,⟨Z1046,Z4664,Z1046,Z1046⟩,⟨Z2010,Z5408,Z2010,Z2010⟩,⟨(R u127 Z2847 127),Z6323,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u24 Z356 24),Z3984,Z7215,(R u24 Z356 24)⟩,⟨(R (R u24 Z1203 24) u32 32),Z4810,(R (R u24 Z1203 24) u32 32),(R (R u24 Z1203 24) u32 32)⟩,⟨Z2155,Z5596,Z2155,Z2155⟩,⟨(R u127 Z3050 127),Z6572,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4228,Z7430,(R (R u76 Z612 76) u80 80)⟩,⟨Z1398,Z5134,Z1398,Z1398⟩,⟨(R Z2372 u38 38),Z5918,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3254 127),Z6752,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4398 u90 90),Z7729,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),Z5290,(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96)⟩,⟨(R u49 Z2546 49),Z6120,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3519,Z6870,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,Z6933,(R u65 Z23 65)⟩,⟨Z940,Z4448,(R Z7780 u118 118),Z940⟩,⟨(R Z1815 u100 100),Z5312,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u52 (R u36 Z2653 36) 52),Z6176,(R u52 (R u36 Z2653 36) 52),(R u52 (R u36 Z2653 36) 52)⟩⟩,⟨⟨(R u65 Z237 65),Z3773,Z7119,(R u65 Z237 65)⟩,⟨Z1085,Z4706,Z1085,Z1085⟩,⟨Z2050,Z5486,Z2050,Z2050⟩,⟨(R u49 Z2920 49),(R Z6443 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4040,(R Z7246 u118 118),(R u65 Z440 65)⟩,⟨Z1290,Z4886,Z1290,Z1290⟩,⟨(R u108 Z2217 108),Z5817,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3140 63),Z6632,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z690,Z4268,(R Z7576 u118 118),Z690⟩,⟨Z1469,Z5195,Z1469,Z1469⟩,⟨Z2401,Z5996,Z2401,Z2401⟩,⟨(R u127 Z3298 127),Z6782,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,(R Z7000 u98 98),(R u1 Z40 1)⟩,⟨Z973,Z4496,Z973,Z973⟩,⟨(R Z1893 u38 38),(R Z5338 u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2739 113),(R Z6227 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3860,(R Z7150 u118 118),(R u102 Z283 102)⟩,⟨(R Z1123 u88 88),Z4768,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2090,(R Z5517 u90 90),Z2090,Z2090⟩,⟨Z2971,Z6492,Z2971,Z2971⟩⟩,⟨⟨(R u76 Z486 76),Z4158,Z7289,(R u76 Z486 76)⟩,⟨Z1306,Z5060,Z1306,Z1306⟩,⟨Z2295,Z5840,Z2295,Z2295⟩,⟨Z3201,(R Z6711 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R Z718 u80 80),Z4310,(R Z7632 u118 118),(R Z718 u80 80)⟩,⟨Z1506,Z5219,Z1506,Z1506⟩,⟨(R u108 Z2497 108),Z6036,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3375,Z6821,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3697,Z7047,(R u1 Z104 1)⟩,⟨Z999,Z4640,Z999,Z999⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u118 118),Z5395,(R (R u102 (R Z1973 u98 98) 102) u118 118),(R (R u102 (R Z1973 u98 98) 102) u118 118)⟩,⟨Z2806,Z6279,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z320 15),Z3885,Z7187,(R u15 Z320 15)⟩,⟨(R (R Z1180 u88 88) u95 95),Z4792,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2133,(R Z5575 u90 90),Z2133,Z2133⟩,⟨(R Z3014 u90 90),(R Z6540 u98 98),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z556 79),Z4192,Z7387,(R u79 Z556 79)⟩,⟨Z1369,Z5086,Z1369,Z1369⟩,⟨Z2349,Z5858,Z2349,Z2349⟩,⟨(R u63 Z3233 63),Z6736,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4358,(R Z7687 u118 118),(R u79 Z753 79)⟩,⟨(R u96 Z1541 96),Z5245,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u113 Z2534 113),Z6080,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3488,(R Z6842 u98 98),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z173,Z3741,Z7096,Z173⟩,⟨Z1053,Z4672,Z1053,Z1053⟩,⟨Z2019,Z5413,Z2019,Z2019⟩,⟨Z2855,(R Z6343 u118 118),Z2855,Z2855⟩⟩,⟨⟨Z375,(R Z3996 u90 90),Z7220,Z375⟩,⟨Z1235,(R Z4819 u90 90),Z1235,Z1235⟩,⟨(R u108 Z2163 108),Z5639,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3061 127),Z6580,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4240,(R Z7444 u98 98),(R u15 Z622 15)⟩,⟨(R Z1418 u12 12),Z5174,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2377,Z5960,Z2377,Z2377⟩,⟨(R u127 Z3260 127),Z6757,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z875,(R Z4409 u90 90),(R Z7737 u98 98),Z875⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5295,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2550 49),Z6128,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3545,Z6884,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3596,(R Z6961 u98 98),(R u65 Z27 65)⟩,⟨Z950,Z4458,(R Z7792 u118 118),Z950⟩,⟨(R u36 Z1822 36),Z5320,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u52 (R u36 Z2663 36) 52),(R Z6195 u98 98),(R u52 (R u36 Z2663 36) 52),(R u52 (R u36 Z2663 36) 52)⟩⟩,⟨⟨Z247,Z3810,(R Z7128 u98 98),Z247⟩,⟨(R u24 Z1089 24),Z4716,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u102 Z2060 102),Z5493,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u113 Z2943 113),(R Z6455 u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4048,(R Z7251 u98 98),(R u65 Z449 65)⟩,⟨Z1294,Z4894,Z1294,Z1294⟩,⟨Z2241,Z5822,Z2241,Z2241⟩,⟨(R u127 Z3163 127),Z6649,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z695,Z4288,Z7587,Z695⟩,⟨Z1479,Z5202,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6004,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3318,(R Z6791 u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,(R Z7020 u118 118),(R u1 Z44 1)⟩,⟨(R u52 Z979 52),Z4508,(R u52 Z979 52),(R u52 Z979 52)⟩,⟨(R u102 Z1899 102),Z5348,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2750 u118 118),Z6235,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z287,Z3866,Z7157,Z287⟩,⟨(R (R Z1128 u88 88) u118 118),Z4772,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2107,(R Z5529 u90 90),Z2107,Z2107⟩,⟨Z2981,Z6503,Z2981,Z2981⟩⟩,⟨⟨(R u76 Z500 76),Z4166,Z7328,(R u76 Z500 76)⟩,⟨Z1313,Z5069,Z1313,Z1313⟩,⟨Z2326,Z5845,Z2326,Z2326⟩,⟨Z3210,Z6715,Z3210,Z3210⟩⟩,⟨⟨(R Z723 u80 80),Z4318,(R Z7645 u98 98),(R Z723 u80 80)⟩,⟨Z1510,(R Z5223 u90 90),Z1510,Z1510⟩,⟨(R u49 Z2514 49),Z6052,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3412,(R Z6827 u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3706,Z7055,(R u65 Z117 65)⟩,⟨(R (R Z1018 u88 88) u116 116),Z4650,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z1978,Z5399,Z1978,Z1978⟩,⟨(R u63 Z2823 63),Z6291,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z3919 u90 90),(R Z7192 u98 98),(R u79 Z335 79)⟩,⟨(R u24 Z1186 24),Z4796,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2141,(R Z5579 u90 90),Z2141,Z2141⟩,⟨Z3018,(R Z6548 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z4198 u90 90),Z7415,(R u108 (R u76 Z595 76) 108)⟩,⟨Z1381,Z5100,Z1381,Z1381⟩,⟨Z2355,Z5865,Z2355,Z2355⟩,⟨(R u63 Z3239 63),Z6741,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4366,(R Z7696 u98 98),(R u15 Z762 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5252,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),(R Z6096 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3495,Z6849,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3756,Z7103,(R u76 Z184 76)⟩,⟨Z1070,Z4680,Z1070,Z1070⟩,⟨Z2028,Z5417,Z2028,Z2028⟩,⟨(R u52 Z2871 52),Z6401,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z392,Z4004,Z7227,Z392⟩,⟨Z1260,(R Z4824 u90 90),Z1260,Z1260⟩,⟨Z2169,Z5650,Z2169,Z2169⟩,⟨Z3071,(R Z6596 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z647 79),Z4246,(R Z7459 u118 118),(R u79 Z647 79)⟩,⟨(R u96 Z1427 96),Z5183,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2381,Z5968,Z2381,Z2381⟩,⟨(R u63 Z3266 63),Z6766,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z888,(R Z4413 u90 90),(R Z7748 u98 98),Z888⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5300,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2594,Z6136,Z2594,Z2594⟩,⟨Z3559,Z6895,Z3559,Z3559⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35048 ok35048)
