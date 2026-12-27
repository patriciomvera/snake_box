import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s34438 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 8560172053591711318066) (lf 57349)) (node (lf 1564827) (lf 981902377450422358) (lf 1564827) (lf 1564827)) (node (lf 51132458688525) (lf 981884780365217846) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577880247) (lf 97865662087176) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268778631) (lf 878287699444989976) (lf 8707773033276978577468) (lf 10268778631)) (node (lf 1941675) (lf 100060390408208) (lf 1941675) (lf 1941675)) (node (lf 118211661586583) (lf 1117015860944044096) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007727) (lf 7231952416195958210572) (lf 1007727) (lf 1007727))) (node (node (lf 14161191059) (lf 4496818222) (lf 1044950569250947154) (lf 14161191059)) (node (lf 1515577) (lf 83567716073496) (lf 1515577) (lf 1515577)) (node (lf 1585337444088922144) (lf 12818907144) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3490077) (lf 101165002326036) (lf 3490077) (lf 3490077))) (node (node (lf 6789122479188201341064) (lf 4832362531) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11806492703664705568800) (lf 7896125283639350624284) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315742763) (lf 13154902084) (lf 7315742763) (lf 7315742763)) (node (lf 3293515) (lf 891802892347424804) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1335443) (lf 107214597963811) (lf 11946131506) (lf 1335443)) (node (lf 15100813465) (lf 1135026963804553306) (lf 15100813465) (lf 15100813465)) (node (lf 1695823) (lf 9298276005921082507318) (lf 1695823) (lf 1695823)) (node (lf 141303956054201) (lf 972885280778911752) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 11476885643) (lf 963859940656201752) (lf 891820484533469252) (lf 11476885643)) (node (lf 3959873587) (lf 7516782608) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 1117005965339246664) (lf 1794139) (lf 1794139)) (node (lf 9445859000902036996286) (lf 882782498953134092) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 237589) (lf 123156241842222) (lf 237589) (lf 237589)) (node (lf 136351858475160) (lf 918817894384107544) (lf 136351858475160) (lf 136351858475160)) (node (lf 1925315) (lf 846758100181942292) (lf 1925315) (lf 1925315)) (node (lf 3309863) (lf 945837291782946836) (lf 3309863) (lf 3309863))) (node (node (lf 14698127515) (lf 136347495432227) (lf 14698127515) (lf 14698127515)) (node (lf 112163408068740) (lf 100060390408238) (lf 112163408068740) (lf 112163408068740)) (node (lf 139104127639757) (lf 1769663) (lf 139104127639757) (lf 139104127639757)) (node (lf 3473751) (lf 11006607396) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13221568645) (lf 83565232717840) (lf 8560172056890246201400) (lf 13221568645)) (node (lf 30239724199943) (lf 819738698689216528) (lf 30239724199943) (lf 30239724199943)) (node (lf 15034073292) (lf 9298122885732774887482) (lf 15034073292) (lf 15034073292)) (node (lf 8255135803) (lf 115457848393736) (lf 8255135803) (lf 8255135803))) (node (node (lf 13758472331) (lf 878301993364799516) (lf 1062957271447470148) (lf 13758472331)) (node (lf 4094107699) (lf 1135043453861691408) (lf 4094107699) (lf 4094107699)) (node (lf 53332555817037) (lf 9150566957436944203852) (lf 53332555817037) (lf 53332555817037)) (node (lf 3162371) (lf 1044912086343974924) (lf 3162371) (lf 3162371))) (node (node (lf 10268893331) (lf 107214598111286) (lf 10268893331) (lf 10268893331)) (node (lf 9224227824150620029098) (lf 85766202310684) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1062977070777794724) (lf 11006631972) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3522871) (lf 7453250307880231714852) (lf 3522871) (lf 3522871))) (node (node (lf 85837127537679366701088780) (lf 123158389325896) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1035941177349128326) (lf 119852807749678) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 70926084186217) (lf 7305541231908302716936) (lf 70926084186217) (lf 70926084186217)) (node (lf 3539297) (lf 14496874534) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13355835527) (lf 112161125400592) (lf 1044936275599786040) (lf 13355835527)) (node (lf 1908901) (lf 918820090991050768) (lf 1908901) (lf 1908901)) (node (lf 6241804309) (lf 1117004865827602496) (lf 6241804309) (lf 6241804309)) (node (lf 14020102025499227553852) (lf 666609716838957068) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 9346855575561) (lf 1008895937198424092) (lf 13288308806) (lf 9346855575561)) (node (lf 65424767508519) (lf 927825091356901400) (lf 65424767508519) (lf 65424767508519)) (node (lf 6241755165) (lf 1117015860944175200) (lf 6241755165) (lf 6241755165)) (node (lf 3293453) (lf 8707601874500905631764) (lf 3293453) (lf 3293453))) (node (node (lf 10330428900450345598984) (lf 107214866546746) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16980091067) (lf 9150422815860589019164) (lf 16980091067) (lf 16980091067)) (node (lf 9076870068535266164902) (lf 860290895269298232) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178821) (lf 101166076067876) (lf 3178821) (lf 3178821))) (node (node (lf 270363) (lf 1008918479804039244) (lf 270363) (lf 270363)) (node (lf 99740291233317385788735498) (lf 113257214492718) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16309182643) (lf 6936714436824497684488) (lf 16309182643) (lf 16309182643)) (node (lf 3408241) (lf 7748542331546732412970) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 891810588928819250) (lf 1106053)) (node (lf 2214830105) (lf 117658683834454) (lf 2214830105) (lf 2214830105)) (node (lf 59928551661581) (lf 1135007169977516086) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150697582724241866934) (lf 7748461248061741924360) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1006739467) (lf 878301993096364056) (lf 118759873019964) (lf 1006739467)) (node (lf 1351821) (lf 1135009369000722448) (lf 1351821) (lf 1351821)) (node (lf 9076798002144061472918) (lf 1135043453861691456) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 115457138689183988937637950) (lf 828739303424589836) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14161240211) (lf 13086818350) (lf 129756465823826) (lf 14161240211)) (node (lf 35737953558553) (lf 1008889885857677336) (lf 35737953558553) (lf 35737953558553)) (node (lf 843877) (lf 860285394758287372) (lf 843877) (lf 843877)) (node (lf 3440927) (lf 7453367392674450538516) (lf 3440927) (lf 3440927))) (node (node (lf 7969822190145161576584) (lf 112161125400640) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 614467) (lf 9298077833243826683932) (lf 614467) (lf 614467)) (node (lf 15906726091) (lf 1044943978019749958) (lf 15906726091) (lf 15906726091)) (node (lf 3408207) (lf 909817290856939556) (lf 3408207) (lf 3408207)))) (node (node (node (lf 872488965) (lf 10939334723) (lf 7305757431078695960632) (lf 872488965)) (node (lf 319523) (lf 1117015863829921888) (lf 319523) (lf 319523)) (node (lf 12322920488879339913230) (lf 963872580610555962) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1153058410315055288) (lf 107761266884616) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1155085) (lf 1008913529116033048) (lf 972888583340376132) (lf 1155085)) (node (lf 7717937171) (lf 981896874993221648) (lf 7717937171) (lf 7717937171)) (node (lf 67626072694859) (lf 1135024762163740744) (lf 67626072694859) (lf 67626072694859)) (node (lf 8658067553) (lf 8560181039900245147660) (lf 8658067553) (lf 8658067553))) (node (node (lf 702645114753925252) (lf 13087146030) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 67623924949035) (lf 927825093638864920) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876069) (lf 12819005460) (lf 1876069) (lf 1876069)) (node (lf 3244331) (lf 1044916484390486036) (lf 3244331) (lf 3244331))) (node (node (lf 14698111115) (lf 138546787123235) (lf 14698111115) (lf 14698111115)) (node (lf 1630279) (lf 102259413696558) (lf 1630279) (lf 1630279)) (node (lf 16980484325) (lf 1564764) (lf 16980484325) (lf 16980484325)) (node (lf 3391835) (lf 6936741474914936373286) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221666949) (lf 89620666875920) (lf 972886383511781432) (lf 13221666949)) (node (lf 12282290311) (lf 918817891967762448) (lf 12282290311) (lf 12282290311)) (node (lf 6107619411) (lf 112155286896704) (lf 6107619411) (lf 6107619411)) (node (lf 16980598971) (lf 14496628744) (lf 16980598971) (lf 16980598971))) (node (node (lf 918820095354028164) (lf 89620667170844) (lf 129755526299716) (lf 918820095354028164)) (node (lf 4094058517) (lf 702645109585575960) (lf 4094058517) (lf 4094058517)) (node (lf 8389369947) (lf 1135019264605814860) (lf 8389369947) (lf 8389369947)) (node (lf 3227907) (lf 127552744914956) (lf 3227907) (lf 3227907))) (node (node (lf 12282159251) (lf 981884785264377910) (lf 12282159251) (lf 12282159251)) (node (lf 1548349) (lf 1008892084880785436) (lf 1548349) (lf 1548349)) (node (lf 7986798663) (lf 860288695306485802) (lf 7986798663) (lf 7986798663)) (node (lf 3440955) (lf 7305712384087305895972) (lf 3440955) (lf 3440955))) (node (node (lf 85837127663781805736230924) (lf 136350381572168) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 57729259986953) (lf 138546787123246) (lf 57729259986953) (lf 57729259986953)) (node (lf 1657395039200723052) (lf 8707493781512778776584) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3309923) (lf 6936804527508742930474) (lf 3309923) (lf 3309923)))) (node (node (node (lf 7305658333200028598407) (lf 117658683621392) (lf 129754720993336) (lf 7305658333200028598407)) (node (lf 1044936279761125512) (lf 1134992876326060048) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 186923151409172) (lf 1117005965339246656) (lf 186923151409172) (lf 186923151409172)) (node (lf 14020102025498287898684) (lf 7231862344203410636812) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1224996691971784712) (lf 1116978477548199964) (lf 972892981789605962) (lf 1224996691971784712)) (node (lf 93696104730989123407855654) (lf 1134990677302951960) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778331) (lf 860264503768612872) (lf 778331) (lf 778331)) (node (lf 3457297) (lf 6567806583544469602324) (lf 3457297) (lf 3457297))) (node (node (lf 119307280507029) (lf 927848738104918074) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564735) (lf 963856087936139292) (lf 1564735) (lf 1564735)) (node (lf 66528037642341) (lf 1062954527768805432) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342661) (lf 8560136017098110894116) (lf 3342661) (lf 3342661))) (node (node (lf 221207) (lf 1117004870861127756) (lf 221207) (lf 221207)) (node (lf 129207314784459) (lf 1135024762163740718) (lf 129207314784459) (lf 129207314784459)) (node (lf 8121147495) (lf 738665111853760520) (lf 8121147495) (lf 8121147495)) (node (lf 3506545) (lf 127554758180906) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 909824987438334002) (lf 1597573)) (node (lf 2214797329) (lf 1135024764781297750) (lf 2214797329) (lf 2214797329)) (node (lf 13758980293) (lf 100063074910262) (lf 13758980293) (lf 13758980293)) (node (lf 13872528070710259417144) (lf 101164197019656) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 2885902347) (lf 83567380529176) (lf 1044938474623041596) (lf 2885902347)) (node (lf 1941645) (lf 117653516058640) (lf 1941645) (lf 1941645)) (node (lf 136903762043033) (lf 1008918473160097864) (lf 136903762043033) (lf 136903762043033)) (node (lf 2105535) (lf 7231970430594467725324) (lf 2105535) (lf 2105535))) (node (node (lf 1677893651) (lf 113260637044782) (lf 1062977069904658536) (lf 1677893651)) (node (lf 8120705081) (lf 918817891968155672) (lf 8120705081) (lf 8120705081)) (node (lf 1990885) (lf 909832137485139980) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 8707745989688981749780) (lf 3178789) (lf 3178789))) (node (node (lf 3959660571) (lf 117658683621440) (lf 3959660571) (lf 3959660571)) (node (lf 1663171) (lf 9298140883638609985564) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 118760813355082) (lf 15772246187) (lf 15772246187)) (node (lf 3539279) (lf 945846087875969060) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1409392645) (lf 117660831105059) (lf 8560136028093227171896) (lf 1409392645)) (node (lf 1368227) (lf 136350381572208) (lf 1368227) (lf 1368227)) (node (lf 16040714439) (lf 1116994970222854202) (lf 16040714439) (lf 16040714439)) (node (lf 2056315) (lf 891787499184635912) (lf 2056315) (lf 2056315))) (node (node (lf 42332338626565) (lf 1116982327987077144) (lf 972892981386952772) (lf 42332338626565)) (node (lf 102816619585683) (lf 1117010363385823248) (lf 102816619585683) (lf 102816619585683)) (node (lf 120410684874907) (lf 1135026961187029064) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658034753) (lf 8707773006888699510796) (lf 8658034753) (lf 8658034753))) (node (node (lf 85772108734596) (lf 136352529055790) (lf 85772108734596) (lf 85772108734596)) (node (lf 103916399648939) (lf 9298140881439586730008) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315693637) (lf 882810541331480612) (lf 7315693637) (lf 7315693637)) (node (lf 3457327) (lf 129752305074196) (lf 3457327) (lf 3457327))) (node (node (lf 15944730714125) (lf 112163272884296) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217785703672605851654) (lf 1008908577555300398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 15570821224) (lf 1957999) (lf 1957999)) (node (lf 3539291) (lf 7305757421183091310630) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2617319431) (lf 100066497314832) (lf 972888582535069752) (lf 2617319431)) (node (lf 15637733541) (lf 1008889885857349648) (lf 15637733541) (lf 15637733541)) (node (lf 133605361377491) (lf 123151745351744) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846250171) (lf 8707908112678497615880) (lf 16846250171) (lf 16846250171))) (node (node (lf 3154255887) (lf 107212853280796) (lf 945864779573641286) (lf 3154255887)) (node (lf 3825508373) (lf 8264843990133075312664) (lf 3825508373) (lf 3825508373)) (node (lf 68725718605853) (lf 1135020364117442638) (lf 68725718605853) (lf 68725718605853)) (node (lf 3350935) (lf 6789140490831622602772) (lf 3350935) (lf 3350935))) (node (node (lf 14429905047) (lf 107214598438966) (lf 14429905047) (lf 14429905047)) (node (lf 4094124061) (lf 819740898383806492) (lf 4094124061) (lf 4094124061)) (node (lf 16577798375) (lf 12819185706) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 97867541135396) (lf 3350935) (lf 3350935))) (node (node (lf 103914654638229) (lf 138546787188803) (lf 103914654638229) (lf 103914654638229)) (node (lf 1663051) (lf 123151745351726) (lf 1663051) (lf 1663051)) (node (lf 7986896979) (lf 7231790284410349322248) (lf 7986896979) (lf 7986896979)) (node (lf 3309929) (lf 7453331375972059414570) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13745036271621) (lf 123156241842192) (lf 882808887232200764) (lf 13745036271621)) (node (lf 10994736874783047434250) (lf 112155286683664) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12618104422856248672278) (lf 117655261069376) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153060609606910140) (lf 8707601870102859120652) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 3422724115) (lf 1134996726765027356) (lf 1044953874362597450) (lf 3422724115)) (node (lf 101717107957911) (lf 7600878297068635340824) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827035) (lf 860288693024784392) (lf 1827035) (lf 1827035)) (node (lf 3408153) (lf 93468420816916) (lf 3408153) (lf 3408153))) (node (node (lf 101715631349909) (lf 1008908582051905594) (lf 101715631349909) (lf 101715631349909)) (node (lf 516143) (lf 1116978477548437532) (lf 516143) (lf 516143)) (node (lf 13282196222757368004680) (lf 1044940129527726140) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3293511) (lf 7748515306650433257508) (lf 3293511) (lf 3293511))) (node (node (lf 778263) (lf 981897979403911246) (lf 778263) (lf 778263)) (node (lf 8634004080183119200394) (lf 1135030259721961518) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7986896951) (lf 7231889363602151653384) (lf 7986896951) (lf 7986896951)) (node (lf 3408249) (lf 7231970451485188653106) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 115460666966066) (lf 1597575)) (node (lf 6509830161) (lf 119857707090010) (lf 6509830161) (lf 6509830161)) (node (lf 13758931085) (lf 9150503894947532996662) (lf 13758931085) (lf 13758931085)) (node (lf 1693423836756508728) (lf 8560136001704948105224) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 10403029131) (lf 918823944382414872) (lf 129754989428796) (lf 10403029131)) (node (lf 61026049810471) (lf 136347495432208) (lf 61026049810471) (lf 61026049810471)) (node (lf 1117015867454570648) (lf 963883575726948424) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2023663) (lf 103363488743436) (lf 2023663) (lf 2023663))) (node (node (lf 1946361877) (lf 117660831105070) (lf 15570108508) (lf 1946361877)) (node (lf 12416639129) (lf 1116976278525247512) (lf 12416639129) (lf 12416639129)) (node (lf 1990887) (lf 9396019212) (lf 1990887) (lf 1990887)) (node (lf 3326245) (lf 8560181044298291658772) (lf 3326245) (lf 3326245))) (node (node (lf 85232590957988797898440714) (lf 123156241842240) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 6778593349) (lf 1116978477548830748) (lf 6778593349) (lf 6778593349)) (node (lf 68727060930661) (lf 13556768842) (lf 68727060930661) (lf 68727060930661)) (node (lf 3490133) (lf 1062968270321975332) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630683653) (lf 123156241842243) (lf 7453367412465659838520) (lf 4630683653)) (node (lf 1315106069256880132) (lf 1135043456478969976) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8781650092016033906830) (lf 102262098165818) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389615675) (lf 8560199052099731406856) (lf 8389615675) (lf 8389615675))) (node (node (lf 9887797112474035109892) (lf 1135014318682636312) (lf 1044953873959944260) (lf 9887797112474035109892)) (node (lf 1089973376620322978) (lf 1135026961187029008) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1126021967331868826) (lf 136347495825480) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 17249050873) (lf 118756651794444) (lf 17249050873) (lf 17249050873))) (node (node (lf 3691192343) (lf 878304194132918326) (lf 3691192343) (lf 3691192343)) (node (lf 102816351084699) (lf 1116976278525575192) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638241477) (lf 105014367060004) (lf 15638241477) (lf 15638241477)) (node (lf 3375413) (lf 972868789983297572) (lf 3375413) (lf 3375413))) (node (node (lf 51129237020685) (lf 117653516124227) (lf 51129237020685) (lf 51129237020685)) (node (lf 118211393151111) (lf 4832362542) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943823) (lf 5460866824533992112136) (lf 16040943823) (lf 16040943823)) (node (lf 3440993) (lf 107763280150566) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9597689991) (lf 10939269136) (lf 118759604584504) (lf 9597689991)) (node (lf 12416508041) (lf 85764994203664) (lf 12416508041) (lf 12416508041)) (node (lf 1089988771729391762) (lf 963882476215304256) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727732019293) (lf 6567707499954620760076) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 5301985295) (lf 927848736091652124) (lf 1062968272603676742) (lf 5301985295)) (node (lf 1387141674337337364) (lf 837753097467314200) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 68725987057741) (lf 1008926170815397978) (lf 68725987057741) (lf 68725987057741)) (node (lf 3293449) (lf 7748371182666264117268) (lf 3293449) (lf 3293449))) (node (node (lf 31337759285257) (lf 1135014320695902262) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389140541) (lf 837755296893321244) (lf 8389140541) (lf 8389140541)) (node (lf 16040911015) (lf 1062954527366152242) (lf 16040911015) (lf 16040911015)) (node (lf 3473729) (lf 972878685588095012) (lf 3473729) (lf 3473729))) (node (node (lf 846764701413228692) (lf 963882483530252364) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 99740291233317385855918146) (lf 1008918473160097838) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16577880275) (lf 666607517815701512) (lf 16577880275) (lf 16577880275)) (node (lf 3244397) (lf 972885283060613162) (lf 3244397) (lf 3244397)))) (node (node (node (lf 9740205138888510980100) (lf 136350381572112) (lf 972886383780216892) (lf 9740205138888510980100)) (node (lf 1053944578863022218) (lf 7516569616) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 135804250415315) (lf 119854284357696) (lf 135804250415315) (lf 135804250415315)) (node (lf 1056887) (lf 6936777489418304241676) (lf 1056887) (lf 1056887))) (node (node (lf 5570453523) (lf 102265520603182) (lf 13556744266) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 9297978751853001097240) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585337444088922204) (lf 909832137216704520) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3244315) (lf 8707664924895688933396) (lf 3244315) (lf 3244315))) (node (node (lf 119309428007061) (lf 1116994973108994106) (lf 119309428007061) (lf 119309428007061)) (node (lf 11806208975238779568160) (lf 1008892084880998428) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16712016101) (lf 909834889686761540) (lf 16712016101) (lf 16712016101)) (node (lf 3490121) (lf 8707745998485074772004) (lf 3490121) (lf 3490121))) (node (node (lf 1319055) (lf 113262784806990) (lf 1319055) (lf 1319055)) (node (lf 51132458688581) (lf 100060390490166) (lf 51132458688581) (lf 51132458688581)) (node (lf 16712130791) (lf 7231925392399170682888) (lf 16712130791) (lf 16712130791)) (node (lf 3539321) (lf 103366038880306) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 90117) (lf 3416479) (lf 107764085456946) (lf 90117)) (node (lf 1826971) (lf 981902379597906006) (lf 1826971) (lf 1826971)) (node (lf 59928551710733) (lf 1008906378532094006) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577781975) (lf 6936804508817045258248) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268778629) (lf 89620398587928) (lf 111063291478076) (lf 10268778629)) (node (lf 15906349227) (lf 1116992771199516688) (lf 15906349227) (lf 15906349227)) (node (lf 9076798002144061571270) (lf 1135030259721961536) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974959) (lf 7305739392490930634764) (lf 974959) (lf 974959))) (node (node (lf 12013723795) (lf 13086752814) (lf 1062964968028864594) (lf 12013723795)) (node (lf 4362543159) (lf 918817891968090136) (lf 4362543159) (lf 4362543159)) (node (lf 17248821465) (lf 9127583752) (lf 17248821465) (lf 17248821465)) (node (lf 3522845) (lf 8560136008302017871892) (lf 3522845) (lf 3522845))) (node (node (lf 7969714099905612644488) (lf 10939334720) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1597507) (lf 8265060165114212745244) (lf 1597507) (lf 1597507)) (node (lf 7181262891) (lf 13154115652) (lf 7181262891) (lf 7181262891)) (node (lf 3342667) (lf 8560181053094384680996) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597587) (lf 100066497421366) (lf 127555295051826) (lf 1597587)) (node (lf 123156108116120) (lf 1135026965952036954) (lf 123156108116120) (lf 123156108116120)) (node (lf 61028197556295) (lf 102259413745722) (lf 61028197556295) (lf 61028197556295)) (node (lf 136904835801273) (lf 882780299929878536) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 13624369291) (lf 963877532842246168) (lf 8560181070686570725444) (lf 13624369291)) (node (lf 3691405331) (lf 136347495497744) (lf 3691405331) (lf 3691405331)) (node (lf 51133398278219) (lf 1135020364117164104) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105473) (lf 8560172032700990390284) (lf 2105473) (lf 2105473))) (node (node (lf 86321931657363) (lf 123151745310766) (lf 86321931657363) (lf 86321931657363)) (node (lf 1531963) (lf 9150503878454858579992) (lf 1531963) (lf 1531963)) (node (lf 1990851) (lf 909832138022010900) (lf 1990851) (lf 1990851)) (node (lf 3326247) (lf 115458653700116) (lf 3326247) (lf 3326247))) (node (node (lf 12550627475) (lf 136350381572160) (lf 12550627475) (lf 12550627475)) (node (lf 1026932878448541828) (lf 100063074762798) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16980484331) (lf 1769567) (lf 16980484331) (lf 16980484331)) (node (lf 3490135) (lf 8707908128071660404772) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10000375941) (lf 89620398407696) (lf 8707746009480191049784) (lf 10000375941)) (node (lf 56628540203047) (lf 837753097467133968) (lf 56628540203047) (lf 56628540203047)) (node (lf 1835214) (lf 9298167921729048674362) (lf 1835214) (lf 1835214)) (node (lf 16980599027) (lf 118756383358984) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537246853) (lf 837759151358033948) (lf 13154091076) (lf 10537246853)) (node (lf 3825623077) (lf 702645107840745496) (lf 3825623077) (lf 3825623077)) (node (lf 68725987057755) (lf 9298140910026889052236) (lf 68725987057755) (lf 68725987057755)) (node (lf 3187075) (lf 1062926485121892364) (lf 3187075) (lf 3187075))) (node (node (lf 10268893319) (lf 918834390481076278) (lf 10268893319) (lf 10268893319)) (node (lf 9224227824150620029082) (lf 85766739181596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892455) (lf 12819152934) (lf 1892455) (lf 1892455)) (node (lf 3178809) (lf 972870989006585892) (lf 3178809) (lf 3178809))) (node (node (lf 85837127663781805736280084) (lf 10939662408) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1035945575395639430) (lf 123151745286190) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13577380161132323242088) (lf 972854494452875272) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3162467) (lf 127554489745446) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11208417415) (lf 112163272884240) (lf 1062950674377703480) (lf 11208417415)) (node (lf 1515657) (lf 1008892084880637968) (lf 1515657) (lf 1515657)) (node (lf 5570600981) (lf 1135019264605519936) (lf 5570600981) (lf 5570600981)) (node (lf 14020102025499227422780) (lf 8707529812508821061644) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 18143082815497) (lf 1008913529384468508) (lf 8707908146763358076998) (lf 18143082815497)) (node (lf 30239992635415) (lf 1008889885857529880) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389369885) (lf 1135030259722092640) (lf 8389369885) (lf 8389369885)) (node (lf 3326221) (lf 90169885884436) (lf 3326221) (lf 3326221))) (node (node (lf 10330428900450345582600) (lf 918836589504331834) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 139100906021021) (lf 9297996768450533867548) (lf 139100906021021) (lf 139100906021021)) (node (lf 1908841) (lf 891817741928415288) (lf 1908841) (lf 1908841)) (node (lf 3195205) (lf 7231970443788607258660) (lf 3195205) (lf 3195205))) (node (node (lf 270359) (lf 112161125695564) (lf 270359) (lf 270359)) (node (lf 120410416455883) (lf 1117005965339246638) (lf 120410416455883) (lf 120410416455883)) (node (lf 1126035163082014898) (lf 7231862342004387381256) (lf 1126035163082014898) (lf 1126035163082014898)) (node (lf 3441009) (lf 111062083518506) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 8560181060790966075442) (lf 1138821)) (node (lf 2214830097) (lf 117660831318102) (lf 2214830097) (lf 2214830097)) (node (lf 59929625468941) (lf 918834384642572342) (lf 59929625468941) (lf 59929625468941)) (node (lf 2039929) (lf 972878683709046792) (lf 2039929) (lf 2039929))) (node (node (lf 1812045835) (lf 878304192119652376) (lf 1044953873423073340) (lf 1812045835)) (node (lf 1941669) (lf 4832362512) (lf 1941669) (lf 1941669)) (node (lf 9076798001593970114710) (lf 927853678659469384) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105595) (lf 8560117989505461846028) (lf 2105595) (lf 2105595))) (node (node (lf 14161436819) (lf 112161125400622) (lf 127557845188700) (lf 14161436819)) (node (lf 66524816023607) (lf 83570400428056) (lf 66524816023607) (lf 66524816023607)) (node (lf 106994141370981130044981282) (lf 860288693293219852) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473695) (lf 7748515297854340235284) (lf 3473695) (lf 3473695))) (node (node (lf 7969822190145161560200) (lf 112163272884288) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 680003) (lf 8265105201110486532124) (lf 680003) (lf 680003)) (node (lf 16040943819) (lf 1062958376529264710) (lf 16040943819) (lf 16040943819)) (node (lf 3440975) (lf 8707773020082839044132) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1409359877) (lf 112163272884259) (lf 7748479288848530505784) (lf 1409359877)) (node (lf 352291) (lf 1117015865977405536) (lf 352291) (lf 352291)) (node (lf 13893198023) (lf 981886979388473402) (lf 13893198023) (lf 13893198023)) (node (lf 1121531562716496056) (lf 7453376393276635529224) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 15944059559947) (lf 89620399128600) (lf 909834883042984004) (lf 15944059559947)) (node (lf 32439284424723) (lf 1117004865827602448) (lf 32439284424723) (lf 32439284424723)) (node (lf 67626072694811) (lf 1008926169741606984) (lf 67626072694811) (lf 67626072694811)) (node (lf 8658067521) (lf 108861046964236) (lf 8658067521) (lf 8658067521))) (node (node (lf 85772108734610) (lf 136347495284771) (lf 85772108734610) (lf 85772108734610)) (node (lf 67623924883483) (lf 9150512885654113337368) (lf 67623924883483) (lf 67623924883483)) (node (lf 7315726437) (lf 860280998322323492) (lf 7315726437) (lf 7315726437)) (node (lf 3309867) (lf 1062930883168403476) (lf 3309867) (lf 3309867))) (node (node (lf 14698373275) (lf 138549404860480) (lf 14698373275) (lf 14698373275)) (node (lf 47834058006599) (lf 918836583665713198) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676941) (lf 778332) (lf 15906676941) (lf 15906676941)) (node (lf 3440987) (lf 6936777503711955402790) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221798021) (lf 107212852920336) (lf 891813887463702584) (lf 13221798021)) (node (lf 15503646887) (lf 927825091356721168) (lf 15503646887) (lf 15503646887)) (node (lf 5839151123) (lf 113254932742208) (lf 5839151123) (lf 5839151123)) (node (lf 16846315739) (lf 1044909887320719368) (lf 16846315739) (lf 16846315739))) (node (node (lf 1171471) (lf 85766403784732) (lf 7748542346939895201862) (lf 1171471)) (node (lf 3422855189) (lf 7526974227183351070744) (lf 3422855189) (lf 3422855189)) (node (lf 6241869853) (lf 9298276018015710412876) (lf 6241869853) (lf 6241869853)) (node (lf 3293443) (lf 6125057704176870785044) (lf 3293443) (lf 3293443))) (node (node (lf 14429642899) (lf 981891933365026870) (lf 14429642899) (lf 14429642899)) (node (lf 4362575931) (lf 85769423536156) (lf 4362575931) (lf 4362575931)) (node (lf 7986798631) (lf 882810541734133802) (lf 7986798631) (lf 7986798631)) (node (lf 3473723) (lf 7748434241857140441124) (lf 3473723) (lf 3473723))) (node (node (lf 86322065875085) (lf 136352529055816) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259970569) (lf 112155286896686) (lf 57729259970569) (lf 57729259970569)) (node (lf 1657395039200723048) (lf 76974940848136) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3342691) (lf 7453313361573549899818) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1122313) (lf 117660831105040) (lf 7305793462074738245692) (lf 1122313)) (node (lf 1400875) (lf 102258474074128) (lf 1400875) (lf 1400875)) (node (lf 186923151294484) (lf 1135020364117164096) (lf 186923151294484) (lf 186923151294484)) (node (lf 140754468946156) (lf 7453223273088327909388) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 1224996691971768328) (lf 1116982328255512604) (lf 945866978596896842) (lf 1224996691971768328)) (node (lf 93696104730989123407855638) (lf 819738699360550936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778327) (lf 860277697908342792) (lf 778327) (lf 778327)) (node (lf 3490065) (lf 6936741465019331723284) (lf 3490065) (lf 3490065))) (node (node (lf 119307280507017) (lf 963877535123947578) (lf 119307280507017) (lf 119307280507017)) (node (lf 532543) (lf 981870486714056732) (lf 532543) (lf 532543)) (node (lf 62129454227529) (lf 12819300408) (lf 62129454227529) (lf 62129454227529)) (node (lf 3162439) (lf 103365099356196) (lf 3162439) (lf 3162439))) (node (node (lf 221199) (lf 1135019267223158860) (lf 221199) (lf 221199)) (node (lf 120410282221707) (lf 119854284357678) (lf 120410282221707) (lf 120410282221707)) (node (lf 8121147479) (lf 8560027915313891016712) (lf 8121147479) (lf 8121147479)) (node (lf 3539313) (lf 6936804531906789441586) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 111062620389426) (lf 1138823)) (node (lf 4362346521) (lf 1135024766928781398) (lf 4362346521) (lf 4362346521)) (node (lf 15906480331) (lf 1116992771199664182) (lf 15906480331) (lf 15906480331)) (node (lf 1693423836756623416) (lf 7231970428395444469768) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 5033385995) (lf 107212584779800) (lf 1062952873400959036) (lf 5033385995)) (node (lf 15906349197) (lf 119852807749648) (lf 15906349197) (lf 15906349197)) (node (lf 136904298930329) (lf 112157702848584) (lf 136904298930329) (lf 136904298930329)) (node (lf 2056439) (lf 7453331359479384997900) (lf 2056439) (lf 2056439))) (node (node (lf 1677893651) (lf 113254932701230) (lf 15571026024) (lf 1677893651)) (node (lf 8120639513) (lf 963853888912949272) (lf 8120639513) (lf 8120639513)) (node (lf 1876163) (lf 1044940126306500620) (lf 1876163) (lf 1876163)) (node (lf 3195173) (lf 107762072190996) (lf 3195173) (lf 3195173))) (node (node (lf 6107144219) (lf 117660831105088) (lf 6107144219) (lf 6107144219)) (node (lf 1728707) (lf 1008892085954936860) (lf 1728707) (lf 1728707)) (node (lf 9224444023324234301610) (lf 1044946177043005514) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391829) (lf 115459727441956) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483134469) (lf 119859854393379) (lf 8707709980683172020280) (lf 2483134469)) (node (lf 1400995) (lf 136352529055856) (lf 1400995) (lf 1400995)) (node (lf 13893165199) (lf 1135009369000771642) (lf 13893165199) (lf 13893165199)) (node (lf 8389615731) (lf 8707754990291166740488) (lf 8389615731) (lf 8389615731))) (node (node (lf 42333143965709) (lf 1116976278525206552) (lf 945863680062013508) (lf 42333143965709)) (node (lf 133603213631667) (lf 1135024762163740688) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003407790235) (lf 123152819290184) (lf 138003407790235) (lf 138003407790235)) (node (lf 8657969249) (lf 111060070252556) (lf 8657969249) (lf 8657969249))) (node (node (lf 1237015) (lf 138549404860462) (lf 1237015) (lf 1237015)) (node (lf 103916399648923) (lf 1008889886931681304) (lf 103916399648923) (lf 103916399648923)) (node (lf 7315693605) (lf 891817740586237988) (lf 7315693605) (lf 7315693605)) (node (lf 3506479) (lf 6789149506826970382372) (lf 3506479) (lf 3506479))) (node (node (lf 51129237069837) (lf 113260637044808) (lf 51129237069837) (lf 51129237069837)) (node (lf 98531217821732469624815622) (lf 102262098051118) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584211023) (lf 15570108511) (lf 7584211023) (lf 7584211023)) (node (lf 3318163) (lf 8707709970787567370278) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 107214597963792) (lf 909828285973217336) (lf 4764803079)) (node (lf 1515687) (lf 83570400100368) (lf 1515687) (lf 1515687)) (node (lf 133605092909203) (lf 7516782656) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846119099) (lf 127552476479496) (lf 16846119099) (lf 16846119099))) (node (node (lf 5301739535) (lf 918823944650850332) (lf 8560235114981610897478) (lf 5301739535)) (node (lf 4093943829) (lf 702645112269930520) (lf 4093943829) (lf 4093943829)) (node (lf 6510321741) (lf 9298276019115222040654) (lf 6510321741) (lf 6510321741)) (node (lf 3178761) (lf 6936714443421567451156) (lf 3178761) (lf 3178761))) (node (node (lf 7896026202252887867526) (lf 1116992774085738550) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8389107771) (lf 7527091322972686172188) (lf 8389107771) (lf 8389107771)) (node (lf 15638257863) (lf 11409285162) (lf 15638257863) (lf 15638257863)) (node (lf 3375425) (lf 6936804524210208047140) (lf 3375425) (lf 3375425))) (node (node (lf 103914386137229) (lf 138551552344136) (lf 103914386137229) (lf 103914386137229)) (node (lf 50033081294923) (lf 7516782638) (lf 50033081294923) (lf 50033081294923)) (node (lf 7986896947) (lf 7305577260705321746440) (lf 7986896947) (lf 7986896947)) (node (lf 3342697) (lf 8560136020396645777450) (lf 3342697) (lf 3342697)))) (node (node (node (lf 40133315338245) (lf 123158389325840) (lf 8560172059089269456956) (lf 40133315338245)) (node (lf 10994736881380117200906) (lf 113254932529168) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12618104422856248573974) (lf 1117010363385823296) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139105000063164) (lf 90169349013516) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 5570207763) (lf 1135014318951071772) (lf 1062968272872112202) (lf 5570207763)) (node (lf 135802102669491) (lf 8264961083723387158552) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827031) (lf 860290892048072712) (lf 1827031) (lf 1827031)) (node (lf 3424537) (lf 6936777493816350752788) (lf 3424537) (lf 3424537))) (node (node (lf 119307817394325) (lf 1008913531397734458) (lf 119307817394325) (lf 119307817394325)) (node (lf 1564859) (lf 1134992876326354972) (lf 1564859) (lf 1564859)) (node (lf 13282196226605860044872) (lf 12819333180) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3342663) (lf 972885282657959972) (lf 3342663) (lf 3342663))) (node (node (lf 86441664369572614215221262) (lf 981897981551394894) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058123378647646346) (lf 136347495825454) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7986798679) (lf 7305676339897124077576) (lf 7986798679) (lf 7986798679)) (node (lf 3424633) (lf 846774592655032370) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204363) (lf 10939293712) (lf 118759201931314) (lf 1204363)) (node (lf 6510092321) (lf 119859854573658) (lf 6510092321) (lf 6510092321)) (node (lf 15906480269) (lf 963870383332311094) (lf 15906480269) (lf 15906480269)) (node (lf 136905775456473) (lf 103363220307976) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 13624254603) (lf 918841536568459288) (lf 7453376426261984362564) (lf 13624254603)) (node (lf 11142328850567594852366) (lf 138546787123216) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 136354006220952) (lf 981897974504865864) (lf 136354006220952) (lf 136354006220952)) (node (lf 2023615) (lf 7305793435686459179020) (lf 2023615) (lf 2023615))) (node (node (lf 1946361877) (lf 119857706909742) (lf 15838576732) (lf 1946361877)) (node (lf 16711622839) (lf 1134990677303164952) (lf 16711622839) (lf 16711622839)) (node (lf 1892547) (lf 860277698713649172) (lf 1892547) (lf 1892547)) (node (lf 3162407) (lf 108861583835156) (lf 3162407) (lf 3162407))) (node (node (lf 10537361555) (lf 123158389325888) (lf 10537361555) (lf 10537361555)) (node (lf 97926681079912863791333380) (lf 1134992876326748188) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68727060930637) (lf 14094426194) (lf 68727060930637) (lf 68727060930637)) (node (lf 3359063) (lf 14496858148) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630814725) (lf 10939662403) (lf 7748515317645549535288) (lf 4630814725)) (node (lf 1351813) (lf 1135043458626453624) (lf 1351813) (lf 1351813)) (node (lf 15101190349) (lf 1135009369000837178) (lf 15101190349) (lf 15101190349)) (node (lf 8255332443) (lf 972892977360420872) (lf 8255332443) (lf 8255332443))) (node (node (lf 9887797112474236461060) (lf 89620667023388) (lf 1062968272469459012) (lf 9887797112474236461060)) (node (lf 1089971177395601554) (lf 1135030259721961488) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1126021967331803290) (lf 138546787516488) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 17249050849) (lf 1044953870201847820) (lf 17249050849) (lf 17249050849))) (node (node (lf 5838675991) (lf 100066497396790) (lf 5838675991) (lf 5838675991)) (node (lf 138001260109995) (lf 1134990677303492632) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638241445) (lf 1044940127917113380) (lf 15638241445) (lf 15638241445)) (node (lf 3424565) (lf 91270471270436) (lf 3424565) (lf 3424565))) (node (node (lf 51131384569877) (lf 117660831105096) (lf 51131384569877) (lf 51131384569877)) (node (lf 127007486173319) (lf 112155286831150) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040911055) (lf 6051162634893771505672) (lf 16040911055) (lf 16040911055)) (node (lf 3473761) (lf 108862791794726) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10134560903) (lf 13086752784) (lf 1044953873154637880) (lf 10134560903)) (node (lf 15637733513) (lf 837755296490422288) (lf 15637733513) (lf 15637733513)) (node (lf 1089990970752647314) (lf 981896874993221696) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727732019261) (lf 6789068428839538032652) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 13892706443) (lf 963877533110681628) (lf 14497136710) (lf 13892706443)) (node (lf 1499191) (lf 83567179055128) (lf 1499191) (lf 1499191)) (node (lf 53332555702301) (lf 9298167939321234718810) (lf 53332555702301) (lf 53332555702301)) (node (lf 3326217) (lf 972867689397911572) (lf 3326217) (lf 3326217))) (node (node (lf 10330320810210796666888) (lf 102265520652346) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 68723839311901) (lf 837755297430192156) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577781959) (lf 11945893938) (lf 16577781959) (lf 16577781959)) (node (lf 3506497) (lf 828752497564123172) (lf 3506497) (lf 3506497))) (node (node (lf 846764701413228684) (lf 981896879892283468) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 99739700883462732043010058) (lf 112157702848558) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577880243) (lf 8559955857719852957704) (lf 16577880243) (lf 16577880243)) (node (lf 3309933) (lf 8560172049193664806954) (lf 3309933) (lf 3309933)))) (node (node (node (lf 9740205143286557491204) (lf 136352529055760) (lf 8560181066288524214332) (lf 9740205143286557491204)) (node (lf 1400997) (lf 136347495284752) (lf 1400997) (lf 1400997)) (node (lf 119311441748119) (lf 1117012562409111616) (lf 119311441748119) (lf 119311441748119)) (node (lf 1056879) (lf 801717705660317708) (lf 1056879) (lf 1056879))) (node (node (lf 10134659219) (lf 107214866432046) (lf 127556905664586) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 837753097870065688) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401457348640) (lf 105012488011784) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3375389) (lf 97866467393556) (lf 3375389) (lf 3375389))) (node (node (lf 119307817394313) (lf 1116999922454822970) (lf 119307817394313) (lf 119307817394313)) (node (lf 11806492703664705601592) (lf 85769423749148) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 136355080093924) (lf 107764958068804) (lf 136355080093924) (lf 136355080093924)) (node (lf 3162443) (lf 107763145932836) (lf 3162443) (lf 3162443))) (node (node (lf 1564833) (lf 1117005970372755534) (lf 1564833) (lf 1564833)) (node (lf 59928551710789) (lf 918834384642506806) (lf 59928551710789) (lf 59928551710789)) (node (lf 16712130775) (lf 7305712368694143107080) (lf 16712130775) (lf 16712130775)) (node (lf 3187075) (lf 7305793456577180106802) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90119) (lf 3441021) (lf 7748524321546269409330) (lf 90119)) (node (lf 1237135) (lf 1008923975214694486) (lf 1237135) (lf 1237135)) (node (lf 59929625468997) (lf 100063074844726) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577781943) (lf 7231952413996934955016) (lf 16577781943) (lf 16577781943))) (node (node (lf 83572078723204) (lf 107212584632344) (lf 8560235109484052758588) (lf 83572078723204)) (node (lf 15906201741) (lf 102258876825616) (lf 15906201741) (lf 15906201741)) (node (lf 8191327264458147414166) (lf 136347495825472) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974943) (lf 7453313345080875483148) (lf 974943) (lf 974943))) (node (node (lf 14161207443) (lf 4832215075) (lf 14093615186) (lf 14161207443)) (node (lf 3825655833) (lf 927825091357048856) (lf 3825655833) (lf 3825655833)) (node (lf 15101272225) (lf 860268902083624972) (lf 15101272225) (lf 15101272225)) (node (lf 3359007) (lf 103364025614356) (lf 3359007) (lf 3359007))) (node (node (lf 7969822190145161576596) (lf 4832387136) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 565315) (lf 918820093407363100) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 909835989198389318) (lf 16040960235) (lf 16040960235)) (node (lf 3457357) (lf 108862657576996) (lf 3457357) (lf 3457357)))) (node (node (node (lf 7158066364012550996100) (lf 10939293760) (lf 129754318340146) (lf 7158066364012550996100)) (node (lf 1335331) (lf 123156241973344) (lf 1335331) (lf 1335331)) (node (lf 12322920488879339946054) (lf 918836583665762362) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1153058410315186392) (lf 8560172030501967134728) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 13624500363) (lf 981874339165716504) (lf 8707755023276515573828) (lf 13624500363)) (node (lf 7717969971) (lf 138546787188752) (lf 7717969971) (lf 7717969971)) (node (lf 67626206978123) (lf 1008923970718318664) (lf 67626206978123) (lf 67626206978123)) (node (lf 8658067577) (lf 8707745985290935238668) (lf 8658067577) (lf 8658067577))) (node (node (lf 86321931657349) (lf 123158389325870) (lf 86321931657349) (lf 86321931657349)) (node (lf 33539064487979) (lf 9298077831044803428376) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990819) (lf 105013293318164) (lf 1990819) (lf 1990819)) (node (lf 3162411) (lf 118757188665364) (lf 3162411) (lf 3162411))) (node (node (lf 14698111123) (lf 136347495456832) (lf 14698111123) (lf 14698111123)) (node (lf 125357547602052) (lf 1116992771199516718) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906726093) (lf 127556167467100) (lf 15906726093) (lf 15906726093)) (node (lf 3539287) (lf 127554355527716) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13221601413) (lf 83567380201488) (lf 107764488110136) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 83567178874896) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1835212) (lf 1135009369001164858) (lf 1835212) (lf 1835212)) (node (lf 16980599019) (lf 1044953869933412360) (lf 16980599019) (lf 16980599019))) (node (node (lf 112710479093893) (lf 878304192388087836) (lf 8707908145663846449220) (lf 112710479093893)) (node (lf 3825623061) (lf 6715317487938654404632) (lf 3825623061) (lf 3825623061)) (node (lf 53332555816989) (lf 9150593979034708475980) (lf 53332555816989) (lf 53332555816989)) (node (lf 3195139) (lf 9395994636) (lf 3195139) (lf 3195139))) (node (node (lf 12282175639) (lf 918841538581725238) (lf 12282175639) (lf 12282175639)) (node (lf 9224227824150619963546) (lf 918820090991198236) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047274567) (lf 11140849702) (lf 7047274567) (lf 7047274567)) (node (lf 3359035) (lf 93469494558756) (lf 3359035) (lf 3359035))) (node (node (lf 85837127663781805736280076) (lf 7516782659) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259987013) (lf 7516717102) (lf 57729259987013) (lf 57729259987013)) (node (lf 13577380161132323242088) (lf 630578720796672008) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3195235) (lf 6936777505910978658346) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13355901063) (lf 113260637044752) (lf 12348784696) (lf 13355901063)) (node (lf 1908921) (lf 85769423388688) (lf 1908921) (lf 1908921)) (node (lf 6241689621) (lf 963883575726948416) (lf 6241689621) (lf 6241689621)) (node (lf 114852675792889672121417788) (lf 81373255860236) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1224988445433233416) (lf 89620667564060) (lf 127556637229126) (lf 1224988445433233416)) (node (lf 65424633258023) (lf 83570400280600) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718491165) (lf 1135043453861691504) (lf 68725718491165) (lf 68725718491165)) (node (lf 3375377) (lf 6936723450620822208532) (lf 3375377) (lf 3375377))) (node (node (lf 84122774184073) (lf 918841538850160698) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980091037) (lf 85766739329052) (lf 16980091037) (lf 16980091037)) (node (lf 66528037642343) (lf 909832140437930040) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227973) (lf 7305757420083579682852) (lf 3227973) (lf 3227973))) (node (node (lf 270351) (lf 112163273179212) (lf 270351) (lf 270351)) (node (lf 129206509478091) (lf 1135020364117164078) (lf 129206509478091) (lf 129206509478091)) (node (lf 2023543) (lf 7305649318299359805448) (lf 2023543) (lf 2023543)) (node (lf 3457393) (lf 14496907306) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 108863597101106) (lf 1204357)) (node (lf 4362346525) (lf 1117010366271782998) (lf 4362346525) (lf 4362346525)) (node (lf 12249124504285601153092) (lf 963870381587365942) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 66528440295481) (lf 828737104401334280) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 2885787659) (lf 83567178965016) (lf 1062968271932588092) (lf 2885787659)) (node (lf 1548429) (lf 112155286831120) (lf 1548429) (lf 1548429)) (node (lf 136904298930391) (lf 963882476215304264) (lf 136904298930391) (lf 136904298930391)) (node (lf 2105591) (lf 8707691942095406694412) (lf 2105591) (lf 2105591))) (node (node (lf 7748434236364146507923) (lf 112163272884270) (lf 129756868477020) (lf 7748434236364146507923)) (node (lf 66524279136281) (lf 1116976278525181976) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892581) (lf 882810539720867852) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 882786896999645204) (lf 3490079) (lf 3490079))) (node (node (lf 1269787) (lf 113260637044800) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 8265123215508996046876) (lf 1614019) (lf 1614019)) (node (lf 16846250187) (lf 13289119814) (lf 16846250187) (lf 16846250187)) (node (lf 3457359) (lf 111061680865316) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2483101701) (lf 112161125400643) (lf 972880885953560632) (lf 2483101701)) (node (lf 417827) (lf 1135030262339436640) (lf 417827) (lf 417827)) (node (lf 16040714443) (lf 1008908577555349562) (lf 16040714443) (lf 16040714443)) (node (lf 9445854497302006923448) (lf 7748524298456525225992) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 42332338626571) (lf 107212585173016) (lf 8560199085085080240196) (lf 42332338626571)) (node (lf 63225878437907) (lf 1117005965339246608) (lf 63225878437907) (lf 63225878437907)) (node (lf 104576584825608357357961242) (lf 119854284357704) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658034801) (lf 972888579582279692) (lf 8658034801) (lf 8658034801))) (node (node (lf 83572884127876) (lf 136350381572142) (lf 83572884127876) (lf 83572884127876)) (node (lf 94905178124558541550665754) (lf 963853890657894424) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047258181) (lf 860288694903832612) (lf 7047258181) (lf 7047258181)) (node (lf 3326251) (lf 9932865556) (lf 3326251) (lf 3326251))) (node (node (lf 8043618171440365453450) (lf 138546787147840) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217821735768226848834) (lf 927843783054671918) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16980484301) (lf 1062977068226936936) (lf 16980484301) (lf 16980484301)) (node (lf 3473755) (lf 6936804525309719674918) (lf 3473755) (lf 3473755)))) (node (node (node (lf 7231862348606289805445) (lf 10939121680) (lf 8560181064089500958776) (lf 7231862348606289805445)) (node (lf 1035927981061849222) (lf 963853888912556048) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7718264915) (lf 117653516124224) (lf 7718264915) (lf 7718264915)) (node (lf 16846315707) (lf 1062924286098636808) (lf 16846315707) (lf 16846315707))) (node (node (lf 1140973579) (lf 107212853215260) (lf 8560199086184591867974) (lf 1140973579)) (node (lf 4094107685) (lf 7895909108658213191704) (lf 4094107685) (lf 4094107685)) (node (lf 68725718605901) (lf 9150566958536455831630) (lf 68725718605901) (lf 68725718605901)) (node (lf 3318163) (lf 6272631656766815633428) (lf 3318163) (lf 3318163))) (node (node (lf 12282159239) (lf 1008913531129298998) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026781) (lf 1116978477548290076) (lf 35738222026781) (lf 35738222026781)) (node (lf 6912794663) (lf 118760074985514) (lf 6912794663) (lf 6912794663)) (node (lf 3506491) (lf 972875387053162532) (lf 3506491) (lf 3506491))) (node (node (lf 103914386186389) (lf 138546787188771) (lf 103914386186389) (lf 103914386186389)) (node (lf 1477237857281687560) (lf 113254932742190) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1657395039200706664) (lf 6051198663690790535176) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3178857) (lf 828755796099006506) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13745036271623) (lf 119857706909712) (lf 7453367414664683094076) (lf 13745036271623)) (node (lf 32438747488267) (lf 4295344144) (lf 32438747488267) (lf 32438747488267)) (node (lf 1761367) (lf 981902372551442496) (lf 1761367) (lf 1761367)) (node (lf 1153060609606910140) (lf 972867688861040652) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1204243) (lf 1116978477548462108) (lf 115462277578826) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 819738699897421848) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778319) (lf 860280996443275272) (lf 778319) (lf 778319)) (node (lf 3522833) (lf 7453250299084138692628) (lf 3522833) (lf 3522833))) (node (node (lf 119309428007063) (lf 981886984287633466) (lf 119309428007063) (lf 119309428007063)) (node (lf 516155) (lf 1008892084880932892) (lf 516155) (lf 516155)) (node (lf 66528037642313) (lf 12348809272) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211591) (lf 7305793448880598712356) (lf 3211591) (lf 3211591))) (node (node (lf 778267) (lf 1135019269370642508) (lf 778267) (lf 778267)) (node (lf 129207314800843) (lf 123152819290158) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121147447) (lf 90169080578056) (lf 8121147447) (lf 8121147447)) (node (lf 3252619) (lf 972878686527619122) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 972892980178993202) (lf 1204359)) (node (lf 6509830169) (lf 1008926174237950042) (lf 6509830169) (lf 6509830169)) (node (lf 13758980237) (lf 1135007169977581622) (lf 13758980237) (lf 13758980237)) (node (lf 1693419988264484920) (lf 7305757404690416893960) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 5033517067) (lf 89620398800920) (lf 12617220156) (lf 5033517067)) (node (lf 1062952877562298508) (lf 123151745286160) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 136354476007638) (lf 1117004865827602504) (lf 136354476007638) (lf 136354476007638)) (node (lf 2056431) (lf 846753701934104588) (lf 2056431) (lf 2056431))) (node (node (lf 1946329107) (lf 113262784528430) (lf 15839461484) (lf 1946329107)) (node (lf 66524816023577) (lf 1008889885857742872) (lf 66524816023577) (lf 66524816023577)) (node (lf 1876131) (lf 1062954524816015372) (lf 1876131) (lf 1876131)) (node (lf 3227941) (lf 7748524305053594992660) (lf 3227941) (lf 3227941))) (node (node (lf 3959644179) (lf 119857706909760) (lf 3959644179) (lf 3959644179)) (node (lf 1613893) (lf 9150593952646429409308) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 1062960575552520266) (lf 1941613) (lf 1941613)) (node (lf 3424597) (lf 118758262407204) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630618117) (lf 119857706909763) (lf 103366441533496) (lf 4630618117)) (node (lf 1466531) (lf 138549404860528) (lf 1466531) (lf 1466531)) (node (lf 16040714383) (lf 918836583665827898) (lf 16040714383) (lf 16040714383)) (node (lf 8389615723) (lf 108860778528776) (lf 8389615723) (lf 8389615723))) (node (node (lf 9887797105876965343236) (lf 1116999920173121560) (lf 115461874925636) (lf 9887797105876965343236)) (node (lf 133602945163411) (lf 1008926169741606928) (lf 133602945163411) (lf 133602945163411)) (node (lf 1126021967331868874) (lf 1117015860944044104) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8657969217) (lf 945832893736435724) (lf 8657969217) (lf 8657969217))) (node (node (lf 1677910035) (lf 138551552344110) (lf 1677910035) (lf 1677910035)) (node (lf 138001394393267) (lf 9150593950447406153752) (lf 138001394393267) (lf 138001394393267)) (node (lf 6778560549) (lf 909832139095752740) (lf 6778560549) (lf 6778560549)) (node (lf 3522863) (lf 6936723459416915230756) (lf 3522863) (lf 3522863))) (node (node (lf 18143888187405) (lf 113262784528456) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821735768159698950) (lf 1116994970222805038) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584210991) (lf 15839256684) (lf 7584210991) (lf 7584210991)) (node (lf 3375457) (lf 103365233573926) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2617434119) (lf 102265520603152) (lf 111063023042616) (lf 2617434119)) (node (lf 1368201) (lf 1116976278524854288) (lf 1368201) (lf 1368201)) (node (lf 1089990970954113218) (lf 136347495497792) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9298289549712696230074) (lf 129751499767816) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3154239499) (lf 918841536836894748) (lf 118760544108614) (lf 3154239499)) (node (lf 1387141674337452052) (lf 9150287705672744402968) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 8389402717) (lf 1117010363386036310) (lf 8389402717) (lf 8389402717)) (node (lf 3211529) (lf 7231862348601457147924) (lf 3211529) (lf 3211529))) (node (node (lf 1253401) (lf 1116999922186387510) (lf 1253401) (lf 1253401)) (node (lf 68723570860061) (lf 8264961085922410414108) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638257831) (lf 909832140035276850) (lf 15638257831) (lf 15638257831)) (node (lf 3408193) (lf 7231952429390097743908) (lf 3408193) (lf 3408193))) (node (node (lf 6936696433977169445004) (lf 927853684363739212) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 58829979639883) (lf 136347495497774) (lf 58829979639883) (lf 58829979639883)) (node (lf 8255332403) (lf 7748299118475156291592) (lf 8255332403) (lf 8255332403)) (node (lf 3178861) (lf 103365502009386) (lf 3178861) (lf 3178861)))) (node (node (node (lf 40133852274697) (lf 10939662352) (lf 8707746011679214305340) (lf 40133852274697)) (node (lf 12550758539) (lf 117653515911184) (lf 12550758539) (lf 12550758539)) (node (lf 103367511432038389123694614) (lf 1135024762163740736) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140754468831420) (lf 6936723446222775697420) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 3422773267) (lf 100066497314862) (lf 14497169482) (lf 3422773267)) (node (lf 135801968418983) (lf 819738702581776408) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827023) (lf 882810539452432392) (lf 1827023) (lf 1827023)) (node (lf 3473689) (lf 972875385979420692) (lf 3473689) (lf 3473689))) (node (node (lf 101715094446217) (lf 102265521045562) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564855) (lf 918820090991411228) (lf 1564855) (lf 1564855)) (node (lf 13282196226605860028488) (lf 12617244732) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3375433) (lf 882795693092667428) (lf 3375433) (lf 3375433))) (node (node (lf 1319067) (lf 1008919577168183374) (lf 1319067) (lf 1319067)) (node (lf 8634058124478159274122) (lf 138546787516462) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986667575) (lf 8560054936911655288840) (lf 7986667575) (lf 7986667575)) (node (lf 3449251) (lf 8560136024794692288562) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335435) (lf 107212584542232) (lf 14496972850) (lf 1335435)) (node (lf 10805813401) (lf 1117012565295038554) (lf 10805813401) (lf 10805813401)) (node (lf 130305886822541) (lf 9150593966940080570422) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905775325369) (lf 7453367386077380771848) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11476787339) (lf 927831143637172248) (lf 7748524331441874059332) (lf 11476787339)) (node (lf 11142328850567594819598) (lf 112155286896656) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1117015867454570648) (lf 1008919572671742024) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1958111) (lf 7453367388276404027404) (lf 1958111) (lf 1958111))) (node (node (lf 1677893637) (lf 119859854393390) (lf 129757942218856) (lf 1677893637)) (node (lf 136901614297241) (lf 7896125281440327368728) (lf 136901614297241) (lf 136901614297241)) (node (lf 1892515) (lf 860285395295158292) (lf 1892515) (lf 1892515)) (node (lf 3211559) (lf 8707773011286746021908) (lf 3211559) (lf 3211559))) (node (node (lf 10537361547) (lf 10939662400) (lf 10537361547) (lf 10537361547)) (node (lf 125907840311429) (lf 9298275991627431346204) (lf 125907840311429) (lf 125907840311429)) (node (lf 13429734148749317144652) (lf 14093639762) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3408215) (lf 1044925280483508260) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9463472261) (lf 136352529055779) (lf 972885284000137272) (lf 9463472261)) (node (lf 1876133) (lf 702645106632753168) (lf 1876133) (lf 1876133)) (node (lf 15034073292) (lf 9298077849736501100602) (lf 15034073292) (lf 15034073292)) (node (lf 8255332411) (lf 945830694713180168) (lf 8255332411) (lf 8255332411))) (node (node (lf 10537246859) (lf 107212853067804) (lf 14497120324) (lf 10537246859)) (node (lf 1089973376418857106) (lf 136347495825424) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956382669815962) (lf 1135043453861691464) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249018081) (lf 1062968268711362572) (lf 17249018081) (lf 17249018081))) (node (node (lf 3691175955) (lf 107214598045750) (lf 3691175955) (lf 3691175955)) (node (lf 138001260109979) (lf 9298275989428408090648) (lf 138001260109979) (lf 138001260109979)) (node (lf 15906676933) (lf 1062954526426628132) (lf 15906676933) (lf 15906676933)) (node (lf 3359031) (lf 6789167521225479897124) (lf 3359031) (lf 3359031))) (node (node (lf 51131384569869) (lf 119857706909768) (lf 51131384569869) (lf 51131384569869)) (node (lf 1035945575865442498) (lf 113254932676654) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 131407344877774) (lf 6789032397843495747592) (lf 131407344877774) (lf 131407344877774)) (node (lf 3490145) (lf 115459861659686) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13355786375) (lf 10939334672) (lf 1062968271664152632) (lf 13355786375)) (node (lf 1515685) (lf 85766202163216) (lf 1515685) (lf 1515685)) (node (lf 8929206034056095482002) (lf 1008918473160097856) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68726792364093) (lf 7231790286609372577804) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 13892706439) (lf 981874339434151964) (lf 1044943972181180486) (lf 13892706439)) (node (lf 31339772796967) (lf 83567715926040) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057693) (lf 1117012562409291866) (lf 68725987057693) (lf 68725987057693)) (node (lf 3178765) (lf 738671708923527188) (lf 3178765) (lf 3178765))) (node (node (lf 10330428900450345598996) (lf 107214866481210) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8389107741) (lf 7527109337371195686940) (lf 8389107741) (lf 8389107741)) (node (lf 16577781927) (lf 12819251250) (lf 16577781927) (lf 16577781927)) (node (lf 3522881) (lf 8560118002699601379364) (lf 3522881) (lf 3522881))) (node (node (lf 846763051944411276) (lf 981896882039767116) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 99740291179273090748661770) (lf 1117004865827602478) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846315731) (lf 81372987424776) (lf 16846315731) (lf 16846315731)) (node (lf 3342701) (lf 107763548586026) (lf 3342701) (lf 3342701)))) (node (node (node (lf 9740205143287027277830) (lf 138549404860432) (lf 108864268189756) (lf 9740205143287027277830)) (node (lf 1548459) (lf 138546786975760) (lf 1548459) (lf 1548459)) (node (lf 135804250415303) (lf 1135026961187029056) (lf 135804250415303) (lf 135804250415303)) (node (lf 1056863) (lf 97865930522636) (lf 1056863) (lf 1056863))) (node (node (lf 10403094675) (lf 4295344163) (lf 1044953874899468370) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 9150422813661565763608) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12987084341976450695200) (lf 1044940126038065160) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3391773) (lf 6936804515414115024916) (lf 3391773) (lf 3391773))) (node (node (lf 119309428072601) (lf 1135009371618508858) (lf 119309428072601) (lf 119309428072601)) (node (lf 96718788228421268288241696) (lf 1116978477548503068) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8255283307) (lf 1044942878508122180) (lf 8255283307) (lf 8255283307)) (node (lf 3195211) (lf 7748524313849688014884) (lf 3195211) (lf 3195211))) (node (node (lf 1269911) (lf 1135020366734786638) (lf 1269911) (lf 1269911)) (node (lf 42336231399437) (lf 927841584031465526) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130743) (lf 801715506637062152) (lf 16712130743) (lf 16712130743)) (node (lf 3219847) (lf 972885283597484082) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 972886383109128242) (lf 77978150488493595035746308)) (node (lf 8191210140627507527822) (lf 1008923977362178134) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 51132458639373) (lf 1116992771199598646) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577650871) (lf 7305739390291907379208) (lf 16577650871) (lf 16577650871))) (node (node (lf 1138699) (lf 819744752580083736) (lf 115461338054716) (lf 1138699)) (node (lf 1548453) (lf 1116994970222805008) (lf 1548453) (lf 1548453)) (node (lf 9076798002144061571222) (lf 138546787516480) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 909407) (lf 972878683977482252) (lf 909407) (lf 909407))) (node (node (lf 12013756563) (lf 4832387118) (lf 127557442535506) (lf 12013756563)) (node (lf 8120639543) (lf 963853888912883736) (lf 8120639543) (lf 8120639543)) (node (lf 1153045214564909216) (lf 860277698176778252) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3408159) (lf 7305793440084505690132) (lf 3408159) (lf 3408159))) (node (node (lf 7969822186296669536392) (lf 13086818368) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 581699) (lf 9150503880653881835548) (lf 581699) (lf 581699)) (node (lf 16846266603) (lf 108864469696582) (lf 16846266603) (lf 16846266603)) (node (lf 3359055) (lf 972888581192892452) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1089541) (lf 13086818339) (lf 7231970454783723536440) (lf 1089541)) (node (lf 303139) (lf 123158389456992) (lf 303139) (lf 303139)) (node (lf 12322920488879339945998) (lf 927843783054721082) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1153058410315186360) (lf 8707745983091911983112) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 7453250302387237781643) (lf 981891931351760920) (lf 108864805060676) (lf 7453250302387237781643)) (node (lf 7718002739) (lf 963882476215304208) (lf 7718002739) (lf 7718002739)) (node (lf 51133398212635) (lf 117655261069384) (lf 51133398212635) (lf 51133398212635)) (node (lf 8658067569) (lf 107761535320076) (lf 8658067569) (lf 8658067569))) (node (node (lf 702645114753925252) (lf 10939662382) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 32439015923739) (lf 8265069170114444247064) (lf 32439015923739) (lf 32439015923739)) (node (lf 8929278100447367282850) (lf 1062954525352886292) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195179) (lf 14496727060) (lf 3195179) (lf 3195179))) (node (node (lf 12550627467) (lf 136352529055808) (lf 12550627467) (lf 12550627467)) (node (lf 1026932878448541828) (lf 102258876825646) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 139104127590605) (lf 753727) (lf 139104127590605) (lf 139104127590605)) (node (lf 3359067) (lf 129753378816036) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074183301) (lf 107212584452112) (lf 7748524324844804292664) (lf 11074183301)) (node (lf 10847144912192639614982) (lf 83567715745808) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1728595) (lf 9298276008120105762874) (lf 1728595) (lf 1728595)) (node (lf 16980599003) (lf 1062968268442927112) (lf 16980599003) (lf 16980599003))) (node (node (lf 13758603405) (lf 85766202220572) (lf 127556503011396) (lf 13758603405)) (node (lf 4094058533) (lf 702645109048705048) (lf 4094058533) (lf 4094058533)) (node (lf 6241869901) (lf 1117004865827897420) (lf 6241869901) (lf 6241869901)) (node (lf 3219847) (lf 8707908114877520871436) (lf 3219847) (lf 3219847))) (node (node (lf 14429659287) (lf 927848737836482614) (lf 14429659287) (lf 14429659287)) (node (lf 9224227823600260169882) (lf 927827290380156956) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274535) (lf 860285396771553322) (lf 7047274535) (lf 7047274535)) (node (lf 3391803) (lf 6936777502612443775012) (lf 3391803) (lf 3391803))) (node (node (lf 85837127663780156267462668) (lf 13087146056) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 40136939708425) (lf 136347495432238) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657386792662171752) (lf 8559919828922833928200) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3228003) (lf 97867943788586) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13356032135) (lf 113262784528400) (lf 127555697705016) (lf 13356032135)) (node (lf 1908873) (lf 1116978477548142608) (lf 1908873) (lf 1908873)) (node (lf 186923151409220) (lf 113257214492736) (lf 186923151409220) (lf 186923151409220)) (node (lf 14020088513050138345532) (lf 6789140486433576091660) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1224996691971784716) (lf 107212853608476) (lf 129755660517446) (lf 1224996691971784716)) (node (lf 65424633159703) (lf 1116976278525034520) (lf 65424633159703) (lf 65424633159703)) (node (lf 794719) (lf 107764958093380) (lf 794719) (lf 794719)) (node (lf 3440913) (lf 91269397528596) (lf 3440913) (lf 3440913))) (node (node (lf 101715094462613) (lf 927843788759089210) (lf 101715094462613) (lf 101715094462613)) (node (lf 138551150198940) (lf 918820090991345692) (lf 138551150198940) (lf 138551150198940)) (node (lf 62129454243913) (lf 105015709237304) (lf 62129454243913) (lf 62129454243913)) (node (lf 3293509) (lf 972880884611383332) (lf 3293509) (lf 3293509))) (node (node (lf 778273) (lf 1117004868713644108) (lf 778273) (lf 778273)) (node (lf 113813212455051) (lf 117655261069358) (lf 113813212455051) (lf 113813212455051)) (node (lf 8121147507) (lf 972867688592605192) (lf 8121147507) (lf 8121147507)) (node (lf 3482023) (lf 11409260586) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 7748542335944778924082) (lf 1335429)) (node (lf 6509830173) (lf 1117010368419266646) (lf 6509830173) (lf 6509830173)) (node (lf 12249124504285601103884) (lf 1008906378532159542) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1693423836756623464) (lf 8560117987306438590472) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 5033271307) (lf 89620398735384) (lf 14497054780) (lf 5033271307)) (node (lf 1941693) (lf 113254932676624) (lf 1941693) (lf 1941693)) (node (lf 123709622509721) (lf 981896874993221704) (lf 123709622509721) (lf 123709622509721)) (node (lf 2105583) (lf 101164465455116) (lf 2105583) (lf 2105583))) (node (node (lf 1220629) (lf 113254932529187) (lf 1769564) (lf 1220629)) (node (lf 4362543129) (lf 1134990677303099416) (lf 4362543129) (lf 4362543129)) (node (lf 1925349) (lf 891817738975625228) (lf 1925349) (lf 1925349)) (node (lf 3522847) (lf 8560172037099036901396) (lf 3522847) (lf 3522847))) (node (node (lf 1946378259) (lf 113262784528448) (lf 1946378259) (lf 1946378259)) (node (lf 1630403) (lf 981870488190664732) (lf 1630403) (lf 1630403)) (node (lf 16846250155) (lf 13288333382) (lf 16846250155) (lf 16846250155)) (node (lf 3490127) (lf 972892979239469092) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4630585349) (lf 113260637044803) (lf 846777891189915704) (lf 4630585349)) (node (lf 1351843) (lf 1135030264486920288) (lf 1351843) (lf 1351843)) (node (lf 13893197967) (lf 102262098100282) (lf 13893197967) (lf 13893197967)) (node (lf 1153058409375531192) (lf 972886380290555912) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 15944059559941) (lf 1116976278524944408) (lf 8707773037675025088580) (lf 15944059559941)) (node (lf 92487031319406406267060242) (lf 117655261069328) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 104576584825608357357895706) (lf 1117012562409111624) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658034785) (lf 909804096717406220) (lf 8658034785) (lf 8658034785))) (node (node (lf 85771907383428) (lf 136347495456814) (lf 85771907383428) (lf 85771907383428)) (node (lf 94905178124558541550600218) (lf 8265123213309972791320) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258149) (lf 860290893927120932) (lf 7047258149) (lf 7047258149)) (node (lf 3359023) (lf 127553281785876) (lf 3359023) (lf 3359023))) (node (node (lf 1286173) (lf 138551552344128) (lf 1286173) (lf 1286173)) (node (lf 98530627489893313900199942) (lf 963872580610506798) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1135037413930598604) (lf 15570108479) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3490139) (lf 101166210285606) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1543577607) (lf 13086605328) (lf 108863999754296) (lf 1543577607)) (node (lf 1368229) (lf 981868287690473488) (lf 1368229) (lf 1368229)) (node (lf 63227757748243) (lf 119852807815232) (lf 63227757748243) (lf 63227757748243)) (node (lf 16846250203) (lf 9127559176) (lf 16846250203) (lf 16846250203))) (node (node (lf 1140973575) (lf 89620667236380) (lf 972892981521170502) (lf 1140973575)) (node (lf 4094107669) (lf 8043483061248158040088) (lf 4094107669) (lf 4094107669)) (node (lf 51133398229021) (lf 1117005965339525198) (lf 51133398229021) (lf 51133398229021)) (node (lf 3326211) (lf 6567779561946705330196) (lf 3326211) (lf 3326211))) (node (node (lf 14429642887) (lf 100066497790006) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311931) (lf 1134992876326207516) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040927463) (lf 1044940128319766570) (lf 16040927463) (lf 16040927463)) (node (lf 3522875) (lf 801730899799851044) (lf 3522875) (lf 3522875))) (node (node (lf 88521223348365) (lf 138549404860488) (lf 88521223348365) (lf 88521223348365)) (node (lf 1477237857281671176) (lf 117653516124206) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1990771) (lf 6936642379230459625480) (lf 1990771) (lf 1990771)) (node (lf 3211625) (lf 101166478721066) (lf 3211625) (lf 3211625)))) (node (node (node (lf 40133315338247) (lf 119859854393360) (lf 972885284268572732) (lf 40133315338247)) (node (lf 58827831894059) (lf 4832215056) (lf 58827831894059) (lf 58827831894059)) (node (lf 65426780905495) (lf 1008923970718318656) (lf 65426780905495) (lf 65426780905495)) (node (lf 140754468946108) (lf 738667310877016076) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 1543675923) (lf 1116999920441557020) (lf 118760812544074) (lf 1543675923)) (node (lf 101717107957927) (lf 7527091320773662916632) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843423) (lf 860285394489851912) (lf 1843423) (lf 1843423)) (node (lf 3375385) (lf 765693306687799316) (lf 3375385) (lf 3375385))) (node (node (lf 88520954912905) (lf 981891933633462330) (lf 88520954912905) (lf 88520954912905)) (node (lf 516151) (lf 85769423683612) (lf 516151) (lf 516151)) (node (lf 13282160193960349040712) (lf 118760075132988) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3227975) (lf 7453367401470543560740) (lf 3227975) (lf 3227975))) (node (node (lf 188431) (lf 963883583041880142) (lf 188431) (lf 188431)) (node (lf 120410416439435) (lf 1117015860944044078) (lf 120410416439435) (lf 120410416439435)) (node (lf 7986896983) (lf 6936741458422261956616) (lf 7986896983) (lf 7986896983)) (node (lf 3375481) (lf 101167015591986) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 8560235103986494619698) (lf 1335431)) (node (lf 4362346513) (lf 1008926176385433690) (lf 4362346513) (lf 4362346513)) (node (lf 15906480325) (lf 918834387058524214) (lf 15906480325) (lf 15906480325)) (node (lf 13872528070710259417144) (lf 972880882732335112) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 9597722763) (lf 107212584845336) (lf 127555966140476) (lf 9597722763)) (node (lf 25841409253391) (lf 7516717072) (lf 25841409253391) (lf 25841409253391)) (node (lf 123159866687640) (lf 1135019264605519944) (lf 123159866687640) (lf 123159866687640)) (node (lf 2056383) (lf 8707709956493916209164) (lf 2056383) (lf 2056383))) (node (node (lf 1946329107) (lf 117658683621422) (lf 1062977062656868444) (lf 1946329107)) (node (lf 11511308769138242404376) (lf 83570400493592) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1925351) (lf 12818939916) (lf 1925351) (lf 1925351)) (node (lf 3309861) (lf 891794096254402580) (lf 3309861) (lf 3309861))) (node (node (lf 6107389979) (lf 119859854393408) (lf 6107389979) (lf 6107389979)) (node (lf 5167980613) (lf 9298167905236374257692) (lf 5167980613) (lf 5167980613)) (node (lf 68727060930667) (lf 13557555274) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473749) (lf 1044953871812460580) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2483200005) (lf 123158389325859) (lf 7305793459875714990136) (lf 2483200005)) (node (lf 1351717) (lf 138551552344176) (lf 1351717) (lf 1351717)) (node (lf 131405532684431) (lf 1008908577555415098) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389615707) (lf 972888579313844232) (lf 8389615707) (lf 8389615707))) (node (node (lf 9887797112474236461066) (lf 1134996726496591896) (lf 118760409890884) (lf 9887797112474236461066)) (node (lf 837769598262853778) (lf 1117012562409111568) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 999919527894007962) (lf 1135030259721961544) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 8657838145) (lf 115458116829196) (lf 8657838145) (lf 8657838145))) (node (node (lf 1677910023) (lf 837769597188259894) (lf 1677910023) (lf 1677910023)) (node (lf 138001394393243) (lf 9298167903037351002136) (lf 138001394393243) (lf 138001394393243)) (node (lf 15906709733) (lf 945860936114782244) (lf 15906709733) (lf 15906709733)) (node (lf 3195187) (lf 7305658340891777351716) (lf 3195187) (lf 3195187))) (node (node (lf 33537050976269) (lf 117653516124195) (lf 33537050976269) (lf 33537050976269)) (node (lf 127008023109831) (lf 1135009369000722478) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449731119) (lf 15838576735) (lf 7449731119) (lf 7449731119)) (node (lf 3408225) (lf 972885282792177702) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4765048839) (lf 107214866432016) (lf 115461069619256) (lf 4765048839)) (node (lf 1908903) (lf 1134990677302771728) (lf 1908903) (lf 1908903)) (node (lf 981902380672499858) (lf 138546787188800) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2072701) (lf 6051198665889813790732) (lf 2072701) (lf 2072701))) (node (node (lf 3154239495) (lf 927831143905607708) (lf 1044953874094161990) (lf 3154239495)) (node (lf 1387139474911428628) (lf 9297861658262689251352) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 6510321693) (lf 1135024762163953750) (lf 6510321693) (lf 6510321693)) (node (lf 3227913) (lf 7305649324896429572116) (lf 3227913) (lf 3227913))) (node (node (lf 13745439023113) (lf 1135007172595253302) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575901) (lf 9297978754052024352796) (lf 4362575901) (lf 4362575901)) (node (lf 16040911047) (lf 105015306584114) (lf 16040911047) (lf 16040911047)) (node (lf 3440961) (lf 7305739405685070168100) (lf 3440961) (lf 3440961))) (node (node (lf 720662262378037388) (lf 927853686511222860) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 50033081278475) (lf 138546787188782) (lf 50033081278475) (lf 50033081278475)) (node (lf 7718199347) (lf 972858892499451912) (lf 7718199347) (lf 7718199347)) (node (lf 3195245) (lf 7305793452179133595690) (lf 3195245) (lf 3195245)))) (node (node (node (lf 9739988966106397196292) (lf 13087146000) (lf 107764756545596) (lf 9739988966106397196292)) (node (lf 15772115115) (lf 123151745138704) (lf 15772115115) (lf 15772115115)) (node (lf 119311441748167) (lf 1008926169741606976) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056891) (lf 93467883945996) (lf 1056891) (lf 1056891))) (node (node (lf 5570256915) (lf 107214597963822) (lf 1062960569982353482) (lf 5570256915)) (node (lf 7010591510958326464662) (lf 9150404799263056248856) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 891817738707189768) (lf 1843297) (lf 1843297)) (node (lf 3490073) (lf 801722103706828820) (lf 3490073) (lf 3490073))) (node (node (lf 119307280490633) (lf 107214866874426) (lf 119307280490633) (lf 119307280490633)) (node (lf 70922862567481) (lf 981870486714122268) (lf 70922862567481) (lf 70922862567481)) (node (lf 16712016103) (lf 891820491177246788) (lf 16712016103) (lf 16712016103)) (node (lf 3408201) (lf 8560172045895129923620) (lf 3408201) (lf 3408201))) (node (node (lf 1319063) (lf 113260637323342) (lf 1319063) (lf 1319063)) (node (lf 1679437) (lf 1135043453861691438) (lf 1679437) (lf 1679437)) (node (lf 16712130803) (lf 6936777487219280986120) (lf 16712130803) (lf 16712130803)) (node (lf 3506553) (lf 8707709977384637136946) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1597579) (lf 89620667195420) (lf 1044932977064902706) (lf 1597579)) (node (lf 15100813469) (lf 1117012567442522202) (lf 15100813469) (lf 15100813469)) (node (lf 1062962225558880396) (lf 1116992771199991862) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141303956185305) (lf 7748515291257270468616) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 13624270987) (lf 927848735823216664) (lf 972886384317087812) (lf 13624270987)) (node (lf 1466419) (lf 123151745351696) (lf 1466419) (lf 1466419)) (node (lf 136354476007576) (lf 113257214492744) (lf 136354476007576) (lf 136354476007576)) (node (lf 1958079) (lf 972885281047347212) (lf 1958079) (lf 1958079))) (node (node (lf 204821) (lf 123151745138723) (lf 204821) (lf 204821)) (node (lf 16711622809) (lf 8265060162915189489688) (lf 16711622809) (lf 16711622809)) (node (lf 1990891) (lf 860288693830090772) (lf 1990891) (lf 1990891)) (node (lf 3227943) (lf 111060607123476) (lf 3227943) (lf 3227943))) (node (node (lf 12550643867) (lf 13087146048) (lf 12550643867) (lf 12550643867)) (node (lf 125358017388738) (lf 100059853537326) (lf 125358017388738) (lf 125358017388738)) (node (lf 13429788191944845590604) (lf 14497079388) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3424599) (lf 1062939679261425700) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000343173) (lf 136350381572163) (lf 882806688208945208) (lf 10000343173)) (node (lf 1368103) (lf 83565970915344) (lf 1368103) (lf 1368103)) (node (lf 1687756) (lf 9298086856935755857978) (lf 1687756) (lf 1687756)) (node (lf 8255266875) (lf 8560235080896750436360) (lf 8255266875) (lf 8255266875))) (node (node (lf 112710479093899) (lf 819744752848519196) (lf 1044942872669552708) (lf 112710479093899)) (node (lf 8929061901273685835922) (lf 138546787516432) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510321755) (lf 8043744298613848326220) (lf 6510321755) (lf 6510321755)) (node (lf 141304157634784) (lf 14496661516) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 5838921751) (lf 100066497462326) (lf 5838921751) (lf 5838921751)) (node (lf 7010609527555859234970) (lf 837755296490569756) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15369543845) (lf 12819136548) (lf 15369543845) (lf 15369543845)) (node (lf 3424567) (lf 6936741473815424745508) (lf 3424567) (lf 3424567))) (node (node (lf 85835946946058649289785356) (lf 119859854393416) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 963883583311200390) (lf 117653516058670) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129856946281) (lf 7231754255613330292744) (lf 62129856946281) (lf 62129856946281)) (node (lf 3514795) (lf 1062968270456193062) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 13086818320) (lf 14497022008) (lf 11208351879)) (node (lf 1351817) (lf 85766739034128) (lf 1351817) (lf 1351817)) (node (lf 6241804357) (lf 112157702848576) (lf 6241804357) (lf 6241804357)) (node (lf 14020102025499227553884) (lf 7453151215494289850380) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 113259295359110) (lf 981891931620196380) (lf 1062958370959097926) (lf 113259295359110)) (node (lf 31339772698647) (lf 918817891967942680) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389369933) (lf 1135026961187209306) (lf 8389369933) (lf 8389369933)) (node (lf 3244301) (lf 8560027921910960783380) (lf 3244301) (lf 3244301))) (node (node (lf 10330428896601853558792) (lf 102265520717882) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12685107357) (lf 8264979100320919928860) (lf 12685107357) (lf 12685107357)) (node (lf 15503777959) (lf 11946156082) (lf 15503777959) (lf 15503777959)) (node (lf 3547567) (lf 8707691955289546227748) (lf 3547567) (lf 3547567))) (node (node (lf 846764701413179532) (lf 1008918477656555596) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 99740291233316286277107722) (lf 1135019264605519918) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846315699) (lf 6789140484234552836104) (lf 16846315699) (lf 16846315699)) (node (lf 3375473) (lf 8560181056392919564330) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9740205143287027277828) (lf 138551552344080) (lf 909830484996472892) (lf 9740205143287027277828)) (node (lf 1400973) (lf 100059853537296) (lf 1400973) (lf 1400973)) (node (lf 119311441649815) (lf 123152819290176) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007735) (lf 6936804511016068513804) (lf 1007735) (lf 1007735))) (node (node (lf 12013707411) (lf 10939269166) (lf 14497235026) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 9297996766251510611992) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450695200) (lf 1062954524547579912) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3473693) (lf 828743701471100948) (lf 3473693) (lf 3473693))) (node (node (lf 119309428007049) (lf 1135014320964337722) (lf 119309428007049) (lf 119309428007049)) (node (lf 11806492703664705601568) (lf 1134992876326420508) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315742795) (lf 1062957277017636932) (lf 7315742795) (lf 7315742795)) (node (lf 3244363) (lf 972886382169604132) (lf 3244363) (lf 3244363))) (node (node (lf 1269903) (lf 1135020368882270286) (lf 1269903) (lf 1269903)) (node (lf 59929625469003) (lf 963870381587300406) (lf 59929625469003) (lf 59929625469003)) (node (lf 16577880279) (lf 8560090965708674318344) (lf 16577880279) (lf 16577880279)) (node (lf 3375485) (lf 882803389674061874) (lf 3375485) (lf 3375485)))))))
set_option maxRecDepth 524288 in
private def p34438 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaf611a82bc84f308cc13c43c1871e0f021dec38f07790efe1c783be87e30e441f843f387220fca22dc39308b5120e2798482890b13cc242450789de141a25ec4f1097912e627884b8896f13c425b44bb89e212ea89ec391227948ce18e9232a30713cc8c141df846a077a8c7c375231d45660229158a47b057491dc7b90de71fd437947078e0e07ca91cc4d5243148de0e682068f471efc3d1473f8fea1cfa91ac19f03a915762ae85550c4d48ce1ba85fd028a0bea918c4e70d6e13f2898c1a7226148be35b84d7023648448e39226a45b0d34914522b8c8e19ba22cc39308b148a626b9218a44f08341a692258322070a911c6af09d6485c22487a70f52203c40187b50f3a13f40f18470a4431abc90fc4d7243b484490dc20f0f82070c381c75f0e05486610d9204a42f065c320844909593dc632483409dbb3b747b88ed508c23dd2280c4e70a010e9602083a4a42b0dd40a282f6a4271ee43f9c7f50fe54846273820f09ae13f2907cc71089231e2906cf2d2186118c882520b8d1a1a4c33544598bc21162904c19d017a0752903cf05210e118c83b445982161162902c4e70d6e13f48d6837e86870dcc1a1520383ea07f40c0472d8ea21cb21d3c04b074d48068fd821d03fa07628ffc10108b547f67c7845f1ee515662ae85590d4147ee10e81809f230e4c08084589dbb3e4476c845f1db93e4623284631f2147e61c984588fa31514029857100f61f4436cc7b30db147de1c78553078145be2e5872fa2de1cba8fac0d105391b462a585d305ca142c12386d10f950d161b98344a3e70dcc3248344a1af067c0ed4ec38d4a198a758c52d0ae13abe115808d04e53a9675290b90792427a752c3cb078e435a74ece9d1d4a3a841fd8ec29d4b3a7475783f91d493abe1ff8e9d9d623abc2028e9ca3e3011c09351ef8d261a2c31651ed8d4e198a8f5c147090d45861c4858322c247928f4c40107fa43028f3c1f503fa060a8f2c22b012a09ca3b3c7b30ecd478e0fa81fd0311372620284071b91478672784611c81477e28b85190ca91f1e09081c28e5314dc2aa91be8dd3086435984e70b6a0dc406883230f6a1eec40787e70e0a1cbc40686e90fca477414e80e701d217242e5826b0a8e014404680290b0214ac139872b0e521ecc3f686cb0f8e1c7c003850b048e04f42f881f30d1206343188344a3bb16d41b880d10535476e35386370b36133433285c923b3200440187e0a3af1aac1be51d589ce1acc27f4675818e02f433a805f0049474e8df86b90d41062e7bd85332191061e0c381f703154746085845c85d70dbc17551cf8daa1d8a8d5c36b23554736017839a856b00940a482b505f5472e3a991c9901e1cba8e3c7b70dfb200c37e51c5828e06228e1c5cb238345bc3c351bf8c8a190c29351bd8b1616f28ddc09b07e146e60f580e6a36f191c33851b5832612ba8d9c5b50b9546c604d83f2a35f0d9433951ad8eb61ef63df87bca357086c1c051a98c82065c19643a380920e8a0efc5e102160aea0eec1dd03ea077a8ccc50b2332167a8d3c54d00ae0eca8d2d133234701e43fec7130dab1ff436a462f884210fa315c62f0d1a18aa8d0c7d90e29467e3618760a33b144c28683c0a337142c8ccc7d50ff61f0a8cbc5810b3946561cd859f231b1d943ecc7ed0fb11c968c687248d9b1d9c36691938e2e44ca8c8c0430191463e303815105f5462604c91888ef71dec8c6c7fb0ec1462e3bd87fb0e2108e601a822b0a6a08e28c4c0130016025c042918782de059410351858bbe194c15e51838c0e05442435181817245fe3bd87fb0db945f602283a2a2f7185c098c6f70f7e1fda095c131001a04aa8bcc57b22ef186c30f86a0a2d70e448b551758afe0ffc2cf516b8b2202941f8512581fa03ec103471b8ae245ac38d4723882e0e8233ac1cb039e02f410380fb0e4519ce339868b0ce91c8e11880c9004a072c0e791248da31b4439151738e421dc63d98770a2e31a242e5880d22df203c3ef516d8ff61dea3b5c38d074d1b0e361876aa2d71fec3e647858fce1e127a0c5810afe3d021d0c38d074145a63fd8724a2cf19742cf5165803604ba8b1c58122c51f3e0a382068edb15141d846c78d8e1f3a39bc6c70ed91c7638e87fd0e6d458e3ea859ea2c30f743c0872aa2bf167c8aec77b0ff61f528adc7fd0e39456629c838d08320e8a8abc0ff025d1e0636687808e4f1c743fe8726a2ab0e341d251538ff61c6a8a8c7ed0e51453e080812ea29b1eec8a5c7e70dd145260a5814f004905260a681490049451e0a181410049451632381a10971450e06880e886ff0dac1bf514181fe0aea57bcaf722820c4c1838aeaa2832bdc603830516192bde1888303061e2bda829c1f703fa076a81cd039207e0ff482950398802101c81c513f843a05140c4513d833a06841f9513b881241b289cc1f903fe076a89bc45f20ad44d689a8e97080e424a89ac409080a3a52717c3c5079638ba899c227047144b6118851905660932894d129225a3dac1618ff8a2631a443458275068944a689482c1059a3d42897c44913b144b68949034a25703fc0128523057944a67b082c71fdd449e02f912580c6081a891c043025d36e68918db9005200b472b4db9a24637340198db8a24700ac01880371b7544868908ebd080e4432890c409080a3ae288fc21b06f9) (ReplayFast.packedGroup 6 0x5e4095533d80a2151c8d244ff89ba13fa99dc6c70a154bae21484270a8a4bac1ef5339832a0cb299bc0b50dc61da2953c27300a21b2c3954115822a4a9a961c30525854cd63bf86c8a6671b1c3b153318d2e19c2997c65104ee0d1297ac37325e94cb601f91b500494cae02083a0a6531bcc3ab8380a503191c9405327828a0612992c1a103b54c5e13a93168383046c0e053238f521eda990c37f038a4c7e380875aa63b034c073531b8ff612ba98cc59b25cd4c5e1588024a62b066c0ce8024a62704e40b04709a2961c22988c23f05f94c3e3d48788a61b1f7c2e4530ba57a03a2984c5ad0ce54c1e0cf91f2a60b140491d8162a6071a343498670a603167c97fc6e30fb94bf613c8294a5f717fc35052f987a64bde2db8426a5eb19341a192f38bb61a82978c5b705354bbe2b892ed8d8e1c4a975c7810e154ba63288344a5cf03442da9160a51b0d6c94652e581a2039a971c4dd25c31aa492252df8c921aec33852dd86b64aaa96dc20b09ae48123e7c4f30f9d4b6635592d786fe199496ac7ed0ea94b4e092812300494b463c787c8a59f1e7c23952cd891e4712965c07501d14b2632392c783424a02962c10f02b5496e92d85c8a587086403a85012476058294dc5b525354b063ad87bd0a014afe02283a0a5371ad494d52bd8de61b9a95dc1eb25394ae68a68500a56f039c8ee92b5a3921b92959c20503014ac61108506a55f052417e52ad81b210a2955c20d09ba4812954c65309794a9e0c781c2a54b17d409f8472a547051417d52678b66499a950c0d308520f242e5529f81a24a761bf927101cd4a6e93b9299a4ba172294bc7a70df54a5633287038e06202a923d24701cd4a4e0fc820503054a460a282fca37346e40e2528f8a7a0e7a946c6ab06fd4a2e0d084baa51316cc21352878abe0f0a942c19309a218dc25752838ef22022940c3e3097549fe8d0859ea4d7083c935527d87ce029a93dd1c9053549e63f485ca8cf706ac32984ba8b9b046c0e145c78b9a19ec2e35277841a49d635a837ea4e7199434085c8a4e31bac3ad526f8d6e0dfa936c3d1083d49ae92191c7038949a63de8732a4cf034c2135265a29603a2931c7e50b9549860e291c72489497e2d983ab085149763ae87eaa4b7494428052598dee1d6a92bc3ab079949560c98637089212b2929d24524a31ef43f4524fa28603a2926c7870dc9492e2db829ca49303a48a185caa48f452c37f52238c6e12b290bc205031147d63f687b6a3d3490c8ebd14d01d11cb6396870ca39b04ec0ae51b580b2016c10351a58d961c2a8cac1f30f91458607385c922871bb43f5512b81a603a288fc10b0bc20af240cc009002a04ba40bc7ed0cd11ba61b986e88ceb010c33a42b586ea0ad240ac3852329204e2f592228da308a436847d187921f42408c02d234913f635784fc901f08d4895480389d2485a400c40323d11fee04a91608feb0dc48fa472984621ca23f3c36b23ad1efe1c291cc8f6713a48da476d870e1db21c0c36b07010a6e1b8829a84e708ac1394271845609c21f0c38907c11ebe10b9142875b0e1c1d643b3870e0eca176c36f05d9091e1148246848b08a4122429d86e20a721eec38907b90ba61b782e8855f08b4157475f86d6447a1bec36b06f90dee1b5837a86f30dac1bc439b870a0e6a1d7c387075d0ec61c383b0876b0e1c1da44af89d212ba213c4ed084d1c163af87048ebb1d7c3ae474f8ebe1d3a3a0c75f0e811cd63af87348ddb1d7c37641f38f7e07ca3ccc7bf0f311c063df87008f1f1efc3c747798f7e1eba375c7bf0dd51d463df87788def1efc37b40078ea2001a38cc7510e311b8e3a886e28db71d4436d46cb8f661b2a370c7b30dc11f963f387e48f1b1f9c3c647318fce1cc23cac7f50f291cee3fa873a8f3f1fd43cf47ed900620023d4c8030f511e4e40187928e8f200c3a347c3901e1f0a367c80f0d9d1e9e40787a68f37203c3cd4787901e1e1a3a2c80f0e891cf6407873c83331fb40cc477f8fda1dfa36fc7ed0dbd1c3e3fd870e8d831fec3604689902a1a22406c8190d111f2e40886888f93205c34447c590261a223e1c80d0d11142e3e2850a8e1f1f0c285470d8f96142a385c7c90a1507ce38681f28e131c2c0f947058e1e07ca37cc70903e51b3e38281f283331be40cc40078d9e001a365c6cb000d1b2636480068d8b1b1400346c18d82001a27fc20f09ce13fc3db8803100218e4331432d86da0cb2197c36d065d12b627484ac88e313ac238447589d611d2239c4eb08e510962768424885313b421443db87120f6a1efc38907bd0f661c483d8a48b139c27e44f989ce13e227dc4e709f548c610d92309ee30dcc7b843a5871a0e921d3c38d074d47ae27991eaa3ff0e4c8ff5243843247528d5c6b7235547962c191e4a3a317848e851b1872246c28c2c235230946a61b691a8a3770e448dd51a7870e469a1d1c38d074545f61c6917ca48314e48aa523f80920e8221cc4f5087112d627884b4873f0e341cf43f587220fd28a0c23522810be61ba82f885fb0dd417e42ff86ea0bfa22ac39308a90d1e1b9834686830dcc1a0433f86e60cfa126c23104990ade11a82b6857708d415d445d8726117222bc39308ad0f0e1c783c2891713cc245448989e61222243c4f3090d0bde1ba82f685f70dd417d42bf846a0afa15cc2350571)) (q (ReplayFast.packedGroup 6 0x33f40169133283e509438b876719d6105c6be4ceb81da00b4a1283f71a653006a0f8d1301da33f4016942507ee14cc6008ceb1b26023c69887110e2e1c548b686e10fb20f7c05c859f09a23692699cd89073534c60768d2b8a66341e016913299d7507c60080ed1a2614cc67e802d284a0fdca138d4f2266023438887170e2a45a437087d904e202d42ce859f0b6a1a9c8b787f4980316042bf8d4f284e364a076cd4304aa3004076945519d600a46834c01a8aa51040769425289a300267bccf7005e00a46864cf799ea00d467440ed81da33dca1294551803106469840ed9a86093c07645cf8a8a15ba076d4511a0e34f4a128cf71a620fdca0f8d3b1a86504c69994591a5616042088d3504021a5c25d8d39011a08ac295854506ea09541298ceb1a5a014c1e480ed0da61b743e687d5286e4fac2b89175062a0c342688c0081db0e1c361870f0d820ecc2e7844f01da11b422e8d36a8b3507c69d852b284a0fdca138d35011e34e413e8d2f037a1974a2bc0b925fe45d2a2ac24f1a8551466a1824f28a1514e67a80531aed514667b9425082e34c2a27ccf5079235da9eec72b0dc24faa67bd41f1a8633dc1278d3a99ef14b4a1283f71a86504c12a8cf707361d8c36387690db60dd412782531a6633ac69680530a8a4f74a1b9447062a2fe26c4d41f1a86504c1e583c71b1150966a182572849513601d802f19d5512e28f82789a9702340478d4b284e35e2a12cd43049e5092396c5830e5a4792a23c02f0ed21d8c36d86c700f60c347584cf7878a0f2c67b5425a84a511ca24d4490a5e14b469854499afa14d469d5447a84a174e2e98d42a88b145c2d7544387963ac2a20c2551a8550fe01f8177010950f609d9393026304c40ae543ba79e1cbc3fa543780a601ea2e9c5d31b01505604694148ba7174c69f53e582aa4f922e9d437058e0b2c16185d2a873002400a812c8ba700eca098d8d1b6235cc6948d6b0a8a0f1412c8d0100a6174c1cd9439267e3682a1cc1d31b52101c68b5437a86a3572677c25519dd50d61b9837505720adc28c8015049950be1e283cb285d50ce04680b4a863095467a542f84aa33da366c6cd073550b628b824ca8571c648995429805a15141e4805306ea1b4c3e6807b0ae20554189860b064235a2a13c3730edb164405282788ba70dd43b487630db61b1c03d857102aa0c4c30583211ad508b62a28053045a160489987110e2e1c4c361870f0db21b1c3b683b30bae17542e9807b0ade15c42d993a10d5a1e8c3e454259a860e7c1ba94238a1a093400483a0a6774cec2b854218b021c3aa0fc2571a8550762c183dca83700343b554198a2e0fc23fec7fd2265505e27680d903e550563658716a8270dd4a08c55f00ce09329c7c08f271e02e2a07c419247d5036042940b80260322a04d31f0385501e04787170dc202e21d6c5450759501602e83c2a80702542c183dea803003400d80c8a7ff14e41cf53fd86e60dd49fdc10b0bc20afa9fcc5890b5d4fde29c93f580821daa9f9c04924814fc620e876aa7df1f7c2e553ed8e6a20329f5c08d01714fa62c08eaea7cf1b7c38a53e58c160c829f1c3c90a8a4f8602983b2a7bf1a4434d8626a7bb0f142a28eb0a7b711dc7c853d988ee4f5e2a983c2a7ab040409653d38a720e929e8d14d27454f3e2da85c8a79b0d643f353cb86da18e43e153c986a60d6461153c78d6a4a7610b929c88a714641e0845309154f1610d8219151d4bce2ef92f285d317b4150830705d1199631c8664a78708840a385070d1a12229e0c5eb0c1d4bde06c92f6a77f051c0c152e3898618dc354820f25c60d748fa53638432034c9b18500a77b08540ae86f30f7214029ddc1ab0ca612e29aac6a926a94ee635e8628a76f085403a9304a76b1af49d35271a4e20e029d9c1910c720cb29d8c36123e54ebe35d85ad275b0d8433853ab8c0a0bfa9d4c6a9098649129d3c21f0a0d4e9635b93a2a63b086498e53a384321402176c5f5027e0bb29d0c13b0bd611c294ac4e525294e7e3a387caa73b1c64386529586aa4a529cdc5b30b911bfe3f286fea73317ac9c987f70f7a1e8c28081e308e14e5e0a8848aa72b130c56b53938bd6184a87bce9d100242ac20490f6a72304240828206a1e743cc75e83fd2175448689090b6a71f13441ef538d8c6e13248f6538b84260d64355830f06f94e261b9819f040d4e1e0cf8344a62701d4989527d833a036c93e534d827e4d329c2d35922514e0e024812ca60f0d8c983526f843649ba9c0c30315054dfe0bc817704d14df610f90d6a6f7085c8ee86b523921d4c1c053798326132c3e3537784161a9c0599318a61b1f0c98651b984161bac38091b8a6eb453407347098e12039a985c20b023201d49858162a6d34da40d282b6a6e70144123537180ea05829b4c1df26d20ae29b7c1190412070a9b6c20f25c54dae31b8664a6834d040e153698bbe12e29b3c693230a0bea9b2c03f01094d8e21393618f1a1eea9afc0c706be435a9aec0c703a94d6e15091a8a6b303fc15b5357828e12229aad24523eb47d4331535381a603445f1535187260e4425b534f833e07629a6c5f505d50fae1f581a909754d2e0429349802a049a9a3c1211e594b3e967878aa68b1c143c8534380d603a20e2c70303894d06380874ca52b064431c929503891be637986f8a67f) (q (ReplayFast.packedGroup 6 0x10141fd907ea0db41c41ff906ca96b047c56a54b38242047c56354b18892132c79054af85420b52950c5b301a61d6c3ac86eb0f1e1f9495080e8a95b16e429354ab81a24dd492154a981a616cc21454a78d1e1a5433554a58d721892a51c5b3289d52868a38180a93f200c99184faa93b083c0e1549b8d5e4e4aa0dc4570a22506a1d3c53f074d52666c494978ee21c5a025c53f00964552a4ac02d2341524e0aa812ca92300b4028948f8ffa01eaa46d1530da5522e07f80430259522636d8772a84308ac2959420a90f0574a42d25906f9337e66f8b9aa66706f405c4eb1a6663ac2a41c0290fa1337e66f84c519c5520607f8126a8ff45b41ee547d87961efaa3dc1750259511e1e594468adf151c2b7547984361adc1c091ad24611b8e371839aa8ef105c3355345a68a109aa3ac6f902b551ce95c80e889eb13bc27a8442a8e303fc15e5251a4a21722a37c03322651f1630787f30f890ec602b854d07614fc6022853d27e151b69098616a8d748f49225181a3020f7a371c7690dc602e2a34c00d28cf14448aa546580924552a31c34706cd1646052859107e94e5607f812c96634e54a318b2f09ba2cc2a31c4c509a22cdaa30c4c9166d4bc606c92f0a8bf0d940ed545d841e516ea269244a8b31b7c36b545586ca19c2a29c6b50b66085ca28d4310701513e3599243289b49442e554418dbe1b229cfc641273e4d6aa1ac6b506f550c69318758a85f4b54331542b8ffa01faa14c0ff23e1509e0808456a3a30e4c8e8542580ba0efa990c6bb274d4aee27280b304161a9c1ad92bb2641507e32981ab06894b5e355863725ad4a1e0339286a82b139c26a84fd2827484c3095395959e4e54568540d86320bf29cbd3330add300604784011801464e3709192a71f191c25a51a18a5e44ca8afc58907e13fa62c883f29f870e7c6c9c0450082012c02480270016111c29e839d0a72364c8f082ef8016009c6c984611d8a002c0138d9308c23e8400580271b260bbc230911a85df002c0138d9308c20bbc2948fc3004e44cc388916d1b2243e27e1c0270a5244cc38886c308c2143c00583f1084236246ab90e085df03cc288852907163e9476482ef1ca5364e6c98f2e81170e2c07b808b0d81364e6c98ddc9b4b05f40b682069b27143c2948e651b263b8c78f83f12266108438886c31b1210ac78d4d9f834212f26cdc49f0bf6125a6c9cf311dc644cc388916d1b2318bc1ee4d8b8a8e014412243dd811e15fc1ee4d898a8a0f2402983b09b0f151c9b94d858a8a0f242b84d7f9a6e44ca6bdd15b0d890f7620183dc85df089c013800d05960b4c1688d7b2046425c83382ef057a3f0c19880511fd250548994d7d82aa11b4305849a9af70b2c15d90229af310241cd4d778d1a19b26b7c607272d355e287850d08560f046aac01307e13536047857f0806457c1ee4d4b86c64df26a1c033005a36fa69cc275034e0cfa69bd15b0e2534d63fc861297432e841468d169a670fec68a4d31841a4c82687c7191a1b14d401d913297432e846b94d0987f615fc2cf4ba19a7e2e841638d5c8ff31d743fc4d078d62184c3fc875d070133f6358838099f710ac21f4cf9a2a6091267ac5190a2215ea677c03d281933ae29b857a99d30dcc1ba935899cf024c11f826897430dcc1ba935901d9174e02e943e81db34a40768d80883b003400a808481db4ff42318d9a8127024c076841d0a5e08dca0f85d2812703b45d0802d01261074297942507ee105c20c841119d235646848d551aae15fc04791330e221c5c38a916d0dc21f646734ce9a86a350a5d0cd43286a2e82600c4a307bd2e860498cef1a8508b68d0859c81275094049841904591e962ce942b0fb908b63d28093180203b420e852f284a0fdc6a19413082244cc11687110e2e1c546878d851b0e45b437087d91741339e1ef80b909a245d2116cd4304aa1e9460080ed083a14bc899822d19d21c543ec87170dc21c448b694250126104460080ed083a14bc1fb8cfb19f22e868ba857f271d08b60768c01083a14bc89987130d8e1c543ec87170db21c443618545070e509404984110f4a0da41e48053286e15c41d981550c1611b4275822d0936367c6c88d4d22ea09f432e8d6e8f4b1e9460080ed083a14bc6a1941306ea362c2a2825519fe0f24029942922661b0c38b871307621b6436380790ae215bc35685b32876094c5d08bb9061635a23d2c093082e5092049c093180203b420e852f044e350ca09836919ea01ac89987110e2e1c4c36186d90ece1b1c6758ce71aee3434a29944f070e1514a1b8d4b076601e42b8821102761b0407080f501f21c143d293a099eb3004076841d0a5e44cc60080ed083a14bca1283f71a86504c38b876719ea50c46a140939802350c67e9431083a350ca098d770a8a339c05480ed0a5e50941fb83690792014c89987110e2e1b0c8b686d907660ec4a1b8079042204ec069841b082a35fc6bc8d7b0e1215fc253809307bd33f660080ed083a14bc89980ed083a14bca1283f71a86504c38b876719eb50bc1cd4c019a860954076802d006600eca128cf5083233a220ecd4304aa507c67e8c01083a34c46be8ceb0ed21c6468380ec9a63300420c9424883b03b411b941f284a5124299841d1b593006a0f8c011b5a34c4a0f80ed046e509420b94489a63507c6008dad01da) (ReplayFast.packedGroup 6 0x5652ad6c893061a24f2ad5c35726f151ae354946aab531e3c3ad550f8aae543aabbc4d70236084403a84fb2b1a1edc0f49576ab4f08341ab837caadb1354ab6553b862254eaad2c20d06b61f9cad1c7f92a3d568628c851f0b79567e10986b1279a137c1ac959b0eaa19fc3f68ec2aa67046c109835b09c61f9c3ab875b0de61c04a99470383861c0c7614131827217b4098559d838606fc20092f6ab370c5469a938aaae7138cab955998bd64f2aa7bc6ad0b3653da3e3c19106a21f1aa35c215023e1354a355597846208d417c5213a4261852acac209248a1ee43db86f30dfa54cea99815cab274f2c31c83550ffe198aac8c4eb24aa18dcac7c7a90f954d0627193af06aa06449a0454f8a9e15ea8d1c02d23465252a56c5bb2959563626b811b09f648ee91d815aab0b0544ac28d6e9d2f420474b9074ab170c3ca435589a0ba40f42048e86a90f084ca435587823e04c2ac2c5e105fd551e1819546817715b405d548782320d5ca435583808604a2241c4870906053c1e050cd87260e3c2414f83846a0e4c2f0852681770c2c05d46799f060f1c7bb461981a64b3a0b1c11f02c5185630c86790c2938ae71590cd0796426aac0c1a108b555fe0d081d6aafb083c52e54138d5e134ca09557b824211a2abcc40b1d3d052e244814b090555de37e949caaeb0364967c13f259d55ce3318703038555c63f987ed2ab955be26f8668a59f0eac2fa92ceaadb0d649185413a82613e2207c4df072e103aab5c13b02b55106a2080b8826304c4309539f89d24e7aab4c119238d559e3578500aacb006c00a80dea47b48f427d556382a20bfa8e3c35d238d5586a6194c507920782aafc13f08e14e7e1b7939ea437486c92254c3a9863e92a44c05327c6522403c41e183c237b2aaec6610cfe184aa7cc56d29f1556e08c815caab31aa4aabc4d524894b3e9678428879f0e5c1e7414b8296116aa63c01b033a531aaaac1fd05fd1b1636a86c4aaa712ec25a81a523f1554692c94bcaa9f1fb43f8554d8d661402aa5c6b309f15316a628f84aa930e5c270811b1e19551e1ab95009d4b07bc2144e2f9d4a38baaa2c3cb07923db2aa1d12502a555062f6830d0c2d50ae016942aaa7f1be40ae5485842604641ab948502bd205e40b8754aa7b1974832553b86ae48c2a50c5150a265282a9cc1ab0346116aa75c41529d554de01694950792014c8d1552782a20bf2871c48d0c5933e667c87109ca3394486283c721c51b3601d86cca6d7041ca9350b9841a0d6c3f34ebba2223aec20490b8a327104425d518b8066464ca1940038066464c00141c5832607149b550d99c8e42ec1e390d883c337741658e008393462c1ef41c7838e07840e441e3806e44ca0b1c6190fee1bdc0afc16303c6057aa9ac19124430484910553383d2070aa98c11f1df5471e26e936d238e072227fc6a909fd54be1838a7eaa5b2c2c1898c84aa5701040424f8b9ef239c41fe8f8aa8db1abca36552983560d1a05bc0b71f163de41fc8f9ea2f710147344e538ff20df2722c5ed22f64c4a717ce451c5e388271ace351ca60f14714419983321b22a93c333057931e663c84c9190d4b0e09c92c2aa4b1fcc309552389be3caaa90c11f05b1547e3528612aa3b17b409c9194aa371abca8cc2150a01542e7aa950b1bbd545e3c787f6aa2b1b64395551387f61efa8d3c6370f851dc63908771234d54462018426aa1f10c403383c0a9df002ca775357891e4d5aa86cded078e3e1292bcde71ee60f1c7bf47758756495c239879b0ee9542e1e38f56a9f31ab4a7c55098056378aa83c3ab08e5541608f815caa03086ca805503a24a049a852c3c907964292918d231235a1d7aa80c6b725821d7aa36d46d0a0102ee2f68616816f02dc7ba83ff1edd02de1fd84051f11000e05d8003016d53f601794fca9ff01748fb54fd80f2473e8e787bea9f7484c28054f98bda53de2e1861729eb1fcc3f154f3862240d2749ce9307f63a42a78d4f11ede100c73454f188120fec7354e9787fa3a5aa77c013010953b608182baa91b523403c54eb885a46eaa74c05d07814e5e9cb839aa9cf1fbc3094675846219d203bc02d00ed1cb61c4872ca60b085498242b58a460ad240ac5311029532610b94c8a93f12fca4f5333811a4ccaa0ac6a5282950ee2da943aa6270844989529f842e4a7a9a3c4e3268d13fe1a984fea983041ca6054b9841e52e2a55c219295534262988d08a82f0dc4a0b52f981b24be2972c21725c9481610c9204a4ab132c92a44fd89ce13f2a65c53529cd50360a694caa7870514a064d438076350a9d9c48f27854ebe1aa93b2a64b19249d7528d841a4a32966c21f2649451611092cc8ebf1adc3af44f189e24512a73c03b073553960cf8346a8fb14b4a3e4271811a160413854e3a24a04baa70c03f02ee04b2a6fc54f0aa21a82a6ec5ed05d543f69229361085143c6878910b094643f2a6dc1a1097153661688deca9af146c289857aa9a3192ca6854d580ca0efaa69c1fd03ee075aa68c1a108a212e2229c0150296114aa67c557078153360308206a997092417e54c986f2472c3fa54c7825a075aa62d00d05963c6aa61d02305963cba03bc7fd00ed53061018201297f4bcc15e54bd84260572a5dc231071e157c8df54b9898a4912451c8a11146149aa5bc20d042e084c51e506da0da)))) (q (q (ReplayFast.packedGroup 6 0x2ade2478493043e4b340ed81dd033605e40bb8457156e2b0463c8c7b187e0d2c6234c3f988a31042398c3e98f7315c1a58c3a98f331e4a798c5698f353cc623cc7918d611cc63a4ac1988e2b046448cbd19a633941a58c6d842e573a55bcc6d2c522adcb508cae956f5a8474c8e1b18f6333466e8ab701c6573e35a95ceabe3085cae7d2a106fd31b6b5195cf18f2309cb528c6c984f15b43528473184e2ef42da95f0ad4b30a4264835321295a8e9e495cf189e5a8626490948e5f16d414e872f2c915a7e5e28a792c4e2f9a87dd0fb2232128c88356498d5a59225f4cbf517ee2f5c5f2847317d159f62db92f72cfa0a72b4ec4c9089244129f6c4ed06e216dc9f6829c88e716cc356856d0b961f8c3f4879f08e556bead785caad3749c4073554faa9e198264cd3931931483e0a2818098f3483c63c9104ad33314c6538aa12c4e32eab02ca8f15162a5c5488a990b6617acb02856d0c1e1fdcb4bc7a308e71e3c239554baa96431ab4ac26303095a4e2d98dc6ad23034c9e3568fa9ea172a30cc5b30c315a36264920cad170d94984568986b21aaca17938aac971ab4b25568784aa0602b42c25305fd5a0e18c92a2ad031ac4960c21b258159fe97892f72cfb1e3c39952998d6a4a641bd545d8d665172b3dd1130792436ab3cc6b30d52321a66cccd919c613445c95677a9ea183a409c4bf10253e8e29a8fa2acaf1654b2b55f98d5e57e2b10c2112c41579e35695e6ab0b181cac252ad8b6e4ab2229c5ff08a559d6299946eace7191c94555278c0e549aa75c58b29d54d162769344acab5954aa654cf8862533a75cd0b71d720ff4877523b842a48eab38ca0b0892286ab37c53d074959b60b0966ba4b20de2aa5d10708c63cba928c6b324a2552a929c6b324a6172292ed25d2bf53f2e2bf85811f9548f6107811b247959a62ab84310b79371e92e92749b8337041e28dc6a1cb0f2c1e390e4a4bb4974afb541d812a5072b33c45f1c815236028948caccb01440298f36acc714bc88e4fa38a6214b47d156618a5e14cc29a90c4a0af41142319056acbf377471484631c81597624f8495028e122aa2dc6b328b5596e8a38188ac1b1784b065659806e3742980c535231502d62c0808d260202d2b2bc53103155956359944ca8631ad4a189276aca706040c38147092959461868130ac9f084c18a95faac731ac4b1c8380ac9b4e4422b564baa9a15b4a2656498ada172a5ced5ad1739591e0c984c5293957ee35a83808d9b14d436655adabf60c54ad652c1a58246aa754c3c71d51496e359925a838308240e056458436590e35b8501235a49bab20c68f0d32189ab1fd25d24e957de35a85c8973b57dc45a4b61973a0d3c1ad8b60973b2e741a68c46902f0d6440b95a6a9f71ceca57549b8d5e53eca4d54dd94b62a6a930c1fd040a029c8a3474186da17b418382a1101a1d043a790f7a9ba07a419650af8432498274ec4d526a9200674e90f71002102c20390aeac7b0d4c612563bac724e2a930c0b309b6498240bc4e5102d58e63fc8614aa2f0eaca8b9392ac6f0d7454d5517aa2e4ab2b1ad11f1add58ce02b8246ac630f44945562f80ea057ab0ac3592c293a5605984cf1d29173627185cc8eeb01d42b685eb02761dd252dca5b14ba0d54542562d8b361992b15c1f70a0d2dce1a8835316e558a61ac8353186157e635895f88e070d743814a5b869e0d6c52d56278d4a085c18893cd2c4b1fe49c95623891e0612b10c21304122972b0fc30718112dae2618b6aac3b2f241a98ba6ac373bf47f582cb1ea5586610d8500aa77135ca9d5617833e0d7c1a1561586a630bab09c5a90a4d58463f6865eac1f0c4c580560d8216116ab05ce11078e4112a97d52f15320c4c522552f861e0c4452a4ba586062e929c0d3812a5e2a629c0c3112701582601e8084ac0f0d641ab8a68ac0b1ac43568a96ac070ee403455f189d657c2b00c3c721b557fe5dd859b179157f6007801d0191502e004940aab0f1ab4ac355fbab5a0c2c44455f98d4a320a82dd04920b60f1481e55f7934e0c244aa55f586a230c2af9c351184557c62f593cb0fde4f02a2ac6950d1e515212cc2fb04b20bfaaf7c139129d57b6358837cabd70d3c5ad55e98b36446a788c3fd1e21579e35786b118fd57962628c7aa96b0484a5a55e398a632e418a8b169c8742dc72183c721a956662759598abc30d74644508ba11641bc1e58e16abbf155c1de55d38a1a574aaeec01700260024124814900d1576e1648feeabb31ac4109943cabaf2b1c1ae8b0eabab2dcc2628c7c981b04ec09c8c0c856b503415a4b6386960d5c1ac8b62a90f04eca434c138622304a2a7c5370a9d574e28785bcaba314c4a7e55cf86b253caae6c35706b22e72ae5c35706962d82ae4cc5518e631a49678c06ab7b0d5c1ac8b4e97370d5c1ac8b9a8d3b1a7c34a869d0d1e56f2ae3d0c322320f1487055c58ada392cae1d0dd078e42fa04cc099012e081aae0c0090016037a752c10706660ada239c5eb07563a9423955bf85424d32adec5590499471e10791c6ab2726bc4c78993119a257435284ed0bd6564aaddc12115a156e61198235132a54a44ad55b7862a54ca91ec4d7247956d609982feab67064c0f947038c6e13440c98702ab630e4c9dd8a22ab5f53d430a5587827617ac1899586aa4b17b4a92559589ae) (ReplayFast.packedGroup 6 0x1f725accb6316e62d62b6cc6970d2219baaf8c08f037a100405c52fb8a6e16ba91bc51f08b513ce27992fa988f14442d741e5a24a04b40978169246d03ae01f95f081cb03940f280ea8c2f1ab43ab87590fe61f946238616adaf0dbc09c8704adab491423587930f6d34c6355819309a234c2b69c6490d76352c1b1841b0ce112be9229323095d5b4633f832cac5b1a9cb1647ef86a61fba93dc1e524f61f7ab67c1a1236e0a440ed56cd8bfa18b2a26c5b50d66513463c5057a0ae3c02b65d60d1add226e4c589890049226644d889900495b26188830f16454ca61099328ad8f0fdc1c696b710015b162c483f2ad872c0c1828bfaa59f16cc9674b9d8aee15e42934131973a262c4f489ed128a226c10986a50261550eaa18206ad8308cc1178294ad7f147428a857aad7b400c1658f12ad7714d42979040a23b14c4296911cad7314b47d256b78a42144c2d756b58a2e143c2bd56b38bfa0bea6bdd31503a909166bd8244ad634fa48b487112ce953fe21594fe845b14cc1169674ad5f084c10b8a50a4b31abc92c55758b6e55d2b56ccd50cd955c62c0859ea66f08ac04686c0a5db4cdc3df50f78d560c443f387572ae21d526c2c52f292a4bb46c24cf999f244ca3f7c307054217b431c90f70fde547a87bc73d0e8a43daa7dd4fb0e9146b663c91ad2bf55aae0d0821f03b15aa62648802ad4f01d40ad529789964de494b88028f3b1ea43ce41a98aa60ef20d2c1a903495a960a396a3843a060ab50c66325aa57b21f6c64f0a4e0fb425d55a586165692b4ac1ab25521164b4a569fa7760d9ab4cc1ab2d2b194c1a1568f90165a1e3ae837e834b06940124e45861a3912b3ec2050915591e2a9848aa55306ac954464f8c96193c29345ff8aa217fc29356318d7619ba3bdc03507b61dec1cd56298bf61892b12c7192ce9584e2c0927e87b713b427483daac1700548fc560589da13a42bf83d8875b13b427583acac0309846a043db811e0f6aaf8c1010049573e36193e2ab93099c6d9555da2d2024413981950d81551600a8249056d545e2bf83dea9eb1dcc38c9494a88f151c0288761288e454c9b954f3892201f2a42c0d92cf9449e1ba85fd0d413fa60528fe89bd7019c6f54fdb8bf6189a7ebd127049937967eb8fdb079237c233ccde52a8a19e2a41c17f02f255826f5c55f078137966f58de3078a37929f3d2f305714f262ee85d90d414e8e7628ea708be3ada9c9c40728f94dc610b86b12c4a0e029a9c6370992197a968c6a909aa18e48fad1f509f1492e06c924aa5830d6cb2352718d6e4b0292cc75b0f7a4e8a924c6fd0eaa0de28a1c5f90bee149a69ac6b50f5e450c8d94cdd870207bc3ab86f31931335e10b830926524c4a66ac5a32c25328610b8ca099a753d4b244cd18bfa0c749dc4ccf842e034c35a85b3249133362f58616995f0c749484ca1a4e203a264cc21126e131ee92c95fa98f31acc9d143ef87de10e2635c2670c55319e35c866a98cb1ab49d187b90f761fcc3f2860f188f1a0c2e54c41862a46aa03fc48100ca0f0a03ec5fb0911000603f800100f930fe18794848907143428884830296116c00a83c0985f156c3504c29a79231ea613d1e703ad306e2d985b517992fa685e96011c912f3eb05904e95831af42498506957b117c8834ab78c8a19aa558c2532d0d2abe10b8dc6901f1ad43538c888e8314348aa41e7843e031c0f3935f035e0fdc40781db04fa0a3c1438f9b1d7e3f943a09114955b16d4b244a83863244fa407ca83024607f40e6880f03120c6412e82b7150f40747cd82c7211d203e0ce81cd024a020412f8263101e44a2541c1d729a65a548f341e7ad16079a4dcc21706fd1d060198473acea4f9c9f541e7891e124c0638155043e0fdc21d935f156e0d2414384730e8226e40f38c8517e6333c66a8abd0d560eac10b92ad2b520dfa0f3c6a703ce2f1c5f195f114f5079e35383710b6a2abc5e7927506f607940f3821706062ac45568a83150e497c31c87910f1a1cd43448ac105392f3e2da83710d4e2a646398c6918624d4c275863924be57243c8878d0e6a1a243fa8ac18bca08fc9e14aaf8b6a1a9c3ad87530eaa1d64375878f23921fb43f2938d0b962abc54c8c7318d24d4c92f4aaf8ac616d45578ccd155a06843d787f503ae01ac11f817904d12abe06c92ad24be0f243d78ab09373315465c8ca117aa2a8c35585b5042e4a7c6e3837f0b321d6c3ac86eb0f1e1f943d792ad2906172a4dbc56d0b6a5a3c9e047418926123c23986a5136e1d04188837b0eae1fcc9c9951f0c2a179434185ed0ada306c5f38aaf278608fca644741ac0a1d04b4f8c27177d1d0635280d1137231c46328c290ada16d439784ed0c7246cc11f87410fbe2ffc9e585e5278526e61b886a509d617ac6138c67185e16dc1d5863925a24ab24dbc493091e11cc3529699136e2ee45458c4d1896308c1b885b501a613ac2f5863927da4f2c3a08689047e1ffc5fc878d271a4f0c97b8c4f0d2658c24dbc6a506220dec3ab875b0ea61d543f9878f23921fb49c9951f0c2a3264aae8bcf136e26e434185e70ad203642cb92f725e24e3404a92ea88e72fa4560847318ae32a435883110bd634d41bd447388e633446438cd70b6e1ac4188951688e71ab42da96490fd61d742398c6b06220dea239c56d08e62acc63a831128a5)) (q (ReplayFast.packedGroup 6 0x1f2e0638706898311bc4d7938f132e1c1c054899f1206216c0118019003e0044a5584c1098a226c06388cc8e0f1f2c23789af0e0e266c35d885b071e0e44b8a895d131602cc14788cd087e44e421c89a78d2a19ba4aed71508de16b44d747cb88de26bcb8a85ad0f9611bc4d7938f132e24f6263898a8f975c5423789af071a3a842d6971713151c1e4cf846f135e4e3cb8a89970b2a12fc383474781a2133610c80e688df1d1c3e584cd133611bc46684c32e05224e05480e68f971654266899b0d52240cb8a80a90f96216a3a3c747133d1f2e06887ad84324dd49224747899a266c23788cd2de2265c2618707920616d4b89885a899b11bc46689030e8e13340f387071126267c35387ad0b2a216c9e787e90dd64b2c4c347ad88de233426680c72e291d1e23788cd0e8e13364c58657133e5adc2cd9715015211bc46696f1132e1334481899f10b6261c35393cf21825bf23a3c1e71126084442d446f88de082c42d446f92ba11bc4d386a51e2e5c643d6890306e2437c560899b26461f2c3a393af053e20340c8870707220e4c382930f132604ec09f8893127a56444cb84b50d265a0aac8c90306e211bc4d390df0d4a3c5cb8c87ad1582266c991880d12ba064438387052b224c3c19181af0cae1344ac955919582266c21d9718a64713b421d898e92bb2b044cd93230412224c4ae89932b1b051cb88495d88de269c35287ad12060dc486f8393072225749549591132d4c8e78b8393072225749548997032611bc4d386a521be240c1b887ad09d22034560899b0e0e1c14987959113254c3e099838f072635bcb88893d0272224a78bc391072618e4b7c4ac18f5a11bc4d386a521be240c1b883910726139c10784dd248a1ed43de87c927965be23d6c9030b6a267a383c90301a2216a237c46f1336083c354839107261c1c954895d0f5306441aa863921211c1e237899b09ba083c0d78023071a00441c78393132e1c1c4c98d6f203624f444981290272046c78b8f0d130e0f1cac6470789ba083c354925526464912237d719133e43344c984e30e0e265c237885a8e0f06bc8668993004600441c7843b131e4d440fa8ac1112604a44c3811b07563c5a237c4d10c6e064c274820b120603442da86a72e320fdc1b8838f07220e4c92a84492b221eb43d4930f0e0e1cc43c6835508de4774a5487fb21955c664c5899f12064ddc42d5717872e261a6cdc4971b36122ab8ac38d0722107c400898aae2708649295711871e0e4c2478484ae1f229c954888aae1b0e441c98961255226fab85c94d1ade281ab84cd6f128955064298d6f10d5437635784f899a721dc42f856d10ce16cc1c7839321460eac4358d6f19a64ecc2214cd390a6217c2b686ad108e334caa050a3871a0e3c1c990dd2146117c8695707ae0e28ac3598a32ae0f1ab43578a26ae0b0844a8e48c1918235bc46d538f87220e4c9c74e3d9c7a2342987c7a70ffe47b23d9d289261e1eca86fc38f072617b42f5893d1ade264a860c38d071e437c1e390c0ae075bc44cb5091824255ca842d0852122117c839570184422b02b7fd25f132543362fd848d21995bf63f486eb01c95bee2518e3eadf3257431b92a9132d5bde0fe81f703b13ca61c783931e520f1486884631e2d3ca688084631e515bd6063841e9c7b220400c838d0022212c04280751baa387c71184631bb1387e230845f1ba137561c683931baa38f42328e1eade7112485956f183424d42b77c3972dd55bb626f84c714455bae1c6838f2dd342fc71190a187924282b73d31d256a4bc2b72d0b3251e440ab71c5dd08a94c9e18e9326a9e3166c9294f8ba9e23e2aabfc21d2afd5b861a78e9c8593457477182c91ea1457e215915eadbf0d7c91a56bd85fa156c3039404a437083c262921a9a2736b42048d128ccb0d3c332566188120ff46ca556781460fd2ab1c55b0bf650123b5c4110ed5161e2c285870d414f76166908ea72f047c0908ad29f474e5c18293dc9eef59847d18f790a563ddaa7acb0f06a62bea9eec303161530ce1ae8c32a72f2bd41878c04a33f00fca3d51738a5a151c9cb501fa23e463a7e1cfc30741406e0a385fb0922121a80bd36118f1403e8cf94ca8cbf0864ab345c58cbe47642e250098c0e558a758c3cb1d6251f2802d6bd1ef53ffe9ee93e89e9f1aec283444f80a60e2c36186c1089e4f8a7a5c0530a8a0e2c014852b045602342c0850b0e161cdc365844b27c53bde2af8253231e09326fec42b29a9364e1fb84449b1736248b98d8a85df1024177840b1ffd355e9e4845a85df102c1778ef707ee48fa3b5cd5708561dac004800b28320f021f8c42b07810bbe1fb82ef001a0e82177d0051bfa102c7a78dfd07ee043c201859501524ffc177839f0a1e0fdc1d38d570742002c6c983f1202e10847a542ef80d60e9c807839f05de0e827a7c3f7074e47e480d84771e9e4ffc80f4f4fa3f211b47a7900929ea4f8a802c3f70a220e7a7a5cf4b200a56cea7a8d889bfb0fdc205932b1bf945768ae82cb05a63fe28aecf05058e3bea213c0d3041a0dac27695fb28a61d6cad98426995f17f465744278eb21f943ad878f0dd61ad410b939b0b66034c295842701ce15fc055859f22ba545ab6ec20b01664b9a8b7c5b522de477293bc34d24ed53e618694f8838b13440e25635ac6a463ab6dc59f2c4a) (q (ReplayFast.packedGroup 6 0x16dc4944775871e0e4c2f585ed1eb10f4e4e583d31456139c1c7839314665c1c49e89550f6a1dd44778a1f0c8225ec4aa83d3145612fc519883d126211bc90c834910f627a61c186e893970dc4498495587a628ac4778a1f097e5c1c27c48ef92aa5bc4477495587a628ac9c78a3b07260e44954897b0c720db4519893d2e0e139c1c792110f6a1dd63e185e52cba0a4a1e9c9cb29ae0f4c51d8775143e5bc447784e3116b0e341c795c68eeb0f4c51d94d713960e341c784a38992571a1e9c9cb271e287c86d89fb141e4e3c50f94d7139628cc49e801900220e3c1c983d313d2128c04289551ade1dd21e9c38d0722131c1e983972155128e45a89cb00320e34008838f10f6021403a84a31c63388c71883c51c95128e43d821101a604e41b7938f143e13a426588ef2da625ec0cb93450d9e128c37792c51ba9283e1c783910726563450783ab0892432c1e990d113d2132c0f388eea1b7535c4e58019071a00441c9843b13d2131c1cb96ef010a5634b798a0ea1ab1bac3d750c18d5e52e285bc08508c542c635689b690970824108884a9f6f0e3c1c985eb1f6d42a61ac83110ebd427e4a0856d12a13ab61c883930f864f2c31b8eaca11304eca5e48898a46144c290851b071e0e4c2f585ed114635bc444505d8432475a82cce2d1dea3a7c71cc56d0f8938b61c783930bd617b4b854e2b89d613a45014775871a0e3c1c98e2b1c720eac3ba8e2d20ba01d443b905910f541761c6838f072622d445690598ada571425190d29c5b0e3c1c98e31094638b23bac86f1436229c3ba8a1e9c73148c2898521071a146c1c783931146283c4358a0b140601d42b696fb2b8938ae29185130a42146c1c88e2b0756228c507886b141601d42b68e389c570e341c783911c5541461c896c6a05b0344492501587220e4cb87500786aa48924a3c38f0726251c6b789ee9ffb0e3c1c995409fb30f241e5909c89830e3c1c9813b027213027dbc5ed09813e1e1c7839311ee35bc48c48c1871e0e4c2f585ed11813d665018d6f12953c96b0887b69a630d6c6984f178d56328277ac37112493ae61d592ac9d5b285c95489729d431ad42e54e9f8b6a2492743d28d08dd390e1fe90829c77064c90d4e378b6a27e26bfc5fd0c512b064b592a91405267e31b86ab0cc5080e10186a0932f17f417c47fda2a61f2a149c46304be0a4a3c0c19f067d0f86003878307c10a4e3fe829307261c1e22f90fe85270a4c1c6838f216e43541e2899722150a4e2318023071a00441c8899f0e0e35fc3c08e37216e43bc1fd910d0526422416682d3158204b47924e3789a65bc4b7696f12642131c50b47818e0e0e341c887809c430b4c79349af87ee263e00f80110191216e879885b2152100c74f47819d72263c85484011d3d1c1e4d7899f004600443c0812d0e0d1e06231878102ea1c1a6e1c28d083d1e062918023071a0e4482f82c3203a43d485e82bd29960c8c19887610f023f924d7c9af211d35fe0118011025e1c1a560d05902ea3c924d7c99f059a0b4c231802300223c9ca3d905e933f0e4c1c6899ba3fa3e524cbc26708c5216e1fd885a8f4b00b429987a4931f0fe42038eac90b710247564463871e118c86d4781a2d24792231c78105b60e341c784631c5e095c1328523004639241e3903d1f6e0b7415d8ffc8f030e341c784631c5e098492b8257131e1e044cd90d9132e216a4cdc781131e0e341c784631c5e098492b826510b60a3c1e3906f059a40f23c0c98f071e0e342318e2f04ae0e441c9899b21b239241e390a921623edc3e590b70e42128c3c0940305023f624cdc98f071a0e3c2318e2f04c2495c12b8393132e388471d845f1c85265e299838d005a0f1c7db8d7f0f95263e1c78393219e0e3484f845f21a9262e1268268930f511ca3e446388c61ff24aec31126e11ff61c690bc88c7261c291802307220e4c3fe8f871f1e118c4a082bb1e9a0a84b8684a31f29118e4c3838f0ffa3dfc724898f08c611bc187898b0622095c2968f9688c7261c7ac83931f1e118c4ae47fd930e39244c7899713361ff416182cb12ba417a4cdc38f0726261c4c78e49132e35bc4dd852300460af4191970d0a6a0e441c986cd22661c5c22489c708de217c484876721d21ad410b80d10b6a544c1fe91608ffb266c1c79007004600443fe49978a46008c008838f0576265c803899b0ffb1ff4a4994368ffb14d43fe499b872640542318ef4932f2504150970d07220e4c87a90ff0946443a4c9c9bb08925c324c7c02f0076379a4c3c38d04ba093c14382890516271c237885f12121ad4068898b1d0e40f44c380291941262e18783030622225c4a08caf1395261e1c6839120ba5624828902d0afe0d6440a495d86020e3c1c98d6f06360c644dd89cb08de576444b493d8b6a24c2481d1cf00f52336349868b0c51216e1c683911c4238dc1fd83fd1c8e0a446e147cb8a9a58ca383c38d072642f4793846321fd14b629687d0898325646b78a1288df11bc4d7890306e2216c068899f0e0e02a49c7899709d213044cd893d0f96233410581930876039c384898f130e1b9498787872dfd24f64c3801f0e0e0044064846f135e0d944c5893d271e265c1c6838f07220e4c1cb843f21661124148899328aa4c0cb3e8438927b11bc4d7938f132e24f423789af271e265c3e584cb1199) (ReplayFast.packedGroup 6 0x1a941be96a10eae13243f987752a3d12f619283d309821a9425e88c108de0d3c37c8881062a084c729951e8df312f445e84bd11a2563446d84c107a61a944db88e6864b0c9425e84c1122a238a192d6f110265bc41e984c10d4a18e429183230046007c29084d50df20afc13c90211fce0c948fa491591b211ba41ec83d1c6e245246cc63904365b82409c4c107a618e450b84e90f63289c352905913811e76257879d2d511be61c783931ade38ac1e984c10d4a18e41b686f9140e38b450b96a90ef21f2474f8a268df30e3c1c98d6f0df2130431c83531d3a086443546f989820f4c1a988130c723a7410c886e898312f405d83d3071e0e4c47984c11ade284c37c89ed0f5628bc40996f114451eae0f3893c8df302ec1c78393098235bc50984bd11e60f4c3af86f91446204c4018449145e1eac3cf93a10f6222e23afd6f12dd9130626086f9817612f4b7888f2898302ec4ac84bd11e60f4c3af8a2f144627ec27486f91f6e0db449a89d70f861bbc27486f91f6e0db43e487a3095e284cac688b913a613041868c9910fd1d7e05d8a2309d212f447986f907a63edc1b686af097e43744ff87b48df30e441c986310c82367c51144bd88de0f4c05d86f911b2272c517820f0d5e0db44c792450f6a1f043ae8a0b0c620e441c98641144612f40fe81f50f6e1bf41c7834d245e1d7c913830b11720c040878959030a35bc24a4a0b8d5e139c7db836d13ff1f0c49a89d78b6a28da4e5c3d3017623644eb89cb13f71ab451b49d787220e4c3188641096a288a4e5c0bb0df223644e5843b13fd272e05d88d9146e02ec46c887f09da0f4c05d88d91f6e0db42d987c90f1e064410580d3232a130445c958d1426497c4e9498f9f6e0e3c1c883930996135c5118a2f26a212d421d81fd0d2618c44ff8a37091613b42d986ad14261f24b4b89d291b3138c05d8355035e0c8c1c6839311b20d9c90348d98c720f4c35283550cc62024380810f244e11ba3d8d58d1262274a37cc0bb0f6218e437c89ec8f6302ec3d8883189c2138c4f647b181760f4c37c89ed0d4a0d54331880b0eba3a1a37cc6f90176414237cc1af131d1b16836908120ea0fe484940bba71e02ea2e4c6c500f502ee05d85c90f620f4c1b686410df2065c265883111b21904274836d138e26ec35685b30bd6563c40148d98b921be426594d7116920c626594d7035e13a41e98023071a00441c783931ade56344188129023623647948f0c928f26c443181af0046006400f8011010a2264094811b128301d46ec46f98f62108405d83d3087e535c37c893d03ce239c46888db0ada0eac851493d8032004424d90b68df302ec1b685c90c821ec4a6b819709d20f4c1c783931ade563441886f911b124662b68e4491b3271c42f89410d5a16cc06997048df30064008808508420db466980d3042201d4444895102720c3437c931291130e341c783930ada5714712845f1c7d213e1c683910b5a5bd2418c4e907a622b444488970d5a16cc71c47b18f62172432084e901760db41e9838f0726213c433843b121a27944d885b50d5a15b4418917090cf0f4c46c886713ae079c990849b113e26d44fc846d0d5a15b47228946909f17241e98019071a0e3c1c88393109e132c4fc94d7136a15b4ae290f1217e50fc794484f8f62172405d83d3087624344f2886301a216d4265884f08dd1ec62e480bb0f62535c00f83f7002206bc06484cf07a60e341c888010b2a246400c80112dde24c4ac680849233271c484885f0d5a5b723d8c5c9098e11bc2e480bb12324c843d883d30d620064008838f07261d74376893d093635bcad6808529ae0e04b778213112d1ec605d83d30b920e3c1c987b11006272c6b789efab1a56b41909064939724c44dd497b842657ea4aac44913dd24f61c683910726563449889bb0892242442f90eb21660ff4972493187a60e341c98397216659c4a6b856d217d24662e480bb071a0e4c43d958d11b61124859839711a121ee0118011025238f2427c1970c8213a41b680230032007c008838f07261ac4106834d106627646b7958d128a547444c48338d62200cb4387b0906317ac2f6970913b117261e98a1b0d5a02ec1c783930b9210ec43794d7137e27cc2b690a30756280c6b7958d1296391445345c993ba17244188a1b07a60e341c894d7137e0e5c2b690ad07fe42fa418ca1b07a60e34a6b89bf072e15b486245c993ba165423785c914360f4c1c6839129ae26fc1cb856d215a100485f45c994360f4c43786ad042e4b9c48e40bb87a60e3c1c984450176289c50d8813097e282c6b7895108de0c2c918834d2d16239a05dc44507ee5c1c32b836d07a60e0c05d8833142e1dd4273891d10de16d410c8c79289a1ed492d85650ad21f0c31e863f233102eeb83836d07a613a432080bb10f512be224955e81775c1c05d864109d20db41e98813097e3ff42f6844d0f861ed486e444d8b6a213a05dc1970c820db410c949f07a631e43da87a7043213a41fb8657097e12bc256844d017620c42e485ed0f8616d448c45c998f21eec3f287b5070623bc3e185c9289e17a42bf8569233102ee63c87c10f6a08641c78393017623bc3e185e5091604cc38280d11f0d23be2da8f86817731e43da85ed0f8616d463c87b90fe6242405d846e90f738b474f86890fca59244e0483d8b66))))) (q (q (q (ReplayFast.packedGroup 6 0x4c6017890281770a14186813101760f4c1c184230946259441589e110c60d8c32f890d0dd22792251c84f0619108e2118285061a02ec4628649026223541c78393052616b4b2e83611aed108e186938f0946108c14280bb07a6285c48e87b114362304b8644a3850a02ec1e9897312c225dc42b88c111f5108e26594d7116a064c14283d31382217c41389c71212430426089e8850b0c3405d802300320044211958d0946222c80a828502522204a6b84cb010a225c79496ea89470c3409880bb0df2128c4d846f98846563400c8011010a1be4186938f07a6008ca6b8775050a04a443d811b0f3a286c43b87ab899625023cec38d071e15b4ae2845f1e1d1dd605d83d312ee1e7442b46f98846563418680bb07a6006400886f929ae02143ba96d312c225dc42b888b0f3b01d444447758846563400c8011010a535c1c780bb07a6008c1c6812910f61dd480a88ad112e132cae2477581760e341c783931baa046c78a8f0b1e420f1c265970c8df3108cac6830d026202ec4b288bd050a23542658946850b192435d8284884704c41e984230df21dd44ec890d13ca42c44d8477582620c349c783d3072610ec418886713e627e4a6b84cb0ada440237cc423061a4e3c37c843b12aa27ca211c30d271e108c37c893d2ce2535c3ba81e707a615b405d838d071e428c1d5898f10d6236c23784cb199e01acae247758176264a37cc131225e22f2211c13108461be44d8428586c6352c98382850ce11be618680bb09474c944b04423861a04c405d8423075625ac99289d8884710841c78393219e126c21f8393071e4344186938f07a6079ca6b90d30ada286c26588e6861b02ec1e9838f07220e4c251842312fe4aa4511830d1426112451b94d713a615b41d590d2861b108c1c98391017625fc9548a230df223cc0c98915145e128c27683d3071e35bcac6895911720dbc09c830d0412046ca9f80d310fd1be648a8423145e04c44f683d3071e0e4c3d581e71ade22e451b895910fe1ab448c89d2884702ec3ce84e3135e108c45e87750f3a138c37c84a301760f4c1c7839311be286c3d581e70b6635bc80a894b29f25c323cec93508470f4c25184ed0d4a18dc2648da70df24d4c3ff89690f3a108c3e185ed128a25ba3bac6f907a61a9448a84a309da02ec1c78391072625cc77a8e2d2552285c264935321c21ffc75684230f391be637c84c90cb2138c1e986a5094613b405d94d72e1a26bc3ba8a1b0b6615b46d787c4935f0e441c992a92de223123d8c391072621bc95488568df31ec437c8637126b02ec1c6838f2e1a535cae346f9926a0f4c6d3879d094625a421186a509da02ec1c783910726198c3ff87c30bd617b437c92a90eea24f46b7896f87a60e441c994d7213e43ea49ac93512d256344d7863712dd26be25180bb131e0eacb86498f87220e4c560496f926a0f4c6d3879d094625a421186a509da198c3ff87c32b1a04c41e98023071a00441c985eb13b2079c097920c92d30e3c870493587a61a9448a84a309da02ec1c8839312e63bd471692a9142e18dc33187ff1d5a16dc49247b187a6245425184ed0cb61ec44a283d313de24d24a2c38f072635bc49ac0bb071a0e3c1c9910529ae571c4c949318c6a18cc285491587a6245426a90dd0f821d74854846e897b16ccb2444a3894602ec1e98391072612f44b98ef51c5a28bc95486a5144e270450b8e9f0ada13a431b9170897b12f448ac3d3126a21fc51b89d3118315b4a2648bd826202ec1c8839312ca4aa44ee44bd87a6135486e87b90fe61abc251829307a60e3c1c9965d092a17946b7860f2a3e12f484f44a3917a02ec1e983910726128c21d89f929ae25a42b692a921f627ca251c8bd026202ec1c6838f07220e4c4b289ed25522774a6b84a2917b04c44d88831887626d23cec39121f11d7e2f6830b0c2512f6185846e8263364c1c98391017604c44bb92a9097a286c2638931138d12f60988393072202ec4bb92a91436131c00c80112b1a271ca6b80852ddd04c61fb838d072204c4b5b8801095257a413f828d071e0e4c254879d017625fcad88449142635bc2918023097a067c15d833e897b0e441c689af100112a61fb883109be1d7c4794131826222f41478291097a131c46084a8897b1924237938f07a61dd433786bb097923be81c8e88918304c432488bd051e0a0423793070b2a0f4c26384492c620e3c1c988c11d3e281c4718d6f041a2534185925c918351e4928830b11dd22f609883f7071a0e44400801f002209fc98380c882634e3c05d838d072225bc0988801051a19ca3cec38d07220e4c87590b307f6440a098c4c70176148c011838f072616541478291051612a4224813112d635bc15f44a9871a0e441c990eb21660ff475a4131898e0f4c35680bb0722112437c836f0bda04c4808907f058e3e22098c4e9095204c447d44bd897a285a37cc38f072625ac6b7893889830f4c1a49220897b0c44a0943258d2619ba098c5b5261902ee1c980bb0982137c1c6839121f2430c1fe83fb27460a4488d40bb89820e3c1c984bd2de21be44ee80bb1ade5a744ec40bb8df2130419284bd2de2277405d83d3071a0e4c4a285ed0f3a2764ac6968d021e04c2409c2112ca11be619284bd071e0e4c3d58d6f03ce5bc41e984c108de18e41a795ad0df2085c10988468df3) (ReplayFast.packedGroup 6 0x19a43f588f9099e0b523f5c23504660d847b844cf91fe0d5c10689270d6a20c41be875b0e0208d41189227054223d43f58921099e1a4c17f8133028a562c44147eb846a08c4804891711fe0d5c10689270d6a20c41be87570de619a426d90891216220c2d6814524160bfa267c8ff06ae083449386b510620df43ad8701244e133c33486bb051e19aa267c66911fe19cc2d6890b1042133c3f3c92112361eae35d922a8cd3249c47f89330fd622ec106835b0fce1d6c3ac87010fca212c48d836311f20d9c3d58669106e24823d5c10f0f55212e47f820d0fce1d543f6884786b620aa41bc8ff06b6083435a8191244e06fc27280a912165b0421d8595273624423f5c7eb106323fc118830f06220c0c441892d195e23d23f5c933124e1fac14688310eaa1fb449988ff104e23e41a78927109a20dc490883d89aa481241bc63911fe0d3c35a8021001e087c9c686611236166c0d0890b03ae079c0964831926623fc41388f9069e50d449347eb91fe209c47c834f286a1fac41388f90c7223fc1a786b50eaa1fb4330480b90161d74946482b89a2267a3f3c8ff06b208d411887e727160c041818883242a23d2413c23504660d7c3c0482189b6486240ec5ad018e5b023f5c22f046616542cd8295018e242a3f1d6d105d51eae11a822f0f3745747b5436383560d8a334c35b09ba083c80392c1293a23e448d818d06c5199e3588ca08a4719a433b86668a430eac3c3879b08521a0ca8343d387a64e9228dc2b1068d144e23b928689e3026c8c844af996e2de42688caa89531a64347862488df17e42b0446d8d5650bc1bd4423adca3ad420190ea87270d645c4439184fa0d1a1c7c4cb09c6135c66d438d841e08341058a9486c708d41198653068d0a4e106820b10b103ae008820501b603740c480eb03090576a5b837881771ad4a2840238046384c1e4907280470f1c1e28e18803f084c63d94bc8033124c9904011852602ec00c80110722124c0428293072202ec24990cd003e5bc40ae8011004604b41c989bb112e26fc08f84491e4505760088023025a05741c6811f06c60e3c03a886b089221ba1c7ce1f1bb10d8e1c6838f0726375478a83c71e15057605d85230a2614841c6851b071e0e4c45188a708920d8c6ea86231fb2552a00fc0110176008c249812d219a148c28985210a360e4c43d801f02ba228c09094b1114e4e3c9a388b882bb046405d90cd02ba4e3c2118a030f5621aa211c38d2a920e3c1c994b113ba21bc21d807513e60eac6e9415d871a0e4cb2f934709e1007e05d849310f60044011812d219a007c1c989bb112e04ec4258119296205744df970d0de24e3c21183510dfa17344e94391852612a44e084af01760e3c1c98391140e35bc80d894d115211bc43986b519ad0e4600f838d072611b424b87e302fe0e423f1c46d092e270405d831f003e0e341c78bce895312a423747c5879240da257c4af02aa00640088085138e21dc03a8023071a04b46ea8e1f023e3762278c07510fd12be2378293017622b424984ae89833a2c1e28e82895f289c254c01f24e1118e2699478889b381c1e28e0e87c30f1c1e5904c872305dc82b4383892633421b1c01f071a0e3c1c9904720760f1c704401f81760e341c784f108de0a4c00f849306c6289c10d892910ee4e943dd964322961ebc03583e108c625421b1c46f0d6a0d8c10d954d0f761f941c8883d0706172a1c8c36309e211bc10d954d0f761f948a596430d6a007c05d838d071e0e441c185cb0b6216d42268439019603a403583e111ee118e657824f04ae118a1c1c38309e2158c1b1846f0436590c1c6838f04aa093c231c2cd0cf10e0e05d801f195e0d8c237821b2c860d24aa6838307c223dc42988210dd20d2c49c43e1860611ba1b1c3e1052602ec00f84931d3e0e4c80d8a0708de1ad4492887323661f8c3ef83630f3e472450b87f5047e32bc4a6844b8bea12ba1f0c2930176007c2498e9f106e0e4c80d8a0708de1ad4278860b07060e341c783910ace24944398217205a110c222842107ee118c11f829d09821ccc039806f1d620f24375909d2136039c224844b011e0f842bf943a88c70a4c05d801f092611bc657830312990d8e3f5875d052602ec00f8493144e11bc1c88393255225cc93b96f111c5007e00c8011010a11bc1b188ad0d6a0c0444288470b6a007c221889f08c61ccc3f4924b2bee172c11f85950ac609a414487c4803f0d8c27880230032007c1c680110842207421d8899072e430c25484c7271e229a40ec46f06c6211c10b88ad110a16d435a881d09e202ec3058383071a0e3c1c888a9088a590cb0c944d24b60fdc1a487bb0ace15ac374914b11161ebc972834f1d620f246a6909a8fff475c9d247c5871a0e443d8c41f087d118e06980bb219a13c4237821706c6148c28985210a361bac3c780e924be01ac23188a28a0310e422144f186c6225c23780bb0526124c4e0885f0432590c1c9901b137613c41ac89d289e3217c10c964306921adc28083930f8a26fcb8684f10f611f1642f8219104e0e0ca4f896112121ba44e344638926118a3d8d22d11a10c962da83248f3b1a2c31347758d72189a37cc0d328e513063d792b50fe9128e1e58fde8847065c0c889bf2de223421e9d14d0f5d0d8e187846e864b08fc14e430d8bfa0bf2142c68d0649)) (q (ReplayFast.packedGroup 6 0x3d41b8822503e604e409e82df1fd6227c2ca85ad052239e4132826300663fd46fb852f292a01dc388886f105a1b0244fc235045e3d1c7fb853304660a5405486b704c637dc94e807690d708d4117823301ea3dc4464887f10b2267435990af131216b414a80a909ae49aa172c37d052e0a642738371064e21ac17248818436083c464486b8d6e1acc4ce484f91c2213c1be899910e2289406893c6909f03d4117823301520a542d689df016621c231fc84f10e2213c4cc88e10c7e277c11a823301ea3dc44b882ab06fa08c405995fd1cea0a64512888324ed18fe11a823120122814275820d046603d47b8897103220df42d6887101a218fc3ad89b906f21ac41808997145118fe07a837d06e208d411881f3026618fa427c235046603d47b8822f109e063443f86c90b5a0a54054926f0eb61bac43588c31092065c98e88dd2502235a435c18d046a08cc07a8f710322064c42a896d263a4a044b346c9846a08cc07a8f710d92258c0c888d28d9308d411980f51ee221fc35b81eb0d924a7490c80b3081621aa43fc95b03222322437c6b7253a02cc43546c98d92064442446c9846a08cc07a8f71118620844ad40f1846208bc79a82351f5603d432b822504660fdc2d682951f6602a42c08533037e206c2cf80f1006e1f64364484f81ea1c2c2d6884f243223244ce89890d6642bc42c486b843621ac1be484f81ea1c2c2d6859506fa20ec10d884f10d71a1c472484f86fa136c94d89e29077232426d89888e1719cc07a46878b6a371a31fd30305fd0b761be80d106e208d41188e751cf20b8c38442ab8d0e0aac4cc88e106fa21c451291dd239649da155c68706fa08bc11982ab10b223244ce80d104161acc8ee873323921bac3ef80e710d64f3a155c37d045e08cc10d82ab1092239406885b523ba1ccc8e486eb0fbe039c43595f6855703d41be8235046208cc1a681911f523f14937875323921d1419786810c7e18f414d80d101ae035440d82ab10423f2443082dd0b5a214498182f88d0f08d411980f51ee20df4461897112b6083c42a80d112ea16d48ee873311061ef4375926f248606f407342ab846608bc79f82351f8a08c47d4822504ca098c7e98def0a8e14bc016870b0a161b2c8ad82ab26e50d063ad837881eb0df443f830101ea26ac51a887d0b6a1ad410b883a81eb21fc42780f5041a085c10988491086209c18c831f10aa21443f7887881eb213c355887f060208d4119838101ea18c43408639068225d4441885481eb213c355887f06020e043a9837d06e203d418c831f06b21a1c44f888110de21e244fc37d046208cc7ea82991f6922063a986ab06fa0dc44418a3110df17b46ba87c28d0f1d4c355837d0d0e253c2a5c5b5110503d642786ab10fe0c041c0875306fa03d4343854b0b6a0c0441dc8830701152e2a5894e8d0f0df411a823110ea21442da900910de21ec43488552b3221e207ac84f0d5621fc180838101ea1d6c343883b1086206c3a987450eb61c04427887f04ca098c1ac888110aa0d8c413886d1092225e268936e90770e04441837d01a222ac38ecca100ea270a343c37d06e21a1c2da88751156034409c81f281eb1d4c3a2884f10fe0994131837d046a08cc0c6833f01ea16d44ba887510760d3c2a58881129d152e11a8231201221ec5049627146103d611a8233031a0cfc0f681eb0eaa1fb43a991c9109e1aac43f826504c60df41b8829d05361f0c2a58897113e17d42f585ef06b203d415783271bee4dcc69b88a6855f24dc43d897881eb08d41178de11e8e4dcc38e832701ea0aba453c6ab005a44cc1ac85330cc1227e43488831411225e3a982350466063419f87450462402444f881b10aa225c428489f846a08c480487530466063419f87451106253c4ba883b112f0d3c44048838eb21f943ad86eb06fa08bc11995f710d64b92427c87f06fa08d4117823310b226742da8897113e063419f895b0322065c464899511060a549668595109d227e43f8897133a1a9c1be85b510b203444458371046a08c444f893b201221ec18c89911346223c27585eb0276465244fc87f112e2674353885911160994131889f1192228e1ae9090913f1a9c445882506fa08bc11988271106256c14a83530b2a22043a587e5279d225e42c829304222324447882706320c7c4ad893b0fde268a445c6310c6e18e4adc46d18e8a16d431c832d279609bc33085990da122263a991c90eb60dc406882170fea221617381f290571aac4dc928d1091202e4ab882b101622fa415c8bf126e20ac1b18948909f213c4cc48838d4e0df405480c726322622433c32d10ce0cba440c37d046a08bc112823104660a847e28f471f563fd41968df704de0904a4a802d2aba1c4243fc235045e44a243dc23504620c6c4cb48778eb61e3c97b4873806a4faa437c235046208cc1a0833f0d265552435c59501520a52433c26f0da1218e09681dc90bf051ca7948578b9601ac2b1826885cb0ca417182e52329214e42c8855069a2122427c4d524a5213611a823329c9212e4258a1509962382425c4d7097e237241bc2172bf520c6804849a8fcf085cb494669869e26e2267d1f929b50df633487eb11f20df445d8365099e23fc1a59094899f19a41be88bb06ca5a2c48584d3098e1f9a1bec12111fe0d5c10689270d6a20c41be87570e76) (q (ReplayFast.packedGroup 6 0x4543d791dd053a0144757872b0d960e1ca54882e9057256c1b187eb132a4b8c4d545b786c61fac510415d82ba16dc472899d144a1c7451a8019069248e238ec365003116de0ae8a2500320d24914899c82bb1c740ae8a3511ca00641a48367133a0d8c355882b14321d5431b84d10fda198a0aec6bb13ee1c74472887500320d844ba899d0322057411097010a0e28c4247831126e228220aec87511ca082c1be85b700320d24455830f02ba53243ad86eb0f1e505c3d792ad027604e403a85728e3b00641b2843f06fa079c4558875146a267406886ab061e1c72490c07503c12476441818292370194a664919816646e248bc6a70622198496a9434922b06ac32993bb08b20d0a488c8c503ad24360f581ef0fc5242e10e920303a9242615e9128920740bc815845f204d23fea7d935a91f7037401248f983de058247bc21923d10cde19b836691eb58d46f5952691e7047c187813b2aa20de2473c0e901ce014c014808f00f6516405c48e389b253c2470c21100ea493cb24477186ca07722bac04927a915ce3b887ca8a1315d428485728aaf155c61748df8c2a11a43c987f091b70c44ad193cc8023004466a48d580222e72469c0112d590fb600883ec8c9f004432745ff802217fa0d2c011034923460088d7a918b004498a48c38022450a460c011255d22f6008965a9177004493048b980224c5a45ac0112bb922b600894ac9153004496948a780224cb233ac0110ce91ca60088728913f00448e94893802246fa0a4c0110291220e0089146910300448a4402580220092293c0110a4d21be2b693c090d70d6c85c92d50a451f8e3ab87530e7e1d143f1486380321fac1b288c2901724ec00c834906ce0c8c40540d5846a08c406a893a90bb13543314853825e061a427c2132cd9080e100820290771a9c98c4833842e0e02334c6ab0cd119963558664904316d475042c986920b2240fc0671ded1dee1fe877a903b086c8d645cd8d62173215ac5250569146e0d1851a902f1adcb0c472d8c8e12ea385c5352d711c2610d96ae8d931adcb3c467d8d56205a31fc3072a49058e18981628b9b0c54a43454b8412173215ac6010569134e355959a864f0c4cacf42e5841255a2171c3c929110b761899520855708ac396426f8d5e4e6207ac34b16e501de10695aa80330b74171826f10b2218400c82e510e100661be826f10ea16d442c82dd01ea006442182131b8e1654339401981ea01dc990826f046a005c11785150a3a19f400c885d0af60f0ca41912884df0b8c2a582dd00ee03d4155821704de278c193821f0d765b3c50c84e9032e134c33e8019141228c4263883289a701dc137821706fa03441b888ab0652077405482910c7e57bc38443298042003c096432785ba2894172c4d3243109be10b82dd04dd0aae171807701ea2674155821904222664447832926410b8e03b881d01e90aae1be85b5045e08cc4c482ab052a1654171899909a6494a171c07701ea0b9499042ab93120df406880f501520a4407386e50e8a0c9c17184e709d226641558994864f152c16e80f5046a46a44ca82ab1fe6134c4cc42e386fa16d48e487f523ba03442a58371064e1b3c171863f12751b068e487f48cfb123c990463f86fa034407a8371046a08c498195b50e110b7616e834b0a970b7411a823301ea3dc41be885512ea085c2da88832bf60c4418182ae85bb267407a885900ee0b9499082dd13310b9642c82dd13320ca417242dd84320b72194c07701ea0df400c848f1346260c858899085cb01dc010800f0e160a4443142dd86fa16d4068822f046631e492d87bb0b2a452c4498294827b0c5493840f18b6a02ea03bc077109203c41be88e50b6a232410b813c81e308d411980f51ee201dc461834b119101de03b8235046603d47b8885510ea216493b875306fa1ad442985b501e2064440d822f02420b7c16e8ef31da6098c161961a85bf0084007812e85bb1d141be8371046a08bc11882331dd634847798ee51da63c0c6e783290a5e014443387c281e303c41be807710ea16d42b1943110b104f6441927480ef04f407880f500ee1aec385859505ba0b7c9158a1885bf4a6c1be42dd8e1616541be813d01e24a6c14880f101ea3a542d689e285571aec8db426fa4ea152c1be413d81e203d411a82331ee221fc4ce813d052219ca09ec20b01ea0df41178233052a16542d689892dba02cc33e86ad05ba268c43d893a81e308d411980f51ee20d441ab895a80ef03c403b88c9046a08cc07a8f71133222044ce837d045e04f414a80a910a6135ca55413d86fa16d42ca85ad1076494a078c07706ae01dc11a823301ea3dc41a588c281ab485444740778c7e213c03b88bf12761adc07a837d045e08cc41089430b5a0a54054929f10a101de4278881055608d411980f51ee201dc461826f12b60df406a82970d6e08d411980f51ee208bc41089630b5a0a54054929d10a9035611a823301ea3dc41be926f104204f43ad896303d6034406b80d50e0203c2137c235046603d47b8837d0b6a25d203bc235046201dc1508faa827b49bc8e5829c80ef0aac1be826d04de213c44084e701ea195c1b88235045e089414c829704860b947a3886b0d6e49bc3a980770d92064419583f70b5a207c3e18ff70be214cc8cc4077a4de1d6c11a822f1e8e0df4120888109ce) (ReplayFast.packedGroup 6 0x215418284a5846a113e1508fee87ff21ec4288019069208d4466862b109a099c42a82a126b61d243cf83ff10860c147f643ff843a4714225886887af21b443d8851055621d41eb856304ce113c25383ff119a1292253c8490042003c421812702323c02252c019069208d411991e3030e0d1c08788ff10a9113e43d88510042003c182884310a60ffe424837d0b6a124c438884b28b90f5e424887b10a20aac43a822f046209a4315806b10b200641a483030d6a50d461f875b10861ef424994b910e10aae43a801906920c041318859286a1d5c3ad87550e7e1fcc38087ed055621e443d831f10a2210c1eb885506c61fac1af886d10fa21240c9889687af210c11a8021001e0a84174c12d2a610aae42c86b506020df400c82ab063221442f683d710fa0d8442a82a105d2090411a822f0c223d44700856d23450f5e00c87ef10aa0d8c1af886d108e2122155c60b10b2006411a823110860c8480488690bd6173426982ab10910f564d189830ada2672136c0d111ed05761058702816b00641a4815d016a160c80b964502ba09b42c1898d016a08641be85b524ce52a41ff92f924b60df428e83d507ae0e240688225094a490c47b94ab29461ed401480530a5615143d3859f23321f5431d955d089e12b2252c37d0a3a086426284a5094e15cc98e914b0f7655322b9c38904320df406886b309ce16d400c834906e25134aa686f90a561ed4014805323921d143e18fff10ce0a7228ec3d70432034435985b523ba5b9c39991c90f7a1bac3ef9245297203a49e785cb005214aca2b43ff8b060574136898d24ce02d41be86b30b6a147439987e923ba4f3c2e5852b0ae60ffc20194aa8b072164136887d10ca02d41be815d0b6a00641a4921924de086c6e3875b0ea61d643c791c90fca4bdc978882107fe14ac38e8849098a15cea01916d22c509b605a8019069209b491c885884db057405a837d0b6a0864136925b131a0df4068857309ba23dc2da936d0f6a472414e80510e8a086435987bd0b32139c00c834906e243f41c3888b0f9220ac0c888668ae70df42da821911c60344359898d0b0649e41be80d10b6a086447185830e660a748ee85970b321acc27385730f221bb407480e700a22094395457386fa03442da821911c6160c399829d23ba165c2cc86b309ce0dc4112926729520e2404a80570f660f24395931d29561b9426186590f864bac2f885ef0ae51ece10c86b30df11cae3a6801906920df41b8822500523ffc9f586390dba1f24aae88668b07165c10c87bd0dd61e3c9d480e901ce00a4933808f230115263ad851d8f7a31e2136c0b5003206fe1a49644816b0df40ae85b500320d241b88225016a06fc068858304da27d441c8999145a13b435a8aaf278e085c4dc8c6d0b36165c3ad87530dd61e3c8e487af24ce52a48ee829d11ce00a4028808f0a9202e439581f284db06fc0ae80b500320d24136851d11ad09b62c1815d037e02d400c83490042005c00e800f06be09b43eb86a70f66263444d859b27361f843f6956e8faf0df406885b500320d244fe89ab13d61ad455793c71372100c43b47b38d4e0df406885b500320d241b88225155e4f1c4dc859b0b32165c3ad875312c6275441686eb0f1e47243a2863909da1ebc93391dd053a1f0c0148051011e1eca136c1e707ee160c00c835f037e057405a82350042005c117800f010a09b43eb888f00ea04b40f047d786fa00641a486b5137231b43ad889d0dd601d43d7426d86fa03442da8019069208944e789831366257c44a88290d4e2abc9e389b909da18e418785990b2e1d4c9bd94c919421d149e5826d005201443d9c0b910ce1caeaae86dc8b0702d400c858306ca235a2c1c1bf02ba02d400c83490e3a14764648c6d119d06fe05a815d0032212443281bf05570d9443e41bf90b21a9c1be85b50a2a003c0df875b0eb21e3c3f292f72bee0f442ca859b10c2031c149d155083d06fe00c8349046a08c41bd938b06020c0c421921510a102d61be815d0b6a0aac28e886510aa02d443e86a703220df406c84ed00320d2411a8231052621641bf875b0ea6505c8e493cb02660a742f282e705fe214205ac191103606bc1be85b500320d2411a822f044a195c149885905be50c435a929b06fe0484295875b0ea61c043c791c9037e567497b92ad25e2160c2a280b5233200cc1538ece8a3b0df4068815d0b6a00641a48235002e08bc118851d0e56195c3d994310d6a2abc9e389b90ac614ac05980af0eb61d4c37591c90f5e477414e806b00a21604ab8854704d21f543ed87dd0fae45a48a986d90e321b1c75782472cea0b6c41783c907820a847a4482f8ae24f9403d47b3835e266416f898d046a005c117851d001e0f044c194c5075626449d9888f010a2482395c2ab035e0d9c00c4549827204ec2b942ab82ba00641a482ab0a921fac2db89ab0d6a26e42e8c75b0e0201da2a4c01906c221f2155c15d0d4e0d8c191837d0b6a00641a4837105261744432886d10b213b406c81930c6e134496b837f0f6616643ad87530ef21e3c8e487c324464ab49788549055517461b1801906921744268899513e231b44de45d18d4e0d8c191801906921cac4ca888b03264242155c5d105551cae1be80d10d4e16d400c8349044a2abc9e389b90b2e02ac057875b0ea61c04375878f2392)))) (q (q (ReplayFast.packedGroup 6 0x2d411a8021002e0074007805512760a840cb889b03e20d944d5859b204907c6191801903e20d9a0cbc2a1064600640cb836503e31ae443f88c90732082c4ca864103e1065e1508323003214540078367135618e417381f1032e0a4c4ca41f186fa034400c834906e20cb43a4874d0e961d3c39f87310fea0f540f8868505d50f56442880c85cf0864108899903ce223a02ac22500320df4146828f0b6a0abc15281ed0556034405a834906e214540078217286a4deca64875b0ea61d543ac87450fda1f9417383d507fe208c4ab82a312860a4c4a484e9032e07cc02a86d087ff006411282ab03da0abc1478349286a1d4c3a287590fca1d5c39d828d016a08d40108515001e0a849ad83ff0a160a4c252831f05d22292285c01906920a840108017003a003c252831f1132047c16a43ff80320d241be8235279e0bbc94f43d580320d241b286b9117e4d6c1cc88dc85cf07b400c8349286a1d4c3a2875b0e020aac10b8323051e0a940d783670d720b9c1cc937912910b9e0c8801906920a8419686310cd5089600c828f055e07b41558349044a0d8443186b912b650d4173896d0733191c33542e78eb61c04105801906924de2112c37d0b6a0abc15281ed0556034400c834906e208d411982251356255c4be82170d6a50d441385b70eb61d4c47884e9032622240f987c3027204fc31888b714220d1c18f849118d6478a112c37d03da0aac00c83490d4e08944ad8367286a06bc3ac87e505ce0a8e353859b279d089615281ed055602d42108363104e0a8c1128399132a064c464439987aa23741cc92dd13b610ec50a43d58d4e0df42da80190692064c8ed82e786fa4dec2da80d100320d2494f8aaf194200a47ff42a380320d241be893b129222fca1a937b07321d6c3fd87792509089641383630d4e0abc0f682ab00320d24112888b1192082c848422586fa16d400c8349286a08943428888844b00641a494350eae1cfc1be85b52992090c3a9875b26f61a9c068822505ce07c427482eb11ba20d494f8aaf286232842cc82a285cf085c353837d0b6a03441b881f30f8604e409f86371402229446e85fb09220c7c96e93b914290abe15281ed01aa0aac00c834906fa0dc451889530b6a0abc173897906c6287427489a30fd61ad4a1a8a390ea622248d342e7855e0a9406a8953146207b415580b505420df42da801906921454007828f051a268c35a943529921d4c3f1874503e20b9c9ad93cb143a28e41b288eb0732279c149c3e305250e6635a801906920df4059929e855f0df406a8a310b6a0a944a9883f03da0aac0688019069207a44d186b5286a4deca6487570eb2090c39f87e5055e25e4150819105d623ac2f88365147227248d9929f155e3284a10859b00e60b8636e93ea855f0d8c4138a1d032623aa152c1ed01aa0df415580d1016a108400c834906e208d4118900910f60a945188a0d134616d427582170d6a50d49bd875b0ea60abc0f9832b0f8617949e188f311610abe1188235201221ec506813302760bdc18c88b0854b0b6c00c834906fa21ec1578a3113460d8c41387eb286a4dec50e88eb14721d6c268819326ee18dc3bc931a83db035411a8231060207b44cb921511620c3c4d141ed83da0c14187893a83db0a9418080d5055600641a4837d051e0a341ea83ff0a1616d41cc83650a3a24ec4d582a10d4e222c292856323661f7c8e487450fea0cb417081ed279514961be80d1045e08c4134862b00d6124c4cc84d511ed14761be85b506020aac00c8349045e08c410b86b524ea1d6c3ac86eb0fca215c3d7450b933a0c0c4a743ff911e0c0c443439987fe006419183670cae0aac11a8021045e14540079155025e40142858235045e08cc49d8983054204841cc8ee91d9e3be42538e588a170df42da820b00320d241819275286224fc3ad83cb21a90ffe4648303117d0f564a9830313450a961528303055600641a4899d12b60d8c41387eb132a23244d5820b03261a9c4459090855317ec31442a581aa0abc41387eb10150356152830106220c1c18980d4854b0aac1ea83fe85470144014808d0b020aa46c382a3054a4692154c72122b61b2c154850a899f525401687110e2e1c4c8a986d9095b1b1c6c382db105d0f5600c8349046a08c41ea899d0d6226e49b8875714121fcc804875f129d0f561be85b50d5a56bc305856d07aa1ab43058019069208d41188217286a4dc43ab86f30fe6184c3af85e5095a0c8480482ff114204cca8244ad863224fa253c2ef2c2659d21ffc3d7016a108400c8235045e08c47f78f611f5e0a3c14690691d1e59d4388916922a645b49f483dd054241543e5842b209d0f5e1198fce855708d411882ab07ae21e4256885105f248542f2884306260ffc25344ad895a21b443a83d710f21ab41be85b500320d2418385ed273e215400c8349104e1fac42c884910fa18dc268846c895b0f5c43c82ab046a08c41b18855095a48544288307089d12b615583d710f20d8c42a82350462210c256831310a2129c17c85e507ff00641b2885909a621f21ebc2ab0042003c43d885107ae0d8c42a84ad07fe23343158267030e04bc2928021043a471426744ad854208d442183051fdd0ffe00c83490a390f5e1558019069221b41eb83ff095a147624988712c8a2162256c84305560f5c43d8851104e) (ReplayFast.packedGroup 6 0x43841e38e4e86c70d8c4e5c30f06062bca4e4c303061e2bb24bec97d040d271e08382069387325461a8c970fde302a229c2b708a60ae24e0c6a50c2124964928cb681eb03d461948819102121a4dfc34d187526f605082789377220423b8068936f19643a549b58d523c9492249b3878a4182279c4f30a4926c610989af86b243da4d5c3350571268e19a8702929706844a5499d8d5e484c908494b8402080c0cf894a93331ac41bd499590464dac90a49939d1e102c8324991a77611644a64559812615624c7c63708d926362ab894491e7084c47949898032076c0ee803f1189260e0fe80a7029125feab1862692fb0694413497981b24fb2301c03b1ccd1586301856092ef0dcc10344af80861a820d3c4af034e135c5bf4975897e2e424adc95b1179257e4af93ba92e7549c24d4971910600942b9818492df014c0288fb092db25b4749487789ea21dc103496d880644ea4b5d0331cfe102481349699922325c5ba84dd19224864624496780d223124b2c6052545258e024872292c3181417f495f83be25324adc043030d256608f81211585255e29a96571f4d25565b8830716a1194666f84dd09862e3a326c64d0ca223521a3c64d068d253e349894e92a721d4a77495189ba2daa2aec55d0c4e17f4126494f8b2618124a6c6532a51252e2c3865492931be48fc4925986e24946074947a03e460a4a2c4f50785250e00d80de928317b4ad2493faaa6115249ec693066a0bea49ac9351b820f2c754493b8a3247e249cce4721760f2c8884937828601a249ace9b1d460f246df493388ca1f2a1b1c363161113ce27986030a4d218e4318c80925b17b41839414905b20b47cd492987960f248534927899231da492c7ef1969248662880751611246e25f84d518f90b9e25f82e691ff085452248b78a2e22da47bc4970d723f6a478c6f911d719648fc48e79e223c72472ce5d1cc60fec72f48dda0ca119482248d78aae0f02467c8cf1e1e376c1e38f18919f233c1e583c51ba5233e6e883c91e0d181630286010a4d23262c68524917f48eca8c48b78a3e1822458cf551eba0f147ab48ab9f2e3dcc1e28f7e914f379c7cb83cb1ee5229680281e10796530a450c11f02bd227e7aa8f5b08ca3b4244ec61d0c42149244dcbf9060e315244ccdbd1d020f1c74148979b0233cc1e58d70912b39448528e27078a38ca251cde5112a128c6f94895878a0f1c6fa488f9186189a43dc16902e6081a011c02310f641aa445c66f0d2622262b08892910f17f43134885847e024c33a82f50b0e149a336c6b90cd921fe0ff81f903b11e76349879c90fb3e047b6845f1ef921ee83d83cb1c291f3e10e87ce90f3230c2d0487788fe0efa1a1c64d068521d60b5817b040d21c6462820690db03fc0124869823e048451e4865912619aa431c3071805218632784b490b30b447cd4857a7d645fca0e48558a663cc2429d3bb0ed921464408484839315fc0e4484d8146027c342484b86660ce414a48498cea0aea423c2c72031210e259883f8b1a0fd241cc64f097520d688f867b23a120be292866b06e60d9a416cf2705964072415ce671eb606e476841a789ba130c5bb41a3834e068c01245f78c5217dc15d48299c2e0f1c83c47fd808605940b780990ffa03240e585d8904f028c1f9482583f24aca411c375028a081a40dc0db0885203629093ee86df0dbc09c94749017047c18786b706ae56523fec01d0132010c45480c88ff7149427a94ce8fd7138c76147e38442051cb1147dd80c6017c10347dba42a549c22c47d7803604b23eac6a10fa7072c10347cb9e5a3c8c22f8f128f67028410347a7863e061a27ac4f51235155e27a85568e9f13d49f3474d89ea540a2c3c4f50b0d1d2e27a8d568e9313d4aa141e589ea0792398c4f522ed1cae27a8da48e3b13d4b26470389ea52fa04cc4f501311be627a93c88dbb13d47eb46d189ea449a350c4f529c51a1627a91868cfb13d4a6f467589ea4bca331c4f52711196627a93908c8313d4453463b89ea4bd22ecc4f52369156627a85588b6f13d433a45a189ea227a2cfc4f52311160e27a91788ae713d4892452589ea1a82103c4f5040d01de1068357249201da28ec21d29a6061228ac8c30c51142e27a81cb2a05142622183bd09df1af4246962889b300cc0188ed084b3176412c44a58e261b1c2e7444f88121b321ffc3c50d990f5e004934887ab29041818a44872300fc097437d8ffa1c421b1c3051805049e01f8126865b0e441b34197832e2dfa174c04f0b910b9e26a8ab885bf5b24630831316050abe09d93bc8557116c321866e854b0dcc27786bb0c92155a149c3a1073e00248ce422f89c6198a112c0c703b907c6189963a83db1a643478628832f57ac5b240d58b42169c46140b58622166c33e402189b2486200ec2ab003a065c472820b054a253c15781ed01aa02d42108019069208d44ce83790eae1d6c39d877900420f5c227897506c61fac50c8a351a624a1405987fa8043239400c8349046a0084117800f04c6099418f88ab024e04640f094c300ea14243e98719292a0b620cbc2a5003a253c15781ed003208d4010800f06be25d415084a5063e0ba44554055a73a59d200ec2a5003208d4112801d0d6a1a9c49d89ab05420d9446482df02423bea00ec22500320df4146828f0b6a0abc15281ed0556)) (q (ReplayFast.packedGroup 6 0x36bc6214da58b5a1112423d1ff0e0d1776132825304c60a0414782911c1207740bc8e1306361884707828f05021e0414881dd035e0a2c6d2848d043e17740ed80fd025a009c6df8df322661c5c3b38d9f108e375455e8e99272641da6d2c497088a0fdc2d684131c2a35c423b8dbf1a86369270acc291bdd384e0ee817920a60c8424f849b043e4b34303900903b6435cb06848b1b9e147c28196692981224e00c85a9112619ba707d3592282382e2ef93868bbb077400c81011ba6509c7c881a10a32144450185dd03b620e496381fb237a376219ec207067a2bca704d33f05020a2c14787cb1b5e1e6a703c253106320c41904df782920bfa6fac6472dc537ce385852f218d37be7b586cd20ed36966d28d9e9b7f36fc7d04de5856e1d3c15c8103086a56826edc48d077d376637c8f90957b2af486347078e0e443a5c8c4df09c2131c5c849bf937e315a6ead6671c511c1e38390bc98870a3c847828b1af528b651683590696310a279c147090e1a342794dd3a4560aaa5cbc1a1096d249e4938c82971b2e5c2648b8c8a03104c28044f38d261a642794dd1a2820aec0a081829b5f36bcb064dcf83ba435ca384dc98d6650ea6e0c3cb0d9936bea0f911e9b3f367c84a4da59b4a211c6df4da5a10a3a646d286e10e2e46846d78f62908f0b1c423845f200536fe7bd8daf88be3e4a6d3c0b301c936969f580b9011e3f426cfcfa1058e40826bdd01d058e3e6a519c6930d321a6c27948278b12209a4bbc977057525f62c4842f12f925a651989688b1b16348dd4cd1978e0c4c56d459d99a216726bbcdc91c4e102c6df4d379a6e242a6b8ce3521ca429c1e490c69aaf587c6444d5598920c4464a4d4d996a0c446284c139e0a0b147fc463b8c7609dc609409d813a21ea60ec221241d218e431830306223072302c6052521352e10b89ae991b312454e8c9512ba323269bc0c3017a220c8fd49d793ae31823d9c09d0f65304e31d8c12818b031405f88829a6303fc3814d218bf6438a679c33305ed1f1644a893508161024b74444d877a0efc28b8d5487c31f141f0844c99b7382c66d903c939759144e54c23802a037c0814bf98bf2308a4e4c9c916020c145fc458faa7a41a219dc33b0b1d053e20a858b236103760a780dc99c308649704cdfaa4e125a669c4091c452766669831113b1336e1e3904881bb0374b014cd5ac0e58dc52e48dd91ba3c02669d60f18a91f1682087c51c0933468c6839a930708144c14cc5813e081a59accc5166a2c22662c313061e3202623cc47198a333e203840920c5331674684051d11324689a8e9120ea102c8384b3586222cd263ed4012b05317606180bd1181313e04c80c8988f410c81f840b1d0130fe37c8454987b38041618dec84ef09dc2934829905241ba61bd2b524952d8600483c2944b409c3668f528cab2d84512458f8b1e1952613cdeb184d30d608182ba986701243504b199632417a116c581045930be0fc9216984f549c1de94d50ab60bf2611c5fb078530666f383c91efd304e9748526981f14942ab860885f3181417c4b9d8aa6495a5c7c67b2c192e269cd91c129512dcea5d852496d716d492d4b19a7ba3e6a579c10305792b069dd81df2d312ae6afd83812bce338251dc975071e2db24bac38f09aa25d251cd63d18c528de1a58359187928965128c3106aa3222518ca3118ae0d745b24a359de23d141658fc69467325c624835b16e928c61ac835716fd285e50b83c28987315c62884c3189d28be4a6827d2d3128b66168353190512fe25f84d51961161e2c392fa9113319ca5388888baf3e3c2eb8f4c945711643e54a298242047c5654a2785e20ccc103479b85921e6a1c9c39318c60d745b3439386ae0e4a512cb6116e1285e8ef855683ab07f40ea494f8d32253a4e3c2bd2b421c0a081c103138d278e32e8fa091df15cc09647cba41a278c3e548e78d7a5b32472cf8b05a223921fcd03911de285c1fc8e8491cb2394473840308123c22511c52f25de44ca510c9dd1add25de083810312ee0ae250fc58b07e52326187925c8b17162c4644a1d8232057a50dc50d2889286668584091ad1285e81c8e80942b1a0496c488f8d72223a509c42b283253a219cc6b90cdd0afe19c944b057d284626b84d516fd283e349868b0c492836506876c8bc71a6434a85e311592836b4c8590800714bc0014a0b86b6308a504d1df0ab1281e30288c0940b332c630835b170d280e28f8c46940328045018f75080239a2501c3f907fa39ba500ce6b1ede101c7c441d583ee0752328c4f70ca127fe271957a845f0d74117485d8d522172075c1f901d5234600c88d091430c4c45042598bc209624fec5332ae11d7e358875e90df1ab443749ab8bbe26aa4fdc01d0049156611f855888470fdc21145c58d4e1712122c229048927e601792ec93ef08acaae49f586a24a5a4f9c35325a127c610e8c26917308d445c49ef85a63c024f6d41f23a127869fd82771f05277e4ef835913c127ae17d9597029127a6580811916c9279eaf08b7093cb313c5b292e318ad278e2308933216927861ae8b6c93bf2e5c1ab8c8293bb1784a9c911e93b70bdc17e82350c092306acb88c093b30c3c58c489b91360c0c60949d593aa275c60c8c612a8e2e1a4ebc311060e2fea4eaccc5062231724e9d03f20960f1c70649cfa186) (q (ReplayFast.packedGroup 6 0x104c2c4913d26421414148945e8b233fa421d8590829f04b41b293210a0a1aecb678e970ce24c0c0a7864503b644f421d9566825b04b414891ae850b23ec43d412d86ca19cc1b293210a0a076c0cd819d227200642d6812d024a05dc454843f050a3b4445d8438850b16b41b2843f2642141435d89670776224a096c365264214140ed819b1ba60a147a3812d2872414c00c8e751312126c023853704d104b61b285a90b464c8428281db0336374c1009053050a006435d812d0012126c519848b299e2dca096d32106ca141409649678032259a142c365050a3d1c00c86bb0ce619bc31385a31e493d1e1b2968b0ce648fc2ee4f3fad0a0c8279ac79d0cd53ca63228f258c8623526e9c6bb1ba53c86019940728dd3c769f592ff2ae13c668fc87069e2b077c9dd936891c3124c22244aba2fa4fd44f8432b9d2620da0ccc7bb03de499207bc0d10b6a2382048c3150d5a17ac2da80d104220dc409d84eb2c9e4dec3ab875b0ea61bcc3cf81f30f8605849d08091095603dc195806d00e2066266ec21100ea1ac418a8cdd19413c46069912b0a421b92787d25d0eb61bac3c7951101cd310692c8c409a6759bc2ee42738b0209ca371c0350dc5213e187884e904358fc4104d11acc234cc68845ff9b02342c69693011a9114deb5f96b50a6e33ac2ff96469d7b3af48904f0da7ae3a7275ecebd2af242ea75ec407080a3af2785c53710f233aa1f8c55307e108ce016948e813b04940918233004a231404e410d83fe0432494cdd512522af2784ce1b20ee0f2c84b4f078d0651b2606c077165d2c4e7ce83c91f0111ee23d88ea867719d419d852495db3034589813f15d93c0e2a382469dfb0e6441f866a9df322a40c24daf839a36ba77bc6cd1c513a7e29996da8aaf155c1e149a79d3e0d5c4d34ef58a324dac9d54ef3a83e0afa775c5331d353ba60288e02896710e405184b3040519b6324866c8e830efc1de80090e8139568648e55078e439a772d6cb231d3b4e20c92be92af40947d382cb1e61062e4ab818a9da308c403380249d9f226c81a4ec798a659146594ec1996e591462b44b389660fca75ad527195e1252756cead16f12886510918e9d5b59145b24ea9882e4a3a751ca33091530d60818c349d434474863852b21913a7eaf98b649d2f1a449984e1d9bda0b1c7004c1f86060c4460f4df19be2479470e4c35986a5684424496d92da3a5a4c5c98b1d463b1c2028ec09317262c8628407222d262e2058409217d15ee28c85110af6262a74ed28704d13a6e7d28e958a5e14ac7d34e938ada185a22ed47918ad0d1e0ef8a2f068e1172050c2070206028247fd5e516e11c2638488fe9c671c247198211152928e60ce913d116e287a086c205021a23ea51bca37147138ce38488ff161125464a895d492971c6411c48ff843223fa424ce3310911826304894a9d2352dc5634e879d0e18122acc55904993a361828c089cff409c2038e7e9d0f22144b24e85824616da55ecabd22312e368329095059a3e824d1c2bf1cf244a41b98674899f14bc267450b8402142a15fd38513dd028605082be92671a2c4d145bb92662e3205fc0bf24f915862dd85609a431af4690486d8826457a421c0a3108508d611a886c90cf19fc433480d8b6620324ddc0091375129e29984a6910b08d444247d580861f52285c1f50a15245e1ac891691a7006446949a38d2a268a5c6c395241924ce1ca893292eb25d45c64839907214447c84e8193de52048944e7993de45048944e5b818e560a0dece6b037a06ec72d4e75918a076a735cefd205e06e473f4e63a26e411272fc21f11a139764c182fa820f0aec15c810723e533164138cc52d89396618c920e92cf44e4829896703b516de11f80930b6d110647d84409ca73d84366904493df27bc723ce471ed60b3c77149efa06a27bc7b04a338d1a28ca728c2192af9392e05992e49c8f0b441668f049bab37547274e4581662d02609cc132069390e12b95269c7f011c3504e2182060ada534d08f1c423e6a52dc5dd082e38fa1a6d4dd14b62a241a68a689c7f4a3c2ee4e3d96762b4c1ad8b0a9c731a0494c4b8f971e447a71bd36b03ad330e2658cc29073509c0d08838956b59ec72442e785ce2ad2428c10110a138d60e881cd0bb137ce28186be8e1737cc3858f7a9c670dcc15b433786ce0dcc19b466781a2199a6fdc3c51bf50cde10383370a4938b683b907d078e386a715c43b077d389e09681dc937f0acc4df406180c2037a712c6ad22dd388e3409252956b2aec2648ab496ef444c7e08d871c91184e3578612898f131c2708b76928720643508943025d387e10f935e99f333e483b49bd843e076c86b89bc825b04b407e81da9c3300bc01c8dcc9c2f02f406180249c2b02f4061821d115224726fbd2872306504241ccf91284e146441c4d3988ee11625b1c1792729282e782846520ed26fe69c8df682931f5c096814901fe0bfa0cbc197137e2d8c5054e1386e603d25b1c32306aa065a5accc5319760d6c5bd49e7ab9a279a57fd4f506960d6457f40f596b22d8c07a4ce586ea4024ac284310ce92d6eafc86a90d66339247dc0db11f50d465b383511849269e1a58b5a91771a3c4d341839176060a2b0c3b70ac138265188dee9b5f059c1034cf99c863a623ebc00b0fad310e2a38cf88bbb177414782810e0e) (ReplayFast.packedGroup 6 0x97c7718855848e1b3478943ff84be3b8c1338f2f048e0ffc789481184be3b8c1238f13050a3cc42988f2d03923c7c12f8ee304ce3cbc1238f130d9a0f143e58f1b08ee10aca124403849e3b9a142c28b050a0a447324285880637747718811048e3c4c29a803b10aa0a0477891330e221b0c8b682471e2610fc12b8421050a3b9c78d83c7076121562018ddd1dc6091c7898f2f07961b342038f2c9023100c6ee88111e5e3eac1478e4690230fdc771853d848e370478944039a660f7e14789ee850b091c789842108563c7c1fe941c848f204414284111e3e3cb420b8f31048e4564732885503910a169ff8247848e3b4c7324247848e37741428f1f08224caa142c2471bba097c771966f1e6259d4388916d1e5e14bc1ef41c98806023cb3a81c90afe100c79084d11d3d091e797853d1dc6525438b86e11da639941428f310052091a29ec28505163cc2252c3c909490a16797852b1da63994035804b1dc6525438886c322da3c9c29e8f1b050a36146be93e2902710441d3481180963b8a252c053005a08cc89988111b0a129410887110d5a50f4ae7456f84ce3cbc22187e3284a3c6c1e291551e2514f63b58f1f07bf100c2bf808f1e423a7c1ef84d11e59091e7968723001614f420b828f1e0a57c478f93f92d8a1eac22240798a8e014401691a10e22454c12387130d8e1c5c36c852f0796510c03c856f29221ab44094fab84ca3c027d4c2571dcd01f6246807c9ea307fc0fc81d69df7463c44295269cc710449ff4cd98ca233623b1c5e3087105360a682f68db7398c83244ad861e295a19fc7610ed21d8c8a986db095907d60fa833e9dd30b040454dd59df637541468ee9046e0dcc34881fb06ea141c0bc82be9bab503c6c0809306ea010c68687130d8e3d447d4826527aa0c846ea8abd0c16151ca214fa9851a3e7611b8f8386e60dd415f4f51a872021277dc2891a7d3ba634b869105220a343358373088a031c07a8d728b1f163c81a4e7da85a09e270ac1770e3710749c1463d8e36361a156c63d055a4ce20fac37303ea07fc0cf8e3e9c03092c3024d91803a3852142cddd1f123c6a04bc21d012e0a1418f8185043a00741af96df2412030c4414097863e025a13acc9706b2312204bc12502460a140cf8373043a190413a8685012e0d7c89c427584ea0a1489f835f1abd09d610e8373033e0a14091812504ea190600e86411179357e0cf8e0f067d0a16470819f06e600746af8285043a067c1af935c9abf124c2214d5d91f6110a142c123024a0a126adcee91f59313e0d2845a96bb16048cd9196929f137cb16488f911e16ba30ec61d09351e8e34682f3109103de07b8c4886a30d441ab834b16b9176646a879c8a1702a4135829488e307e41028184844f05cc0b48c4e83c7260c4a782fc811717647a88d5d03c61c5c3b3808b2006089c1fb94cb08e23804a3e83c720464074806850b0b06406422f90208b07154c08093db08ee115c288864b035210c42c1450b81161e8c801447183c61c5c3b385d91ea2022c801822707ee532c1339023078a4074806805d0a163e0a113c5d91ea2022c8018227204a078c388916d08e239f42278d912026356c7008d5f201a0f1413390229abf078c388916d08e239f411390251b2233ec8094d5b878e33ec80647a39df6142e232902088e3089c812827f1f8e16042ec8f510116400c29981e30e2a1f641468ff9204210148b3408b81163b4c73e42ef88324caa045c2ef01164cac70042ef844e409417785d91ea214cc0f187150fb21c448b684112026408404791751e421344a8b408b83c61c448b68227204a3644809876b01164032113c1e30e22089cb378e01082e0a047e3916d052239f421f8421011640343b59013283a1004810408b8bb23d446af8d5b01164ffc811408b81161292113c227052239f2113d00305023f1c0f18717044e0a3c7fc42278bb23d4401d86e1044e4ccc8104227880e40820f1c1e3204617647a884711cfa59d48128d0d2006258c77d82d1044d11c60f190230bb23d448ac8d0d2005089e1328fee83c717647a8852f1aba3434a4a91a128de078c8018e01004e39f477d84190ffa142c042408ba92a1c44361802d0a5e089c1c3854500a654dc6c28f891b124f8c07180e10d5a16cc2f5813b01161fa43e4939b0afa0bbc38786331d3d022e3d181f3011611c2252c52f292a0f242524f898a5e0f240298232903f157c033881f0785176614385d9051239f22ecc5d91f120bbc7ce4f8984f63e227cec28b20493e267e380291ff20a2c812804b200614c436f876528fa098481145d984be3802285c3d700b2002428581cf0bb13e1e0dc8f209f0750fc77d46df811a454436f87d927d202e41aa957092a7028c4a94f818b0215fc7f14f7d9c9242f41e591129edf447c8044f6da23e35bc2294f598b0215fc7f04f4dabb63c02668ccd106220c3c5734f4998ba414c17e4f478d72221a794c5fd18ba414c1864f25a4d247725b0cb61235d3b461b28b730ce53a5e13082949c6f039c2668e329ba7031c2224b738b5a04b42224b618b5a4a3a308c6b10c212a9e71b81dc94670e7c1d0850d16c103de5468bbb18c2317c07b8b02931b11f44c64989823e29124b3c11f161919c65538a4911e62a32096c12d235d053e3358f291e6904b6096836505220772096c12d029e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdce040818086d30da41ae835718110da65a8835916ad0a660fe8cf283f7084463d8c9881db41bc846844f1ecd024e2a3863c80f3020404181a2808b01e46d4804500821c8c99585dd0832024c07683f7074a14a469f81fb1b2a3e1c68a41fb9b2e072468b4093812603b468d86131a4d0116253804501da339a049c045094e03b4049823f04d201e4674871a81db012c03c404584ba011469f80ed06e6133c6da81fb0b0215fc6a8876d1b2d07ee1b985351a2e0a646cb81fb0eda354214cc1c91b5107ee04981fb094e36c4016805118860a6414b94950e22454c6c386c300f20da46cb876b1b1a0e1c7c495371b1227dc09c82112689184e3098d048d2310ec3a045ffa65252f229aced300f1133e391807883f7129c2978db0808b011469f93fd03f60806165808a83f701e4024816a808b01e4024816b00f2012435b8079008a07ec024820103ae296c34b869f0d221a6c169882f1ae5129e1328a19099e14cc03c84a70a6a4ffc1fb85dd0bfe184c0dc82d11acd184e69281c91a4517fe7908d6505a2348a2eec41100f1129e50c84a700f2342c16893f31a0914d69f98078899f286403c853904ca133c6b4946513f9133e03c841727fd129e8ac807886eb305cb108e90845b17b430941178102020c01240b98a6a00d4899871708121c543ec86e10e2245a48c586ff10e501e603c822d1b6101e605c807901db098c6804079822e2e8408b80ed1a5a02e46788d8100f235a422783c51b42358c02e943f1a3e11946b34079851e01e2076c1171a7e1d9408b85ff1b4205dc07682c305a23472138c5811d3d045e1438078817301e41438ba11b0208b4a248079017201ac2ff80930796151c0288375051e045c69e84091d624f94098411781260f2c071c54700a2133a05cc0a90126014401783851a76129c071827d051e51bc6a78d131b5a1c4438b8715011a45a499b86e10fb202e408b8270894f02a413e828f1a9e344c8c5407980f2129c2ee8d6a894f129c44b4ce982ee368244bc3011f051d96116837527be2bda2ffc22d19cd129e145807980f22e841448d1680f308b41b984a70eda09ec2ff8d810152344469f8079112e1b3203cc09305a636c403c8d008bff129c13d82631f05129e054829504be02a414a8d81045a44746da8d011b62102401a809328fa261c3b2825d1ac21b7c6a4422d84c2129c1168d2f1ca207ec10081db2db2384a253c2651f3a08b66c08a190a6a00ec116826504c2099c89987150fb21c5c370871122d233dc674810f1ca2158c13e8d170812129c2ff8ced10e650cc37fc20b04e117fe6c08535007644cc38b87150fb21b8438891690b2a0b0c6a485ff01c609c2253c4090a6a00ec89987170dc2351c2538873041650ca138c409232e09c49f488732ae2138c35390070dfe46ca253c535007644cc38b84090dc21c448b48d47094e4fa49a0887299ef08b450c8ce9051e35641618d68845b08b450cc2611a7d08b61478d8104c22e84728826719ee09941a48563143208b413e8d509433286420489fd85a2349a116c53528de1c543ec87170dc21c448b48385012621cc1168cff1a4e014408b9336845b08b413893e913fa16d431c86a709c6172c8ec91ec8bff360450c85fe9ca302a41308ba09c8f02ac03680069c67443c23090fe9bbb42f4232910e8963066c2589237227907060f487b70dfa07026ead1f1285203ecb59429d8b6a0a724fcc11906ae0b622cec31b135622720dad20b2949013e0468531070a16040da81b1005220542ce87bf13f21a9c3b080e122d209c42da85cb0fd207cc077804f266d370612f8186802f004c00b47d59baa1f520e4c533039135f60fe8ef4867b1a5c19e47fd9baa1ff22cfcdd50b3d34ce35d8398842b135410a47a38d321e8a1f7c0db07dd2ae6719870989ee1c22499c69712651f4e0e78dd50fa526fe10d8e5092fb104c4be49bba3562ae2493d5971cb90ca600c89be82930ca40a4459d8a62167231dc0190c75005e00b89ba9237246c493433d8bbe0cf2449c8930ce51c163da91c90f820dc4382829d02664c42540c3031501085610a92e09a53006410e8e749a130c7c3154cc98092453a631d4831569305e104820b041a291242acec5102305ac2308eb68d6f3e842decee308c23e4a0ded12d0a4e092c15d41b7837a39ac74481b71dfd16162c285bc8d63121c242855b078117069f885dc8b770874488456f8ade1abc3588c508adf32d435b8c548a7b086495c8e3688070c2400f43b187621ad43558cc88763317c3538c62850b4f44266424798be331c1858c1682d73c9c1238f13050a3cc40b584051e5905ae1d88ee30806091c78982851e6205ac6ee83ff1e5e0ec41308ee287ff0144017853128fa0f2c2a3876122e653f40988eb122a6170410896511b0d0ec642a83b11e3e091c789816b1bba00bc1428f3107960f1c7978f1b0aa63cb42bf853122661c4438a916d0fb234243e584c908ee0f6421083bc876305ac6ee82471e2614f479783b1078e3c6c2a9842b077a11dc2dd43b1848e3c4c1428f310a62532c3b4871907621054a378e648763091c78994cb0ec21b0c0b58ddd0a7a3cbc21f842108563c6c1d88fa882d7098c4088e65007a00747968285048e099c12f85411e2634a41ff8f1b00ba58240bd816b01320094699856f0866196422f8f229a67) (ReplayFast.packedGroup 6 0x30a467c4713991a28dc71644ab851609a213ac01d03ce009409181250e2621ea06dce4f1f423e2487040bd906e56a4a54403d842e5a6a012c275010209d40f3821d087e12ac06d801d108e061428e8141007a02f40124847803a04940b2863c81b7087400e820500b2036c77c44ab84c609d21f7c01d0106020431e427583ce08741f78275247e5a948f384ab0a1a23c213ac2751efa0fbc48e970113e20874283868b03ce10fc215928b19ea211a13ac21d0a0e1a2c0f3843f07de10ac9459701025a2474541889b131e200413a498fae022a0c52d898284eb325c6248275191e13244c7491d843a00746c880bd018613d40e5891c87df0fbc4f884b1ad46050c6c843efa766079c10e843f0a0e1a3c91f8707024a007409188fb08720874a1384b107de220c10349839136417a389c8fb087d173e27a83be8a87137caf4416180ea08443dc87bb0de6452c0b0827183de21c20f0c6a7252906b633d838e8307141443b41538a6649fc899414b82961aec8aa800d02a616b41cc85ce82a704b44c1812b0906054c35d804b0d6e052c8aa800d0016456400e83f70cae16b4992866b294e2194381864504e210ec77e8183091a0c8457b82791931060e24185770935054e0a982872611054e35d81e10a8604b40a59155001a1b1c00581ad0d7616b43358a0f029613bc8aa800d0012260c21d85050306054cae082068d8f16b469945cf8d761d2c2d694a68a87052c8aa8027001a0e94096898302560dd400e86bb0876105c1cc94a710ca1d2c38185430d6e1424a618e9523421c4438986c30d8e173c6f5874120120c8457b85a68b9f530cab094c519ce173c9f095871f11260e0a586bb02aa088421d84190822105c283804b28ca45541d283990cd6529c247800d0c921d04b7187030d6e14244c194c51f12530a4c1c6bb0cd60e641108507091e5b8c1fb88550d6e19cc32b827d04ca310c4b0c2c30115249e73981b91f41169e7b08201840205aa17cc5331ec109c62aa896120120be40fb85070c46126a0f0c64928ed052e2d385110d7619ac32481e1057219cc146827d0a72052c63d94a7073214fc294850d07ee195c4938271044210ec2088507091e285c1de86b713060b0c64c49838d760884a41850684e319cc146827d0d76529c1cc83f704e20c842778a170d6e0b2c0b542718cae3cd457b90691f9e3a3c26c8f1d04e220aa493c6bb0b4e19ac0f085110c920ae404541e18b4e1aec3358c7b0c92482c288850d03c20c6c1298319124e0af400a843b0782447c7b6849b0905249e17f88312c5514268f0816a83c314e463d839d0d76169c79a866b0c92482ca0681e1183a14240fb82fb223e249a284c6bb0a0e126c21d88f483c3095461f418386361e720a5c5a70ce61aec3358649051a09f463d94a7073214fc1ce85390a22143400e843b0822052c4c182b904c6142419081550442060c24783bd142e078435b450988761aec305850909de285c662cce70d6d260e29c839d0a7e31ec208814b0876169c33986bb0cd61924146827d241600744c18cc483c3530c0f08f892989339ea6181e11b0a5312662c25305fe447c43989278a0a120e719816a829710ec2d386730d7619ac324828d04fa482c79a814b124e21cc110850513b2417a0a5c5a70ce61aec32b83f71e6a226c1cc843b04fa144414694a72416331450b874b090611dc00d801501be052a662c6b71933310c42a4c7b873a04b409582210876250a621d0691f963a7a61fd3c3010930d621d83c0890710ec241414b942e25c4282814a8b3b04640b54045808a1672477c04511dd1d36022874c8c830114320484d808a21322c1c0450b05089e02282269867011471a4953808a254a3d9c0450f652636022898c984701147854557808a155a513c045144d0276022809c982f01146d74c0f808a30ca604c045186911ee022847a895f01142574ba1808a38fa19dc04506752d5e0228e209473011451c40a1808a0282579c04519892bb60228dd889e701142794943808a250a4bec04512f9287e0228de4943301146984a17808a30fa4fec045142d161e022858693d701146074949808a25224e3c04515e526de0228a1e8207011408148eb808a23aa4bac045138d162e022858a92e301144db4877808a21da4a2c04512e123c6022894490f7011443d4875808a21d246bc04511ad2276022889c8f9f01143e74879808a21e23eec0450fb91fee02287fa89eb011427a474f808a1d3a3a5c0450e951d26022874883cb01140f24731808a1cc2395c0450e551c76022871c8e0701143814099808a026236ec0450db91a8602286a08d0b0114342467d808a19f233ac0450ce9196602286588b4301142d04573808a15ca292c0450a49081e0228206912b0114478440395da324c6248c0b08062c421c7c38f12e9128e33c8935094609c444a446588ca05aa44bd1f90df30114ad086f890e701144e3801b184521c610892ca820f041c7b8482f801645923ecc03f22ad1d9610b85b301a63c3c41b4715808a50e406f88ee8dff592c2b68f06862b0c54af6469f84160834546469b86062bba34bc30f2d8518f6022821d10e118be0d78a288c274cdc170458d801a0ac44f54203808a53ac215844d087a163443b847d0a06080a226c42b089917761918eae8a6b18bc6c444cf8d4e498a253c0492901)) (q (ReplayFast.packedGroup 6 0x145c700402f806a00bc01d8dba9297252c1688e109297377ca6c8dcc923b047c0908ac891cf06dc18448b5aa4e092c77d4875960a0c145fe486d803a053a409cb7326051f56124814c8f9304ec10880751e21082610483132ab50c263ea8b670f920c223eacb6706220c223e7c64d23dd0c2618484f708890c265c18b87170a29845ba87cf06125c045658b670d6a0c6c3ea430986122d123eaccd716a50c26b808acb00ea2d9c35a80d11a6a32842b1830911ce2d4a3e7d70115962d9c2468b8102760c3c0fd47c9970a29841958b748f871164a9381de809b013439b812a8e9b21ec3a647838d764ac23c0c3d726c91dfe20884388bf70b447d045578d2617ec2ab464f80b210e2042c00b0026213404244618a4a193c4db40998086026463e41838ffa060c677402d805a5962061c0c300991146230816a87db193c25c845107d9018e02f80628efb0884411477b8862577a3b7c50504451cde43d887500991c4e8a68c788a7b034429e46418012004c00a864128711c1600594c68d9f4804b7b89fc806700cc382404f8066013a1b7c03306dd1a26019930c8cc700ccb6b458380664f2a0f9c03303e515fe01986ce8a9b00cc344452980661f22276c0330f8513ae10e81d729a607fc48e414f8d72053a19fc0510a8e0cfa274c05b26c9139e092863c88cb051431e445f83a619ca21ec8fb004a110a20dca11196e138c5bc43bf8d620efa202c16702e21f521fecc290f0228c21eec31b10910f6e31385fd0575060e0c1936487b3124409543bd8f9e049447d43af8f660a521d6c819004a50e2177cdeb1add096eab1862c84730684064c21f03ad0266064816702e202620c1c05b00b21f4a051c48d0d7a0aa2019c0331b6e096c1d784ed006636dc17783ad047236641de80a31b1e340c1e383d90d861d84a65828b1a81028e3b5886d0856004c04f80a3087a47dc64581831ef90ebe1d78d82877b0ebc6c184071b550ed64a58772875f0eb4019928f1b6d08e61d680331b6e08e49478d8284730bbc68180331b6e0ff41ed878322da1c643b0947d1b6609841408d410472354a1d6c0331b6e0bbc68183f7082e360c2098d99083634641ed916d0ec251f46d9877d0e6e0f646c78dab08be11946ce85831b450bbe177825f1a8201746d18263287e35b4168c2d102d50bbe1d795c91b1e00cc6db966f1b060f141d686c30ec2532c0198db72cde360c6d5840704b70a4468c403384b60bbc6cc80331a8210ac1da859509da13a42738c9b193a34cc6518dab0cba0a1c6ba42ef876a00cc6a083bd1b0614c43bd82ee877b00cc0258d40876b00cc6a082611b6600cc6a083b51a060f2c1de425b806635046c7825b07ba36cc1e283bc87bb00ccb0043bd8096360a04dc0350135096e12d8d03076b00cc1d7c25f1a81096e0198d4104b60bbe1448d1884b713b42758053075e1b0c3b0876f0efe00cc6a0802907ba366404d88131b05026e2988d78806700cc04d8d8304b6346420482ef1b1e0f1c80783d885df096c68c809b1b06113c12d8d1909da0ed41778d98876b00cc04d8d83079636cc2a98da308560ef46d5847708be367212dc09b1b0600cc12d87110d8645b41da8d99082a0f6467d8d8e87b313b42758053078e0eba1dac3fb2c09096e69580328137026c7698d188137026c6d983d91cc6366204dc03309da525438886c322da36241ee8d8f0ed63662019cd0300660ed46d993d31b06026c2ca841f29fe363c12d8528876b026c68c83b51b0610446d581c91b310ed61fb8dab076a1c5c3b394cb08ca0f146d185d31b1d0ed604d96751a3100ce68195c91a06026c68c80331b061024b3a87110e2e45b43b383db299636641e28d8f1b46284c02bc09f12a500ce04d8d19006614cc9fb8db3080a36643b58d8f00ae09546a240578a8a13b427580572266525c1da4405813634641ecc4ed05df0f74b1287828137026c1778d828137026c2028daa81370f646cc809b082a284c6c7828d04fe35d46a9825b0b0200ec29984ed09d60e6c40a876106a645a43618273000a0eba1ecc4ed09d215fc1fd83d91a1e1e0a294c2671b66113c68c803b0a6244cc366871107ee0fec3618d99075a026c5098d8e84b713b427583c51b66096c6a280570a9a0ed46878772877701d443892bd02b5028633189c680c7018c12480a084eb54347bd41e7a8361152012c21d077600940f38a0904ea3b4ca698713073e4cac0c085110a523f0c9ff83a7091e140c45a8aa715620554284898f0d6d282610e81e7004a123c2818713116a09d43e549fd90fe0fba4c7d48329223ef248ec3ef240522d638e8a17086a10fa389c2752afe182614696aa889b097414a43bb804a123c10e83bb03fe10cc2e743bb804a079c247844d0a0609d4096821d0776081c43b84f503b205042188949096e0d7c4fe43bb804a140c247812d033e06844fe8275043a079c00483a10e3a1f2a13ac025091e124c0f3821d003a05e4092923f04ea07fc0d088c50e3a1c4c94381cd033e072c0968503089a10fc21883bb143205343048801146e4254843845f20ed182650186088e27009413a81cd024a007446281a1033e072c0ff81e7247e05dc0b4848f092604b403487130a0622d4504891c916b00940f382750342124c24781770a06049400e88c503fe22d451c491d900224746758d70923b) (q (ReplayFast.packedGroup 6 0x447c55e404da89a2cd2013c301008608ec15485270ac6095c01381251da254bc57b82df19a2549c14c804d06be067c99792fb052a09ac8b78e25101d01362da837106ee01341898c891862166c26f86390b890dde10b8821061e2bfa14cd52d061e2ce44ae8b2c848f085c1088b0a809b2bec5878b0d160e18e4352859b0bd61a22013c0270a4e095c180812b009a4a44076d2150c0251c2026c5270ac60aa408793810f8a01341a480ed020f307c2ac40ed81a2289c4aa89d7041613840599247038d01361548027001a149c180823b19ea2422013c52704ae0aa401f8049008608ec00580ed06920a3c13e812b004e1f142b196b519ea450451783f310020c2434f8246804f0c04013800b0012549c14c9215028a0acc08393d706ee013406f842f10020c2472a8275139e3e04271815286ef06241108444820f0c04a93800d1e32002c004804d01be3554217880081db149c1548301007e0124021823b00120e4c0958377020e0a044b68fe922d60fc421781ab0e6e20a40768ebe820f0a542d78a1b19ea254c08343778726149c12b82a906020124021823b06ee4a444a9868d0d2618044698a31072e0b347bd45af99d60a521bbc56327021f141bb826b052a33ac50d8cf5020d0dde1bb85af041625523e2c7c506222e923e2cb9f060e2f1a2d7c0d106ee255405992b70ab330141838c8486ef0ddc8b78c1e87270aa46aa83090552149c12b812b0d3e15642b18301007e01240048393048e549c9eb8e2c848f275c41082468727095c1c985af0d1a1aec9e189d48b5f33d41c986490cfa234a293c2a9007e012411d80090a4e3274222455997ba0c445dd4527888a15642938145024a1f14180803f047609a412582a90092010c00680090442451478688930b5e0a0450191f919de507c5798929146233e2677c3011211224e35d88928a4f149c676ced10255149e3e28301007e08ec13482a90092010c095852713b21114829821f259a2bcc4008a0328e247fc40f892895e72bcc7f482948a4f010c3e2812b21ae087c2224343801e00340048527037a0d0a3e2c445051e1564180803f04760aa40248043001232742d788010f8a10ac61347c58f8a27622d7c301007e0124021800902aa04948a28f0d0b5e036c4c54c9d86020b7c8a28f0d1ae235522d7c7c50b5e13845b245af89c20c445be4559888a0c0401f823b04d20024126941105520124021800b0ab239f46768517007e0124021800b051e16bc699865711360fcc40084a28b5f327457b4559849a146428b850d28220c042ac85af19da09f48a0894d15ee47fc1f99145100224a464645598d7619242ac4ced8a324504180912885530c0401f823b001233bc1548269049a17e467644618bf21dd2154c4450552186c30f85790aee33bc0248043001e002c249843f08c204ac34b8ed10b0e2002677c2a919ee095c2bb85790602549c657861f0ac617f40248043021e003c005843f08c204ac7688f290b0e0d24400867119de33cc10b8821061e2c8267bc5fd060233b66768626937b09f44de4cf396062a3462c8c4904220344678c13b077527ce5d38bc913e62f0a677cbbb061e2b7a676c6bd08890aa622286bd0602012400681ed055225243834ce98af218aa66bc5a30b52230a34dc54913711a5eb6186970d3532760928366993738bc24b849b110f1af44434a1992c2495a4a3c48d128d16862fe85790b4124f6349893d14320bea230c42d08c132660b38171040d00be0178d431bc600a47344c8b84c631aa06ac6b901aa1492274c16509d130fe13182672c81136661f919e806f3c0426c80371ccd1dfe00e84430efe11125b9cb7320c931f6184812b0c5e05aa460c5fd118131ee09d801e98872d1438749c18d565a3c4cf45c38b361a9c4e094f70b8619fc62149c18d061a04aa789c098874764330471b84c61c6a61fc31f08391c6e38d804b13dd1c6e020804b0e364d2c0ba812f01fe44a238dc0410742031c020871b010234a2327c05d0c9d2ff6221844507ce10e23bfc8fb0efd2e1e1fb93ea941305e45044b2fa8c22cba5c2c12b123a3c025c1c49f20bd2e0609594b31e012dd64df838d16d92dce4b08fa096cf1ba463c47038d1a1a4c34c93870e052d4e167816a968b179c31986a509da539a17cc23305f241a2565c6db12c236fa564c1cd03a2081a530c48d276928e601d8e18807300e401b95088df31be47c84a33a9a647ea513c2171041284e1688030941303fc9c143bf88660efa4feca27138d264e31086be82130424ac0498f856e382c15d464d8a4a0cd4381445188a2441a2c7c6dd04d114d63b590828a5f0b4c0b54293a51e14bc1498fc3221114be23b8a3285274cac1d392bf1f864ffc1498421073e14341d08009078611dc7c991071d6e3904a4a876b0e2251fc876447384524cf2200c149064106ee326873083730344074924d25ed00c68328f01037240d40dd84011c2259bc2c7906927a6419c2958ed31d1e264c0ee80311e3a0c247e7841104f641540e48f60837310047088f0120ca097c7b080372cde41a4146827d1d1e264c7e781b908e51006200804b1ec1100611b89ef20ca100483391591d1e398c82a93ff082e07248344401a0ca3c04297898f209e3b4c200949520aa1c4420886c30a69263e3b59055051a100674781b908023c824a9c01d0a1a) (ReplayFast.packedGroup 6 0x18f2033c123024a00740338deb11f6139a05fc025003a0204454881b108d005e0918125004a007400b80811aba211a00bc017227e048c0928025003a3ad424a8249118a02741de930711e9005e0918125004a007405f8495002e07f41de844283fb125400e88c501ba110a00bc025092a50440fe81ff039a204cb2e80170ce507f6a088169043a007443d87dd0dba22a428685170a32027c751967323fd02fe052821d23c619040c491c520be226c05f8f0d16c238ba05fc04b1c5e00ec38340a583fa04949208123004a087400e84450886031c47d8207110602fc05287250506107a392c02503fa087422280c703b507f60ff81fd07de067c0e68123004a0874132825704c2062475a82b72251005e10e801d024a07f41f7819d117a23140d0819f039a258c091802513ba042422b87d50a32124400b847719d608fc22285950a0222ec3928c29145a0f8436493810f8a50ec083472580463b3a300c70712c6120a2aac96120bd11862aa846086e7050c1b941058d26180203fcb531e9900ee082807e805b00ec016458d8036163218ac213062911ee102847a84630c644a941bd846206f2372c8bb11151a2690588888c6308ac5ae44b383fe12ca317c96120891806346898c8be71ae479a43298c020ca2113c043044d17ae0b88c1688f707dc23d45a790920bd4326448182d6022c16285a680ff120449d807e8b8b166c26f85af942a371a0e0c4d7247a070427d41fb80ea3c5c0f781fa8ab30c242718cc28aaf4a341ad931f0a9514a62948b2516060d640a48a490a522c94581883d163d085614f8a2e82932c445818a49042e2c842948b2515be05241ac88208293292456f80d11606085c590814901d2452c3ac855724e9052610a8b210ada2c8c035869715be08541808b2114922c0c2948b250d4e17f4a068557253e0e4c054823b050e093c63e81491cbd155e2948359164908565908a49160614a459286a7106e1d5c3ad87590f3e1bac3f28adf279e1ebc55691b307962c8c2b18557042a156432e903e8ab320dc3ad86eb0f5e01ac1c98287204d155e56f8b03042e2c842948b2506362bbc1ac882107924a942778b1c87e30c2409583f08a533b4463e43f18c5e3c021a1c18727a618aa10ac445042a12341d0800d073e14448fc93ff0d7a189c2fe964126560e9c91f82930c161adc4248ce6842b4ffc31541e18aae1892026c59b03c100ce1cd872527d1003e5408a8a800704947688003006612b4007830f1791003e187823b004e003c092804d042a000c38480331da212b408786b32a321ee43ca87b70fda1f043ae83f10a5213541a484f7060227cc0cf932f060a2e7c4da85950686095c46a82b3132d0d0e0cf8349007e0124134824b068514a6340865b24b50fc69378bc909aa4e3442e8469178218c41f844ad95b62ba4192c359247100ce11d803f004e0494026821500061acc7688301021e0c9401980d70e1212b491c8a44895b48e4a8c84d50f724d543ca86310c6e11a454983f1888e536a192c301064a12b418080d6864b2a6c06bc0d1064900ce0138125009a08542da80030d661c241fb810f006607bc06880d706b22914a8c84d50f72516c92896d50de6056c1e595d0806708ec01f8027024a013410a8003021e0fc41ac85b50d661c241808325148a546426a83052caa29fcb6a85fd00660f2c0f488be87e308ec01f8301004e0494026821500060d641928a8a86ef1ba49214325a89a31e42b183250f690c5e9be8c288007000c11d803f0602010c0138125009a085418b8ed106ee0e4c18783f0868715041a143f186922bfc9be8359166d0e4e06882170d6a26e441087530ac60c968e4832504d10dde10b86b5061e2b8c5748359087626e456e92a115c10c5e0018125062e0c3c51f43178006009c092804d042a0c04006830f14a20c0c35e821f14c210ec520935f149a291c4ba8a4b132e3ae406c823f0f221cd414e40038476010c024803f004e0024092804d042a3b440d783f70602003418b8a9b152a291453683050d4e1af410f8a61087629fc9af8f0d15222a2c4ba86f9151e265c09d83ab01b2203412b887d000624d218bc04d024a009c18b8adb17862ee4530843b177e1f245de43178476012401f80270012049402682150c163b4418083710b6a0ddc4468b0f11222c2458086a70d7a087c530843b26be3c345838b050df22bec1d595751d7218e443e8b89062e1e3c29485330b2e1d0c2f785f30e1d0dde068823b0086012401f8027024a013410a8ed10602043c006821106ee0a643538c8318ae29846788c7486ef0844068830101d221c449089c90d7a087c21d935f189625d44cb96b3047e414ca42828f24d90a662da86e50dd647243f4829905390856768810f06ee2c2c5e28a97190e0844068821518fe29846298cf118e1085654b80d1042a1eec8a5887118a50dde768830f14a62cec57282470d560d644dc875b0f7a1e3c1bb8a6108762c5c5968eb916510ddeaab8b32809b049402682a9aa5a0c3c1888b38853308fc13485630b9501360928cd12a5e03440138301007e012411d804d0ac609a411f829d0e661ef414c821f26be2bdc180843b13b223d46138c9a853331e459a404d824a002457b952f19a2009c180803f009208ec006804d043e4d7c14c89d91e1a126c64d8cf51e310a66a93918f04ae)))) (q (q (ReplayFast.packedGroup 6 0x3432166ce7f205d06de744904b20c23f347ad8e0d076a3622094c4072089015e1fb843f07f210ac133904500ae130420389b32095015e623828f07f2311c1fb81290b12111402b83f3259a1414133842f003a01ac140941f059a0e8c0db42cd859a1234501819711d6240a094c3f7188e0fe41338589088a10ac82d828f0c5601ac0db803f010a18f41f9801501024b3409441b783ba06dc52f8b6516fa199c5a1463d8c7a4d9232cc3f9188e0fdc7029041087e19643b98719292a0a2c7aa4659884210ac6c490368c83047c0b5463d82de00fc0ba8177003a213421789448aeb1ae42ba42d382d60b4c6f6463b8c762b1c1818ac48c770c3c1828b508c531acc2da85cb24f659521dec0d1106600f41de87528c23047cadd45eb8bda178a1a0c9190681178e30887f919f9176606985b323864a2201cc0391da917362da86ad0b95170600e895a8b3b0d8496f437390320dca2bac1ed0c52233406a920a8aa304ac2ce44db89b61eb21c8c48f028e020c1c883bf010d14ce24b905e8a5b031c3b84199843254640cc88be8a3b04ac9cb8f008a2f00048fd450f8cee1a042e5450b8e0a1c52275c5750002332226ccbb924e22f42255c12d02564cfc3c1446f85a209d219cc33914b646ba19cc01d08ca0d9419c44658c8a190c2ec445f800208741b9890b01062342220c12b10d23c02048c5cd012110f600089f0880b088424793be877f2064350812f02020efa201d40523c623c21e3c3c71bf637fa1e3c3c70796402a159c5e10565100600087a687f7077c88f952713d90e46000839087d7000428e43d78eb60e4c3759342877b4724285829a829300940a443a382ee1e0217cc5b30d664d8a166c5a90b46223a159c4772c164f62141d15700024e5213cc51f056609e2093c41d26ca30cc09342498a8e15147dd422b840e196462741e58a66598a0edcac907ad07662a88cea83a703fc9c18001025d073e272891883970994721407f80fe304a026c20b016601320c1c001043a0762092d28f1a65048e8f18c2f0ef904263fa92a7053503b60008d3681bb009422240bf804a374c05f80db800213aa05fc0bf004a036c641831918060c7c64087ef06be30b206dc365017f00040ee409d9aee027200cc2531ba600640e7800100864ed4283868d0801006605f80010936010c0e78001018e23bc00c80a5886610fa00cc25300862d8c00093d503a6006431185c10512031c95f8541087e178c26c831b08be188405f81cb021e11bc31d80a5146e008c20140bf800202fc6e9848d1c0d02fe000948a814b02943118043018e060c2e0845f257e074c0e7827f16c610fc00093d511de10cc21786c512520ff2052c001093502766e28cd31c99021e00d885080d320e45cb40018002296c0438069000205e40918125004a087400e809d0882101204ed0d703b611340ce82790a1e147c1d181090e0d021e000806902ce049410e8a5b26be031c22687b30eda09e420f850f22a901a60008123024a17ac00e843c80cf03b417e400581b64462000c0a5000234240528001002e025c305815502ee00144b182910956019c147828b005e018c614808700d240a470190312d761f42043cf631ed237842968f6480d302940bb800112c612ac033806305220b0c0bb8125014a12ac4b1809711c20fdc69486cd2a8a3fc2031c08700450016002821d003a048c092843d03c900160b4817702460494012801d000a018c22188fb0c7a093c0344063800a0a240258282800b05dc052912904d2001403140878cf20b341f0406382ee02941348e850529005e00e877519ae482a000c025002e018c1de8001047e03740438c57196e02261889270810f021c26a808915162ee467082190f6a26d48e486810fe9022610d89ae810f31446a58a9e80c7037400b802518aa32d41928cbc800b0874031809c80030ef400083eb01ba02fc2ca8155209e3844029824f05f23d82000c0dd002e000465e831118ad000600e83bd000a0924454812508ca027c09188fb017e44fc04e8e85047e0fac06e8017004a00040448b5b003a0924454812508ca027c7428595010e0fdc91f8800810f007412488a9010e029408781af0456135423587950f7213e2115c595223a1b8a044c02501ba3532000c0251a9a0294087802502aa2d6c1fd80891d563b246e58e7704364f141c385450a5600041158a9914da1b54306893112f10fee0878219011313547558ec91b963accb6a80530a560fec09840058b2a037400b80a5021e00949c0886304322d6c27384d52ab25b543dd911d22961f1406884cd270200944318409043206bc0aa86e3000a022409880e889cf355c181831118410ef605280bf01ba0fac13484ab05120ef40aa95270096226c82790691d1e3a848228e1100a6102409843eb81ba02fc052810f043a0ef40a391c508fa019c17e82690956226c025828920d238448338faf208a3a3c20483fe877b037405f8025092a2a0c4c140dd817e029406e806704d20a2402584ab050700940fec443088a10ac20f4067a50e051c03340dd817e029401280dd092a2ad206ec1fd28ca143c286923f024a1c8c05f80a501ba09a410e8e8505061b740e6819d033e4bf2141c147024600741248ee511524d9c1f541fd817e02946b840dd814a048c0928025003a012c1278e2f088605a424a88fb01ba) (ReplayFast.packedGroup 6 0x18142d6cb8d088a16b4147828114b63bcc1c745ff851e17fc3ee943e8bff11142ff82250faa05aa3eec7dd187e111402c805d0a011f7624f85ff94b6097c0bb83de893b417463c401d94b6007445a849c8abf157c28985ff071d1f6e009801b03790f561ea830f060a29fa3eac6112966591416792708d8b549c3ed86c50935142e000823513f603f4a3142cb9cf639841658e6e877b085c53140398b6a0ef2016ca39005a00e200ec01d0a1514ee00e853a890700742414277803a09da08bc01d022d15d600e857488cb00742324087803a021a115c01d045501a600e806881ab007406a45a1803a16823e7c01d0f9d145600e8514837700740dd43ed803a0fb23d9c01d1c2d03b600e80ec80f3007403c41a3803a068a2ddc01d0b75078e00e81e28f4b007475146e5803a1b923b9c01d10c91a2600e868889e700742794771803a25f2062c01d0189181600e86048e6b007450346a5803a2202318c01d122117fe00e88608be3007443c40eb803a03aa008c01d0021179e00e88d4834b00740d2457d803a230a2abc01d1179134e00e88ac897f3c541c743f5abfe2f121e3c31b063e2d449618ac6876b214c2c843918b160fd421d89b6865f011c1414327878e40047fd83c91bf10c5625f8cab099232da10ac12b0cf907a6629839119760cbc58b8327062a07a418783590a3a085481a439198a60c9c096832f162e07a4187851c865f0c9cb808314864f0cbc1938b17061e314a193c3150e6a314a18accb9062a2dec6298391064e54ec6594391862a07a4af1851c864f0c545bd8c531542088465c81e9003a0484188895d1e02329c1c89144862b0c540128327065f1dcc659432791360c5401281e9043a00040a2818515623ad218ad5e3197207a47688cbb20be126c24f8c5306b22c5c0f489990426341c1da87530eaa19fc60891c90fda3b0ca9384df047e324c21d8c9f24962f4a0f4c77106923b1c62981e9062a5c0458b43158ee20d2418081e9042a2dec10683790eaa1fb43ab873b14b601dc65683151a6632ea18acb7b0d56138c2f88557045e21ac0f589f90afa2a843d28f16842b0d240128b1718a623cc5308ca683d332e43d98cbb0d4a1dc41a48301138a0854012835f162e314c61c811f04260c54193863909a617fcb1c89b10ea617a42f381e90a561d14318832e842b1ecc65c877106920c045bd812118a60d9c4cc80770eae32b439d821505a91ece52d8301025a2dec62980771a6632b23b9d27118a517c65bd85f101662a823b8c3010ee22dec6298773004a49c465947738ee22dec58b8c530efa32ec32080190ee51df652d86728ee7084c1ac923919664b340968cad197613244e047718ee20d5c6294771824206bc0b5812b02f2423a2f8cb7b04261aac32b8b5906fe1d6c55081cf19264a742f880d3193d17c632b8b59087648e465941f3821e055c0f945d591ee127a175c1390be213b42ea82ea8ec7165c621475f8d7a25fa3a4d48d1b0d1b3e00086ce809f02342048531009e1b8a04cc0190131171e10b85c6811f023c0799335180114fe29f94648e871784b2e4737909212020e9c04903a51cd6659873516f6025c19c8c29247232ea39accb306ae48a20f9c0a901c2075c0c681f28dab1b5465b47258c721faa1a1c21701a20d0a29dd6b504a214ec3024723a50e0f0c2ad92908e331aac10b837f0eb61e3c37585b32d221f9c89594a9286202bc2cc87d08e2b1f5c38a464f800228ca2c7c0012afd14e671895c30796428228bc51904964502285ca5b04623a1a241d18f12ca12721ebca5b04d10e9652d828f22510e76000850a86870f5c4dc410d820605c40b9834282070c7c08192332e0211142218411021a0d0ca3293f302ee012c286839d03fe163a1cec04b27e605dc24896411d3a10e21a1c049248218aa086c3432e0211142088443020604343278491073a012c0c081431e190e76b8084450822110c081810d08721a54248801d073a193c3b1920309761c72086c491003a209402083a527a6043428887188207040c07f8001009204ba081c103264e053e0ef848282072384208970108863aa424884591da6053c081864f0e461c9429c809729a6145c18e8b568e4b19cc4998c668e47461425a4539ae020e3c18f804b0bf6284c7ad439d91c25c04221864f240612442868539073a23c4b208bfd2941193e208849102fe0e949e996410a1a10e432783c2829f5c0439181ff11c210442488459096e3b4c7a8804b1d52007418f8031029e0e3c2fd4723863e11c238cc79d127d1b2e09a81370d951b566288a9f196a589c65244798d1a11e44a446c5aa4e11644cb46ad9c4626d233ec91d02d519de42582068cdb2b6c08c8b408ccf0d84336401f823e007a32cc91706b238e22e3d63f0b8d0b361ad82cc814f206c053463d9f3e39bc2048f748b132cdcb228b0e8ab343d48878ebf03923e6a260d3ff00ad101e73884071ef110b62fe93b887f330647cb419980ea066215ecb910ab109e6345832c84ef09e413b82bc876b26643ab87f30ebd0e8e933936124850b3627285ae836f0c6c3a44129a506267a02bc3f707f2015c0db843f0856226409489d2836f311c1fb83f90b120a2c140843f084210ac0db92fb088a1aec216801d184619f4324828f059a3b444d341b780ae19640db84071cce3a0c7458dbd2932)) (q (ReplayFast.packedGroup 6 0x1ae406a848d1a6604ac0af814b294e285c3e5415f825612341a48529051a057ca598ac701661384730415f8a520dd418083790eae1e7c0af8acd159e112c18d8ac482bf13841a040d582c213a400b830108ca0d24a80815f14b61ae41cc8c0c802f06fc00b849309f5005e0df833908ca04ac06a84fb091a005c9ff87cb1bea0a3c63340d5867204ac27d814b11ba13ec06a814b037e0ce4095853d0a4e52cc0b5453d82563e8c3e582570d89149e06a85630a4d03562f9879d2c820352293c4650692171c2ca886c837f203435c88cd0cd505860b081be88f3098c6eb41bf8d7220349058c670c4a190c32285e6822304443094161867258840b0848d037e11e45b4813b02aa52cc1dd80d1168111e603a8465069211e43ad86eb0a0321c40f7884e88f30c3c1bc43c782760eea0dfc16102aa0ce43b7848d00ea11941a48119037e14041808305078e0eec099813b17fe0c3423c886c878f0ce40aa812b2c42032c0f780d102b61bd48a58da7177610ec1e385851a661c72280c465069205840df833902aa04ac3b7848d00ea588435c8b81143a4c2c52d86f5019634cca538c67229625c43248da7078e309462c89f518b50f1e0a587ca837f01d4427830f03de4c2a0b0c16100ea0ce4b1084650692057c280830f2cd628720b0c465069255dc27b8465069259140df83390d722dbc0aa8c790d6605841e38d7f0c7506fe0df850189d2057c27d8301261603445e144fb833a21b2274c15f037e2c242488c6f0672018c0ce84650d720d8461689f5073231da0dfc15f0672018c0ce84d709f61edc37e87c70cce11941a486b926f20e64615415f867206740af81bf16ca29745b786b3078e21b20dfc15f037e11920afc33900c611941a48b7916da298c0af833908ca0d24274873d0ea649d45c944e9867213a4180830316aa3ad412b8f4689d30ce42488b8b08ca0d845af95bf16aa17f418e8eb504ae1dd20afcad100ea0c3c1bc87570de618440af44658efa1ae4232866e80731ad401c44cd89c2246225ac30f28f1120e5858b09148a2b6c446889115f61acc23dc6e92489115610e80252ca511364908a94884f0d54392441594b611321d2c68b0749104e00c9122810f003404342278002089a1fec4f70a790fee11b8ce6877708441dd43df80e2391a107c0ff0bed070610781c087b309fc4de43d786920ff21dec765084d0e9634a893c871b30f47084373821e284a101c415040507d619781f4859715dc2d041d7912a55944a440dd84ba0094222821d0002031cb6f81d701ba000441641d784c6037410e800125260c645ab40dd81ba0094000817f8a5a111206ec17f004a087400081af063e1afc1b9826501ba0fdc20c841103ba075c2c7819b06323a942218421033a097413e8db912ae558451a8eeb08621d2c1c691330e2e1b849f5881105950e367c688571ce50dce129825d02fe00940ce80010186111422180c71ea2107c2dd842b126d0a861ac8aba85230a8448642818002061a0cecda50039031638984cc80c70e3403140a7973a229a031c9bf077a2dd200ec0c5088a16ac2d2828f0516018c35f84e90b0a203452d80a704d20074004819d0d32134ca87869d0e86120a0ceca5b06e62032053c0c5088a16ac2d2828f0516018c35f880d14b6153c1b9401d803a296c4068063018a13a414884450c9e105c36d914f11b900760628445082e104c2d585a505020a4414580630d7e203452d83a50a3233d43fc823f07ae0ad4241801d014e1f6ca87819d018a11141fb828f051613a407a80231bdd0f5e2ca87c5020e4e046e48862874b031422285ab0b4a0a3c14580630d7e16144068a5b09a60dce00e89a2818b0a2c06280630b0a10ec50d8ceb140620342828a5b06e60e9414883df0a4e0a3c6e78e8086e703142c2843b14062034754850514b60094247837307ae0f647c883f185062b2a1ecc5850876280c40685050f96115423d87710cf60d9c07a880e87af0034013855c818b161421d8a03101a3aa452d80c5091e186a062c5850876280c2c2843b1d52296c148828f00ae237436d83f1259a47fa031ca5b0b0e111406284e907ae59041478291101a105c031913903ba140440f85130506000c36d406394b620342c384e905160a3c22285ab018a0f5c20984170f3a27bc8948b8d07b220d42af84b500c6069a1ebc28b07ad03162c384450b4a16ac2be828f051613a452d825707f6031494885ac87f7161c22285a5051e16ac12b85e7101a187c2be82810516296c2ca8ab913de44a420983fb0cea177c5c684b50b62204c51d8b3111923362409cf491c1d161e2c2843b08f2203435e8a030b0e0a2c52d880d1d52124c2468269083a53842aed1f90f9511e67548a5b0d7a203412b855d2c82189c00a83ad08f21f2a327c64f093d031652d8001043a0604062828f03a9186e46e8f910db5088e0b981d10445161614782910c36161421f8413082e2e3c3e545858c36203407f8443087e141428185ab0b4a204c0958585109256848a0458594b6181412585851109204e86b89748c370a2c1d245878c36161a407ca0b212920361458a5b051e2c623fcca5b09d233ac13447dd90b20b4476d45ff8c8658c2274c4450b5616942ff825f14b61f7413382550c560f7c27489db15ee417a3eec5ff14b60a441f5828f088a16ac2d2825f04aa) (q (ReplayFast.packedGroup 6 0x123c82f40bb81762f5a07cc2ed0bea4d342a38d8b048a03e423a40bb98ae2a940f48301106e1d4c8e4875b0dd6060c65b8091163600945bf85b526f61fd418f8319197a30545188243048202ec2b481611c96325a0b0cc57030632dc0488b1b004a2dfc4e88aa5139a07a41fb87530e8a1d6c37587af25ca058494d40bb997a315c5528183196e024458d802516fe082c2f5409181220c3c62b409181222a940f48c570d6a0e02048cc5703d22f5c2da8aa5106e1d4c8e487f50eae1cfc9bd86b506e208444e889cd0176497429585470b020244305809305d64cea048caa503d21ad441b8757197a18fc60a8bd70b6a1d4c8e487f5047e27444e680911952402414f95270fe61cec08f861501c60b5a0c1cc5703062c6c187927118ad060e27b84e1099606142488ca9154a086404b8c3b293e32c40d084f71d820d240c14185954a07a40cb806b030a09b45eb418589ee106c0c284f71ba60faa0c2c19700d6061460a84cb03d21acc55283011422315c04b91ab194230ec6148290832f065c1408a11000212c2140c19709ee10f420d4197832e0c0422e4197850207a43598aa5043227444e68c5724320d240cb847b17ad061626584f7028a0c740c284e198ae106c51892188997132c44d8bd7197a07a43598aa5043213dc4e889cd0b6a034462b89bb28f2328405d813d007a49749bd8753081615942b491c90e8a063e0c7829c89970b6c55281e9197a197c3dd87e522961ed48e4821917ae034414e87470b9a03a40288d8700521c8436c8c57188201ea1c0c21307021d5c37988f91941130608f830f18f5128e3048238890f188c2404185843a00040c2444b8ada170a211c21f269d0eee5b981d30bf64192163c2c701150e6613e8ecc87230b447d343518c0e0cec8044341872a123c1d08fc3001a25242114027804e061a19bcb131bd10b8670e8e1a8587033c07442ad9ede460a152c21701ca039c972807501a62b8205fcadb017e2d0205ec22101790a66126912d254509ce71781e884a30c3c82f41d183a21c52113c06305022ae201ac0350c0506fe82280319c2200c470a905e82bb10ec03c40bd828a01e40c04099a256514c7c480bc80f3009c03c81bf013248fc0bc815c837f009c0bc802509e201e491f8a5b1d79057652d885a810b16e42c94079810a009c0bc8079247e09947be4085804e02140b38179021e009418482210f064ac421f815d0d16045c0d583191385045e103842f0975021618f8027822e02141138221004a48fc02b843f004e1a84141842f12c220041458a00822f0214281923f02d2124c03c91450442009408b81bf04a24d64139877b014a2bb45d08aca84e700941108079228a02142498503022e06fc0b4825104e648fc1a4830901aa1a7c6b8856319ea186c3e28821020d09ce91f8351053238b2128c309247e09cc12842998ef602945d089a284e70c241d6923f04e60d845e789cf09c6139a139c50307861dec05282a50ab60cda0dfc117010a009418483ad247e124c03c91450e4606fc1288309247e0354139853907c2138c1888361199509ce91f8cf50a763e4430d8acb004e0a0a128c91501aa509c1ab8903062233042659094837f01e48a28085075a1c8c08b923f02d2009403381bf06a2095c01141bf810a05a40338079228a0eb43918117044e48fc01283670cae095c147827d050e128a0c4c2c3064d045e042849300f24514646408580f245140878221004a06240918143010a0c243c1811727fe5c0467a94ed037e270c517815c837f4f5c0d2ccdb04c228620aecc97153a32540ae8c8e822f1e0c0128085061201e4091923f2e023df46058c97192a138c1839064810b088403c8c2f0ae6009404291230d4218ac01384c0810b48fc1108f4f010903f61c888b707e5021603c8123185e10fc01292b10d1e03f421c808509e2226c02b40fd844201e4617880d031245140128dfd095e2002042c80d19b64364083859b09cd01e603c868502ea05dc21f80eb247e1c1a03cc177256203f40ff868f087e01e421c8085022d01e601f805d034a08840b28175087e01e421586bb0d1a1a8c0ff818d0ffa043c012923f057a06fc400830901aa0d4434f940906fd06fe50d8a03080608ac24340f78806154c2ad862c81ab035462c8c4901ee31845dd90b118bd03de07b8c48821315dc2fc862c81ef1114b808a8d0a5203dc5fd8bbb01a221c437386f30d2e4c4a07bcbbb0bfa0c6c5468017088a14a41d88c5f0d7a03442da88710dd61fa42e585630c4d03562228a8d01aa312407b8383002e0c6c29483b11776317ca938d2101a2099c128829910e103de62480d50c0e2a3463080f7278608fc5dd80d10e5e317a06acc4917f6111406a814902722a345dd80d1023e0eea06acc5f088a042435d80d5018a03da06ac0d5151904265468bbb01a22fec22281090d7a312418480c50a5204e408d83ba82132eec1d88bfb18c217b4624856d2cee2ab2062c48f256101c62da80d106e20864aa6849d16d6513406287b50f8201b403891c923ba1fd42c0808d037e27dc08482e0837f198c2bf8d870d961c82084c0d10211063e0288160821306440c7810882c31604046802900f6172436986d722d21c3c36f82ad04e503566248017802e296c06a81b504ca005a0afc6830175035600b831f002e296c0b0833908ca) (ReplayFast.packedGroup 6 0x3162da82170d6a0dfc34388210ea614ac04986c0817b4c0c9e1409fa8724d9203bc34908c9006e10f81f52469004603b8673101a1aec05e80770b46027c00883f300360aac0058827087e10bc947812d0a0a1d343e540118b52027c03b843f018a134c05e928f14b6119435d812d01fa1a4c0088439024a07e4102872904ce141c17e813f093614dc155810128022bdc08d413f813e01e441240118b52027c03b843f018a134c00880bd251e119435d83b7142e04fc24d80790f9504fe05e86bb0b52027c21f80c509a6285c300412581fa16a404f8077087e031426980110d761b9421c81f904961aec3248077013e04fc52d8a1f00fd03f603b9630818b01dc2ff40bd80ee1eaa05dc59104fe107a04fd30900ef0a3c05e825300ee319c3228643013e179c0da409f80ee1aec05e84ab1a6614142468623013e052c21d8c6704ba0a342a0841f034a1a2204fcc671bea188c3228657087e0a34210826304ba09f46dc850910aa063435b82931f860e8405d95b30016439c86883f308163d640a94077817a1aec03b809f0876031428288310cd6192443940c5817a01dc04f814b0d76141c0fb83210876482ca5382ff0c9a006c77e8dc2813f01dc05e84ab0d7604b421f83210b3a027c24d850703ee126c1468349018a3af41d0920b294e00343268f3e818b126c2948a29191a19c403a8478813f1aec156900919ca141488f89fd086635ba03bc6bb256202f43358d3300ee10fc0a58dc3107e210c04f872a80ef1aec062866b025a34cca53920b256202f455b84ab060210ec14680fd07420034499807705264ffc21d83a71a661aec09684b30e5610bc1a09483098d01de18480d500ee058207ec6bb031902f60dc80fd087602f435d92b1018a0884096866b1a660a3420f883f1086002c04f874d031903f60dc8079017a1aec062818c817b1aec95880c52e02052c995923f05260e84092843f017a2094a53800b01fa10e20dcc1b90482082c99583a7047d082e43682430d76063410581b92a4e2bda121c12d02550906096812b02961aec1208575091a0632120c20b15ee052c0dc86bb2a4e0632105c12d041508fe9ff826884170d2428e844117020dd41bc87590fca04ac7808b85002e256455694b4837306e435d812d0cd634cc321820b047e10ec146841f1dfa006c417845b0f9508fe11f813f825a04fa11fc1b90d7619ac32486430572093c240420b8296508c1cf41b98d7606e40fb8151028a141c436849a8373482c17d81b90d76092c3b98257049e15020dcc6bb294e052c1d0800d0c9906260c48678835718f4205917a834b210c2e741979d262b4a0c6c66b1bea1f2a0b0caa9197e2574660411b80ae239a073c0e719022a64642811b02c22dc4964967318d20f4417c4161990a039c64086b302c206340d595f5030b048490f4161823632140738c8115321cb494083d118d2135c1d1411b888a039e08d80e716e204840b5813f80f204aa073ca99004a2c341088c85023604b46448c6101ce30c45e382a310761f8405487ed259a0d244a7411b9532321421d8c6901a604fc58681610236063425d83d124ce1e44376887118a9046e0cb8a99027e2c3410880e718621b1c6448639190a1a9c21d8c690b66034c1b6811b24ce4d143c4878d02761bf42a68c730bca0694a688184834b0694644411b82c22a6409f8b0d0d8e32240738c31190a0f449458b710caa084431c86a7023655ca0cbc161153204fc586821101ce30c43638c89190a10ec63485b301a60db46038139032e4d142bf83d10df64a2c0d2cb710caa152a0cbcc851532039c618843b18d204fc0b08c07031a064425d8b7107a2499c3c5873b018e4b3411c8349021e2bdca574161953210ec63480d3027e2c340738c3102c2301c62a80750422065c5b880c704720eb49b2832115ee38420cbc19102360dba0b0c64b0d2604fc586843b18d2039c0b08c73030b05445868c55030a259c0b594711e7d06160a88a9901a60bf411f8bc7186e21c20b0ca990f92315209fc0e718621b1c6448c850d4e2a640128b7104161ea2073c161264a05840d5865309760f441918c891c3e04fc5b8894d01ce0b6c78a4161990a05846448c610356194c54c8bc70b6a03449bb82a316e21f7c8e4829b04d60d7c1a241618ca61aec1b0866e81cf2a641058c850d4e2f1c068937701aa10ec63492670bb206e4a42967f0f221e1c6c386ed0fbe1c7c073939b22a24fa209fca99190a09ac5e391dd0e6647243c787df24ce0a8c63480f988760352067c0dd0d9d02ee228911881230c7c11084930d7a0e0c01581090122451420181031c5e061c10781a48123124c635402b830632dc0488b1b18ae00ac05d838306063052009c009002602042ab40bb98ae00ac1888cbc8057315c55281e9030632dc0159453194610ec0158c57154a07a441b875b0dd61d5c3f980bb0d6a060c65b8091163600945bf8079192e1f8c6d38ca900d6061c2498ccd197900ae62b8aa503d220dc3ad86eb0eae1cfc3cf80bb0d6a060c65b8091163600945bf89d1027e01e464b87e31e021d940598da7195200ac972803d00d607bc06680cf017a03e460a413f8ac602ec62b8183196e024458d802516fe2a940f48161197a0e0c690843b182a32a4651813f0779058662b8aa50176060c65b8091163605844ae8ca882c3))))) (q (q (q (ReplayFast.packedGroup 6 0x9d44b08bce84e310ecae0418983120f82137c6cd2cca04c2125c32f04d106de7479069208a113c7b0419b8f6221dc42188d682bb2f3c7294141800205cc607405799223ba402b40cf8876309a060c493091a030435e83ad27ae2fe431340c181820504282877b019e22720a0c0190255033e008812b075a435c96691df0785030609583ad043e07346ed8433036d00ee060815d04ba451413080c104420094008800d1cb2480c0c08141019e386c0119097007637f41e5843b096e0af483840cf81ea097413d834716a6415a060c221001a02ec130825d01823704412920310ee233c1f082cf0045030605d80470442092a05dc011003a030414a80cf00f210ec006819b083e02ec506876d0bc209bc8a2891484df0c648a040c1819e01e4060819b019e01e421d8101082608848a285c10a061be20cdc221019e003403c819b008610ec125c0251285066e20f83b50529033e0128011001a09141258f08801b066c122800d019e0044012804b0497279c06f856d17362dbc1ae8c86819f00340cd8245088a10440ce8673019e012c4f380f513be14bc06f856d0cf619447d0424584ca09844f7400d8336003420b841904890036025839f074227bc288800d06320aec3cd424580963dac20890951d3242640e490828337012c024819b02f2075e14191288337012c0248283150d057e0af85e281bf14bc7d240a18096140c2828011092612340508243074249048aa843b2ba6075c35b81d70c163b4c1fd88732776284c30e804506761052050c5050a06012c0508493048612343058009001600340cd843b01be225c1258c090489092e76985031d52012c2498243014200340cd843b091a225c208831b077605444f7824b04fa0c8c2de837310220724b588eec83371234249860b00963f0c1cf93ff0a2247e40cd82bb0636221a0cdc3fb2ac2247476c40a18926090c246860b0096141476996df0192534c7a8823903361c74125839f27fe14440508cc48497124c121860b0096140c21d8975048b121c66242438a0a3b4c91f812b009210ec1ce424180da514a11fc19d03f908b65b782051681082e6438bc9040b034424e40778d4e166c272807682af391453640ef81c215fc0ab80ef05d10336066944083f3084413896a683eb3c9463c41d194ce23b44748b67173106e62ac9114836b0b447d241a5a12e0f2c0259026833f18bc7bd419380ea2c346368b2a82c310ec5f14153890220945ab4151872241a209fc43b0525036610f8630812b110c1f1844480bf017c126408b9dba14bc9034077839e1fa4404927280d301a451e808b149e064c5298a4506ea1ad403b801114ae18dc451407794a20364522809500d228f496e921900ee295a06cca53148a1ad40348a3d0116293ca9785d12b4d02560458a4f00d228f426284d114a2004452b408b80d228f40458a5706ba04fc5288a53147e16d42508841108a29141ba928d253620843ad87530b32166c2cb878f23921d14294843b1496036497892f707a2025433d92eb14860a9c9d7413f8116295c0348a3d25ba2912045c01114a206743238c67011501a609f833914ae01a40b0413f80d22944045c08b14a901a60088a57148a0d640a8819f00d204fc52784c908da0c04a97894707a904fe0088a5700d2298409f41518022295c31c819f148504fe52a8069033e290c0a98a532a5e1fbc520813f0876291c2258528827f161409f85430a5104fe06381298342087c0a8820704721c141d680de80d304fc529859b0a52031c526819f1486054c522843b148e292c1d585b30252293c966806904720f4421287910eba07440019434825313240948802827f067c521863902a6294c3538661100e1f9409f939b149504fe21d813f0a51067e0a98a53147e16d40b08e1f0a52067c8ed8a4e833f067c1af932f07b2507a0b0c153148a48e4528415386b22912034c069047104fe523839709be291452986a70b3604fc3cb87950f0a2014206852326a619941e88349149e5a54521413f949a291c1cb84df148a294c2cd846708d6111c224810f149e04fc3c288070a460d241ad96ab147904fe523839709be2914529859b0cae103c20680a907a208e49548a3d069a4a6c51f408b82c204fc0a9844708b2022c0d281b5165a063458341b5827e054c223816108b2022c13741a584de2932045c2c50115054e30584f7027e12647198160827f04fc7688161029628f4569818d296504fe30584f702c2054c0dc81b50f721fcc09f81a502a2181c24f8489088610ac0878b8f1bba012c41641b994ae06e43e0875d03e906e652b84d521b9054e30586af09ee054c0d28307045a1fdc3de81b514ae135427c41b5843231e4aac8b3a834b290457a818d15d505860b081a50e1213f43dc87c10f2a1fcc3ae8469027e111c0dc81b483eb42a452241b989ee182c0dc90a902a62baa0dcc15315f106d630584f70932069438484fd0f721e5423484470d5e5b541ca8706834b058426a8a5716762c3c0c6c31110390586676816a82a7127c8c1414b824206bc095816a827f0c1c116406d81a616cc35a821706d61d6c3a987590dd61e3c3f2912b08524e6c03685450b32165c99d85710c661f3427686c30bde0eca096c30101da09a4a9783d5051203f2092c0b309b5046e0d081dd096e13ac20f40fd861a265c134832f03a9) (ReplayFast.packedGroup 6 0x5052121c0cb104a01ac24e423184622d345a58b4106d60864354955909aa49c4b2286ad18ca1ed4306865b0b7e13b2118c23125ba2f12118d2dd178e08c42b68c6484634b745dc4223a5c62f020eccb1903af010c4f7408b8f36077c045419b88ca0d2496d4173869e31b20a0c0ff1c1e1c0c7a4413786b6138c4e041318b3600aa047c7dd20bd01fe9f9826500fe3b4c12b93d3017609844f78db91296054413e8e6314263d041dd87c302d63cec7398f8d1f2608a40288389011d01fe240828700fd046e13281ed119a09841338563059610b436886a302362ae4098813720be2164b2a830f033216d45364137a0be0c3c2268e48826304c41288c7e8263417c42c830f03322a5a08dc11b16662c2c1928b3a823701a408d8b3716122b8c1ac8342823701a4a2684ac820309940f6856303d22724165842d00562ae407d835924ea0c3c0348549162903ee0f48a8b1772513462840a590be32bc05d80a50086000408688cd03da478c0c580fb0202077c894832d0d72252207dc10d02aa0306724899b046652440298fba814b32bc24082d100c3077c35b405f84c2095c13381cb061a01947864057821a0032021c0570086017c0ce81fd0886111421980c7025605cc257405f80be000428285030022010c060801d075a126ca67847f08fa11dc2928061087e029421587d311de2b2419e8b97008e0a54894825306a20c82030c04300be00041d687d70a0a140c008801d00ae031c21d80610335017e02183ad0256123c715807880af010c14994650a1a015c1d68c3480af010c0258293082e074c0248ed30ba610442218433028223bc09582232d16046c89482e11b3e0c0418a82e700ea246c9388b2e8087017c02580fb00be0a1c023804327aa093c130828b0512097412f80570db63ba484b8e1b20ee261c7da40fb865e017e021805f025502768998fb906fa429a02fc0fb008604c409b825304ca049c147828d021e35c402f809d1dee37b202fc18b0602017c4c581ab01c612947dd41ab8c7a06ac203405f8602062c0eb86cd00be431a0ebcf3b1ef63e941ff8fa6826f04dc07dc043270603ec27582431b35067e0f29132826f04c40218127051e0a340cf804300064f541f84131826e44a407f94e10261067e8228e8f199e0572098c137225203fc0218ced003a067c12b813103ae09fc0dd905303b239e40ef851f0a221e9424b41d981fe007412b81d70376010c0e58f290931075e74b898f0e0631720ddc21f04fe0f6428f8dce833f04dc89482690a2e074c07f8043003a15040cf8e812b06002c14a419f826e44a40e9801d0a8209a428b80ff0b6e0a54141800b8012002c13b824c826f04c476881310032010c09b804909d64e0c07d8e27043e366a09bc1310032094c13282630086043c6b88a5b026e32446f741379ae2296c18081370312067c643961521ae087c63f86c909aa446c7d08a97048e0ff422796d4833f49c41ac834b19c64df4622418997ea0d645e2413794b635c40178301026e06240cf881d06b20d2c5f8937d176d067e56d8bc92c3a084435390d7043e2f0c9de84d52daa07bc3d686ad089e3e820c4cd71052a09ac01c81f502f330a49be8c50826f01a409b816994fa0d64536413794b60a541358301026e0c5c1508a94826f1b249de9305055e18a409c813705c61d248d18f368263010c09540bb833a004400e405f894a1b34853404382ee05e4021853f28ca4fcc0e9810d02821434894826903fe05a40bc800100be463c1d2832d00221252021c0bb04ae062405d8179000220641278131092606742a0819f008611847a3824c8087010c20d81ba80870a3402181d683770674417836716e60a5415f80ff0a2e09da0cfc1790176093c0988493033a0624000866708362dcc07f82832246212c43d95c1088a0674217841e826302ec127818902f206ec146828f026200441b084952c6a226c0db4131817606ec147854104fa0a343858001103220bc0c4816902f206dc1b3889b02620e9424a86bf0a36142c8c78a210b4e44b443d84d32b8104c603c83f7031209f40008819105e02ec0bb816902f205541b3889b04620e9428581d905ea0e340cf89610262014c7c241d982f20a64951936b04e221ea0ddc1890002076400881bb00f107660008179225203fc891882f031202ec0ce8541052a0764981965d0a2e09dc0ef41d9800205e420d8b8c83770fdc704418982ee02ec12b8d70817705dc0bc81d901760624130827483130f841938189050e0b0401140bb82ee05e412581bb03b205e40bb817304c233d48a082ab00f202ec162828283b309bc148817902d20a040dd8cf522824a44346869303b24eb41378291037633d48a0826102f205cc0008a31055601e414183f71bde0b161388994855705e475a41bb852209840bc8169050203fc0008493195e06ec0ce91232282212cad0843510f50a46197937e8503019c9ac426f82ee05e4137826902f248540bb827b050e0a047088e1b113611941eb428180020a1c13d82810926119420d83d721290a06000817904de0a1c13d828b051248540aa889b05223dc44d38280854f14ac098429182f209bc90a889b050e09ec145828902aa0f5c140cea120ee25bc4b5813084df09840bc921502ee05541c69129033e0a3c0c5826f092601e444d83f71ca509be6c9826e84eb)) (q (ReplayFast.packedGroup 6 0x4a452c8091168500f60638089002256f409b803d00aa2f7c0088a7d025210ec5f28c6d005501560088a7d02521ad4188837b099a1d6a01ec129018e022400895bd026e02d401e8a7101222f2a01ec1290d6a0c441bd87590fca10ec01e8a73097a29ba01ec1290d6a0c441bd843b0eb61bac3ab873b0ea60dac0488905120e2f34b48912b013200f402a41378022001c0948a7b169a2fdc95d8bdd0e320582044c007011204965f781350239022600381290622049440e8088824b031c066c0cd17a1015605580af01de0b6201ec1eb062220dc3aa87ed0eae1cec1ab86b50cb2057c01e85970b3215940d981b11d860b643198054819b0c4409486b5019a569c3ad87bd102e0cac53b40cdad022d22063c007018e009406680e99da2038608e8bf0819b0094003812904622fbc53b809117a1031e003812900d22b9c56e8091842e056a036c1250239001e0948007043601b419c813d012e024406391d50f821d741ac938b240a01a2063c00709aa02460368007067204f404b8ae9061e49c2036c00709ee067403686670122031c26a8b4e818f001c26b8091800e13dc0ce806d0cce052c00384f7033a01b433395bd240901b6094800700da1ad4072813d08ca005c1a48a5903220612036c00709ee0674537806d16864b740c18667134e4b6a036c007067200ac26a8007067204f404b84b515b9001e00381af025207040c680910c16031c5e88bcb120a241c0128e1f08762b7407280e1183619a403684cf0eb1031e00381af025207040c6809101d2248c48f80c715c603349c540db835e04a433480cd8eb61bac3ab86f3042e07e406681fa818f001c0c68bd9018e0c7c06d40e9800e07040c680910252009407481490876387c570817301c903a609481c10d6a01d40c44007825207040c6819b2b7a001c0748309168631b421d8b4681d3001c09481c1042e066cade92750eb21f943aa87ed0eb61e3c37587010eae1e540c680910d6a048411784e3026e148c31a8633038e070c2cc80ab03d61a0428780e9022a2f2c482890725d6044a08ac3cb08d5001e09481c1042e066cade92750eb21f943aa87ed0eb61bac38080910d6a248c48f8bd11692048411784e30a4618d4319850f237204540e185990ace02ac05781eb0e1a03a40378006838329dc048970100d2084c187938b0eae1bcc0e08a5914c229d408f91cc83830c3ca99418d8122063453b81290b36070452c802500d2137c10983590b5d07062cd820d059906360488129042e0d642e24091833604a40c68a7d17e200ac10b927501221d6c57486eb00ea14020cdc01114ee005c5e8418d869211945f8834908ca00ac53e809115d201d409486b503130c3c1c0414b829629f2094c12917ea00445f68a7903122d2ca9d8bf3002e07a20c4c18915ca04a45fa801117da0ce40008bf30a5a0c442318bda831304a45fa801117da0554405812506722d2a094ca79042e0634572819b169607040c4834906be039431c830f27161d5c379873b023e4734a57968917ce2e8c26f84c917b62fac146843b025106260c68ae50cae062408f816b0086423a0e0c32517d9066e1ad819b25562fb20cdd28d0eb61bac1ad818d15ca29e410b81e900ea066c0e78bda833729e421d912b17c1063632b819b023a2fb4012818d1695066e0cd8ba30cae0e0c0e0419b8412066c5f942098412124c18f830320bd082632b81c183822d2c96e8bec8383025c012813d17d9066e32b860b128204745a5802517d906365f9928d0eaa1fb41ad8a79042e1fac33f88da81c30394334875b0dd61d5c379843b01c22d1a0adc56d0622057a070c43b121e244c5e6821707ee06bc0128ae1054a21c40fd80cd01c104f6072813d17920d2c09e96451791052e96e8a58827b039409e88d914d904f6072813d11b22f1209ec0e509aa04f41a79204827b135492187b70fda039431c961d10b90476128813c822710ec5e640e581ca2ed408982511762047459f802515b229ac5d38cdd175104765358bb302262edc5d392bb17560d6c0728bb504a208245d84113976603945da8a6b00222ec40c68ba681cb0704072814b176d03960cd8339167d03860f780e102b503360ac8113023a03a407282c3019907060088bb70432070459f4219974e2ecc535835b25762eac104cba918da10ec5d6419b974e29ac008819b176107060e0814b06722eda0e0cba700221af40128bb715b20d644798baf091a4e9a0a5cbb1064a2e9a09ec23117ed04d65e38135169a022426b8357240904d65e3808917e60494000852d17ba118c18082430f890496668813d011208640a586af178a23f44808adb2a361ee43798ed1168219b41048a1d276e07bc09a899d09ae07042b481252daa0f7c3b487be82972f1c09ec13d1da22d344058ae6827b3b4409e814b158509460448231179206345fa424384860512125c1190626091e82f80431e01022653d808914d908c61188a7b14da091c854875b0f7a5562123c21b14d908c61188325178d08c6118824715ca04f45e242478462086427b8cd10dfe1362118c23104320004123824b048631e43e0875d028a09443e28cfc84a305144968b9e828b000410e814507de483a125c2470602037440e8bb8848f2f1412380dd03d1091e000821d0432091c5d18145241e01ac1f780cb0ffd091e10c85ed0616) (q (ReplayFast.packedGroup 6 0xd841af802b025606dc0aa81231a9a089c35f841b11c6004c2c586cd285637c204cc02d0086025e88f8706812300c47be4077805a010c4068031046e01dc12b8579031602448a0935903be147c04b828300120d7c095815509e64f5c0604097805a010c03b809126b245042ed81df012e47ac1af812a812f00b403b80430506002401893d717d1024612b9527085a32bc08d81010a6501de03b802c80db2c0490c8b14805b0a340368265012201b4129806d14b608dc2a0802d0d9a0fdc3e58a2b087e58344ee856107d90246036802d04ca00c47be809701220f2c69c954a812300c469c965e805b01b4132806d218e08dc018802d14b6062c899871122a60244129816b1d4e3ee40288f0305b6077c85a827d071603cc99b8fdc812f00c46b84091806238a2036c031046e252c16880bb02a24114747808f081200c411b844f02ba0f2c82b82b320cd013624e8b3480630134020806d00d602440ba803105062582048c263009a01ac16880308113398479596b11ddd00fe01e8175007e020403ec23522510136036804d02ea010c01f82830aa901ee133817500ef010c315406d80d6098c03680312a56016c02c871b03b60b42036c09f009901567d183d5040a0d8a026c25504c608dc24082d10f86415a01ec59f075d007e06a801f07622aac6638a050685007e18880d4803b28ac24040078b6a5c4c00394aa802f137400b83550025005e35980d106e213749b6801304da1eb43da8191015e02ac077921c802716d4068971304da52ac921859700521ed48e4829d05360144757951500f5001e06885b52486513c13687b50a5615948e48745031e4772001c0030022001c5368bc5179200f400980d5003a2f1c26f8017177215b403a8397079e11ac3c98776802f000c003801301aa00445e48bc514da13dc00b80be803b001c5dc800314da00f4b808adb003e2efc02a86f10dfa001c00980d5000600441fa803d179229b400e804d16824ed40219522809b02cc272835d038d007e0038a6d00065c0456d82110d7a004c06a801107ea2f145e486a7091a4ed4283843f1682055c0fb804d00fa0394215867b17820d740e24013800e2ee401e8007000600445e48bc514da13dc00f8bc700262efc43787f70fe21bdc3bc87990fda015405f84e324aa109c2348bc101ca111c9dd4055842201d4ab54013800e2f1400f8bc70ada000c0088bc90d4e29b427b8013035e02fc03a81628027001c5e2801f178e15b4001801100aa00f45e48b4109c60244247814700260c0446f83ad088e10ec3584013828e000c2478221000e2f142b6803d00222f243538013228a01ac041806d0fee183c2f285ed26ae47ac5cf8c2704b203ac115406d8ea21e641e684690752111c242401f80aa001c001806d003e2efc530812a803f001c536806d15b60844001803d003d01b600186bd000e2f14536822109260e0c18f843b00262e7c0848bbd0782186442f8bbe80ab00f40b5401f82765a9c377801f01a6148201ec11f000e000c27b8121017d007e21d8bbc802f0d7403b4003800e007c0018349002e2f1c08e836506c22d04a9a80e4802f001c536803d1792005c5dc403d803e001c0018657027a0d7c5a08121003e001c5e286b30006195c09e835f16820d2471d8bc126da1ee43ca89ff088e5a7a001c03d003e000c00380a90cae04f4118805515b6025c5a08121238d015600380a90cae04f411882e5168202242fe831b281a16343d94003803e00f432b813d04620154036831b0122000c0ea830d049e27ba001c5fd0636503408780430f9e4e1cb0b88b90006091a048c00715b615445a0406d803e00f402a800700da2b6a044c00700db2e7c182813928d5015600f803d0462195c003831f027a117c5a08055000e2b041114055807a007c0038231063e117c5a08bc526da1eec3f287b70fda1ee43ca84dd195e09541ae885d0242386c2878115177100f60038bc9003e1194003813514da2f14632856d1771007e5e18007800e00f402a801f14b22d3466e8b42803f01b41fb801f002200f40038099011224ac4978bf717aa387c06d80e48113026400f806d07ee087c044801100aa00f4187812912f61d6c3c786eb0eae1cec109836b19ba2f5c08987e72d22499c895859901210266003803d061e04a404c897a80db001c01e830f025225ec036809994f63a4c537406d803e004401e8007015a026403640ad800e2f7466e8bca8133022401e812904261712048c1f31e420b62044c01f0022001c01e835902d201b65fb8cdd17ad007e02a8007007a0c3c094897b0eae1bcc0aa806d024a2d2400f88a101120d6404840898eae001c0448091ad160382044c007007a05540368129024a247c491873b061e084c1b588db03e226bc34185e90ad21d8c388949505b9007e02a8007007a05540368b4917b202240488a77015a02c4094830f123e248c092897b0eae1cec379801f0d960b7445086170e2e5252048c00706b203a2044c007007a05540368a7702520c3c4bd875b0dd638dc0f7801f807a0c3c00f812880ab001c02a803d02aa01b40d780cd024901561ab8007007a0c3c094897b0022015453d892b125e2fdc95d8bdd08762f8c636824080ab004401e8119061e04a44bd87570de6015453e962f17ad0156adb803d818e022400895bd026e0154106803c80ab) (ReplayFast.packedGroup 6 0x374012825d04a6000c18c835f124a00ac0f4815506023cec7d3956d09aa08a40058c5515162614003401584ba001400a8045005e015c7b58047063601841644057805e0852022c015005e097410a80450022127c0238a68808b00bc00a825d042a0114023c0051ed6010c45384a71af5011600282151ed6279c66a82d301be01d42b68e3c802b00bc095800504ba00bc180804700ae011400a84970172373476f83c901c23b5a00ac31b04ba01dc35c801480ef0d9c13e8077129a02aa022c00504ba011c02b8079091a022c33c88a50ef60112045c48d010e02a4022408781b6558203cc6bd0029015e002825d005e0c0402b8011093e02b476d4057800a00bc19082db04a60974180828d06ce0c8c0568dcd1dc23b7c7658e5700ae0e6200ac00507f2005441640579b0e16043938eae808f19f4017c005005e01e4021816702e2021c02b88a71c5e011c1df4087863e097418081e9005e021c031856f000600e404b89a706ae2a2c4c0898518a2135c23d408780220014518825d1ed501e612e802f01160c0403c831f001901e6002804b1ed6032c0f48ed3052a09ac001803906ae2a2c0fa8c50805f001412e809f0086059c0b8802f114e0fe402483be805f027c146804304ba021c7bb802f0066364c12980b280670014146801100f20d9c13e83f706463e9c7bd8f45006639ca043c09f02e2059c146804304ba13ac0248c0f28ca0a0c09781ff0a1a09f405783bf010d02be00288f11bce3e5c7cc8e6d1e863e3c2eb8f4b1efd02260218088813f0c7c00280cd04ba0c6404f8679015e1114221842b1b8502be0028679114e1014281877b114a19d44d589ea813f033418c825d015e035424a809f06c2027400280e2813f0c6412e80e5013e3c541c780c081cb001412e80e398c6038623b86b681ab03544168361013903564168077897e01da057c0cd063209742028221015e03547528c6301b71a4414940d5800a101411080af0e56018463184330e8102be00291e707f202bc41640cd819a0d24756812102d5034e0908eac819b001412e8011051a0d9c13e8db9064605ac7d38f451ce6002c4938ffe819700441108a3102060032063c36712be069a060c005066d02ce059839b000a3e5c6f3833f1e7102fe1ac834b1511022e18c808a817318444349397103a52ca05ac0051e7102ce0028f72816319dc4e340ab871e01da04cc00513c5025e0028f6a807307a452f803916c902460028f66804301a429480b3158e2b5c0108ad080ef00147ca403187ee01dc005c13103d100160058043006200142aa4089802209e495840318122094c1328005006208dc04480970156010c14682e10132425a055c005051a457204ccfb52116038a04bca5b04ca022400580430062350c129819f0e2e1d9c52d81e50062392475f90bd012e102475d893901c63efa04bc0311c9242f47be87be81133b4c0444091800a0b1a044c26504a6002c02180992225002e100800580163b4c002800b012e094c04481d30121026652d807f006208dc7e08e490372038c3b58ab48113296c005807f006228242978e991c36425c84c8fb501c60f2484a907d039214d2002c00b03a6025c04482db14b6002c03f8031046e36e40cf871122a600141298b768113025c52d808906420014005807f0c1609f40018253060202741af8099002a1af4055401589520f7400a81e0813305ac1ba8031046e36e455a81e913d2026407840af9ba213d428c83c281570c8c1b0835f1e2a0e3c7f3911b2d623b12044c00b03a6001404b8319029d001604b800b01120c640b6817d1d4a26ac10380ab015e10cc01880250022055403f82370876045c15e8004815f5594ae09467057502ae04b808906320c7c0058097013e077c0aa807f006208dcb2e868d0d321d3c1b0835f2d3e0e3c002409f82da3a940be82071356041427a8495013e264c1b0843308a5027e46b84370a49022604b8253011202ac190809f05e2002c24d8d6f2b0a042c88f960d2a7224cc1af91930ede045c21f409f8016282414980af05e600441b38333066a027a057c21f154e1464004c51122aa002461a40ada96a4e5c43494b306562472055c00b00fe00c402284ef01531dec050409f9be61dbc3fd4089812e09f424f8a5b00162824022831b294e3c54044835f013b0adca3482b88113296c1b3838f06461f5404440998492288a04bc00b03a6284a03bc011088900b6024877e80270bbc09f8d6e8017004c52d802d00ee002c07f84131d7e445422790bc8017002c01680918a5e423a03bc02d00260994048402d8026002c01682370062010c52d82651eee094c2978e1b02d63ed4028811f046500b6021801304ca002c018852f1e11004e005823703b1002e01680132282146475281df26b2010c4068237001609947bb80ff0f460c040878349053e00c4001835f025620640aa8c9923d6032c1e182731c5e0b5439c91c9053a5244724401380160c64016804302560d7c04b400b805a002c03b801319ea4502009c00b04ae549c16d802d05060024018828d1a86010c40682370316158c03b810f19ea4f5ca3891151d7e0cc404e80b91fc9002e0168283001208dc01882690a2e093411b803104d200b4021880d1eee0a346a191330e2245a41418009012207a42a0851700ee03fc17a8003001616d404c8323037a)))) (q (q (ReplayFast.packedGroup 6 0x34a013c0030002001c035802d004e00bc82f402d84ce001c3158027804e001c0eb402780d6000c0008007004e00bc5c140278002049c12a841d000e322c013835f005a0adc240402d8002001c66f4027800209540358003000e009c66f8054804f02e41234025800e18aa000c02d0002001c019803500221af41108493004a10b405180271462042408180f7119a1e9c8f1820f0dba0fdc19680a5144900d6019802d0002001c01a80ed006d00d600080bb000e21b40038033006a010c412802d00720d7c10e814502a500e60158349268e3ab201ac033005a00042008035006f11945188096806b001c00080bb10da09f41a480330002001c1138401000600b4684856304ae03bc65780c6806700040198007006a12440bd8103003900d60038c6b000100b60008007005a1af41108493014603dc08180c504ce02b2016c001000e00b401a81d90922010c01b807f003900de2488269006e4a1c10e8103015d00de24880bb04d24a1c05788e10be6030420881ad06cd00d6000802d02f6040c021800701c900b6000800718d600b2019c07b000100b600080070f4e0434056844308562c6400080070f4e043406a81ed015a017c2bc80a70802478c46680bb04fa164c2f880df0659000601c800704aa0004021802c8003000401b8011004a28c404880390106020401b8025044200440008007051a0d9c0d1803308e2208c4c14033804a004412a802b03d201ac05d803d113601e40df8599072a00d4019403d804a1f6490a40378052010c000803904ce01ac003825503ae07a400185b506e215bc05d800706920a3413e80e9007a01e404c81bf00c200dc0498077006215a42b28385013608a42c087610ec6205201ec1e91a9a0c441028a8a800300e40038255000200b624087c301b5000601c8083010202ec003816f02ca000401e807c800300e401680110002020c040836703461f64044402d807205dc0b2816f021e0954133806b0176001c016803f0006001c13e8048805b05dc0b282f727865af403382b10d3200b40624049848e02d40368863020e4e0414b849c807300e402180288073001c078803900fe0914001828d009208fc070c46f0199012607080088073001c4f78007007203c405d828d0092034e0fe80ae80931154901818701a60d8424a804901b5034e1b38481066a11148c9838f077500e607880070176000c06980ed01c23c04090803881c307a46a680e101ae2a8a069c0f10ade000c003834901d20384780845501a503860f48d4d06220382078c007104a088460e8481030225dc0a1857a81df07a42da882128b63142075c0991c220f2404f40e983d231541a18aa281cb124400e40e398a2038606b8a8a800f296c132800681bf077c06c40ddabae0d641ab8ad6808b097c0258044800b00141fc40a7800a029a06dc0050d6d0366002899a81ab001445340cd800a542a062c0051155030e00288b0816f001441540b3800a3e2a057c0050cf102b600292568157001476e40a9800a3b5204fc0051ead02760028f54813300147ae4095800a3d6a049c0051ccd022e0028f52810f00146ef4079800a3d7a03bc0051e7901b60028f4280c300147994057800a3d82028c0051dad01360028ede808f0c0c06240459c22425c819896b204e356c153402faa5e034402682a880332c141818af0802b00140d54009800a227a003c263002a0024017800704ba010c00c822508890066002821f00223dac02181dd084621fc7698679044a080c05b8a36800f0974002802f00860024003801500320ce401586411ed60d645804019803200bc003849e80330014004801500323daa014c0051f350066008802b09ee0d6461481790032108a004c005000e005412e80090052011402180470cf22294028849708ee3b72028c6210086087c246877b051a19d45534047800a002402280430052005412e8007008e125c1af86b70093010c88f84772ac1011e769804304ba123404380c906363a92022c029002a0024003800504ba229c1fc80450fae50e4a32804909d62fe428686a5078501161af825d000a0c6c453809d105900a6003830103d200a402280430c8201a4580881d16290116014801500120974003828d067201140028445083e025418a8fa0808b001419c8045039a13ac50784b9008d01161a4844508220112023c3151f29011619c8a0f25160c54320806c80530024014848d0086005412e828d000a08e410f8f510e3a1ada014c015276a002612e8007002a06bc190825300120a3413e849f000a0b6c6f38f971e7239b47a180511e0600a439084450dc22e1a004c015000e01140238043043e0044129832104ba0a341af82391062126cb0682f305e2122c00480c31be621cc1dc80d88013010c10f829301922a9c6be8008808f001412e88a707f20014129832104ba0d7c1568741087648fc2518fc303ce3e3a022c00704a60c8412e8015060201141b2835f093e001455c82db055a379c7cb8f991e721b54295809324e2526c6264045800a07a4003832105b6094c12e801506020044015828d04fa00bc00180431d360dc42da8db9047220c4b06816b1f4a37b479d8fa71ce63d147c980930b2e02341c580f3168a11ca017c00504ba3e6a003c007002a009406e800104ba05fc002802b1ed602647d34007863e00541b28005002a) (ReplayFast.packedGroup 6 0x98484b856d167a2c340c98aaf0b365b241f383e50e690066000825f050e0014a978007049e2bdca93800301a2005413d800b0022386c5a98ee90282037200ac30f062601d46398e1b059e0f1a005c00500020984143825f000e2ae400a8e110012002c7688019003a113458686ff161500761ab89bb032e2b5200ccab900ea006454c824b14b900661ab89bb14ce3a4c532400b8002097c003800b002b2ae4002800300020a1c154802f2a5e2cd42da80752c962c3445788b316ce59141a58afc800b000411d800304c209ec144828704be001c23280050146004c00a8e110012006403a801d15362afc2608ab28033037400c8afe803b0d4c1ac8cd5150a006610f8d5f24690056232801500320c3c7464019961e0c0c57c40159f4616d41ea80d104be005470d909700ea0f2400c8aeb160e4b3c95288750f421f9415180f880330f5412f8e1b00ea3e8c6368aaf0032166c21d8528802b0d7431d821f1c4d004e1308886800b0004143846504be001c002800b9c22002c0098b0f24e22cda009c075157649c454d400b800e000414382610012097c708800306b2002c57f844d161622344488b6700d1002e1ac80751312091a004c25f034a3842002c001050e119411d8003047a0984127827b05120a2c12f8007000a00240058013161e0c0c07e8af8802701d41878a9a80170024000828708ca000c005806900260d6457f844d161622344488b6680270024005806900de01cc00180d1000e0004143828b051209ec1278261047a08ec00281af1572119484b8013089a2c2c44886c92ab20a142da88e30ad607d45b587b51ffe184c8e487450b060654433829c802700041438261049e0a2412f800701fa272a005c009000e0004143828b051209ec1278261047a000c11d800504be01d4096400980020a1c00184650012002c0348b0f07a62cda005c30f1906082c54d400980020a1c12f8e1b059e001c127800308ca0d641a980090d92002c03482051615002e45f8133061a0152004c001047609841278287000e0d8c61685fd1182265c2c6832922620f6a002c46504be00140058e1b00121622005ccd513be037416786c903310016232825f000a002c66a807501b9002e12f8465000a2ae4004800b16122b1c26e84ff0905002e0348ab90d5659144e5929f13722ccc46081e300424a841f38b26801301d40ac83d51baa05aa002ce1b06b233544ef835d0459000600280070002005400980bb004a0044002802b0002001c21689c90012001c01280130002001421689c903d2004401580bb00f2166400f859700160a3413e8093003a01da00fc03301390076046809b0dc61d840d791690bba0d9a009c00703b200140008007002600564ec80568027007c13e828d017600140008007002a00744ec809d012601dc03c808d0a621b8c0d78b848013022c04a865d00f10016003800900fe004c013800504d237dc275808e804f001c00080250012004c01982552a56417c57b814d004e049c3c081bb0281009e003808f0027001c0eb800900fe001c0008025004e00a4134804300060d24016801301d500b64a582a92a5e06d42b6839300ea2c32014c04309023b4c05d839500d653bc020952b037e016402d8af7056a141405840278012007e03f80250002001c35e80a3003e09a494380a0803f010c20e825529de010461f88c10e6d004e289928700265042004c0250006000400380bb0012009c06a80ad20be029c0148af70396309c1e18433087610ac03282df011e007c3e980b2805302ec01280070d7a10b405188cd03da15e40d489a30a2a10ac13e8084804f02ec133905f018a0174014960926ca2bdc613842b0876239416f4009800e010c0168027003a00b402180bb004a0004003828d002a03840048af7019e0b7a00ec043003900b601682550002010c003800912e62bda016c26700860094003875f018600b404b82cf009a02a41e28050805b009428280070146000420e8043051a09f40168f510192068438e80aa805b010c00883671322115c055401f8876007ca0580b280531af412d4027848a09a405785130155007e008843b003d0076003802501460072012c0250002127c0144025804e000c003802d0062119401281e9005602441ac80e2806701fc31540258062001c00089ef2252111407f8e5b005a00c4012807f000e44a4000811b0aee33a40ce829513c20362018c02d004e0004003828d006200cc4e4805680670674019807f03fa02b2019c26928220012018c349005a000455c8003000e00c40f48035000e00b43154031823618aa016c00703b2010c3058027033a000c1b88001000e0a3413e802d006601e40438247012601dc018856300fe121c04e89ab009e1cc40668431088500c603b8093048e021c0ce8079008636e4134941101d6026404f852b00620e1c3e88053016e0442019c36307aa035c7d1402d8692000455c8003005a07a401980358ac6208407d4033805a0004003803500660d7c76884972c6a23d4149879d258e0c541dd4033808600ca01ac007051a000401a835f092e08fcb1a40358086001c01680010067175401c402d8086009c003802d00fe017c070402d800e010c000802d06be125c8c7911f01b500b60138007051a000424b918f005a1754021819d06ce212c19a80db2c1a464c222402d833a)) (q (ReplayFast.packedGroup 4 0x2412f800501da03d4a0f800313be49c400a400b8002097c1438007000a03b40018261049e0a2c009801108ca018c006800b003202f4431810712aa16d49c0964b2bea039c4d289a111fe0dda00cc001050e1194008825f000e0014076800306220d5cae581d11729002e008800105120a2c143825f0015004e000825f050e001c00280ed00060984127827b05120a2c00980f5283e006400a82210076451406584930d7a03dc717401580c600544ef401986220c0cae68caf06d100563648cd512a200541ae8c87135226b423d401596de232c463847a8027098412f8013044200ec08184932115004e130825f0096002e0fe8022800b000c0008287000e001400580131da22e12009c00700020a1c0018005001609ec1449035185228c400d8ab903d200ac3538003000209ec1438c2906b2507c628898515162604261847a801707a44e489d908ca00ac00986a70016291c5808b1506b21a6a005cab903d216d41878c51130a2a2c4c088e300e10016000826104f60a24143825f000e002c00880051c22002400a807501ba006c57f40158022335400d80bf15360d4c5424005800208f4130825f000a2d4c02194651ef9001600c800104be0a1c002952f000e093c57b95270006034400a82a90b6a0a2411e823b051609ec0f1800b0022) (q (ReplayFast.packedGroup 3 0xa2c143825f000e093c130800502aa03b40048003008a28c44d393b123c6010c90140038012000412f8287000e0014076823b049e0a2c005800308ca02f444d400b84be002c44d8c1d0086048a005c22104be124c6e0882f0aad000e000828704be001c00280ed001228c470d802b000607a42da823b047a093c13d82890516018c0058d4d1136238c0f1860512d20fa40d3921913c9002e03181e902aa182c657800f008e31444c28981002e2d92004c00104be0a1c003800501da0984144828b00160024009801108ca00340fe83e08027097c110803b228a032c24986bd01ee0f82008c001050e09ec00382610016) (ReplayFast.packedGroup 0 0x827b0512)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34438 : (runProg 6 (evenMask 217) (s34438,get4 s34438 0) p34438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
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
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h42 h44 h58 h84 h86 h88 h90 h100 h104 h106 h110 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34438 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,Z7594,(R u1 Z3 1)⟩,⟨(R u79 Z749 79),Z4674,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1933,(R Z5603 u96 96),Z1933,Z1933⟩,⟨(R u127 Z3057 127),(R (R Z6817 u58 58) u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u84 Z175 84),Z4052,Z7710,(R u84 Z175 84)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z4828 u72 72) u100 100),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2230,(R Z5748 u96 96),Z2230,Z2230⟩,⟨(R u63 Z3238 63),Z6972,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4327 u87 87) u96 96),(R Z7837 u110 110),(R u65 Z441 65)⟩,⟨Z1394,(R (R Z5002 u96 96) u100 100),Z1394,Z1394⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6026 u58 58) u122 122),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3456,(R (R Z7117 u58 58) u122 122),Z3456,Z3456⟩⟩,⟨⟨Z612,(R (R Z4513 u96 96) u100 100),Z612,Z612⟩,⟨(R Z1631 u24 24),Z5159,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2707 49),(R (R Z6566 u58 58) u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3668,(R Z7261 u110 110),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3922,(R (R (R Z7629 u58 58) u110 110) u122 122),(R u65 Z31 65)⟩,⟨(R u79 Z791 79),Z4706,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1977,Z5652,Z1977,Z1977⟩,⟨Z3116,(R Z6843 u44 44),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z237 65),Z4098,(R Z7737 u110 110),(R u65 Z237 65)⟩,⟨(R u26 Z1236 26),(R (R (R Z4865 u72 72) u100 100) u120 120),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2295,(R Z5766 u100 100),Z2295,Z2295⟩,⟨(R u127 Z3263 127),(R Z6997 u110 110),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u42 (R u26 Z478 26) 42),(R Z4354 u87 87),(R u42 (R u26 Z478 26) 42),(R u42 (R u26 Z478 26) 42)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5026 u120 120),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u113 Z2535 113),Z6127,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3505,(R Z7159 u110 110),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z648 79),(R Z4545 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5433 u87 87) u100 100),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2787,(R (R (R Z6686 u44 44) u58 58) u122 122),Z2787,Z2787⟩,⟨Z3721,(R (R (R Z7289 u58 58) u110 110) u122 122),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3973 u72 72),Z7649,(R u65 Z65 65)⟩,⟨Z934,(R Z4738 u72 72),Z934,Z934⟩,⟨(R (R u104 (R Z2080 u72 72) 104) u120 120),Z5697,(R (R u104 (R Z2080 u72 72) 104) u120 120),(R (R u104 (R Z2080 u72 72) 104) u120 120)⟩,⟨(R u63 Z3140 63),(R (R Z6873 u58 58) u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u86 Z283 86),Z4140,(R Z7764 u110 110),(R u86 Z283 86)⟩,⟨(R u26 Z1289 26),(R Z4903 u72 72),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2350,Z5809,Z2350,Z2350⟩,⟨Z3317,(R Z7031 u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z539 79),(R Z4432 u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1495,(R (R Z5091 u87 87) u96 96),Z1495,Z1495⟩,⟨(R Z2593 u122 122),(R (R Z6231 u58 58) u122 122),(R Z2593 u122 122),(R Z2593 u122 122)⟩,⟨Z3579,Z7194,Z3579,Z3579⟩⟩,⟨⟨Z693,(R Z4576 u100 100),Z693,Z693⟩,⟨(R Z1814 u100 100),(R (R Z5459 u87 87) u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2870,Z6722,Z2870,Z2870⟩,⟨Z3764,(R (R (R Z7391 u44 44) u58 58) u122 122),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4014 u72 72),(R Z7682 u110 110),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R Z4759 u72 72),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u42 Z2143 42),(R Z5723 u96 96),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R Z3199 u58 58),(R Z6897 u110 110),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z354,Z4174,(R (R (R Z7793 u58 58) u110 110) u122 122),Z354⟩,⟨Z1350,(R Z4958 u87 87),Z1350,Z1350⟩,⟨(R u42 Z2366 42),(R Z5869 u120 120),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3378,Z7051,Z3378,Z3378⟩⟩,⟨⟨(R Z590 u44 44),(R Z4476 u100 100),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u86 Z1535 86),Z5136,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2645,Z6450,Z2645,Z2645⟩,⟨Z3632,(R (R Z7237 u58 58) u122 122),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z726 15),Z4608,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1897,(R (R Z5485 u87 87) u120 120),Z1897,Z1897⟩,⟨(R u113 Z2958 113),Z6753,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3827,Z7462,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R Z7601 u110 110),(R u65 Z19 65)⟩,⟨(R u15 Z759 15),(R Z4682 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1943,(R Z5607 u96 96),Z1943,Z1943⟩,⟨Z3068,Z6823,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z195 1),Z4072,(R (R Z7723 u44 44) u110 110),(R u1 Z195 1)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R Z4848 u72 72),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2240,(R Z5752 u96 96),Z2240,Z2240⟩,⟨(R u63 Z3247 63),(R Z6978 u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4332 u87 87) u100 100),(R (R Z7842 u58 58) u122 122),(R u65 Z450 65)⟩,⟨Z1400,(R Z5008 u96 96),Z1400,Z1400⟩,⟨(R u49 Z2509 49),Z6050,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3463,Z7129,Z3463,Z3463⟩⟩,⟨⟨Z616,(R Z4518 u96 96),Z616,Z616⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5164,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2732 113),Z6590,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3682,(R Z7268 u110 110),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3935 u100 100),Z7634,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4714,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2002 u40 40),(R Z5657 u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z3120 u122 122),(R (R Z6847 u58 58) u122 122),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z247,Z4108,(R Z7743 u44 44),Z247⟩,⟨(R u26 Z1245 26),(R Z4871 u72 72),(R u26 Z1245 26),(R u26 Z1245 26)⟩,⟨Z2312,(R Z5778 u100 100),Z2312,Z2312⟩,⟨(R u63 Z3267 63),Z7006,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4360 u87 87) u120 120),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1465,(R Z5033 u120 120),Z1465,Z1465⟩,⟨Z2541,(R (R Z6166 u58 58) u122 122),Z2541,Z2541⟩,⟨Z3521,(R Z7167 u110 110),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z659 79),(R Z4549 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1765,(R (R Z5444 u87 87) u100 100),Z1765,Z1765⟩,⟨(R u86 Z2797 86),(R (R (R Z6698 u58 58) u110 110) u122 122),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3735,Z7296,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3978 u72 72),(R Z7655 u44 44),(R u65 Z70 65)⟩,⟨(R u84 Z951 84),(R Z4742 u72 72),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u42 Z2084 42),(R (R Z5708 u96 96) u100 100),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z3154 127),(R (R (R Z6877 u44 44) u58 58) u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4146 u96 96),(R (R Z7768 u58 58) u122 122),(R Z295 u72 72)⟩,⟨(R u26 Z1294 26),(R Z4911 u100 100),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u42 Z2354 42),(R Z5815 u120 120),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3321,(R (R Z7035 u58 58) u122 122),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z550 79),Z4450,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1500,(R Z5098 u87 87),Z1500,Z1500⟩,⟨(R u49 Z2608 49),Z6302,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3593,Z7218,Z3593,Z3593⟩⟩,⟨⟨Z697,(R Z4582 u100 100),Z697,Z697⟩,⟨Z1828,(R (R Z5463 u87 87) u96 96),Z1828,Z1828⟩,⟨(R (R Z2883 u24 24) u40 40),Z6729,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3773,Z7423,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z139,(R Z4026 u72 72),(R (R Z7687 u58 58) u122 122),Z139⟩,⟨(R u84 Z1020 84),(R Z4767 u72 72),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R (R u42 Z2159 42) u44 44) u58 58),(R Z5730 u96 96),(R (R (R u42 Z2159 42) u44 44) u58 58),(R (R (R u42 Z2159 42) u44 44) u58 58)⟩,⟨(R Z3203 u58 58),Z6907,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4181,(R Z7803 u44 44),(R (R Z378 u24 24) u40 40)⟩,⟨Z1363,(R Z4965 u87 87),Z1363,Z1363⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5954,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3395,Z7069,Z3395,Z3395⟩⟩,⟨⟨Z595,Z4484,Z595,Z595⟩,⟨Z1553,(R Z5142 u96 96),Z1553,Z1553⟩,⟨Z2658,Z6486,Z2658,Z2658⟩,⟨Z3641,Z7245,Z3641,Z3641⟩⟩,⟨⟨(R u15 Z731 15),Z4616,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1905,(R Z5498 u87 87),Z1905,Z1905⟩,⟨(R u63 Z3023 63),(R Z6760 u110 110),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3831,(R (R Z7487 u58 58) u122 122),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R Z7608 u110 110),(R u65 Z23 65)⟩,⟨(R u15 Z763 15),Z4690,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z1951 104),(R (R Z5614 u100 100) u120 120),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z3093 u58 58),(R (R Z6828 u58 58) u122 122),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4079 u96 96),(R Z7727 u110 110),(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z4853 u72 72) u96 96),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2278,(R Z5757 u100 100),Z2278,Z2278⟩,⟨(R u127 Z3252 127),Z6982,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4338 u87 87),(R Z7846 u44 44),(R u26 Z462 26)⟩,⟨(R u26 Z1407 26),(R Z5012 u100 100),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2527 113),Z6070,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3488,Z7135,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z621 15),(R Z4530 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5186,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2745 113),(R Z6610 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3688,(R Z7279 u110 110),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3950,Z7640,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4722 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2009 104),(R Z5661 u96 96),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3124,(R Z6852 u110 110),Z3124,Z3124⟩⟩,⟨⟨Z260,Z4114,(R Z7754 u44 44),Z260⟩,⟨Z1273,(R Z4892 u72 72),Z1273,Z1273⟩,⟨Z2339,(R Z5782 u100 100),Z2339,Z2339⟩,⟨(R u63 Z3271 63),Z7014,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4364 u87 87),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1478,Z5050,Z1478,Z1478⟩,⟨(R u49 Z2547 49),Z6194,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3540,(R (R Z7172 u58 58) u122 122),Z3540,Z3540⟩⟩,⟨⟨Z676,(R Z4556 u100 100),Z676,Z676⟩,⟨Z1788,(R Z5450 u87 87),Z1788,Z1788⟩,⟨Z2806,(R (R Z6706 u58 58) u122 122),Z2806,Z2806⟩,⟨Z3741,Z7344,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3998 u72 72),(R Z7662 u44 44),(R u1 Z91 1)⟩,⟨(R u84 Z1000 84),(R Z4747 u72 72),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2121,(R (R Z5713 u96 96) u100 100),Z2121,Z2121⟩,⟨(R u127 Z3165 127),Z6881,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4152 u100 100),(R Z7783 u110 110),(R u15 Z308 15)⟩,⟨(R u26 Z1302 26),Z4917,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2358,(R Z5836 u120 120),Z2358,Z2358⟩,⟨Z3328,Z7041,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z557 79),(R Z4460 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1506 26),(R Z5116 u96 96),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2622 113),(R (R Z6346 u58 58) u122 122),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3613,(R (R Z7226 u58 58) u122 122),Z3613,Z3613⟩⟩,⟨⟨Z709,(R Z4587 u100 100),Z709,Z709⟩,⟨Z1871,(R (R Z5469 u87 87) u100 100),Z1871,Z1871⟩,⟨(R u49 Z2926 49),Z6738,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3799,Z7436,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z152,(R Z4034 u72 72),(R Z7693 u110 110),Z152⟩,⟨(R Z1046 u22 22),(R (R Z4804 u72 72) u87 87),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2212 u44 44),(R (R Z5740 u96 96) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3227 u110 110),Z6915,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u1 Z414 1),Z4186,(R Z7809 u44 44),(R u1 Z414 1)⟩,⟨Z1370,Z4983,Z1370,Z1370⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5982,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3433,(R (R Z7081 u58 58) u122 122),Z3433,Z3433⟩⟩,⟨⟨Z603,Z4498,Z603,Z603⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5146 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2671 u20 20),Z6522,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3649,Z7251,Z3649,Z3649⟩⟩,⟨⟨(R u15 Z737 15),Z4630,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1920,(R Z5505 u87 87),Z1920,Z1920⟩,⟨(R u63 Z3031 63),Z6783,(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3859,Z7578,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,(R (R Z7622 u58 58) u122 122),(R u65 Z27 65)⟩,⟨(R u15 Z767 15),(R Z4698 u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z1963 104),Z5623,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R Z3097 u44 44) u58 58),Z6836,(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨(R u65 Z225 65),Z4086,(R (R Z7732 u58 58) u122 122),(R u65 Z225 65)⟩,⟨Z1142,(R (R Z4857 u72 72) u96 96),Z1142,Z1142⟩,⟨(R Z2291 u106 106),(R Z5762 u100 100),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u127 Z3257 127),(R (R Z6991 u58 58) u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4348 u87 87),(R (R (R Z7850 u58 58) u110 110) u122 122),(R u26 Z471 26)⟩,⟨(R u84 Z1428 84),(R Z5019 u100 100),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2531 113),(R (R Z6099 u58 58) u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3496,Z7142,Z3496,Z3496⟩⟩,⟨⟨Z643,(R Z4538 u96 96),Z643,Z643⟩,⟨(R u42 Z1726 42),(R Z5190 u120 120),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2764,(R (R Z6627 u58 58) u122 122),Z2764,Z2764⟩,⟨Z3713,(R Z7285 u44 44),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3959,Z7644,(R u1 Z44 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z4730,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2029,(R (R Z5669 u100 100) u120 120),Z2029,Z2029⟩,⟨(R u63 Z3128 63),Z6860,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z272 u22 22),Z4120,(R Z7760 u44 44),(R Z272 u22 22)⟩,⟨(R Z1283 u90 90),(R Z4897 u72 72),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2344 u110 110),(R (R Z5786 u100 100) u120 120),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3291 127),(R (R Z7027 u44 44) u110 110),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4424,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1490,(R Z5054 u120 120),Z1490,Z1490⟩,⟨(R u113 Z2570 113),(R Z6218 u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3563,(R Z7183 u44 44),Z3563,Z3563⟩⟩,⟨⟨Z689,(R Z4567 u100 100),Z689,Z689⟩,⟨Z1809,(R (R (R Z5454 u87 87) u96 96) u100 100),Z1809,Z1809⟩,⟨(R u127 Z2846 127),Z6713,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3760,(R (R Z7361 u58 58) u122 122),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4006 u72 72) u96 96),(R (R Z7678 u44 44) u110 110),(R u65 Z115 65)⟩,⟨(R u84 Z1004 84),(R (R Z4753 u72 72) u87 87),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z2133 u106 106),(R Z5719 u96 96),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3185,Z6888,Z3185,Z3185⟩⟩,⟨⟨(R u15 Z320 15),Z4160,(R Z7789 u44 44),(R u15 Z320 15)⟩,⟨(R (R u26 Z1314 26) u58 58),(R Z4954 u87 87),(R (R u26 Z1314 26) u58 58),(R (R u26 Z1314 26) u58 58)⟩,⟨Z2362,(R Z5863 u120 120),Z2362,Z2362⟩,⟨Z3357,Z7047,Z3357,Z3357⟩⟩,⟨⟨Z579,Z4468,Z579,Z579⟩,⟨(R u26 Z1513 26),(R Z5127 u96 96),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2633 113),Z6442,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3617,(R Z7233 u44 44),Z3617,Z3617⟩⟩,⟨⟨(R Z720 u110 110),Z4600,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1892,(R Z5477 u87 87),Z1892,Z1892⟩,⟨(R u113 Z2952 113),(R Z6744 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3813,(R Z7448 u44 44),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4042 u72 72),(R Z7700 u44 44),(R Z164 u20 20)⟩,⟨(R Z1075 u87 87),(R (R (R Z4810 u72 72) u87 87) u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2218,(R (R Z5744 u96 96) u120 120),Z2218,Z2218⟩,⟨(R u63 Z3233 63),Z6960,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4322 u87 87),(R (R (R Z7814 u58 58) u110 110) u122 122),(R u1 Z426 1)⟩,⟨Z1389,Z4990,Z1389,Z1389⟩,⟨(R (R Z2475 u40 40) u44 44),Z5998,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3445,Z7105,Z3445,Z3445⟩⟩,⟨⟨Z607,Z4506,Z607,Z607⟩,⟨(R Z1627 u24 24),(R Z5153 u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u84 Z2688 84),Z6538,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3658,Z7255,Z3658,Z3658⟩⟩,⟨⟨(R u79 Z744 79),(R Z4640 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1929,(R (R Z5598 u96 96) u100 100),Z1929,Z1929⟩,⟨(R u127 Z3049 127),Z6808,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3864,(R (R Z7587 u58 58) u122 122),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R (R Z7596 u58 58) u122 122),(R u1 Z4 1)⟩,⟨(R u79 Z750 79),Z4676,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1934,(R Z5604 u96 96),Z1934,Z1934⟩,⟨(R u127 Z3061 127),Z6818,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4062 u87 87),(R (R Z7711 u58 58) u122 122),(R u84 Z181 84)⟩,⟨(R u86 Z1111 86),(R Z4836 u72 72),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2236,(R Z5749 u96 96),Z2236,Z2236⟩,⟨(R u63 Z3241 63),Z6973,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4328 u87 87) u96 96),(R Z7838 u110 110),(R u65 Z446 65)⟩,⟨(R u26 Z1395 26),(R Z5003 u96 96),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u104 Z2497 104),(R (R Z6027 u58 58) u122 122),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3458,Z7125,Z3458,Z3458⟩⟩,⟨⟨Z613,(R (R Z4514 u96 96) u100 100),Z613,Z613⟩,⟨Z1659,Z5161,Z1659,Z1659⟩,⟨(R u49 Z2719 49),(R (R Z6567 u58 58) u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3670,Z7262,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3923,(R (R Z7631 u58 58) u122 122),(R u65 Z32 65)⟩,⟨(R (R Z810 u72 72) u96 96),Z4708,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1989,(R (R Z5653 u96 96) u100 100),Z1989,Z1989⟩,⟨Z3117,(R Z6844 u110 110),Z3117,Z3117⟩⟩,⟨⟨(R u65 Z238 65),Z4100,Z7738,(R u65 Z238 65)⟩,⟨(R u26 Z1238 26),(R (R Z4866 u72 72) u100 100),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2300,(R Z5767 u100 100),Z2300,Z2300⟩,⟨Z3264,Z6998,Z3264,Z3264⟩⟩,⟨⟨Z486,(R Z4355 u87 87),Z486,Z486⟩,⟨Z1447,Z5027,Z1447,Z1447⟩,⟨(R u113 Z2537 113),Z6138,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3506,(R (R Z7162 u58 58) u122 122),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z656 79),(R Z4546 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1761 u100 100),(R (R Z5440 u87 87) u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u86 Z2788 86),(R (R (R Z6687 u44 44) u58 58) u122 122),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3722,Z7290,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3974 u72 72),Z7650,(R u65 Z66 65)⟩,⟨Z935,(R Z4739 u72 72),Z935,Z935⟩,⟨(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u120 120),Z5704,(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u120 120),(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u120 120)⟩,⟨(R u127 Z3151 127),(R (R Z6874 u44 44) u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u86 Z290 86),Z4142,(R (R (R Z7765 u58 58) u110 110) u122 122),(R u86 Z290 86)⟩,⟨(R u26 Z1290 26),(R Z4906 u87 87),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2351,Z5810,Z2351,Z2351⟩,⟨Z3318,(R Z7032 u110 110),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z543 79),Z4434,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1496,(R (R Z5092 u87 87) u100 100),Z1496,Z1496⟩,⟨Z2594,(R (R Z6290 u58 58) u122 122),Z2594,Z2594⟩,⟨Z3581,(R Z7197 u44 44),Z3581,Z3581⟩⟩,⟨⟨Z694,(R (R Z4578 u100 100) u120 120),Z694,Z694⟩,⟨(R Z1815 u100 100),(R (R Z5460 u87 87) u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2880 u40 40),(R Z6726 u44 44),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3765,(R (R Z7396 u58 58) u122 122),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4016 u72 72),(R Z7683 u110 110),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4764 u72 72),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u42 Z2145 42),(R Z5724 u96 96),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R Z3200 u58 58),Z6899,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z364,Z4176,Z7794,Z364⟩,⟨Z1355,(R Z4962 u87 87),Z1355,Z1355⟩,⟨(R u42 Z2367 42),(R Z5870 u120 120),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3380,(R (R Z7052 u58 58) u122 122),Z3380,Z3380⟩⟩,⟨⟨(R Z591 u44 44),Z4478,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1536,Z5137,Z1536,Z1536⟩,⟨Z2647,Z6458,Z2647,Z2647⟩,⟨Z3633,Z7238,Z3633,Z3633⟩⟩,⟨⟨(R u15 Z727 15),(R Z4610 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1899,(R Z5486 u87 87),Z1899,Z1899⟩,⟨(R Z2961 u122 122),Z6754,(R Z2961 u122 122),(R Z2961 u122 122)⟩,⟨Z3828,(R (R Z7467 u58 58) u122 122),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,Z7602,(R u65 Z20 65)⟩,⟨(R u15 Z760 15),(R Z4684 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1944,(R Z5608 u100 100),Z1944,Z1944⟩,⟨Z3071,(R Z6824 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z199 1),Z4076,(R Z7724 u44 44),(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R (R (R Z4849 u72 72) u96 96) u100 100),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z2241,(R Z5753 u100 100),Z2241,Z2241⟩,⟨(R u127 Z3248 127),Z6979,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4334 u87 87),(R (R Z7843 u44 44) u110 110),(R u65 Z452 65)⟩,⟨Z1401,(R (R Z5009 u96 96) u120 120),Z1401,Z1401⟩,⟨(R u49 Z2524 49),Z6054,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3464,Z7131,Z3464,Z3464⟩⟩,⟨⟨Z617,(R Z4520 u96 96),Z617,Z617⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5179,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2738 113),Z6594,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3683,Z7270,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3938,Z7637,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4716,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2004 104),(R Z5658 u96 96),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z3121 u122 122),Z6848,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z249,(R Z4110 u120 120),(R Z7744 u110 110),Z249⟩,⟨Z1247,(R Z4874 u72 72),Z1247,Z1247⟩,⟨Z2314,(R Z5779 u100 100),Z2314,Z2314⟩,⟨(R u63 Z3268 63),(R (R Z7008 u58 58) u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4361 u87 87),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1467,Z5034,Z1467,Z1467⟩,⟨(R u49 Z2542 49),Z6174,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3524,(R Z7168 u110 110),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z660 79),(R Z4550 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1770,(R Z5445 u87 87),Z1770,Z1770⟩,⟨(R u86 Z2798 86),(R (R (R Z6699 u58 58) u110 110) u122 122),(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3737,Z7321,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3980 u72 72),(R Z7656 u110 110),(R u65 Z71 65)⟩,⟨(R u84 Z952 84),(R Z4743 u72 72),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u42 Z2087 42),(R (R Z5709 u96 96) u100 100),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u127 Z3162 127),(R Z6878 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z300,(R Z4147 u96 96),Z7770,Z300⟩,⟨(R u26 Z1296 26),Z4912,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u42 Z2355 42),Z5816,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3325,Z7037,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z551 79),Z4452,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1501 26),(R (R Z5099 u87 87) u120 120),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2609 49),Z6310,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3594,Z7221,Z3594,Z3594⟩⟩,⟨⟨Z702,(R Z4584 u100 100),Z702,Z702⟩,⟨Z1834,(R (R Z5464 u87 87) u100 100),Z1834,Z1834⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6730 u58 58) u122 122),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3774,Z7426,Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z141,(R Z4028 u72 72),Z7688,Z141⟩,⟨Z1023,(R (R Z4801 u72 72) u87 87),Z1023,Z1023⟩,⟨(R (R (R u42 Z2162 42) u44 44) u58 58),(R Z5731 u96 96),(R (R (R u42 Z2162 42) u44 44) u58 58),(R (R (R u42 Z2162 42) u44 44) u58 58)⟩,⟨(R (R Z3224 u110 110) u122 122),Z6909,(R (R Z3224 u110 110) u122 122),(R (R Z3224 u110 110) u122 122)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4182,(R Z7804 u110 110),(R (R Z379 u24 24) u40 40)⟩,⟨Z1364,(R Z4980 u96 96),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5962,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3397,Z7071,Z3397,Z3397⟩⟩,⟨⟨Z600,Z4492,Z600,Z600⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5143 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2659,(R (R Z6490 u58 58) u122 122),Z2659,Z2659⟩,⟨Z3642,(R (R Z7247 u58 58) u122 122),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z732 15),Z4618,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1906,(R (R Z5500 u87 87) u120 120),Z1906,Z1906⟩,⟨(R u63 Z3024 63),Z6761,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3832,Z7567,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R (R Z7611 u58 58) u122 122),(R u65 Z24 65)⟩,⟨(R u15 Z764 15),Z4692,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z1953 104),(R Z5615 u100 100),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R Z3094 u44 44) u58 58),Z6829,(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4080 u96 96),(R Z7728 u110 110),(R u1 Z212 1)⟩,⟨(R u86 Z1122 86),(R (R Z4854 u72 72) u96 96),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2287,(R (R Z5758 u100 100) u120 120),Z2287,Z2287⟩,⟨(R u127 Z3253 127),Z6984,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u42 Z463 42),(R Z4339 u87 87),(R (R (R Z7847 u44 44) u58 58) u122 122),(R u42 Z463 42)⟩,⟨(R u26 Z1410 26),(R Z5015 u100 100),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2528 113),Z6090,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3489,(R (R Z7136 u58 58) u122 122),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z622 15),(R Z4532 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5187 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2750,Z6618,Z2750,Z2750⟩,⟨Z3708,(R (R Z7282 u58 58) u122 122),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3954,Z7641,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4724 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2010 104),(R Z5662 u96 96),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3125 63),Z6854,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z262,Z4115,(R Z7755 u110 110),Z262⟩,⟨Z1274,(R Z4893 u72 72),Z1274,Z1274⟩,⟨Z2341,(R (R Z5783 u100 100) u120 120),Z2341,Z2341⟩,⟨(R u63 Z3272 63),(R (R Z7015 u58 58) u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z512,(R Z4366 u87 87),Z512,Z512⟩,⟨Z1479,(R Z5051 u120 120),Z1479,Z1479⟩,⟨(R u49 Z2548 49),Z6198,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3542,Z7176,Z3542,Z3542⟩⟩,⟨⟨Z680,(R Z4558 u100 100),Z680,Z680⟩,⟨Z1789,(R (R Z5451 u87 87) u120 120),Z1789,Z1789⟩,⟨(R u63 Z2814 63),(R (R Z6707 u58 58) u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3756,Z7351,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4000 u72 72),(R Z7663 u110 110),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4748 u72 72) u120 120),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2125,(R (R (R Z5714 u96 96) u100 100) u120 120),Z2125,Z2125⟩,⟨(R u127 Z3166 127),(R (R Z6882 u58 58) u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4154,Z7784,(R u15 Z309 15)⟩,⟨(R u26 Z1305 26),(R Z4918 u120 120),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u42 Z2359 42),Z5837,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3351,Z7042,Z3351,Z3351⟩⟩,⟨⟨Z562,Z4462,Z562,Z562⟩,⟨(R u26 Z1507 26),Z5118,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2623 113),(R (R Z6347 u58 58) u122 122),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3614,Z7227,Z3614,Z3614⟩⟩,⟨⟨Z714,(R Z4588 u100 100),Z714,Z714⟩,⟨Z1873,(R (R (R Z5470 u87 87) u100 100) u120 120),Z1873,Z1873⟩,⟨(R u49 Z2927 49),Z6739,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3800,Z7441,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z154,(R Z4036 u72 72),Z7694,Z154⟩,⟨(R Z1048 u22 22),(R (R Z4805 u72 72) u87 87),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2214 u44 44),(R Z5741 u96 96),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R Z3228 u110 110) u122 122),(R (R Z6916 u58 58) u122 122),(R (R Z3228 u110 110) u122 122),(R (R Z3228 u110 110) u122 122)⟩⟩,⟨⟨(R u1 Z415 1),Z4188,(R Z7810 u44 44),(R u1 Z415 1)⟩,⟨Z1371,Z4987,Z1371,Z1371⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5986,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3434,Z7096,Z3434,Z3434⟩⟩,⟨⟨Z604,Z4500,Z604,Z604⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5147 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2672 u20 20),(R (R Z6530 u58 58) u122 122),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3651,(R Z7252 u44 44),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z741 15),Z4632,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1922,(R (R Z5506 u87 87) u120 120),Z1922,Z1922⟩,⟨(R u63 Z3035 63),Z6784,(R u63 Z3035 63),(R u63 Z3035 63)⟩,⟨Z3860,(R Z7584 u110 110),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3895 u72 72),(R (R Z7623 u44 44) u110 110),(R u65 Z28 65)⟩,⟨(R u15 Z768 15),(R Z4700 u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z1966 104),(R Z5640 u120 120),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3105,(R (R Z6838 u58 58) u122 122),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z227 65),Z4088,Z7733,(R u65 Z227 65)⟩,⟨(R Z1153 u24 24),(R (R Z4858 u72 72) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2292 u100 100) u106 106),(R Z5763 u100 100),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨(R u127 Z3259 127),Z6992,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4350 u87 87),(R (R (R Z7851 u58 58) u110 110) u122 122),(R u42 Z472 42)⟩,⟨(R u84 Z1429 84),(R Z5020 u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2532 113),Z6102,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3498,(R (R Z7144 u58 58) u122 122),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z645 79),(R Z4540 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1735,(R Z5191 u120 120),Z1735,Z1735⟩,⟨Z2767,(R (R Z6670 u58 58) u122 122),Z2767,Z2767⟩,⟨Z3716,(R (R (R Z7286 u44 44) u58 58) u122 122),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3963 u120 120),Z7646,(R u1 Z45 1)⟩,⟨(R u86 (R u84 Z902 84) 86),Z4732,(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨(R u104 Z2058 104),(R Z5671 u100 100),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u63 Z3136 63),(R Z6869 u44 44),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4130 u87 87),(R Z7761 u44 44),(R Z273 u22 22)⟩,⟨(R Z1285 u90 90),(R Z4900 u72 72),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2345 u110 110),(R (R Z5787 u100 100) u120 120),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3293 127),(R Z7028 u44 44),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4426 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1491,(R Z5055 u120 120),Z1491,Z1491⟩,⟨(R u113 Z2571 113),Z6222,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3566,(R (R Z7187 u58 58) u122 122),Z3566,Z3566⟩⟩,⟨⟨Z690,(R Z4568 u100 100),Z690,Z690⟩,⟨Z1810,(R (R Z5455 u87 87) u96 96),Z1810,Z1810⟩,⟨(R u127 Z2849 127),Z6714,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3761,(R (R Z7369 u58 58) u122 122),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4008 u72 72) u96 96),(R Z7679 u44 44),(R u65 Z116 65)⟩,⟨(R u84 Z1006 84),(R Z4756 u72 72),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2134 u106 106),(R Z5720 u96 96),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3186,Z6889,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z341 79),Z4168,(R (R (R Z7790 u44 44) u58 58) u122 122),(R u79 Z341 79)⟩,⟨Z1341,(R (R Z4955 u87 87) u96 96),Z1341,Z1341⟩,⟨Z2363,Z5865,Z2363,Z2363⟩,⟨Z3359,(R Z7048 u44 44),Z3359,Z3359⟩⟩,⟨⟨(R Z587 u44 44),(R Z4470 u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1516,(R Z5128 u100 100),Z1516,Z1516⟩,⟨(R u113 Z2634 113),(R (R Z6445 u58 58) u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3618,(R Z7234 u110 110),Z3618,Z3618⟩⟩,⟨⟨(R Z721 u110 110),Z4602,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1893,(R (R Z5478 u87 87) u120 120),Z1893,Z1893⟩,⟨(R u113 Z2953 113),Z6745,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3816,Z7450,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4044 u72 72),Z7702,(R Z165 u20 20)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R (R Z4811 u72 72) u87 87),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨Z2219,(R Z5745 u96 96),Z2219,Z2219⟩,⟨(R u63 Z3234 63),(R Z6967 u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4324 u87 87),(R (R Z7816 u58 58) u122 122),(R u65 Z434 65)⟩,⟨Z1390,(R Z4991 u96 96),Z1390,Z1390⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6014 u110 110),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3451,(R (R Z7106 u58 58) u122 122),Z3451,Z3451⟩⟩,⟨⟨Z609,Z4508,Z609,Z609⟩,⟨(R Z1628 u24 24),(R (R Z5154 u100 100) u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z6554 u110 110),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3661,(R (R Z7256 u58 58) u122 122),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z745 79),Z4644,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1930,(R Z5599 u96 96),Z1930,Z1930⟩,⟨(R u127 Z3050 127),Z6809,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3866,Z7588,Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3876,Z7599,(R u1 Z8 1)⟩,⟨(R u79 Z751 79),Z4678,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1941,(R (R Z5605 u96 96) u120 120),Z1941,Z1941⟩,⟨(R u127 Z3062 127),Z6819,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R Z4064 u87 87),Z7720,(R (R Z189 u72 72) u100 100)⟩,⟨(R u86 Z1112 86),(R (R Z4838 u72 72) u96 96),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2237,(R (R Z5750 u96 96) u120 120),Z2237,Z2237⟩,⟨(R u63 Z3242 63),Z6974,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4329 u87 87) u100 100),(R (R (R Z7839 u58 58) u110 110) u122 122),(R u65 Z447 65)⟩,⟨(R u26 Z1397 26),(R Z5004 u96 96),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u104 Z2498 104),Z6030,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3460,(R (R Z7127 u58 58) u122 122),Z3460,Z3460⟩⟩,⟨⟨Z614,(R (R Z4515 u96 96) u100 100),Z614,Z614⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5162 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2727 113),Z6570,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3675,(R (R Z7264 u58 58) u122 122),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3931 u96 96),(R (R Z7632 u58 58) u122 122),(R u65 Z34 65)⟩,⟨Z811,(R Z4710 u120 120),Z811,Z811⟩,⟨(R Z1998 u40 40),(R Z5654 u96 96),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z3118 u122 122),Z6845,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u65 Z239 65),Z4102,Z7739,(R u65 Z239 65)⟩,⟨(R u26 Z1239 26),(R (R Z4867 u72 72) u100 100),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2303,(R Z5775 u100 100),Z2303,Z2303⟩,⟨(R u63 Z3265 63),Z6999,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z496,(R Z4356 u87 87),Z496,Z496⟩,⟨Z1452,Z5028,Z1452,Z1452⟩,⟨(R u113 Z2538 113),(R Z6154 u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3517,(R (R Z7163 u44 44) u110 110),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z657 79),(R Z4547 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5441 u87 87),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u86 Z2789 86),(R Z6690 u110 110),(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3724,(R (R Z7291 u58 58) u122 122),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3975 u72 72),(R (R Z7651 u58 58) u122 122),(R u65 Z68 65)⟩,⟨(R Z940 u20 20),(R (R Z4740 u72 72) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u120 120),(R Z5706 u120 120),(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u120 120)⟩,⟨(R u127 Z3152 127),(R Z6875 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z291,Z4144,Z7766,Z291⟩,⟨(R u26 Z1291 26),Z4908,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2352,Z5812,Z2352,Z2352⟩,⟨Z3319,(R (R (R Z7033 u58 58) u110 110) u122 122),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z544 79),Z4436,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1497,(R Z5093 u87 87),Z1497,Z1497⟩,⟨(R u49 Z2597 49),(R (R Z6291 u58 58) u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3589,(R (R Z7201 u58 58) u122 122),Z3589,Z3589⟩⟩,⟨⟨Z695,(R (R Z4579 u100 100) u120 120),Z695,Z695⟩,⟨Z1821,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1821,Z1821⟩,⟨(R Z2881 u24 24),(R Z6727 u110 110),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3767,Z7412,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4018 u72 72),(R (R (R Z7684 u58 58) u110 110) u122 122),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z4765 u72 72) u120 120),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u42 Z2154 42),(R Z5726 u96 96),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3201,(R (R Z6900 u58 58) u122 122),Z3201,Z3201⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4178 u120 120),(R (R Z7795 u58 58) u122 122),(R (R Z376 u24 24) u40 40)⟩,⟨Z1356,(R (R Z4963 u87 87) u120 120),Z1356,Z1356⟩,⟨Z2368,(R Z5872 u120 120),Z2368,Z2368⟩,⟨Z3392,Z7057,Z3392,Z3392⟩⟩,⟨⟨Z593,Z4480,Z593,Z593⟩,⟨(R u86 Z1546 86),(R (R Z5138 u96 96) u100 100),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2652,Z6462,Z2652,Z2652⟩,⟨Z3635,Z7239,Z3635,Z3635⟩⟩,⟨⟨(R u15 Z728 15),(R Z4612 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1900,(R Z5487 u87 87),Z1900,Z1900⟩,⟨Z3018,Z6755,Z3018,Z3018⟩,⟨Z3829,(R (R (R Z7482 u44 44) u58 58) u122 122),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R (R Z7604 u58 58) u122 122),(R u65 Z21 65)⟩,⟨(R u15 Z761 15),Z4686,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1945 u40 40),(R Z5611 u100 100),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z3080,(R Z6825 u110 110),Z3080,Z3080⟩⟩,⟨⟨(R u1 Z200 1),(R Z4077 u96 96),(R Z7725 u44 44),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z4850 u72 72) u96 96),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2274,(R Z5755 u100 100),Z2274,Z2274⟩,⟨(R u127 Z3249 127),Z6980,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z455,(R Z4336 u87 87),(R (R Z7844 u44 44) u110 110),Z455⟩,⟨Z1404,(R Z5010 u96 96),Z1404,Z1404⟩,⟨(R u113 Z2525 113),Z6062,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3465,(R Z7133 u110 110),Z3465,Z3465⟩⟩,⟨⟨Z618,(R Z4522 u96 96),Z618,Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5183,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2743 113),(R (R Z6598 u58 58) u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3684,(R (R Z7271 u58 58) u122 122),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3939,(R Z7638 u44 44),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4718,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2006 104),(R Z5659 u96 96),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3122,Z6850,Z3122,Z3122⟩⟩,⟨⟨Z251,(R Z4112 u120 120),Z7745,Z251⟩,⟨Z1254,(R Z4881 u72 72),Z1254,Z1254⟩,⟨Z2318,(R (R Z5780 u100 100) u120 120),Z2318,Z2318⟩,⟨(R u63 Z3269 63),(R Z7011 u44 44),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4362 u87 87),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1470,(R Z5044 u120 120),Z1470,Z1470⟩,⟨(R u49 Z2544 49),Z6186,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3525,(R (R (R Z7169 u58 58) u110 110) u122 122),Z3525,Z3525⟩⟩,⟨⟨Z669,(R Z4551 u96 96),Z669,Z669⟩,⟨Z1786,(R Z5446 u87 87),Z1786,Z1786⟩,⟨(R u86 Z2799 86),Z6702,(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3738,Z7332,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z87,(R (R Z3990 u72 72) u87 87),Z7657,Z87⟩,⟨(R Z969 u87 87),(R Z4745 u72 72),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u42 Z2089 42),(R (R Z5711 u96 96) u100 100),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u127 Z3163 127),(R Z6879 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4148 u96 96),Z7773,(R u15 Z302 15)⟩,⟨(R u26 Z1299 26),Z4915,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2356,Z5830,Z2356,Z2356⟩,⟨Z3326,Z7038,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z555 79),Z4456,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1503,(R Z5100 u87 87),Z1503,Z1503⟩,⟨(R u49 Z2610 49),(R Z6330 u44 44),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3595,(R Z7222 u44 44),Z3595,Z3595⟩⟩,⟨⟨Z703,(R Z4585 u100 100),Z703,Z703⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5465 u87 87) u100 100),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6731,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3793,(R Z7430 u110 110),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z146,(R Z4030 u72 72),Z7689,Z146⟩,⟨Z1037,(R (R (R Z4802 u72 72) u87 87) u96 96),Z1037,Z1037⟩,⟨Z2189,(R Z5738 u96 96),Z2189,Z2189⟩,⟨(R Z3225 u122 122),(R Z6912 u44 44),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z406,Z4183,(R (R Z7807 u58 58) u122 122),Z406⟩,⟨Z1366,(R Z4981 u100 100),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5970,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3399,Z7074,Z3399,Z3399⟩⟩,⟨⟨Z601,Z4494,Z601,Z601⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5144 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2664,(R (R Z6491 u58 58) u122 122),Z2664,Z2664⟩,⟨Z3644,Z7248,Z3644,Z3644⟩⟩,⟨⟨(R u15 Z734 15),Z4620,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1911,(R (R Z5503 u87 87) u120 120),Z1911,Z1911⟩,⟨(R u63 Z3025 63),(R (R Z6763 u58 58) u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3854,(R Z7573 u44 44),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R Z7618 u44 44),(R u65 Z25 65)⟩,⟨(R u15 Z765 15),Z4694,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z1954 104),(R Z5616 u100 100),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z3095 u44 44) u58 58),Z6830,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4082 u100 100),(R (R (R Z7729 u58 58) u110 110) u122 122),(R u1 Z213 1)⟩,⟨(R u86 Z1127 86),(R (R Z4855 u72 72) u96 96),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z5759 u100 100),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u127 Z3254 127),(R Z6988 u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4340 u87 87),(R (R (R Z7848 u44 44) u58 58) u122 122),(R u26 Z465 26)⟩,⟨Z1413,(R Z5017 u100 100),Z1413,Z1413⟩,⟨(R u113 Z2529 113),Z6094,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3491,Z7139,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z630 15),(R Z4534 u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1712,Z5188,Z1712,Z1712⟩,⟨Z2753,Z6622,Z2753,Z2753⟩,⟨Z3710,(R (R Z7283 u44 44) u110 110),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3955,(R (R Z7642 u58 58) u122 122),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4726 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2013 104),(R Z5663 u100 100),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z3126 63),(R (R Z6855 u58 58) u122 122),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z270 u22 22),Z4116,(R (R Z7758 u58 58) u122 122),(R Z270 u22 22)⟩,⟨Z1277,(R Z4894 u72 72),Z1277,Z1277⟩,⟨(R Z2342 u110 110),(R Z5784 u100 100),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3273 63),(R Z7023 u110 110),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4368 u87 87),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1480,Z5052,Z1480,Z1480⟩,⟨(R u49 Z2551 49),Z6202,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3543,Z7177,Z3543,Z3543⟩⟩,⟨⟨Z682,(R Z4560 u100 100),Z682,Z682⟩,⟨Z1791,(R Z5452 u87 87),Z1791,Z1791⟩,⟨(R u63 Z2815 63),(R (R Z6710 u58 58) u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3758,(R (R Z7352 u58 58) u122 122),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4002 u72 72),(R (R Z7666 u58 58) u122 122),(R u1 Z102 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4749 u72 72),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2130 u106 106),(R (R Z5715 u96 96) u100 100),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3175,(R (R Z6883 u58 58) u122 122),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z314 15),Z4156,(R (R Z7787 u44 44) u110 110),(R u15 Z314 15)⟩,⟨(R (R u26 Z1311 26) u58 58),Z4919,(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨(R u42 Z2360 42),(R Z5860 u120 120),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3352,Z7043,Z3352,Z3352⟩⟩,⟨⟨Z565,Z4464,Z565,Z565⟩,⟨Z1510,Z5123,Z1510,Z1510⟩,⟨(R u113 Z2624 113),Z6418,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3615,Z7228,Z3615,Z3615⟩⟩,⟨⟨Z718,Z4590,Z718,Z718⟩,⟨Z1885,(R (R Z5471 u87 87) u100 100),Z1885,Z1885⟩,⟨(R u49 Z2930 49),Z6742,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3810,(R (R Z7443 u58 58) u122 122),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4038 u72 72) u120 120),Z7695,Z159⟩,⟨(R u86 Z1057 86),(R (R Z4807 u72 72) u87 87),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2215,(R Z5742 u96 96),Z2215,Z2215⟩,⟨(R (R Z3229 u110 110) u122 122),Z6921,(R (R Z3229 u110 110) u122 122),(R (R Z3229 u110 110) u122 122)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4318 u87 87),(R (R (R Z7811 u44 44) u58 58) u122 122),(R u1 Z423 1)⟩,⟨Z1382,(R Z4988 u120 120),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5990,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3436,(R Z7102 u44 44),Z3436,Z3436⟩⟩,⟨⟨Z605,(R Z4502 u120 120),Z605,Z605⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5148 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2673 u20 20),(R (R Z6531 u58 58) u122 122),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3652,(R Z7253 u110 110),Z3652,Z3652⟩⟩,⟨⟨(R u79 Z742 79),Z4634,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1923,(R (R Z5507 u87 87) u120 120),Z1923,Z1923⟩,⟨(R u63 Z3037 63),Z6790,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3861,Z7585,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3898,(R (R (R Z7626 u44 44) u58 58) u122 122),(R u65 Z29 65)⟩,⟨(R u79 Z785 79),Z4702,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1969,Z5648,Z1969,Z1969⟩,⟨Z3107,Z6840,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z232 65),Z4090,Z7735,(R u65 Z232 65)⟩,⟨(R Z1154 u24 24),(R (R Z4859 u72 72) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2293 u100 100),(R Z5764 u100 100),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R u127 Z3260 127),Z6993,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u42 Z474 42),(R Z4352 u87 87),(R (R Z7852 u58 58) u122 122),(R u42 Z474 42)⟩,⟨Z1430,Z5023,Z1430,Z1430⟩,⟨(R u113 Z2533 113),Z6118,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3500,Z7150,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4542 u96 96) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1757,Z5192,Z1757,Z1757⟩,⟨(R Z2776 u22 22),(R (R Z6671 u58 58) u122 122),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3718,(R Z7287 u110 110),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3966,(R Z7647 u44 44),(R u65 Z62 65)⟩,⟨(R u86 (R u84 Z903 84) 86),(R Z4733 u72 72),(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨(R u104 (R (R Z2078 u72 72) u100 100) 104),Z5679,(R u104 (R (R Z2078 u72 72) u100 100) 104),(R u104 (R (R Z2078 u72 72) u100 100) 104)⟩,⟨(R u63 Z3137 63),(R Z6870 u110 110),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4132 u87 87),(R (R (R Z7762 u44 44) u58 58) u122 122),(R u86 Z281 86)⟩,⟨(R Z1286 u90 90),(R (R Z4901 u72 72) u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2347,(R Z5788 u100 100),Z2347,Z2347⟩,⟨(R u127 Z3296 127),(R Z7029 u44 44),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4428 u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1492,Z5056,Z1492,Z1492⟩,⟨(R u113 Z2573 113),Z6226,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3572,Z7190,Z3572,Z3572⟩⟩,⟨⟨Z691,(R Z4570 u100 100),Z691,Z691⟩,⟨(R Z1812 u100 100),(R (R Z5456 u87 87) u96 96),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2855 u87 87) u120 120),Z6719,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3762,(R (R Z7387 u58 58) u122 122),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4010 u72 72) u100 100),(R Z7680 u44 44),(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R (R Z4757 u72 72) u96 96),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z2135,(R Z5721 u96 96),Z2135,Z2135⟩,⟨Z3197,Z6891,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z344 79),Z4170,(R Z7791 u110 110),(R u79 Z344 79)⟩,⟨Z1343,(R (R Z4956 u87 87) u100 100),Z1343,Z1343⟩,⟨Z2364,(R Z5866 u120 120),Z2364,Z2364⟩,⟨Z3372,(R Z7049 u110 110),Z3372,Z3372⟩⟩,⟨⟨(R Z588 u44 44),(R Z4472 u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u26 Z1519 26),Z5129,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2635 113),(R (R Z6446 u58 58) u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3619,Z7235,Z3619,Z3619⟩⟩,⟨⟨(R Z722 u110 110),Z4604,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1894,(R Z5479 u87 87),Z1894,Z1894⟩,⟨(R u113 Z2955 113),(R (R Z6747 u58 58) u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3817,(R (R Z7452 u58 58) u122 122),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4046 u72 72),(R (R Z7704 u58 58) u122 122),(R Z166 u20 20)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z4812 u72 72) u87 87),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2223,(R Z5746 u96 96),Z2223,Z2223⟩,⟨(R u63 Z3235 63),(R (R Z6970 u58 58) u122 122),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4325 u87 87) u96 96),(R Z7834 u44 44),(R u65 Z437 65)⟩,⟨Z1392,Z5000,Z1392,Z1392⟩,⟨(R Z2477 u44 44),Z6018,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3452,Z7107,Z3452,Z3452⟩⟩,⟨⟨Z610,Z4510,Z610,Z610⟩,⟨Z1629,(R Z5155 u100 100),Z1629,Z1629⟩,⟨(R u49 Z2705 49),Z6558,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3663,Z7259,Z3663,Z3663⟩⟩,⟨⟨(R u79 Z747 79),Z4646,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1931,(R Z5600 u96 96),Z1931,Z1931⟩,⟨(R u127 Z3051 127),(R Z6814 u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3868,(R Z7592 u44 44),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R Z7600 u44 44),(R u1 Z18 1)⟩,⟨(R u79 Z757 79),Z4680,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1942,(R Z5606 u96 96),Z1942,Z1942⟩,⟨(R u127 Z3063 127),Z6820,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z194,Z4070,(R (R Z7722 u58 58) u122 122),Z194⟩,⟨(R u88 (R u86 Z1113 86) 88),(R Z4847 u72 72),(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,⟨Z2238,(R (R Z5751 u96 96) u120 120),Z2238,Z2238⟩,⟨(R u63 Z3244 63),(R Z6977 u44 44),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4331 u87 87) u100 100),(R (R Z7841 u58 58) u122 122),(R u65 Z449 65)⟩,⟨(R u26 Z1398 26),(R Z5006 u96 96),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2503 u110 110),Z6034,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3462,Z7128,Z3462,Z3462⟩⟩,⟨⟨Z615,(R (R Z4516 u96 96) u100 100),Z615,Z615⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5163,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2731 113),(R Z6586 u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3680,(R Z7267 u44 44),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z35,(R Z3934 u100 100),Z7633,Z35⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4712 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2001 u40 40),(R Z5655 u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3119 u122 122),Z6846,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z244,Z4104,(R (R Z7740 u58 58) u122 122),Z244⟩,⟨(R u26 Z1242 26),(R Z4870 u72 72),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2304,(R (R Z5776 u100 100) u120 120),Z2304,Z2304⟩,⟨(R u63 Z3266 63),(R (R Z7000 u58 58) u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z4358 u87 87) u120 120),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1464,Z5032,Z1464,Z1464⟩,⟨(R u113 Z2540 113),Z6162,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3519,(R (R (R Z7166 u44 44) u58 58) u122 122),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z658 79),(R Z4548 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1763 u106 106),(R (R Z5443 u87 87) u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2796,(R (R (R Z6697 u58 58) u110 110) u122 122),Z2796,Z2796⟩,⟨Z3733,(R (R Z7292 u58 58) u122 122),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3976 u72 72),Z7654,(R u65 Z69 65)⟩,⟨(R Z941 u20 20),(R (R Z4741 u72 72) u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2083,Z5707,Z2083,Z2083⟩,⟨(R u127 Z3153 127),(R Z6876 u44 44),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4145 u96 96),(R (R Z7767 u58 58) u122 122),(R u86 Z293 86)⟩,⟨(R u26 Z1293 26),(R Z4910 u96 96),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u42 Z2353 42),(R Z5814 u120 120),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3320,Z7034,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z545 79),Z4440,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1499,(R Z5094 u87 87),Z1499,Z1499⟩,⟨(R u49 Z2598 49),Z6298,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3591,Z7216,Z3591,Z3591⟩⟩,⟨⟨Z696,(R (R Z4580 u100 100) u120 120),Z696,Z696⟩,⟨Z1822,(R (R Z5462 u87 87) u96 96),Z1822,Z1822⟩,⟨(R (R Z2882 u24 24) u40 40),Z6728,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3769,(R (R Z7422 u58 58) u122 122),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4020 u72 72),(R (R Z7686 u58 58) u122 122),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4766 u72 72),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R (R (R u42 Z2157 42) u44 44) u58 58),(R (R Z5729 u96 96) u120 120),(R (R (R u42 Z2157 42) u44 44) u58 58),(R (R (R u42 Z2157 42) u44 44) u58 58)⟩,⟨(R Z3202 u58 58),Z6905,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4180 u120 120),(R (R Z7796 u58 58) u122 122),(R (R Z377 u24 24) u40 40)⟩,⟨Z1361,(R Z4964 u87 87),Z1361,Z1361⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5915,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3394,(R (R Z7067 u58 58) u122 122),Z3394,Z3394⟩⟩,⟨⟨Z594,Z4482,Z594,Z594⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5139 u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2653,(R Z6478 u110 110),Z2653,Z2653⟩,⟨Z3639,(R Z7243 u44 44),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z730 15),Z4614,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1901,(R (R Z5496 u87 87) u120 120),Z1901,Z1901⟩,⟨(R u63 Z3019 63),(R Z6759 u44 44),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3830,(R (R (R Z7485 u58 58) u110 110) u122 122),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,Z7606,(R u65 Z22 65)⟩,⟨(R u15 Z762 15),Z4688,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1950 u40 40),(R Z5613 u100 100),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z3092 u44 44) u58 58),Z6826,(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4078 u96 96),(R (R (R Z7726 u44 44) u58 58) u122 122),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z4851 u72 72) u96 96),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2275,(R Z5756 u100 100),Z2275,Z2275⟩,⟨(R u127 Z3250 127),(R (R Z6981 u58 58) u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z459,(R Z4337 u87 87),(R (R (R (R Z7845 u44 44) u58 58) u110 110) u122 122),Z459⟩,⟨(R u26 Z1406 26),(R Z5011 u96 96),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2526 113),Z6066,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3467,Z7134,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z619 15),(R Z4524 u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5184 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2744 113),(R (R Z6599 u58 58) u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3686,(R Z7278 u44 44),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3943,(R Z7639 u110 110),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4720,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z2007 104),(R (R Z5660 u96 96) u120 120),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z3123 u122 122),(R Z6851 u44 44),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z258,Z4113,Z7746,Z258⟩,⟨Z1261,(R (R Z4891 u72 72) u120 120),Z1261,Z1261⟩,⟨Z2319,(R Z5781 u100 100),Z2319,Z2319⟩,⟨(R u63 Z3270 63),(R Z7012 u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4363 u87 87),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1471,Z5047,Z1471,Z1471⟩,⟨(R u49 Z2545 49),Z6190,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3536,(R (R Z7171 u58 58) u122 122),Z3536,Z3536⟩⟩,⟨⟨Z671,(R Z4552 u96 96),Z671,Z671⟩,⟨Z1787,(R Z5448 u87 87),Z1787,Z1787⟩,⟨(R Z2800 u120 120),(R (R Z6705 u58 58) u122 122),(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3739,(R (R Z7342 u58 58) u122 122),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3992 u72 72) u87 87),(R (R Z7659 u58 58) u122 122),(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z4746 u72 72),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z2099,(R (R Z5712 u96 96) u100 100),Z2099,Z2099⟩,⟨(R u127 Z3164 127),(R (R (R Z6880 u58 58) u110 110) u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4150 u100 100),(R Z7782 u44 44),(R u15 Z305 15)⟩,⟨(R u26 Z1300 26),Z4916,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2357,(R Z5835 u120 120),Z2357,Z2357⟩,⟨Z3327,Z7040,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z556 79),(R Z4458 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1504,(R Z5101 u87 87),Z1504,Z1504⟩,⟨(R u113 Z2621 113),Z6338,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3596,(R Z7223 u110 110),Z3596,Z3596⟩⟩,⟨⟨Z708,(R Z4586 u100 100),Z708,Z708⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z5467 u87 87) u100 100),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2912,Z6737,Z2912,Z2912⟩,⟨Z3794,(R (R Z7433 u58 58) u122 122),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z148,(R Z4032 u72 72),(R Z7692 u44 44),Z148⟩,⟨Z1038,(R (R (R Z4803 u72 72) u87 87) u100 100),Z1038,Z1038⟩,⟨Z2209,(R Z5739 u96 96),Z2209,Z2209⟩,⟨(R (R Z3226 u110 110) u122 122),(R Z6913 u110 110),(R (R Z3226 u110 110) u122 122),(R (R Z3226 u110 110) u122 122)⟩⟩,⟨⟨(R u1 Z408 1),Z4184,(R (R Z7808 u44 44) u110 110),(R u1 Z408 1)⟩,⟨Z1369,Z4982,Z1369,Z1369⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5978,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3432,(R Z7078 u110 110),Z3432,Z3432⟩⟩,⟨⟨Z602,Z4496,Z602,Z602⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5145 u96 96) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2670 u20 20),(R Z6514 u44 44),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3645,Z7249,Z3645,Z3645⟩⟩,⟨⟨(R u15 Z735 15),Z4628,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1912,(R Z5504 u87 87),Z1912,Z1912⟩,⟨(R u63 Z3030 63),Z6782,(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3858,(R (R Z7577 u58 58) u122 122),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,Z7620,(R u65 Z26 65)⟩,⟨(R u15 Z766 15),Z4696,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z1962 104),(R Z5622 u120 120),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z3096 u44 44),(R Z6834 u44 44),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4084 u100 100),(R (R Z7731 u58 58) u122 122),(R u65 Z221 65)⟩,⟨Z1141,(R (R (R Z4856 u72 72) u96 96) u120 120),Z1141,Z1141⟩,⟨(R (R Z2290 u100 100) u106 106),(R Z5760 u100 100),(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨(R u127 Z3256 127),Z6990,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u42 Z466 42),(R Z4346 u87 87),(R Z7849 u110 110),(R u42 Z466 42)⟩,⟨(R Z1419 u20 20),(R (R Z5018 u100 100) u120 120),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u113 Z2530 113),(R (R Z6098 u58 58) u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3495,(R Z7141 u110 110),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z634 15),(R Z4536 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u42 Z1723 42),Z5189,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2755,(R (R Z6626 u58 58) u122 122),Z2755,Z2755⟩,⟨Z3712,(R Z7284 u44 44),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3958,Z7643,(R u1 Z43 1)⟩,⟨Z864,(R Z4728 u120 120),Z864,Z864⟩,⟨Z2022,(R Z5668 u100 100),Z2022,Z2022⟩,⟨(R u63 Z3127 63),(R Z6858 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z271 u22 22),Z4118,(R (R Z7759 u44 44) u110 110),(R Z271 u22 22)⟩,⟨(R Z1282 u90 90),(R Z4896 u72 72),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2343 u110 110),(R Z5785 u100 100),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3274 63),(R (R Z7026 u58 58) u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4422,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1483,Z5053,Z1483,Z1483⟩,⟨(R u113 Z2568 113),Z6210,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3555,Z7179,Z3555,Z3555⟩⟩,⟨⟨Z688,(R Z4565 u100 100),Z688,Z688⟩,⟨Z1808,(R Z5453 u87 87),Z1808,Z1808⟩,⟨(R u63 Z2826 63),(R (R Z6711 u58 58) u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3759,(R Z7357 u44 44),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4004 u72 72),(R (R Z7677 u58 58) u122 122),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4750 u72 72),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2131 u106 106),(R (R Z5716 u96 96) u100 100),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3177,Z6884,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z317 15),Z4158,(R Z7788 u44 44),(R u15 Z317 15)⟩,⟨(R (R u26 Z1312 26) u58 58),Z4920,(R (R u26 Z1312 26) u58 58),(R (R u26 Z1312 26) u58 58)⟩,⟨(R u42 Z2361 42),(R Z5861 u120 120),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3353,Z7044,Z3353,Z3353⟩⟩,⟨⟨Z567,Z4466,Z567,Z567⟩,⟨(R u26 Z1512 26),Z5126,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2632 113),(R Z6434 u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3616,Z7229,Z3616,Z3616⟩⟩,⟨⟨(R Z719 u110 110),Z4592,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1886,(R (R Z5472 u87 87) u100 100),Z1886,Z1886⟩,⟨(R u49 Z2932 49),(R Z6743 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3811,Z7444,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4040 u72 72) u120 120),(R (R Z7696 u58 58) u122 122),(R Z162 u20 20)⟩,⟨(R u86 Z1058 86),(R (R Z4809 u72 72) u87 87),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2217,(R Z5743 u96 96),Z2217,Z2217⟩,⟨(R u63 Z3232 63),(R (R Z6945 u58 58) u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4320 u87 87),(R Z7813 u110 110),(R u1 Z424 1)⟩,⟨Z1388,Z4989,Z1388,Z1388⟩,⟨Z2454,Z5994,Z2454,Z2454⟩,⟨Z3437,(R Z7103 u110 110),Z3437,Z3437⟩⟩,⟨⟨Z606,(R Z4504 u120 120),Z606,Z606⟩,⟨Z1619,(R Z5152 u100 100),Z1619,Z1619⟩,⟨(R u84 Z2682 84),Z6534,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3653,Z7254,Z3653,Z3653⟩⟩,⟨⟨(R u79 Z743 79),(R Z4638 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1924,(R Z5508 u87 87),Z1924,Z1924⟩,⟨(R u127 Z3045 127),Z6807,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3863,Z7586,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3903,(R Z7627 u110 110),(R u65 Z30 65)⟩,⟨(R u79 Z788 79),Z4704,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1975 u110 110),(R Z5650 u120 120),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3114,Z6842,Z3114,Z3114⟩⟩,⟨⟨(R u65 Z233 65),Z4092,(R Z7736 u44 44),(R u65 Z233 65)⟩,⟨Z1235,(R (R Z4864 u72 72) u100 100),Z1235,Z1235⟩,⟨(R (R Z2294 u100 100) u106 106),(R (R Z5765 u100 100) u120 120),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨(R u127 Z3261 127),(R Z6996 u44 44),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u42 (R u26 Z475 26) 42),(R Z4353 u87 87),(R u42 (R u26 Z475 26) 42),(R u42 (R u26 Z475 26) 42)⟩,⟨(R u84 Z1440 84),Z5025,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2534 113),Z6122,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3501,(R (R Z7151 u58 58) u122 122),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4544 u96 96) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5432 u87 87) u96 96),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R Z2778 u22 22),(R (R Z6674 u44 44) u110 110),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3719,(R Z7288 u110 110),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3967,(R Z7648 u110 110),(R u65 Z63 65)⟩,⟨Z917,(R (R Z4736 u72 72) u87 87),Z917,Z917⟩,⟨(R (R u104 (R (R Z2079 u72 72) u100 100) 104) u120 120),Z5686,(R (R u104 (R (R Z2079 u72 72) u100 100) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u100 100) 104) u120 120)⟩,⟨(R u63 Z3139 63),Z6871,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z282,Z4138,(R Z7763 u110 110),Z282⟩,⟨Z1287,(R (R Z4902 u72 72) u120 120),Z1287,Z1287⟩,⟨(R u42 Z2349 42),Z5802,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R (R Z7030 u44 44) u58 58) u122 122),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4430 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1494,(R Z5090 u87 87),Z1494,Z1494⟩,⟨(R u113 Z2577 113),(R (R Z6230 u58 58) u122 122),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3575,Z7191,Z3575,Z3575⟩⟩,⟨⟨Z692,(R Z4572 u100 100),Z692,Z692⟩,⟨(R Z1813 u100 100),(R (R Z5458 u87 87) u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2860,Z6721,Z2860,Z2860⟩,⟨Z3763,(R Z7390 u44 44),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4012 u72 72) u100 100),(R (R (R Z7681 u44 44) u58 58) u122 122),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R (R Z4758 u72 72) u100 100),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u42 Z2141 42),(R (R Z5722 u96 96) u120 120),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R Z3198 u58 58),Z6893,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4172,(R Z7792 u110 110),(R (R Z349 u72 72) u87 87)⟩,⟨Z1349,(R Z4957 u87 87),Z1349,Z1349⟩,⟨(R u42 Z2365 42),(R Z5867 u120 120),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3375,Z7050,Z3375,Z3375⟩⟩,⟨⟨(R Z589 u44 44),(R Z4474 u100 100),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u86 Z1534 86),Z5134,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2636 113),(R (R Z6447 u58 58) u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3620,Z7236,Z3620,Z3620⟩⟩,⟨⟨(R Z723 u110 110),Z4606,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1896,(R Z5480 u87 87),Z1896,Z1896⟩,⟨(R u113 Z2956 113),Z6752,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3826,Z7458,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4048 u72 72),(R Z7708 u110 110),(R Z167 u20 20)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4827 u72 72) u96 96),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2224,(R (R Z5747 u96 96) u120 120),Z2224,Z2224⟩,⟨(R u63 Z3237 63),Z6971,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4326 u87 87) u96 96),(R (R (R Z7836 u44 44) u58 58) u122 122),(R u65 Z440 65)⟩,⟨Z1393,Z5001,Z1393,Z1393⟩,⟨(R Z2478 u40 40),Z6022,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3455,(R Z7114 u110 110),Z3455,Z3455⟩⟩,⟨⟨Z611,Z4512,Z611,Z611⟩,⟨(R Z1630 u24 24),(R Z5156 u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2706 49),Z6562,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3665,(R Z7260 u44 44),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z748 79),Z4648,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1932,(R Z5602 u96 96),Z1932,Z1932⟩,⟨(R u127 Z3056 127),Z6815,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3873,(R Z7593 u110 110),Z3873,Z3873⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34438 ok34438)
