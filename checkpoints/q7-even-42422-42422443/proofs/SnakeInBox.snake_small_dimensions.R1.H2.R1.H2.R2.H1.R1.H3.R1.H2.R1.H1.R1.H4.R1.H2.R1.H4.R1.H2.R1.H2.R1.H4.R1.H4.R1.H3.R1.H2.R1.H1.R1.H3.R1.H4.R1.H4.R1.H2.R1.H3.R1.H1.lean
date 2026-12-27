import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
private def s37243 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 57349) (lf 57349)) (node (lf 1237135) (lf 1099000913752653832) (lf 1237135) (lf 1237135)) (node (lf 63227757764691) (lf 8117369107938839773192) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712114419) (lf 8707773023381373927466) (lf 16712114419) (lf 16712114419))) (node (node (lf 11476770955) (lf 102264245534736) (lf 11476770955) (lf 11476770955)) (node (lf 129754989936780) (lf 1004423674323501094) (lf 129754989936780) (lf 129754989936780)) (node (lf 138003542139091) (lf 828739301008605196) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732084845) (lf 936852088531943474) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10134659219) (lf 1116988373152940072) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 1004418177973239864) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 893029) (lf 8707628896098669903892) (lf 893029) (lf 893029)) (node (lf 3195139) (lf 8560199080687033729084) (lf 3195139) (lf 3195139))) (node (node (lf 12416458905) (lf 117660227125306) (lf 12416458905) (lf 12416458905)) (node (lf 12027736546106405347334) (lf 1099008064269221996) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1957999) (lf 828753594659766310) (lf 1957999) (lf 1957999)) (lf 3350935))) (node (node (node (lf 106501) (lf 3375485) (lf 106501) (lf 106501)) (node (lf 88521156264080) (lf 909832137485139980) (lf 88521156264080) (lf 88521156264080)) (node (lf 8929188018558074372242) (lf 7748479262460251439112) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130803) (lf 990889780730806320) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731940491) (lf 83567715876888) (lf 9731940491) (lf 9731940491)) (node (lf 62125695688745) (lf 1062954526829281322) (lf 62125695688745) (lf 62125695688745)) (node (lf 761947) (lf 7453313345080875483148) (lf 761947) (lf 761947)) (node (lf 141304224719085) (lf 9002920932959310135346) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10182981044251920580612) (lf 14227767336) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 136351858475160) (lf 1062954528037240892) (lf 136351858475160) (lf 136351858475160)) (node (lf 16040911015) (lf 936846588960456724) (lf 16040911015) (lf 16040911015)) (node (lf 3457297) (lf 936859786455629894) (lf 3457297) (lf 3457297))) (node (node (lf 14698111115) (lf 136353267253326) (lf 14698111115) (lf 14698111115)) (node (lf 1663051) (lf 9002641686692668473352) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 8560118003799113007142) (lf 16040911023) (lf 16040911023)) (lf 3375437))) (node (node (node (lf 13355901063) (lf 13087719478) (lf 13355901063) (lf 13355901063)) (node (lf 126456052375686) (lf 105013292957716) (lf 126456052375686) (lf 126456052375686)) (node (lf 121510330785941) (lf 1044949471886901256) (lf 121510330785941) (lf 121510330785941)) (node (lf 13872528070710259417144) (lf 945859281344233520) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 13892706443) (lf 783712100156768284) (lf 13892706443) (lf 13892706443)) (node (lf 12550824083) (lf 122610311200816) (lf 12550824083) (lf 12550824083)) (node (lf 121510733455517) (lf 936859782563315724) (lf 121510733455517) (lf 121510733455517)) (node (lf 1007727) (lf 7453331383668640809016) (lf 1007727) (lf 1007727))) (node (node (lf 3691192343) (lf 1135023662652096552) (lf 3691192343) (lf 3691192343)) (node (lf 1548349) (lf 1004418179181199434) (lf 1548349) (lf 1548349)) (node (lf 136905372803303) (lf 7453331363877431509012) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473695) (lf 1062963874825601098) (lf 3473695) (lf 3473695))) (node (node (lf 86322065875085) (lf 1117012562409111624) (lf 86322065875085) (lf 86322065875085)) (node (lf 6241738765) (lf 6936723444023752441864) (lf 6241738765) (lf 6241738765)) (node (lf 141303419347153) (lf 1098992669428711462) (lf 141303419347153) (lf 141303419347153)) (lf 3359067))) (node (node (node (lf 79791760605869320014209030) (lf 85771570872336) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 10994736874783047434250) (lf 1044940126843371540) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 9076798001593970114710) (lf 6789068428839538032652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812360888) (lf 120960238452784) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 114908697059465) (lf 116558702215196) (lf 114908697059465) (lf 114908697059465)) (node (lf 2007229) (lf 990896933328093234) (lf 2007229) (lf 2007229)) (node (lf 843877) (lf 747678905225494548) (lf 843877) (lf 843877)) (node (lf 1958079) (lf 1044949475108126776) (lf 1958079) (lf 1958079))) (node (node (lf 18143619751945) (lf 1116988373153153070) (lf 18143619751945) (lf 18143619751945)) (node (lf 516151) (lf 990907379560972370) (lf 516151) (lf 516151)) (node (lf 16040943787) (lf 1044949472692207636) (lf 16040943787) (lf 16040943787)) (node (lf 3162419) (lf 9003002015344788996178) (lf 3162419) (lf 3162419))) (node (node (lf 270363) (lf 860288693024784392) (lf 270363) (lf 270363)) (node (lf 131405532717255) (lf 801715503818473480) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880275) (lf 9002812842170206535722) (lf 16577880275) (lf 16577880275)) (lf 3260771)))) (node (node (node (node (lf 155659) (lf 3228021) (lf 155659) (lf 155659)) (node (lf 1826959) (lf 1004393985764278284) (lf 1826959) (lf 1826959)) (node (lf 12470512453668838203410) (lf 6936804508817045258248) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 139104933028053) (lf 1098992669697146922) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 11476885643) (lf 116557896908816) (lf 11476885643) (lf 11476885643)) (node (lf 61026184060967) (lf 1098983323579875366) (lf 61026184060967) (lf 61026184060967)) (node (lf 138003542139035) (lf 990868890009862156) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727329366109) (lf 8707709977384637136946) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013723795) (lf 927841584031383592) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 1098983324787834936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7986815079) (lf 846758097833033748) (lf 7986815079) (lf 7986815079)) (node (lf 3293443) (lf 1044949475376562236) (lf 3293443) (lf 3293443))) (node (node (lf 3959660571) (lf 138550948364346) (lf 3959660571) (lf 3959660571)) (node (lf 127007486173319) (lf 6272523563778688778248) (lf 127007486173319) (lf 127007486173319)) (node (lf 7449960527) (lf 990883183661023270) (lf 7449960527) (lf 7449960527)) (lf 3227973))) (node (node (node (lf 1543577607) (lf 3539325) (lf 1543577607) (lf 1543577607)) (node (lf 1368103) (lf 1004418175020449804) (lf 1368103) (lf 1368103)) (node (lf 6241820755) (lf 9002857859474782650376) (lf 6241820755) (lf 6241820755)) (node (lf 16577880279) (lf 846777889042399280) (lf 16577880279) (lf 16577880279))) (node (node (lf 1171471) (lf 95667712540696) (lf 1171471) (lf 1171471)) (node (lf 11216124826914795094032) (lf 122607492284464) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8389369947) (lf 8707691942095406694412) (lf 8389369947) (lf 8389369947)) (node (lf 141304224522429) (lf 1062963873214988338) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10268876947) (lf 16643981352) (lf 10268876947) (lf 10268876947)) (node (lf 32439015923739) (lf 1004413780866187334) (lf 32439015923739) (lf 32439015923739)) (node (lf 9076870068535266164902) (lf 8707664924895688933396) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227925) (lf 1044949476047650886) (lf 3227925) (lf 3227925))) (node (node (lf 33537051025429) (lf 136353669906516) (lf 33537051025429) (lf 33537051025429)) (node (lf 6107521035) (lf 6789068426640514777096) (lf 6107521035) (lf 6107521035)) (node (lf 62129856946281) (lf 8117414160427787976742) (lf 62129856946281) (lf 62129856946281)) (lf 3408207))) (node (node (node (lf 13745036271623) (lf 14228676692) (lf 13745036271623) (lf 13745036271623)) (node (lf 57727649128487) (lf 860288693830090772) (lf 57727649128487) (lf 57727649128487)) (node (lf 134705007206549) (lf 8560235080896750436360) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130793) (lf 1098981670956531760) (lf 16712130793) (lf 16712130793))) (node (node (lf 7600842263877932630150) (lf 85766739132444) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1089973376620322962) (lf 134153237332016) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 121510666338460) (lf 9002920912068589207564) (lf 121510666338460) (lf 121510666338460)) (node (lf 2105591) (lf 8707709980683172020280) (lf 2105591) (lf 2105591))) (node (node (lf 10268893319) (lf 100067235512366) (lf 10268893319) (lf 10268893319)) (node (lf 173731159187484) (lf 1044946177043005514) (lf 173731159187484) (lf 173731159187484)) (node (lf 16644907238) (lf 8707709960891962720276) (lf 16644907238) (lf 16644907238)) (node (lf 3211559) (lf 8707854105766852788298) (lf 3211559) (lf 3211559))) (node (node (lf 88521223348365) (lf 122606687084582) (lf 88521223348365) (lf 88521223348365)) (node (lf 892941) (lf 8707610875103090622472) (lf 892941) (lf 892941)) (node (lf 1085498367919587536) (lf 9003001991155533185062) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3490139))) (node (node (node (lf 83572548509830) (lf 837748699420753936) (lf 83572548509830) (lf 83572548509830)) (node (lf 15772016811) (lf 1098983322371915796) (lf 15772016811) (lf 15772016811)) (node (lf 16711852185) (lf 7748299120674179547148) (lf 16711852185) (lf 16711852185)) (node (lf 8255135803) (lf 990907372917112880) (lf 8255135803) (lf 8255135803))) (node (node (lf 114909770817673) (lf 136349911810076) (lf 114909770817673) (lf 114909770817673)) (node (lf 31339772796967) (lf 1062954527366152242) (lf 31339772796967) (lf 31339772796967)) (node (lf 13060808272824844976162) (lf 8707610881700160389140) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 8658067577) (lf 8560280143281303289912) (lf 8658067577) (lf 8658067577))) (node (node (lf 10330428900450345598996) (lf 113261912113206) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564847) (lf 1098993770618060882) (lf 1564847) (lf 1564847)) (node (lf 9224444023324234301610) (lf 8560235087493820203028) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326259) (lf 9003056064037875679324) (lf 3326259) (lf 3326259))) (node (node (lf 221199) (lf 1004411577682149384) (lf 221199) (lf 221199)) (node (lf 8781650092566125297806) (lf 909801896485978120) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16309182643) (lf 7453331375972059414570) (lf 16309182643) (lf 16309182643)) (lf 3211625)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 2214830097) (lf 122604942131212) (lf 2214830097) (lf 2214830097)) (node (lf 133605361361107) (lf 7748461248061741924360) (lf 133605361361107) (lf 133605361361107)) (node (lf 1135043461982863572) (lf 9003056036550084984874) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1155085) (lf 136349106503696) (lf 1155085) (lf 1155085)) (node (lf 96218744414351) (lf 860288695306485802) (lf 96218744414351) (lf 96218744414351)) (node (lf 138003407790235) (lf 6936777489418304241676) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672658419804) (lf 7748524321546269409330) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14161436819) (lf 1135007169977434152) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136281) (lf 1004413780195098684) (lf 66524279136281) (lf 66524279136281)) (node (lf 7449927719) (lf 945837291111579668) (lf 7449927719) (lf 7449927719)) (node (lf 3178761) (lf 8707809062073997606972) (lf 3178761) (lf 3178761))) (node (node (lf 6107389979) (lf 14227767368) (lf 6107389979) (lf 6107389979)) (node (lf 1035941177349128326) (lf 6936606350433440595976) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 110620845065368920025317422) (lf 6936777503711955402790) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3162439))) (node (node (node (lf 4765048839) (lf 3441023) (lf 4765048839) (lf 4765048839)) (node (lf 88859811120682653817520134) (lf 1044957718492545036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7852499029) (lf 8707754990291166740488) (lf 7852499029) (lf 7852499029)) (node (lf 16577650871) (lf 945857082320945200) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301723147) (lf 113259898847256) (lf 5301723147) (lf 5301723147)) (node (lf 63225878470707) (lf 122608834625584) (lf 63225878470707) (lf 63225878470707)) (node (lf 1024093) (lf 936852085981806604) (lf 1024093) (lf 1024093)) (node (lf 9445872513900345131196) (lf 9002956961756329164850) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10537345173) (lf 119852807815208) (lf 10537345173) (lf 10537345173)) (node (lf 102816351084699) (lf 1004423676470984774) (lf 102816351084699) (lf 102816351084699)) (node (lf 66528037642313) (lf 7453313349478921994260) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375385) (lf 8707854103567829532742) (lf 3375385) (lf 3375385))) (node (node (lf 51129237020685) (lf 136354072559706) (lf 51129237020685) (lf 51129237020685)) (node (lf 981897982089117834) (lf 7748299118475156291592) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13577380161132323242032) (lf 8707755006783841157158) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3162451))) (node (node (node (lf 22541666164741) (lf 16644595832) (lf 22541666164741) (lf 22541666164741)) (node (lf 31339370061833) (lf 1004411578487455764) (lf 31339370061833) (lf 31339370061833)) (node (lf 1540295949585891350) (lf 8707854069482969071624) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 17249018101) (lf 1062958370958917680) (lf 17249018101) (lf 17249018101))) (node (node (lf 26940249612297) (lf 6862972507520915324956) (lf 26940249612297) (lf 26940249612297)) (node (lf 1548467) (lf 860290894866645042) (lf 1548467) (lf 1548467)) (node (lf 1827035) (lf 1062963870664851468) (lf 1827035) (lf 1827035)) (node (lf 2056439) (lf 8560181064089500958776) (lf 2056439) (lf 2056439))) (node (node (lf 14429642899) (lf 9297996778346138517550) (lf 14429642899) (lf 14429642899)) (node (lf 12685107357) (lf 1098989372571549770) (lf 12685107357) (lf 12685107357)) (node (lf 7315742795) (lf 8560181044298291658772) (lf 7315742795) (lf 7315742795)) (node (lf 3162411) (lf 990907380701823058) (lf 3162411) (lf 3162411))) (node (node (lf 121506572181645) (lf 860268901815189512) (lf 121506572181645) (lf 121506572181645)) (node (lf 1504245711217672206) (lf 7305676339897124077576) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 1990771) (lf 114360618188842) (lf 1990771) (lf 1990771)) (lf 3408225))) (node (node (node (lf 1138699) (lf 954842291477217296) (lf 1138699) (lf 1138699)) (node (lf 1548459) (lf 860285396503117862) (lf 1548459) (lf 1548459)) (node (lf 136353804877976) (lf 9002677717688710758412) (lf 136353804877976) (lf 136353804877976)) (node (lf 16980598971) (lf 1044956066809086000) (lf 16980598971) (lf 16980598971))) (node (node (lf 936836693155233932) (lf 9298113862040845713436) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 93696104730989123407855638) (lf 860290895269298232) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990891) (lf 6789167512429386874900) (lf 1990891) (lf 1990891)) (node (lf 1056889) (lf 9003074058645175894072) (lf 1056889) (lf 1056889))) (node (node (lf 10268893333) (lf 136351656640566) (lf 10268893333) (lf 10268893333)) (node (lf 696393) (lf 1062970471157170268) (lf 696393) (lf 696393)) (node (lf 68727060930661) (lf 8707854076080038838292) (lf 68727060930661) (lf 68727060930661)) (lf 3211577)) (node (node (lf 1319063) (lf 1004418174752014344) (lf 1319063) (lf 1319063)) (node (lf 16107839694) (lf 1044909887320358920) (lf 16107839694) (lf 16107839694)) (node (lf 68727597867109) (lf 7453376411968333201450) (lf 68727597867109) (lf 68727597867109)) (lf 3178861)))) (node (node (node (node (lf 872488965) (lf 3506553) (lf 872488965) (lf 872488965)) (node (lf 270353) (lf 1004403881369075724) (lf 270353) (lf 270353)) (node (lf 133605092909203) (lf 9002839845076273135624) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147479) (lf 891810587452260400) (lf 8121147479) (lf 8121147479))) (node (node (lf 1946296333) (lf 6862891440528599253016) (lf 1946296333) (lf 1946296333)) (node (lf 1071961176664260750) (lf 114362028474410) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956933029609626) (lf 8707664920497642422284) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245789) (lf 9002902918560800620594) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 46731190542357) (lf 981886979388424232) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639129) (lf 990896933999181884) (lf 12416639129) (lf 12416639129)) (node (lf 16577798375) (lf 1098959680723877908) (lf 16577798375) (lf 16577798375)) (node (lf 3326217) (lf 9003002003250161090620) (lf 3326217) (lf 3326217))) (node (node (lf 14698127515) (lf 16643981384) (lf 14698127515) (lf 14698127515)) (node (lf 4899528713) (lf 7748263089678137262088) (lf 4899528713) (lf 4899528713)) (node (lf 16175194287) (lf 7305739406784581795878) (lf 16175194287) (lf 16175194287)) (lf 3342663))) (node (node (node (lf 13355786375) (lf 13087473688) (lf 13355786375) (lf 13355786375)) (node (lf 127005875298439) (lf 1099000914021089292) (lf 127005875298439) (lf 127005875298439)) (node (lf 14832804051) (lf 8707773004689676255240) (lf 14832804051) (lf 14832804051)) (node (lf 66528306077753) (lf 1098979471933243440) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731956871) (lf 136349643374616) (lf 9731956871) (lf 9731956871)) (node (lf 11289920815357025861650) (lf 13960208432) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 6241820701) (lf 936857583540027404) (lf 6241820701) (lf 6241820701)) (node (lf 9445872510601273245884) (lf 8707908135768241799218) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 954848893111279762) (lf 1117005965339246632) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7010609527555859234970) (lf 1098987173548294214) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 108807751488355205487820872) (lf 8560117993903508357140) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3490077) (lf 9003074066341757288518) (lf 3490077) (lf 3490077))) (node (node (lf 85837127663781805736280084) (lf 138555109113976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 761931) (lf 9002677715489687502856) (lf 761931) (lf 761931)) (node (lf 132507192107217) (lf 9002920926362240368678) (lf 132507192107217) (lf 132507192107217)) (lf 3359063))) (node (node (node (lf 40134926082057) (lf 684626310882066448) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400875) (lf 945860935041040404) (lf 1400875) (lf 1400875)) (node (lf 14430134423) (lf 9003074032256896827400) (lf 14430134423) (lf 14430134423)) (node (lf 17249018089) (lf 1044946171204288560) (lf 17249018089) (lf 17249018089))) (node (node (lf 10035244966473436872712) (lf 7822239228152575868956) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 1548473) (lf 1004413779524010034) (lf 1548473) (lf 1548473)) (node (lf 23623073824) (lf 8707854071681992327180) (lf 23623073824) (lf 23623073824)) (node (lf 2023663) (lf 8117477220718175928376) (lf 2023663) (lf 2023663))) (node (node (lf 7896026202252887867526) (lf 117659421818926) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2072765) (lf 120960239263836) (lf 2072765) (lf 2072765)) (node (lf 16846266603) (lf 8707773011286746021908) (lf 16846266603) (lf 16846266603)) (node (lf 3326251) (lf 1098999269317050460) (lf 3326251) (lf 3326251))) (node (node (lf 8117414157133615939732) (lf 860280996443275272) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 131405666967755) (lf 8117333079141820743688) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577896691) (lf 6936777505910978658346) (lf 16577896691) (lf 16577896691)) (lf 3514795))) (node (node (node (lf 2885902347) (lf 1134986279256391696) (lf 2885902347) (lf 2885902347)) (node (lf 15906201741) (lf 860290894061338662) (lf 15906201741) (lf 15906201741)) (node (lf 12765696388745191374922) (lf 8560036924712169029644) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 16846250171) (lf 1099005860212703280) (lf 16846250171) (lf 16846250171))) (node (node (lf 1812111379) (lf 11677319208) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 1004413779926663224) (lf 101717107859607) (lf 101717107859607)) (node (lf 7315726437) (lf 936842190913880084) (lf 7315726437) (lf 7315726437)) (node (lf 17249018097) (lf 8707755018878469062716) (lf 17249018097) (lf 17249018097))) (node (node (lf 10805780629) (lf 9298122883533751631926) (lf 10805780629) (lf 10805780629)) (node (lf 47834058006599) (lf 1062977068226936936) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175177963) (lf 9003074038853966594068) (lf 16175177963) (lf 16175177963)) (lf 3440955)) (node (node (lf 1269911) (lf 1062954524547579912) (lf 1269911) (lf 1269911)) (node (lf 131955422773392) (lf 7305712368694143107080) (lf 131955422773392) (lf 131955422773392)) (node (lf 13724918087124272316500) (lf 9002902914162754109482) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3211631))))) (node (node (node (node (node (lf 90117) (lf 3506545) (lf 90117) (lf 90117)) (node (lf 1564823) (lf 860268902083624972) (lf 1564823) (lf 1564823)) (node (lf 47834460741651) (lf 8560090965708674318344) (lf 47834460741651) (lf 47834460741651)) (node (lf 139104664576213) (lf 9002920928561263624234) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13624254603) (lf 837748700360425488) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 1044957720237375526) (lf 1433647) (lf 1433647)) (node (lf 121510733439131) (lf 846753699786522636) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732084797) (lf 7748479285549995622450) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10403094675) (lf 837769590141796392) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 990896933730746424) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 958565) (lf 9002776801278559600660) (lf 958565) (lf 958565)) (node (lf 3219847) (lf 8707773033276978577468) (lf 3219847) (lf 3219847))) (node (node (lf 12416393353) (lf 119859250413626) (lf 12416393353) (lf 12416393353)) (node (lf 12027736550504451858438) (lf 1099008066416705644) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7584211047) (lf 846767993437683750) (lf 7584211047) (lf 7584211047)) (lf 3547567))) (node (node (node (lf 172037) (lf 3391869) (lf 172037) (lf 172037)) (node (lf 319523) (lf 1004413776973873164) (lf 319523) (lf 319523)) (node (lf 8929206032956583854226) (lf 8117414143935113560072) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130791) (lf 1044932977064558640) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537246859) (lf 927825091356852248) (lf 10537246859) (lf 10537246859)) (node (lf 62125695688721) (lf 1062972119015325738) (lf 62125695688721) (lf 62125695688721)) (node (lf 8389369947) (lf 936849886958518284) (lf 8389369947) (lf 8389369947)) (node (lf 141304224719069) (lf 945870282903142450) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10182981046450943836164) (lf 14362001448) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1531963) (lf 1062972120223285308) (lf 1531963) (lf 1531963)) (node (lf 16577781959) (lf 7748434233061047418900) (lf 16577781959) (lf 16577781959)) (node (lf 3522833) (lf 8560199086184591867974) (lf 3522833) (lf 3522833))) (node (node (lf 14698373275) (lf 138552290541646) (lf 14698373275) (lf 14698373275)) (node (lf 6107553867) (lf 6124985639985762959368) (lf 6107553867) (lf 6107553867)) (node (lf 16040714415) (lf 8707691956389057855526) (lf 16040714415) (lf 16040714415)) (lf 3391821))) (node (node (node (lf 13356032135) (lf 13087752250) (lf 13356032135) (lf 13356032135)) (node (lf 1035927981531652230) (lf 122605479002132) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16443482325) (lf 1062963870396416008) (lf 16443482325) (lf 16443482325)) (node (lf 13872528070710125199416) (lf 990895278289027120) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 11745222791) (lf 819740897712603164) (lf 11745222791) (lf 11745222791)) (node (lf 16308986035) (lf 127556167467056) (lf 16308986035) (lf 16308986035)) (node (lf 139103053766813) (lf 8117477196528920117260) (lf 139103053766813) (lf 139103053766813)) (node (lf 974959) (lf 936852088934596664) (lf 974959) (lf 974959))) (node (node (lf 5838675991) (lf 1117010363385823272) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860061) (lf 990902981514461258) (lf 68723570860061) (lf 68723570860061)) (node (lf 136355549880550) (lf 936852086518677524) (lf 136355549880550) (lf 136355549880550)) (node (lf 3490079) (lf 8560235117180634153034) (lf 3490079) (lf 3490079))) (node (node (lf 121506572230805) (lf 9150666041026793046100) (lf 121506572230805) (lf 121506572230805)) (node (lf 7315480589) (lf 936839991085285384) (lf 7315480589) (lf 7315480589)) (node (lf 141303419314385) (lf 9002956955159259398182) (lf 141303419314385) (lf 141303419314385)) (lf 3391835))) (node (node (node (lf 79791760605869320014209028) (lf 9297861653864642740240) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 10994736881380117200906) (lf 1044957719029415956) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16711868629) (lf 6936642381429482881036) (lf 16711868629) (lf 16711868629)) (node (lf 2056315) (lf 127557308317744) (lf 2056315) (lf 2056315))) (node (node (lf 88520417976457) (lf 117658213859356) (lf 88520417976457) (lf 88520417976457)) (node (lf 2007189) (lf 1044940128856637490) (lf 2007189) (lf 2007189)) (node (lf 942181) (lf 6789149498030877360148) (lf 942181) (lf 942181)) (node (lf 1827007) (lf 1062963873617641528) (lf 1827007) (lf 1827007))) (node (node (lf 31337759285257) (lf 102266795671606) (lf 31337759285257) (lf 31337759285257)) (node (lf 516143) (lf 1044950575089516626) (lf 516143) (lf 516143)) (node (lf 16846250187) (lf 1062963871201722388) (lf 16846250187) (lf 16846250187)) (node (lf 3227955) (lf 9003056058540317540434) (lf 3227955) (lf 3227955))) (node (node (lf 270359) (lf 1004403881100640264) (lf 270359) (lf 270359)) (node (lf 113813078204559) (lf 828737101985349640) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880243) (lf 7453313361573549899818) (lf 16577880243) (lf 16577880243)) (lf 3309923)))) (node (node (node (node (lf 9518673074317735018500) (lf 3277173) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 8191210140627507527822) (lf 860280996711710732) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410953392339) (lf 7305739390291907379208) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980582645) (lf 8560280135584721895466) (lf 16980582645) (lf 16980582645))) (node (node (lf 13624369291) (lf 117657408552976) (lf 13624369291) (lf 13624369291)) (node (lf 61026049777679) (lf 1099000915765919782) (lf 61026049777679) (lf 61026049777679)) (node (lf 138003407855819) (lf 1044912086343614476) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366077) (lf 9002857882564526833714) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161207443) (lf 954863182198259752) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 1099000916973879352) (lf 1515577) (lf 1515577)) (node (lf 7047274567) (lf 891794094777827348) (lf 7047274567) (lf 7047274567)) (node (lf 3326211) (lf 1062963873886076988) (lf 3326211) (lf 3326211))) (node (node (lf 6107144219) (lf 1116994970222919738) (lf 6107144219) (lf 6107144219)) (node (lf 127008023044231) (lf 630578717843881992) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449960495) (lf 1044926379994775590) (lf 7449960495) (lf 7449960495)) (lf 3260741))) (node (node (node (lf 2617319431) (lf 3359103) (lf 2617319431) (lf 2617319431)) (node (lf 30239724216359) (lf 990896930777956364) (lf 30239724216359) (lf 30239724216359)) (node (lf 7852433491) (lf 936857583271591944) (lf 7852433491) (lf 7852433491)) (node (lf 16577880247) (lf 891813885987192880) (lf 16577880247) (lf 16577880247))) (node (node (lf 1140973579) (lf 100065759117336) (lf 1140973579) (lf 1140973579)) (node (lf 1369155862660497424) (lf 105015708942384) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 761941) (lf 9002839847275296391180) (lf 761941) (lf 761941)) (node (lf 139104664527069) (lf 1098992670234017842) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 117108257235091) (lf 16912449576) (lf 117108257235091) (lf 117108257235091)) (node (lf 94905178124558541550665754) (lf 122609506762822) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1908841) (lf 9002812830075578630164) (lf 1908841) (lf 1908841)) (node (lf 3277077) (lf 1062963874557165638) (lf 3277077) (lf 3277077))) (node (node (lf 33537051025421) (lf 138552693194836) (lf 33537051025421) (lf 33537051025421)) (node (lf 129207314800843) (lf 6936642379230459625480) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722695729) (lf 8560136018197622521894) (lf 62129722695729) (lf 62129722695729)) (lf 3440975))) (node (node (node (lf 40133315338247) (lf 14362894422) (lf 40133315338247) (lf 40133315338247)) (node (lf 31338833174537) (lf 1004403881905946644) (lf 31338833174537) (lf 31338833174537)) (node (lf 1098999269653364884) (lf 8707809033486695284744) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905775456441) (lf 114362497417264) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1187857) (lf 954848888546983964) (lf 1187857) (lf 1187857)) (node (lf 1515699) (lf 134155384815664) (lf 1515699) (lf 1515699)) (node (lf 1135028616763703452) (lf 945870280353005580) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105583) (lf 9002857885863061717048) (lf 2105583) (lf 2105583))) (node (node (lf 12282175639) (lf 9297978763947629002798) (lf 12282175639) (lf 12282175639)) (node (lf 1548475) (lf 1044957722653294666) (lf 1548475) (lf 1548475)) (node (lf 16644964585) (lf 9002857866071852417044) (lf 16644964585) (lf 16644964585)) (node (lf 3227943) (lf 8707908148962381332554) (lf 3227943) (lf 3227943))) (node (node (lf 121506840682645) (lf 122608834625599) (lf 121506840682645) (lf 121506840682645)) (node (lf 1495254456089526284) (lf 9002758780282980319240) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 1153054011731837136) (lf 8707908129171172032550) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3539291))) (node (node (node (lf 9664798854) (lf 9664004112) (lf 9664798854) (lf 9664798854)) (node (lf 12550758539) (lf 1099000914557960212) (lf 12550758539) (lf 12550758539)) (node (lf 16644751572) (lf 8117234002149041668108) (lf 16644751572) (lf 16644751572)) (node (lf 16980599027) (lf 1044950569250865200) (lf 16980599027) (lf 16980599027))) (node (node (lf 720655664502898824) (lf 138548935098396) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772796951) (lf 1062972119552196658) (lf 31339772796951) (lf 31339772796951)) (node (lf 1925351) (lf 9002758786880050085908) (lf 1925351) (lf 1925351)) (node (lf 8658067569) (lf 8707854095871248138296) (lf 8658067569) (lf 8658067569))) (node (node (lf 10330428900450345598984) (lf 116560447045686) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1630403) (lf 1099000918718709842) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 8707809040083765051412) (lf 1941613) (lf 1941613)) (node (lf 3359031) (lf 9003074078436385194076) (lf 3359031) (lf 3359031))) (node (node (lf 188431) (lf 1004413776705437704) (lf 188431) (lf 188431)) (node (lf 8781650092566125265038) (lf 114358336487432) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224480056519836713138) (lf 936852087995072554) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3260777)))) (node (node (node (node (lf 1204363) (lf 3375481) (lf 1204363) (lf 1204363)) (node (lf 270365) (lf 860285394758287372) (lf 270365) (lf 270365)) (node (lf 120410819158163) (lf 8117396129536604045320) (lf 120410819158163) (lf 120410819158163)) (node (lf 2023543) (lf 9003074050948594499626) (lf 2023543) (lf 2023543))) (node (node (lf 1140957195) (lf 138548129792016) (lf 1140957195) (lf 1140957195)) (node (lf 131403384971431) (lf 860290894329774122) (lf 131403384971431) (lf 131403384971431)) (node (lf 9224371956933029675210) (lf 7305712370893166362636) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658288700) (lf 8117459203021131530290) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7748434236364146507923) (lf 12482723880) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279021593) (lf 114362028621884) (lf 66524279021593) (lf 66524279021593)) (node (lf 7986798663) (lf 990873288056373268) (lf 7986798663) (lf 7986798663)) (node (lf 3211529) (lf 9002956967253887303740) (lf 3211529) (lf 3211529))) (node (node (lf 10537361555) (lf 14362001480) (lf 10537361555) (lf 10537361555)) (node (lf 1035945575395639430) (lf 7305541231908302716936) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194347) (lf 7305712385186817523750) (lf 16175194347) (lf 16175194347)) (lf 3211591))) (node (node (node (lf 9597689991) (lf 3506559) (lf 9597689991) (lf 9597689991)) (node (lf 100617059360903) (lf 1062954524816015372) (lf 100617059360903) (lf 100617059360903)) (node (lf 6241820693) (lf 9002902895471056437256) (lf 6241820693) (lf 6241820693)) (node (lf 9150697582724241866934) (lf 990893079265738800) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5301723143) (lf 116558433779736) (lf 5301723143) (lf 5301723143)) (node (lf 11289668611578869858322) (lf 111063492804656) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 761885) (lf 8560136003903971360780) (lf 761885) (lf 761885)) (node (lf 9445872513900345000124) (lf 8560280139982768406578) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 117108525703317) (lf 131948912115752) (lf 117108525703317) (lf 117108525703317)) (node (lf 138001260109995) (lf 1044943978019749958) (lf 138001260109995) (lf 138001260109995)) (node (lf 66528037642281) (lf 936849887495389204) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424537) (lf 9003002008747719229510) (lf 3424537) (lf 3424537))) (node (node (lf 51131384569877) (lf 138553095848026) (lf 51131384569877) (lf 51131384569877)) (node (lf 1053955576127045770) (lf 8117233999950018412552) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13577380161132323209264) (lf 9002902911963730853926) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3277139))) (node (node (node (lf 22541666230281) (lf 16912449571) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728186064937) (lf 909832138022010900) (lf 57728186064937) (lf 57728186064937)) (node (lf 1540295949585793046) (lf 9003001974662858768392) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 16712114409) (lf 1098987168514752560) (lf 16712114409) (lf 16712114409))) (node (node (lf 10035172900632860393480) (lf 95667980976156) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1466517) (lf 891817741525762098) (lf 1466517) (lf 1466517)) (node (lf 1827031) (lf 1098992667683880972) (lf 1827031) (lf 1827031)) (node (lf 2056431) (lf 8707755016679445807160) (lf 2056431) (lf 2056431))) (node (node (lf 12282159239) (lf 11677532206) (lf 12282159239) (lf 12282159239)) (node (lf 16980091067) (lf 1099000918181838922) (lf 16980091067) (lf 16980091067)) (node (lf 7315742763) (lf 8707754996888236507156) (lf 7315742763) (lf 7315742763)) (node (lf 3195179) (lf 1098993771758911570) (lf 3195179) (lf 3195179))) (node (node (lf 121508719730829) (lf 1004384089891045384) (lf 121508719730829) (lf 121508719730829)) (node (lf 1504262753983479822) (lf 7453250292487068925960) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 7852679251) (lf 990885382684278826) (lf 7852679251) (lf 7852679251)) (lf 3440993))) (node (node (node (lf 2885787659) (lf 981863889644093456) (lf 2885787659) (lf 2885787659)) (node (lf 1400973) (lf 1004400584578973734) (lf 1400973) (lf 1400973)) (node (lf 16644751512) (lf 6789149493632830849036) (lf 16644751512) (lf 16644751512)) (node (lf 16846315739) (lf 1062970465587003440) (lf 16846315739) (lf 16846315739))) (node (node (lf 936836693155233928) (lf 9298140883638609985564) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 93696104730989123407757334) (lf 891817741928415288) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925315) (lf 6936741465019331723284) (lf 1925315) (lf 1925315)) (node (lf 1056881) (lf 936857586761252924) (lf 1056881) (lf 1056881))) (node (node (lf 10268893321) (lf 138550679928886) (lf 10268893321) (lf 10268893321)) (node (lf 827477) (lf 1062972122370768988) (lf 827477) (lf 827477)) (node (lf 8389533805) (lf 9003001981259928535060) (lf 8389533805) (lf 8389533805)) (lf 3277113)) (node (node (lf 1319055) (lf 990896930509520904) (lf 1319055) (lf 1319055)) (node (lf 14027440272) (lf 1062924286098276360) (lf 14027440272) (lf 14027440272)) (node (lf 68727597867093) (lf 8117459198623085019178) (lf 68727597867093) (lf 68727597867093)) (lf 3244397)))) (node (node (node (node (lf 1409359877) (lf 3539321) (lf 1409359877) (lf 1409359877)) (node (lf 10805813401) (lf 860290892316508172) (lf 10805813401) (lf 10805813401)) (node (lf 133605361344659) (lf 7305757404690416893960) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121147447) (lf 909824986230177840) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946263557) (lf 85772107743256) (lf 1946263557) (lf 1946263557)) (node (lf 1071961176664227982) (lf 945860936517435434) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956382669815962) (lf 9002812825677532119052) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245757) (lf 8117477217419641045042) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10182728842672787832836) (lf 1080966172666970152) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16711622839) (lf 1004423675799896124) (lf 16711622839) (lf 16711622839)) (node (lf 15638257863) (lf 6936777493816350752788) (lf 15638257863) (lf 15638257863)) (node (lf 3178765) (lf 8707908141265799938108) (lf 3178765) (lf 3178765))) (node (node (lf 12550627475) (lf 16912449608) (lf 12550627475) (lf 12550627475)) (node (lf 57729259986953) (lf 8117197971152999383048) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943823) (lf 7453313359374526644262) (lf 16040943823) (lf 16040943823)) (lf 3375433))) (node (node (node (lf 11208351879) (lf 13087506460) (lf 11208351879) (lf 11208351879)) (node (lf 100067236438150) (lf 860278798225293332) (lf 100067236438150) (lf 100067236438150)) (node (lf 16443416787) (lf 9002920909869565952008) (lf 16443416787) (lf 16443416787)) (node (lf 13872528070710259515496) (lf 891816085010481200) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 11745239183) (lf 138548666662936) (lf 11745239183) (lf 11745239183)) (node (lf 12550856883) (lf 115461539381296) (lf 12550856883) (lf 12550856883)) (node (lf 68725718556701) (lf 8560181039900245147660) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056887) (lf 9003056040948131495986) (lf 1056887) (lf 1056887))) (node (node (lf 1237015) (lf 963886874261880872) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029098) (lf 1099000917913403462) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 108807751488355205487820840) (lf 8707691946493453205524) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522845) (lf 945870284513755210) (lf 3522845) (lf 3522845))) (node (node (lf 85837127663781805736280076) (lf 1117005965339246664) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 893003) (lf 747672308155727880) (lf 893003) (lf 893003)) (node (lf 132507192074449) (lf 990906278371622950) (lf 132507192074449) (lf 132507192074449)) (lf 3424599))) (node (node (node (lf 79791760533807327459983364) (lf 83572547584016) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 32438747488267) (lf 1004418175557320724) (lf 32438747488267) (lf 32438747488267)) (node (lf 16577650887) (lf 6272559594774731063308) (lf 16577650887) (lf 16577650887)) (node (lf 141303956185273) (lf 1062960569982206000) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10035244966473436856328) (lf 102265050841116) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 1515669) (lf 122609506598962) (lf 1515669) (lf 1515669)) (node (lf 193522637176864) (lf 8707908114877520871436) (lf 193522637176864) (lf 193522637176864)) (node (lf 2023647) (lf 8560199078488010473528) (lf 2023647) (lf 2023647))) (node (node (lf 1253401) (lf 131953073193006) (lf 1253401) (lf 1253401)) (node (lf 16980091037) (lf 127557309030504) (lf 16980091037) (lf 16980091037)) (node (lf 15906726091) (lf 9002920916466635718676) (lf 15906726091) (lf 15906726091)) (node (lf 3359023) (lf 1062977069367787624) (lf 3359023) (lf 3359023))) (node (node (lf 8117414157133615939724) (lf 105012487651336) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 114912858300559) (lf 8560054936911655288840) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846332147) (lf 7305712387385840779306) (lf 16846332147) (lf 16846332147)) (lf 3539297))) (node (node (node (lf 5033517067) (lf 95667175669776) (lf 5033517067) (lf 5033517067)) (node (lf 1548429) (lf 1004411579695415334) (lf 1548429) (lf 1548429)) (node (lf 12765696388745191374874) (lf 9002758782482003574796) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16846119099) (lf 1099008059235991600) (lf 16846119099) (lf 16846119099))) (node (node (lf 3422724115) (lf 95662343831592) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669479) (lf 114362028589112) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852597349) (lf 7748398204264028389396) (lf 7852597349) (lf 7852597349)) (node (lf 141304157634800) (lf 9002902924058358759484) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 10268876937) (lf 12482838586) (lf 10268876937) (lf 10268876937)) (node (lf 43435608825863) (lf 1062977070374420584) (lf 43435608825863) (lf 43435608825863)) (node (lf 16980484331) (lf 7453250308979743342630) (lf 16980484331) (lf 16980484331)) (lf 3506491)) (node (node (lf 1269903) (lf 1062972116733624328) (lf 1269903) (lf 1269903)) (node (lf 16107839632) (lf 7453286321284087955464) (lf 16107839632) (lf 16107839632)) (node (lf 13724936101522781798484) (lf 7748542331546732412970) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3285391))))) (node (node (node (node (node (lf 155653) (lf 3539313) (lf 155653) (lf 155653)) (node (lf 1826967) (lf 1004384090159480844) (lf 1826967) (lf 1826967)) (node (lf 63227757748243) (lf 8707664918298619166728) (lf 63227757748243) (lf 63227757748243)) (node (lf 16980549875) (lf 990906278640058410) (lf 16980549875) (lf 16980549875))) (node (node (lf 11476787339) (lf 9664266256) (lf 11476787339) (lf 11476787339)) (node (lf 26941189349415) (lf 1062954526560845862) (lf 26941189349415) (lf 26941189349415)) (node (lf 138003542139083) (lf 909804095509233676) (lf 138003542139083) (lf 138003542139083)) (node (lf 70926889558125) (lf 8117414167024857743410) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12013707411) (lf 12214255656) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 1044940129259290680) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892455) (lf 801722100888240148) (lf 1892455) (lf 1892455)) (node (lf 3260675) (lf 9002920938456868274236) (lf 3260675) (lf 3260675))) (node (node (lf 6789122479188201341064) (lf 131953878499386) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 127008023109831) (lf 5460866824533992112136) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211023) (lf 114360349753382) (lf 7584211023) (lf 7584211023)) (lf 3178821))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 352291) (lf 114358605045772) (lf 352291) (lf 352291)) (node (lf 8929206034056095482002) (lf 8560136001704948105224) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 1062947375842476080) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537279629) (lf 963853888912687128) (lf 10537279629) (lf 10537279629)) (node (lf 62125695639569) (lf 1098983323848310826) (lf 62125695639569) (lf 62125695639569)) (node (lf 6241869909) (lf 8117396131735627300876) (lf 6241869909) (lf 6241869909)) (node (lf 141304224719037) (lf 990906279176929330) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10182981046451145187332) (lf 14630469672) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 33539064487979) (lf 1098983325056270396) (lf 33539064487979) (lf 33539064487979)) (node (lf 16577781927) (lf 8117369114535909539860) (lf 16577781927) (lf 16577781927)) (node (lf 3178773) (lf 9002920943954426413126) (lf 3178773) (lf 3178773))) (node (node (lf 8043618171440365453450) (lf 119860995244116) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7181295691) (lf 666607514862911496) (lf 7181295691) (lf 7181295691)) (node (lf 8855513644349823500462) (lf 7305757421183091310630) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3457357))) (node (node (node (lf 7305658333200028598407) (lf 1597512) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339370061863) (lf 860285395295158292) (lf 31339370061863) (lf 31339370061863)) (node (lf 14832803989) (lf 1098992667415445512) (lf 14832803989) (lf 14832803989)) (node (lf 136905775554793) (lf 1044938474622779440) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 13892706439) (lf 837755296490520604) (lf 13892706439) (lf 13892706439)) (node (lf 16308920467) (lf 129755190755376) (lf 16308920467) (lf 16308920467)) (node (lf 139103053717661) (lf 8560199054298754662412) (lf 139103053717661) (lf 139103053717661)) (node (lf 14093889000144529899582) (lf 8117414170323392626744) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 5838921751) (lf 1135026961187029032) (lf 5838921751) (lf 5838921751)) (node (lf 173731159187514) (lf 1004423676739420234) (lf 173731159187514) (lf 173731159187514)) (node (lf 136355549880550) (lf 8117414150532183326740) (lf 136355549880550) (lf 136355549880550)) (node (lf 3522847) (lf 8707809069770579001418) (lf 3522847) (lf 3522847))) (node (node (lf 103914386186381) (lf 9298276025712291807322) (lf 103914386186381) (lf 103914386186381)) (node (lf 893021) (lf 8117315064743311228936) (lf 893021) (lf 893021)) (node (lf 9445818464107210014928) (lf 8560280133385698639910) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3440987))) (node (node (node (lf 84122371432583) (lf 783705503087001616) (lf 84122371432583) (lf 84122371432583)) (node (lf 12550791339) (lf 1062954525352886292) (lf 12550791339) (lf 12550791339)) (node (lf 14430150809) (lf 7453151215494289850380) (lf 14430150809) (lf 14430150809)) (node (lf 8389615707) (lf 129756331606064) (lf 8389615707) (lf 8389615707))) (node (node (lf 114908697043081) (lf 119857237147676) (lf 114908697043081) (lf 114908697043081)) (node (lf 1098981675520901268) (lf 1044957721042681906) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 942183) (lf 6936723450620822208532) (lf 942183) (lf 942183)) (node (lf 9445859000902036996286) (lf 1098992670636671032) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 31338296188937) (lf 9297996782744185028662) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564859) (lf 1044957723190165586) (lf 1564859) (lf 1564859)) (node (lf 16846250155) (lf 1098992668220751892) (lf 16846250155) (lf 16846250155)) (node (lf 3277107) (lf 9003074072938827055186) (lf 3277107) (lf 3277107))) (node (node (lf 270351) (lf 860290892048072712) (lf 270351) (lf 270351)) (node (lf 8781650092566125297862) (lf 846751500763267080) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846315731) (lf 936849888971784234) (lf 16846315731) (lf 16846315731)) (lf 3342691)))) (node (node (node (node (lf 1138823) (lf 3309941) (lf 1138823) (lf 1138823)) (node (lf 1318945) (lf 1004396184787566604) (lf 1318945) (lf 1318945)) (node (lf 133605092925651) (lf 7453313342881852227592) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712114389) (lf 8707854088174666743850) (lf 16712114389) (lf 16712114389))) (node (node (lf 13624500363) (lf 119856431841296) (lf 13624500363) (lf 13624500363)) (node (lf 91277957943850287122169870) (lf 105014769352746) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 120410684874907) (lf 1062926485121531916) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329235005) (lf 7453376416366379712562) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12013756563) (lf 963870381587218472) (lf 12013756563) (lf 12013756563)) (node (lf 31339772715033) (lf 891817742196850748) (lf 31339772715033) (lf 31339772715033)) (node (lf 7047274535) (lf 909808493555744788) (lf 7047274535) (lf 7047274535)) (node (lf 3482023) (lf 1098992670905106492) (lf 3482023) (lf 3482023))) (node (node (lf 3959644179) (lf 1135009369000837178) (lf 3959644179) (lf 3959644179)) (node (lf 1035945575865442498) (lf 6567671468958578475016) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449927759) (lf 1062940778772693030) (lf 7449927759) (lf 7449927759)) (lf 3293509))) (node (node (node (lf 4764803079) (lf 3383707) (lf 4764803079) (lf 4764803079)) (node (lf 56628540203047) (lf 1004423672578670604) (lf 56628540203047) (lf 56628540203047)) (node (lf 5704933397) (lf 7748524298456525225992) (lf 5704933397) (lf 5704933397)) (node (lf 16577781975) (lf 909828284765110320) (lf 16577781975) (lf 16577781975))) (node (node (lf 3154255887) (lf 102264782405656) (lf 3154255887) (lf 3154255887)) (node (lf 1466419) (lf 105015977410608) (lf 1466419) (lf 1466419)) (node (lf 8389369941) (lf 7305757406889440149516) (lf 8389369941) (lf 8389369941)) (node (lf 139104127525053) (lf 8560235103986494619698) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10537312403) (lf 113254932742184) (lf 10537312403) (lf 10537312403)) (node (lf 94905178124558541550600218) (lf 1004418178912763974) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66527500754985) (lf 6936804515414115024916) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293461) (lf 1098992671576195142) (lf 3293461) (lf 3293461))) (node (node (lf 33537319477269) (lf 131955757547606) (lf 33537319477269) (lf 33537319477269)) (node (lf 120410416439435) (lf 7305577260705321746440) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577380161132323242088) (lf 9002857875967457067046) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3457359))) (node (node (node (lf 40133852209159) (lf 14631329882) (lf 40133852209159) (lf 40133852209159)) (node (lf 57728185999399) (lf 860290892853379092) (lf 57728185999399) (lf 57728185999399)) (node (lf 1761367) (lf 9002956938666584981512) (lf 1761367) (lf 1761367)) (node (lf 16712130745) (lf 990900775847247920) (lf 16712130745) (lf 16712130745))) (node (node (lf 26939175854089) (lf 981870486713860124) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416606357) (lf 860288695843356722) (lf 12416606357) (lf 12416606357)) (node (lf 138553297944732) (lf 990906276626792460) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105567) (lf 936857586492817464) (lf 2105567) (lf 2105567))) (node (node (lf 14429659287) (lf 102266258800686) (lf 14429659287) (lf 14429659287)) (node (lf 12685107357) (lf 1062960575552520266) (lf 12685107357) (lf 12685107357)) (node (lf 1925227) (lf 936857584076898324) (lf 1925227) (lf 1925227)) (node (lf 3260711) (lf 9003056054142271029322) (lf 3260711) (lf 3260711))) (node (node (lf 103914654638221) (lf 860264503768612872) (lf 103914654638221) (lf 103914654638221)) (node (lf 1695823) (lf 765686706665242632) (lf 1695823) (lf 1695823)) (node (lf 1153054011731804368) (lf 828755793683021866) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3318163))) (node (node (node (lf 10201669766) (lf 79169669365776) (lf 10201669766) (lf 10201669766)) (node (lf 15772115115) (lf 860280998456541222) (lf 15772115115) (lf 15772115115)) (node (lf 14363033752) (lf 8559955859918876213260) (lf 14363033752) (lf 14363033752)) (node (lf 16980599019) (lf 1062964968028782640) (lf 16980599019) (lf 16980599019))) (node (node (lf 7674566190327676371080) (lf 1134992876326420508) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 65424767508531) (lf 1098983324385181746) (lf 65424767508531) (lf 65424767508531)) (node (lf 1990887) (lf 765693303735009300) (lf 1990887) (lf 1990887)) (node (lf 1056893) (lf 9003002001051137835064) (lf 1056893) (lf 1056893))) (node (node (lf 10330428900450345582600) (lf 117659958689846) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1663171) (lf 1044956072647655516) (lf 1663171) (lf 1663171)) (node (lf 7584194667) (lf 9002956945263654748180) (lf 7584194667) (lf 7584194667)) (node (lf 3424567) (lf 9003074085033454960744) (lf 3424567) (lf 3424567))) (node (node (lf 10551816850932691550222) (lf 114362028195848) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 8781650092016033906830) (lf 945830694041813000) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 8117414162626811232298) (lf 2007157) (lf 2007157)) (lf 3309929)))) (node (node (node (node (lf 1597579) (lf 3424633) (lf 1597579) (lf 1597579)) (node (lf 2214797329) (lf 1004400582834143244) (lf 2214797329) (lf 2214797329)) (node (lf 133605361377491) (lf 8560117987306438590472) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147507) (lf 828760191729549360) (lf 8121147507) (lf 8121147507))) (node (node (lf 1946263563) (lf 9298113855443775946768) (lf 1946263563) (lf 1946263563)) (node (lf 855780147877691534) (lf 909820588183773226) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8191345281055680184474) (lf 936846588423585804) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672121417788) (lf 8560181060790966075442) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1220629) (lf 102259413696552) (lf 1220629) (lf 1220629)) (node (lf 1405154423445192728) (lf 945860937725395004) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 6912794663) (lf 1044916484390125588) (lf 6912794663) (lf 6912794663)) (node (lf 3260681) (lf 8560280145480326545468) (lf 3260681) (lf 3260681))) (node (node (lf 10537361547) (lf 14630469704) (lf 10537361547) (lf 10537361547)) (node (lf 8486466157489704943750) (lf 7453115184498247565320) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194343) (lf 9002812839971183280166) (lf 16175194343) (lf 16175194343)) (lf 3260743))) (node (node (node (lf 10134560903) (lf 1597475) (lf 10134560903) (lf 10134560903)) (node (lf 127005875364007) (lf 1062972117002059788) (lf 127005875364007) (lf 127005875364007)) (node (lf 64327672045589) (lf 936859782294880264) (lf 64327672045589) (lf 64327672045589)) (node (lf 2039929) (lf 1044936275599491120) (lf 2039929) (lf 2039929))) (node (node (lf 5301985295) (lf 117657945423896) (lf 5301985295) (lf 5301985295)) (node (lf 11289920815357227327522) (lf 122609103093808) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8389369885) (lf 8707709956493916209164) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513899808129212) (lf 8707854092572713254962) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14295441557) (lf 138546787188776) (lf 14295441557) (lf 14295441557)) (node (lf 138001260109979) (lf 1044957722384859206) (lf 138001260109979) (lf 138001260109979)) (node (lf 62129453998121) (lf 7748461254658811691028) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522841) (lf 8707908146763358076998) (lf 3522841) (lf 3522841))) (node (node (lf 51131384569869) (lf 136355548954736) (lf 51131384569869) (lf 51131384569869)) (node (lf 1053962173196812426) (lf 8559955857719852957704) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577380161132188991536) (lf 936859784308146214) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3293523))) (node (node (node (lf 40133852274697) (lf 16913031292) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727649128457) (lf 1004413777510744084) (lf 57727649128457) (lf 57727649128457)) (node (lf 14430134471) (lf 8707908112678497615880) (lf 14430134471) (lf 14430134471)) (node (lf 136905641238713) (lf 114362765885488) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10035244958226898321416) (lf 7822203199355556839452) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 2007219) (lf 1004411580500721714) (lf 2007219) (lf 2007219)) (node (lf 1827023) (lf 9002956940865608237068) (lf 1827023) (lf 1827023)) (node (lf 2056415) (lf 9002902921859335503928) (lf 2056415) (lf 2056415))) (node (node (lf 14429642887) (lf 113261375242286) (lf 14429642887) (lf 14429642887)) (node (lf 139100906021021) (lf 122609641062482) (lf 139100906021021) (lf 139100906021021)) (node (lf 7181262891) (lf 9002902902068126203924) (lf 7181262891) (lf 7181262891)) (node (lf 3244331) (lf 1044956073788506204) (lf 3244331) (lf 3244331))) (node (node (lf 6936696433977169445004) (lf 860278797419986952) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1504262753983447054) (lf 936842190108573704) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 7852679219) (lf 1044928579018031146) (lf 7852679219) (lf 7852679219)) (lf 3473761))) (node (node (node (lf 5033271307) (lf 1080943082922639376) (lf 5033271307) (lf 5033271307)) (node (lf 1941675) (lf 860288695038050342) (lf 1941675) (lf 1941675)) (node (lf 16644735128) (lf 6936723446222775697420) (lf 16644735128) (lf 16644735128)) (node (lf 16846315707) (lf 1098999263142838320) (lf 16846315707) (lf 16846315707))) (node (node (lf 936836693155217544) (lf 9298275991627431346204) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 101717107957927) (lf 1004411580903374904) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990851) (lf 7305676346494193844244) (lf 1990851) (lf 1990851)) (node (lf 17249050873) (lf 8117459208518689669180) (lf 17249050873) (lf 17249050873))) (node (node (lf 12416393367) (lf 963870381587365942) (lf 12416393367) (lf 12416393367)) (node (lf 1459221260487163908) (lf 1098999268176199772) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 13429788193594314408036) (lf 8707908119275567382548) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3359035)) (node (node (lf 1564833) (lf 1044940126038065160) (lf 1564833) (lf 1564833)) (node (lf 131955422773392) (lf 1098953083654111240) (lf 131955422773392) (lf 131955422773392)) (node (lf 13724936103172250681444) (lf 8560181056392919564330) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3260781)))) (node (node (node (node (lf 73733) (lf 3187075) (lf 73733) (lf 73733)) (node (lf 10805813393) (lf 1004406080392364044) (lf 10805813393) (lf 10805813393)) (node (lf 8929206034056162730178) (lf 7453331357280361742344) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986798647) (lf 114361155076144) (lf 7986798647) (lf 7986798647))) (node (node (lf 9887580933094851559428) (lf 837753097467265048) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8781505959233624260750) (lf 990896932791222314) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1810525) (lf 6936804511016068513804) (lf 1810525) (lf 1810525)) (node (lf 139105067180253) (lf 8560199075189475590194) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 83418980732527781374738436) (lf 589864) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136901614297241) (lf 1044940129527726140) (lf 136901614297241) (lf 136901614297241)) (node (lf 15638257831) (lf 7305712375291212873748) (lf 15638257831) (lf 15638257831)) (node (lf 3244301) (lf 9003056046445689634876) (lf 3244301) (lf 3244301))) (node (node (lf 14698111123) (lf 116562057658446) (lf 14698111123) (lf 14698111123)) (node (lf 7047028745) (lf 8559919828922833928200) (lf 7047028745) (lf 7047028745)) (node (lf 16040943791) (lf 936849888703348774) (lf 16040943791) (lf 16040943791)) (lf 3424585))) (node (node (node (lf 13355835527) (lf 1597480) (lf 13355835527) (lf 13355835527)) (node (lf 126456052433063) (lf 1004393986301149204) (lf 126456052433063) (lf 126456052433063)) (node (lf 14295916693) (lf 945870280084570120) (lf 14295916693) (lf 14295916693)) (node (lf 13872528070710259515448) (lf 909830483788398640) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13892722831) (lf 954846689523990552) (lf 13892722831) (lf 13892722831)) (node (lf 12282388627) (lf 122609640030256) (lf 12282388627) (lf 12282388627)) (node (lf 8389369885) (lf 8707754992490189996044) (lf 8389369885) (lf 8389369885)) (node (lf 1056879) (lf 9003074055346641010738) (lf 1056879) (lf 1056879))) (node (node (lf 1677910035) (lf 1080980466318344232) (lf 1677910035) (lf 1677910035)) (node (lf 9224227824150620029082) (lf 114362766843978) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 108807456308923179341512744) (lf 9002839851673342902292) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359007) (lf 990906280787542090) (lf 3359007) (lf 3359007))) (node (node (lf 85837127663780156267462668) (lf 1080980466318344264) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 614413) (lf 6567788562548890320904) (lf 614413) (lf 614413)) (node (lf 141303419347177) (lf 1044949473900167206) (lf 141303419347177) (lf 141303419347177)) (lf 3473751))) (node (node (node (lf 79791760605864921497911300) (lf 702640709391581200) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10994520702000933650442) (lf 990896931314827284) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14430036119) (lf 666609713886167052) (lf 14430036119) (lf 14430036119)) (node (lf 17249018041) (lf 1098989367538040880) (lf 17249018041) (lf 17249018041))) (node (node (lf 79724190736521) (lf 10469572636) (lf 79724190736521) (lf 79724190736521)) (node (lf 2007225) (lf 945860937054306354) (lf 2007225) (lf 2007225)) (node (lf 193522637176864) (lf 9003056020057410568204) (lf 193522637176864) (lf 193522637176864)) (node (lf 2023615) (lf 8707773031077955321912) (lf 2023615) (lf 2023615))) (node (node (lf 13745439023113) (lf 136351119769646) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980091037) (lf 127558315802728) (lf 16980091037) (lf 16980091037)) (node (lf 15906726059) (lf 945870280889876500) (lf 15906726059) (lf 15906726059)) (node (lf 3211569) (lf 1099005866386817128) (lf 3211569) (lf 3211569))) (node (node (lf 8117414155484147122316) (lf 122604673695752) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 131405666967751) (lf 8707628889501600137224) (lf 131405666967751) (lf 131405666967751)) (node (lf 16443662547) (lf 7453286339975785627690) (lf 16443662547) (lf 16443662547)) (lf 3162467))) (node (node (node (lf 9597722763) (lf 7895990169053459496976) (lf 9597722763) (lf 9597722763)) (node (lf 1941693) (lf 122609506500646) (lf 1941693) (lf 1941693)) (node (lf 12765696388745191309338) (lf 7453250294686092181516) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 9298289549712696230074) (lf 9002839868166017318962) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570207763) (lf 954858784151683112) (lf 5570207763) (lf 5570207763)) (node (lf 100617327796375) (lf 122609506648120) (lf 100617327796375) (lf 100617327796375)) (node (lf 860261) (lf 8117333085738890510356) (lf 860261) (lf 860261)) (node (lf 3162371) (lf 936859785784541244) (lf 3162371) (lf 3162371))) (node (node (lf 12416393365) (lf 113262180548666) (lf 12416393365) (lf 12416393365)) (node (lf 56630687899719) (lf 1099005865245966440) (lf 56630687899719) (lf 56630687899719)) (node (lf 16980517101) (lf 8707628905994274553894) (lf 16980517101) (lf 16980517101)) (lf 3178813)) (node (node (lf 1564827) (lf 1098953083654234120) (lf 1564827) (lf 1564827)) (node (lf 1728595) (lf 936846588155150344) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250566740) (lf 8117477213021594533930) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3441009))))) (node (node (node (node (node (lf 155655) (lf 3178869) (lf 155655) (lf 155655)) (node (lf 1564815) (lf 860278797688422412) (lf 1564815) (lf 1564815)) (node (lf 12470512451469814947858) (lf 9002812823478508863496) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16443662549) (lf 1044949474168602666) (lf 16443662549) (lf 16443662549))) (node (node (lf 13624270987) (lf 113259361976336) (lf 13624270987) (lf 13624270987)) (node (lf 61026184060971) (lf 1062972118746890278) (lf 61026184060971) (lf 61026184060971)) (node (lf 121510733373595) (lf 114358604922892) (lf 121510733373595) (lf 121510733373595)) (node (lf 70926889558077) (lf 8560136024794692288562) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14161191059) (lf 100060390408232) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 1062954527768805432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7449944167) (lf 828743699055116308) (lf 7449944167) (lf 7449944167)) (node (lf 3285391) (lf 990906279848017980) (lf 3285391) (lf 3285391))) (node (node (lf 1269787) (lf 136351925076026) (lf 1269787) (lf 1269787)) (node (lf 118211393151111) (lf 6124949611188743929864) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584210991) (lf 945847186716229670) (lf 7584210991) (lf 7584210991)) (lf 3195205))) (node (node (node (lf 1006706695) (lf 3506557) (lf 1006706695) (lf 1006706695)) (node (lf 417827) (lf 945860934504169484) (lf 417827) (lf 417827)) (node (lf 1744981) (lf 8707709954294892953608) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 1098976173398310960) (lf 16712130743) (lf 16712130743))) (node (node (lf 85771571798154) (lf 1134990677302902808) (lf 85771571798154) (lf 85771571798154)) (node (lf 1369155862660497448) (lf 105015306240048) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 51133398294557) (lf 8560117989505461846028) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224653533) (lf 1044949474705473586) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 86321931657363) (lf 16107044904) (lf 86321931657363) (lf 86321931657363)) (node (lf 67624059232307) (lf 1099000917242314812) (lf 67624059232307) (lf 67624059232307)) (node (lf 15503777959) (lf 8560090972305744085012) (lf 15503777959) (lf 15503777959)) (node (lf 3195157) (lf 990906280519106630) (lf 3195157) (lf 3195157))) (node (node (lf 1286173) (lf 131955623329876) (lf 1286173) (lf 1286173)) (node (lf 7181393995) (lf 6567707497755597504520) (lf 7181393995) (lf 7181393995)) (node (lf 1974385) (lf 936852087726637094) (lf 1974385) (lf 1974385)) (lf 3359055))) (node (node (node (lf 1122313) (lf 13826023502) (lf 1122313) (lf 1122313)) (node (lf 26940786663433) (lf 1004400583371014164) (lf 26940786663433) (lf 26940786663433)) (node (lf 16443416725) (lf 8117513223126915891208) (lf 16443416725) (lf 16443416725)) (node (lf 16712130805) (lf 1062952873400696880) (lf 16712130805) (lf 16712130805))) (node (node (lf 13892968591) (lf 10469310492) (lf 13892968591) (lf 13892968591)) (node (lf 133602945163411) (lf 129757338239024) (lf 133602945163411) (lf 133602945163411)) (node (lf 138553297944788) (lf 8707773006888699510796) (lf 138553297944788) (lf 138553297944788)) (node (lf 2105595) (lf 8560136028093227171896) (lf 2105595) (lf 2105595))) (node (node (lf 10268893331) (lf 1117024657037197352) (lf 10268893331) (lf 10268893331)) (node (lf 1423205656064114716) (lf 1044946171204288575) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16108036326) (lf 8560136008302017871892) (lf 16108036326) (lf 16108036326)) (node (lf 3162407) (lf 8560280153176907939914) (lf 3162407) (lf 3162407))) (node (node (lf 121506572230797) (lf 9298276037806919712880) (lf 121506572230797) (lf 121506572230797)) (node (lf 761869) (lf 8560036922513145774088) (lf 761869) (lf 761869)) (node (lf 1153054011731837160) (lf 8707854085975643488294) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3473755))) (node (node (node (lf 83572548509830) (lf 819734300642836496) (lf 83572548509830) (lf 83572548509830)) (node (lf 11745452171) (lf 1062972117538930708) (lf 11745452171) (lf 11745452171)) (node (lf 16711868569) (lf 936830095748923404) (lf 16711868569) (lf 16711868569)) (node (lf 8389615675) (lf 134154378182704) (lf 8389615675) (lf 8389615675))) (node (node (lf 114909770817677) (lf 131951865233436) (lf 114909770817677) (lf 114909770817677)) (node (lf 1499191) (lf 1062947375842582578) (lf 1499191) (lf 1499191)) (node (lf 942187) (lf 7748380189865518874644) (lf 942187) (lf 942187)) (node (lf 2105473) (lf 9002956965054864048184) (lf 2105473) (lf 2105473))) (node (node (lf 10330320810210796666888) (lf 12214403126) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1564855) (lf 1062972121699680338) (lf 1564855) (lf 1564855)) (node (lf 15772246187) (lf 8117513229723985657876) (lf 15772246187) (lf 15772246187)) (node (lf 3309875) (lf 8707908158857985982556) (lf 3309875) (lf 3309875))) (node (node (lf 221207) (lf 891817738707189768) (lf 221207) (lf 221207)) (node (lf 8191291231262545068174) (lf 891787497708060680) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846315699) (lf 8117396148228301717546) (lf 16846315699) (lf 16846315699)) (lf 3178857)))) (node (node (node (node (lf 1204359) (lf 3342709) (lf 1204359) (lf 1204359)) (node (lf 2214830105) (lf 105012756086796) (lf 2214830105) (lf 2214830105)) (node (lf 118211795902611) (lf 936849886690082824) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980549845) (lf 8707908131370195288106) (lf 16980549845) (lf 16980549845))) (node (node (lf 7453250302387237781643) (lf 131951059927056) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122137102) (lf 860285396771553322) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 138003407855771) (lf 1098955282677366796) (lf 138003407855771) (lf 138003407855771)) (node (lf 68726792364093) (lf 936857586090164274) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14161240211) (lf 1116992771199516712) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136297) (lf 1004411581171810364) (lf 66524279136297) (lf 66524279136297)) (node (lf 7449927751) (lf 114359141793812) (lf 7449927751) (lf 7449927751)) (node (lf 3383707) (lf 8560235109484052758588) (lf 3383707) (lf 3383707))) (node (node (lf 6107127827) (lf 13825065032) (lf 6107127827) (lf 6107127827)) (node (lf 963883583311200390) (lf 6789032397843495747592) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449731119) (lf 1098969576328527910) (lf 7449731119) (lf 7449731119)) (lf 3342661))) (node (node (node (lf 2617368583) (lf 3408255) (lf 2617368583) (lf 2617368583)) (node (lf 88859811084653856798556166) (lf 1044940126306500620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 64327135158293) (lf 8117459179931387346952) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 114361557778480) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301739535) (lf 10201137176) (lf 5301739535) (lf 5301739535)) (node (lf 32439284424723) (lf 108864469516336) (lf 32439284424723) (lf 32439284424723)) (node (lf 6241820701) (lf 7453331359479384997900) (lf 6241820701) (lf 6241820701)) (node (lf 9445872513900345131228) (lf 8707809056576439468082) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14295408787) (lf 116553870278696) (lf 14295408787) (lf 14295408787)) (node (lf 94905178124557991190806554) (lf 990900782491205702) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 57731139051561) (lf 7305739396888977145876) (lf 57731139051561) (lf 57731139051561)) (node (lf 3326229) (lf 8560280150977884684358) (lf 3326229) (lf 3326229))) (node (node (lf 33537050976269) (lf 138552827412566) (lf 33537050976269) (lf 33537050976269)) (node (lf 1053962173398212802) (lf 936830095480487944) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13577312605488510992432) (lf 936857585284857894) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3539279))) (node (node (node (lf 13745036271621) (lf 16107724912) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727112241161) (lf 891817739512496148) (lf 57727112241161) (lf 57727112241161)) (node (lf 1540295949585891398) (lf 8560280116893024223240) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 141303956283625) (lf 1044943972181000240) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 26939175837705) (lf 1134992876326158364) (lf 26939175837705) (lf 26939175837705)) (node (lf 16443187379) (lf 846774590708875314) (lf 16443187379) (lf 16443187379)) (node (lf 138553297895580) (lf 1044949472155336716) (lf 138553297895580) (lf 138553297895580)) (node (lf 2105535) (lf 8117459206319666413624) (lf 2105535) (lf 2105535))) (node (node (lf 12282159251) (lf 837765193034842158) (lf 12282159251) (lf 12282159251)) (node (lf 16980091067) (lf 1062972121162809418) (lf 16980091067) (lf 16980091067)) (node (lf 7449976939) (lf 7748524305053594992660) (lf 7449976939) (lf 7449976939)) (node (lf 3309863) (lf 9003074068540780544074) (lf 3309863) (lf 3309863))) (node (node (lf 121506840682637) (lf 1004379691844468744) (lf 121506840682637) (lf 121506840682637)) (node (lf 61028197556295) (lf 6936741458422261956616) (lf 61028197556295) (lf 61028197556295)) (node (lf 1153054011597586640) (lf 909820588183650346) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3375457))) (node (node (node (lf 10201727113) (lf 927820693310341136) (lf 10201727113) (lf 10201727113)) (node (lf 1053944579064422538) (lf 105014500917286) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 136353804877976) (lf 8707529812508821061644) (lf 136353804877976) (lf 136353804877976)) (node (lf 16980599003) (lf 1098993765584617520) (lf 16980599003) (lf 16980599003))) (node (node (lf 936828446616682632) (lf 8043735265026314502172) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93694038668630720082395158) (lf 1099000916571226162) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1892547) (lf 6567806583544469602324) (lf 1892547) (lf 1892547)) (node (lf 8658034801) (lf 8707908139066776682552) (lf 8658034801) (lf 8658034801))) (node (node (lf 84122774184073) (lf 131953610063926) (lf 84122774184073) (lf 84122774184073)) (node (lf 1728707) (lf 1044957723861254236) (lf 1728707) (lf 1728707)) (node (lf 8389501035) (lf 8560280123490093989908) (lf 8389501035) (lf 8389501035)) (lf 3506487)) (node (node (lf 1319067) (lf 122609506254856) (lf 1319067) (lf 1319067)) (node (lf 132505178595473) (lf 990866690986606600) (lf 132505178595473) (lf 132505178595473)) (node (lf 68727329415253) (lf 8707709972986590625834) (lf 68727329415253) (lf 68727329415253)) (lf 3342697)))) (node (node (node (node (lf 106662426919046) (lf 3449251) (lf 106662426919046) (lf 106662426919046)) (node (lf 270361) (lf 860288693293219852) (lf 270361) (lf 270361)) (node (lf 120410953375891) (lf 8707691939896383438856) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147495) (lf 846774590507466800) (lf 8121147495) (lf 8121147495))) (node (node (lf 1140957189) (lf 702645107438092312) (lf 1140957189) (lf 1140957189)) (node (lf 1071961176664260774) (lf 909832139498405930) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956933029675162) (lf 8560090967907697573900) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245805) (lf 8707755013380910923826) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 15944596496403) (lf 954865381221548072) (lf 15944596496403) (lf 15944596496403)) (node (lf 11511308765289750265880) (lf 1004418178241675324) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16040927463) (lf 1062930883168043028) (lf 16040927463) (lf 16040927463)) (node (lf 3293449) (lf 8707854098070271393852) (lf 3293449) (lf 3293449))) (node (node (lf 12550643867) (lf 16107044936) (lf 12550643867) (lf 12550643867)) (node (lf 7047028807) (lf 936825697433911304) (lf 7047028807) (lf 7047028807)) (node (lf 16175194319) (lf 6936804525309719674918) (lf 16175194319) (lf 16175194319)) (lf 3293511))) (node (node (node (lf 11208302727) (lf 13087408144) (lf 11208302727) (lf 11208302727)) (node (lf 127005338427527) (lf 1098983321835044876) (lf 127005338427527) (lf 127005338427527)) (node (lf 7852433429) (lf 8560199052099731406856) (lf 7852433429) (lf 7852433429)) (node (lf 70926621122665) (lf 1062950674377408560) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 9731956875) (lf 131951596797976) (lf 9731956875) (lf 9731956875)) (node (lf 11289920813158002606098) (lf 13959159856) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8389369941) (lf 9002857861673805905932) (lf 8389369941) (lf 8389369941)) (node (lf 9335178535360133824700) (lf 9003001997752602951730) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14295474325) (lf 954876376337989672) (lf 14295474325) (lf 14295474325)) (node (lf 138001260044443) (lf 1062972120894373958) (lf 138001260044443) (lf 138001260044443)) (node (lf 66527500509225) (lf 8117396136133673811988) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391773) (lf 9003056051943247773766) (lf 3391773) (lf 3391773))) (node (node (lf 85837127537679366701088780) (lf 138554572243056) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8634058124478159274122) (lf 8707529810309797806088) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192107241) (lf 8560199068592405823526) (lf 132507192107241) (lf 132507192107241)) (lf 3342675))) (node (node (node (lf 40134926016521) (lf 131954482479176) (lf 40134926016521) (lf 40134926016521)) (node (lf 57728185999369) (lf 122609506353172) (lf 57728185999369) (lf 57728185999369)) (node (lf 16577650899) (lf 9003056017858387312648) (lf 16577650899) (lf 16577650899)) (node (lf 16712114361) (lf 990902974870536240) (lf 16712114361) (lf 16712114361))) (node (node (lf 10035244966473436872716) (lf 100066027552796) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 16443138197) (lf 909832140035276850) (lf 16443138197) (lf 16443138197)) (node (lf 23623368796) (lf 8560280119092047478796) (lf 23623368796) (lf 23623368796)) (node (lf 2056383) (lf 936859785516105784) (lf 2056383) (lf 2056383))) (node (node (lf 14429905047) (lf 116559910174766) (lf 14429905047) (lf 14429905047)) (node (lf 1548445) (lf 120960238452799) (lf 1548445) (lf 1548445)) (node (lf 16040960235) (lf 8560199058696801173524) (lf 16040960235) (lf 16040960235)) (node (lf 3309867) (lf 1062970472298020956) (lf 3309867) (lf 3309867))) (node (node (lf 8117288054694580748428) (lf 1004393985495842824) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 114912858300615) (lf 7748398197666958622728) (lf 114912858300615) (lf 114912858300615)) (node (lf 7718199347) (lf 1098971775351783466) (lf 7718199347) (lf 7718199347)) (lf 3490145))) (node (node (node (lf 2885804043) (lf 1116971880478474256) (lf 2885804043) (lf 2885804043)) (node (lf 12684976269) (lf 1004403883113906214) (lf 12684976269) (lf 12684976269)) (node (lf 1794139) (lf 936839991353720844) (lf 1794139) (lf 1794139)) (node (lf 16846250203) (lf 1062977062656868400) (lf 16846250203) (lf 16846250203))) (node (node (lf 1204243) (lf 819750793317302312) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 909832140437930040) (lf 101717107957911) (lf 101717107957911)) (node (lf 133056612319426) (lf 7453250299084138692628) (lf 133056612319426) (lf 133056612319426)) (node (lf 17249050865) (lf 8560181066288524214332) (lf 17249050865) (lf 17249050865))) (node (node (lf 88520954912905) (lf 7822347328837284118582) (lf 88520954912905) (lf 88520954912905)) (node (lf 1630279) (lf 1099000919389798492) (lf 1630279) (lf 1630279)) (node (lf 139104396091627) (lf 9003056024455457079316) (lf 139104396091627) (lf 139104396091627)) (lf 3391803)) (node (node (lf 1826977) (lf 1044957718224109576) (lf 1826977) (lf 1826977)) (node (lf 131955422773392) (lf 6936777487219280986120) (lf 131955422773392) (lf 131955422773392)) (node (lf 13724936103172250681428) (lf 8707755008982864412714) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3309933)))) (node (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 10805780625) (lf 1004411577950584844) (lf 10805780625) (lf 10805780625)) (node (lf 8043744303020015894674) (lf 936852085713371144) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986667575) (lf 945853783786012720) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321394720907) (lf 10200875032) (lf 86321394720907) (lf 86321394720907)) (node (lf 26941189333009) (lf 1044940128319766570) (lf 26941189333009) (lf 26941189333009)) (node (lf 6241869909) (lf 7305739392490930634764) (lf 6241869909) (lf 6241869909)) (node (lf 139105067049149) (lf 8707773027779420438578) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10182981046451145187346) (lf 13825065000) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 16711622809) (lf 1062952873400721468) (lf 16711622809) (lf 16711622809)) (node (lf 16040911047) (lf 7453286327881157722132) (lf 16040911047) (lf 16040911047)) (node (lf 3260685) (lf 9003074060844199149628) (lf 3260685) (lf 3260685))) (node (node (lf 12550627467) (lf 131955220676686) (lf 12550627467) (lf 12550627467)) (node (lf 1477237857281687560) (lf 8707493781512778776584) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16040911055) (lf 8117396146029278461990) (lf 16040911055) (lf 16040911055)) (lf 3457353))) (node (node (node (lf 11208417415) (lf 13087653934) (lf 11208417415) (lf 11208417415)) (node (lf 126455515504774) (lf 860280997248581652) (lf 126455515504774) (lf 126455515504774)) (node (lf 134705007206611) (lf 990906276358357000) (lf 134705007206611) (lf 134705007206611)) (node (lf 13872496543863466164280) (lf 114361826246704) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11745222795) (lf 9298113859841822457880) (lf 11745222795) (lf 11745222795)) (node (lf 16308953267) (lf 120959097602096) (lf 16308953267) (lf 16308953267)) (node (lf 139103053766869) (lf 9002902897670079692812) (lf 139103053766869) (lf 139103053766869)) (node (lf 1007735) (lf 7305757431078695960632) (lf 1007735) (lf 1007735))) (node (node (lf 1677910023) (lf 1117009263874179112) (lf 1677910023) (lf 1677910023)) (node (lf 9224227824150619963546) (lf 122609506795594) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 108807751456828358694338600) (lf 7305757411287486660628) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440927) (lf 1044949476316086346) (lf 3440927) (lf 3440927))) (node (node (lf 85837127663781805736230924) (lf 1117009263874179144) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 7315628107) (lf 6789149491433807593480) (lf 7315628107) (lf 7315628107)) (node (lf 132507057856721) (lf 1062963872409681958) (lf 132507057856721) (lf 132507057856721)) (lf 3490135))) (node (node (node (lf 79791760605869319544422404) (lf 6862891436130552741904) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10994736881380318601250) (lf 1004423673115541524) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 16577650839) (lf 6567707499954620760076) (lf 16577650839) (lf 16577650839)) (node (lf 16712016057) (lf 115462680231984) (lf 16712016057) (lf 16712016057))) (node (node (lf 114908697059469) (lf 113260167282716) (lf 114908697059469) (lf 114908697059469)) (node (lf 1548437) (lf 1004418177570586674) (lf 1548437) (lf 1548437)) (node (lf 23623368736) (lf 9003074034455920082956) (lf 23623368736) (lf 23623368736)) (node (lf 1958111) (lf 990906279579582520) (lf 1958111) (lf 1958111))) (node (node (lf 31337759301641) (lf 138550143057966) (lf 31337759301641) (lf 31337759301641)) (node (lf 516155) (lf 134155385569396) (lf 516155) (lf 516155)) (node (lf 16040943819) (lf 990906277163663380) (lf 16040943819) (lf 16040943819)) (node (lf 3244337) (lf 1099008065410072684) (lf 3244337) (lf 3244337))) (node (node (lf 8117414157133615890572) (lf 860285394489851912) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 114912858267791) (lf 9002776794681489833992) (lf 114912858267791) (lf 114912858267791)) (node (lf 16443662515) (lf 8707664936990316838954) (lf 16443662515) (lf 16443662515)) (lf 3195235))) (node (node (node (lf 10403029131) (lf 100065222246416) (lf 10403029131) (lf 10403029131)) (node (lf 1941645) (lf 1004418176765280294) (lf 1941645) (lf 1941645)) (node (lf 121510733439179) (lf 9002776796880513089548) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 7305757427780161077298) (lf 2072701) (lf 2072701))) (node (node (lf 5570453523) (lf 963865983540641832) (lf 5570453523) (lf 5570453523)) (node (lf 135801968418983) (lf 945860937456959544) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852630117) (lf 8560054943508725055508) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 8117477222917199183932) (lf 3187075) (lf 3187075))) (node (node (lf 10805780617) (lf 116560715481146) (lf 10805780617) (lf 10805780617)) (node (lf 12027664488512367419398) (lf 1099005867393450088) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 138554573168874) (lf 801731996492890150) (lf 138554573168874) (lf 138554573168874)) (lf 3326269)) (node (node (lf 1826971) (lf 1098983321566609416) (lf 1826971) (lf 1826971)) (node (lf 50033618231379) (lf 7748434226463977652232) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028083) (lf 8560199070791429079082) (lf 139104933028083) (lf 139104933028083)) (lf 3457393))))))
set_option maxRecDepth 524288 in
private def p37243 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd9c183430986ce0c2220ec36f08390cee1b2833a86730d9419c442586de109220fc36f083d0e4e1b5839288c3134c230430186ce0c02182c36706090e461b58390871b0dac1c6438f86d60e3a1d9c36d07650ed61b683b488470dbc211449b89a2126a24bc4d1092d125626884948933134424c4f7d86da3df21cac36b0729423618e908ca08b0dbc8224fbf86ce3efa85ac5990b9942ce07d82b7201e048a858c0f3007608fa857c169215b1f4c399c8170e650a6611d82410a420a62855c295018602ec03350a980460dd2853d0610245429607e9062a1471dbc3dfc7d90f7d1db640b876ca14338dc3458e38a13f16642e3509d843e03ca84dc5f921330dd484bc78d1019370e07d906299cf339c6e150958e5a2032849c03b211e08fa848c5250a3a19822bbc57709ed3ec60d08fb0872b010c2938394a11f030c05f8016a11b0d9c313814b0609422e6898e43035e3222844c66f09861aca843c8af12ce0c3448e442186de1082673c42b086e339a842c36901763ed2841c189037142060d080b7041541fe37884af20da084c3ed81b90e771e0c39d447b87fe11ea83ec21f030941ee338833aa0f3134c23550778a3a152283ac5950b2613da839c36702960c02838c6f109b618ec837c7d3102b205c40a506d842612bc26d506ba0d6227c1888904a0d70c4c18788aaa0d302940ee5065984a2e740d78bb4976741945c2cbb3036606d45c24bb3976606bc5cd50678a3a1512832cbab172206c46114cc987760f246644f619ae610b47b0506380460484830d01706e910862f48420a0a3414445c505f832a028c0ea4f138dee15f43584dc399d610b46e14d4b9a9610b4789505d9a3210b473744218222108282dc36d0ace13da82cc4ef0022090219ec3650679415e0f781f90309415601b8066a0a7154c03984e904c21f943acc7810eb14146494830d12e1413e0fb8205030941360838422a097410c823504989a611ba823c0370481411626884d30839410e29285210dc94106132833a856f089c15b503f8436061281ec36f020e108281dc67106793f4e37b8fd2a0730dbc21050378af613da81ac50b005a14fc819c05f20631fb438bc7cd0e2d40be0bd806ca05b0c1c0a5815300d940ae1b5851b072140a628e823c867f0d9419f502786ca19c419f5025843a0294078429b86d20a6a811c4fd0a7d0976112807304b9408614b901f8b42167427b4cd9844a01cc1314cc39986407c1dd8cd8a03f0ee46614cc7873a13f41ba4cc3998e0f14661501d8dd61a4a80dc22500f6098a3c6c7cd0f191cb63e6872ca0330c4c2fc50178f1e1cbe3c0872e988f311c2158c52a02b13ac276867c9043149c410428d8b0e0d8c15180ad0519404e05d80f0a0231bcc26e46b9814a028c35c803b002d403e07a8724a01b3fd437a86e4a0170dac26a84d307294026325865b0dc91d8603d826081eb20743b040ef81ea07cc0775007854221ea802c21f017a03b2801c4f70bfe15fa800c11108490bc61b082f09fff1c4c3c342c7802e3e2416383049ffb020c1d84ffb833206541d8475b905a1d6a7fcc4dd036e3fde3e88737904a1cda7fac66d0cd613da7f9c0bb01e53fc604183b29fdf39941dd8e549fdb3fb41de83bb19a13fb67a083c919813fae2b183af0ce613da61acc43077630d27f4c66f09861ad27f3c18b08f93f962c382a10b650fa626a80c707d13f8e04183b49fc3130c7efc35d0d6d3f761e283c719a13f6e66683c91ead3f6605d80ee8faf1f643eb4fd78cd206441954fd586ca19e47e9c5930dc9077e26883650cf61b920eec1dd03de077a7e8c43701f6048a7e7c51500620e0a7e6c08909de13ac1378fcb8336005a389c81f0e253f262cc85ca9f8f19c437247318f7220b43984fc589d21fc440e87dc886b1a2421a85fa9f87056c09047898f121fce40887f29f831a2c2fd47078e0e202c2fd4fbf8c62055c1824fbd8b7a16dc3724fbb885e03f40914fb9842607b426d873d105a1f3a395c5d301fa1022327c7fb0e551916322864f0dc93ede2cb85ca9f6b166414d4fb386c2050430d82f30c821dac41688129f6319bc24b4faf8a863eb632486590dc93ea61b68fa89f57147417c85cf807e09022e4c5c90d96173a7d4c567011a0eca7d3cfa71a960b746964fa785c20b6469e4fa58cf20cea7d1c1030202082a7d0c761103a201a1f4c5a307d13e7e1b482989edf13542d183ec8d7307040e480a3041604047b746b78d6e1b1c35c4f6f814e005c0e081c91edd3e7602080169f37052c18c81848f2f13541f447918f9a1e5a37fc6ff0f213e663c8881d0fcd1e9640087a48ea320743a84f97829a082a3d9c7070f651fa628583808e071c0c3f447658e0e1d923c9c7030f251d2640f8748852b0da414a4f958e92207c3a94747903a1d1a7c9c7630eab20443aa4f918a1a14fa7c7c0db1f1b1f54390c8010e413e2e0a88155002d3e260a9814f002d3e1e26880bd0172005c2098497092a158c1d94f858292051c00b4f838cde066424b482180860902387c775105a2082386c5870de602b410c84dd0f9e1f54387870d0f821c843ff847d01ae0f0c2d84f8183e207e40ed4f7f878e0ef476c4f7d832a06641da4f7b877a0f2476e4f7986da0ef41e48f029eef07cc0fd81da9eeb213c41b82a3107d3dce36786cd1ee300ec7b7c03f0415) (ReplayFast.packedGroup 6 0xcae0c48667065546ce3178308a3631bb425184dca35f12841d18f3ca29b08648a651ad8432137a8d5c61f028a0bca8d4c4b50375469e0a1861908a146961cc8e4e8e770d0c39d5171868645c28d1c7d30faa20543ff86410d8616b28d0cf89002e0af418251878622461a8cfc311233b050430d82f2a337055c2305199842e05aa8cbc6190c79461e0a09186a32b064c0ea4f4999860ef41e48f488217043c085820aa327104c2665191881611ca8c7c4b109661284479518d87da0fc28c5c13703a923c625884b3095623c28c4c00d00d9461e3789115842e44528c2c197069a07528c1c365032e082a8c0c197067d45fe2d180c707d50bc60a282f0a2870d548a150e78cd2439a8bec09904223f6c8bdcf8d01ad04fe0cb813ea2f3030c119829a825704ac00b47418e82035a8bbc2192213442406c51678b46459a8bad0bd07e945ce0f3832c8e731ce40dc51718ae61cea8b7c3d322db1eb43ea505189b6414434950538dda414a8b5d08f053545a61b7836d0929459e063829aa2cb065c0ec42f18c3e0bc239ec73d02d5446688c87aa8f5f1cfc3d75163833a082a39cc7390ef51cee0c486670e7606ea39ec7330e7945861338f9ea2bf1c0c3ef515d8e5a1d5a85ec0c72179456e3848756a26f0d9489b5159a0a2136a8abc1fb01e545562be85ca82db084c08c816d20d9454e05b80f0a2a3068c19e514f8436076a3e1c7c30fa1453605780d68e4715cc391514b8dee15f47e450278da620a209fc265204d04f609f813d056e45263b28704a243062489051478326065400b5121868644823a0c7210e81451611483068f531f0c3d45143832e409a8a0c4df02db42b40b6513f8d921b4435a4c8999120ee4642513d8c521b9289dc3a32273163c1e951378cea0cf489ac5e30dc944ce7be83eca24b065c8925131807201a2897c3c7077a395a391c0ad0b0e1c8a896c7d30f3b1e741cf512b84223f6c878c34321e144a639087d509b1449e37684dca24b099441491238da60cfa890c66706593e5e2698f96a23f1e7c3ea511d824e005a88dc4c108d544663dd8452a22f086402a911589be444e856816aa2230624887c1bb221b1cdc3e884d8a217015406d91099f1a137a883c2010309441633483a308f9440e1348568a2033e2418350ff816a0f5287ec67b093543ee08c8168a1f3028400b50f786f243d630f90f3828a114a878c189096a084c3e88737013206ea877c21f01d543b60a58304a1d702e407950e9817620a61328f9e8f0315cc37584bd031619941d186950f0211f239dc6950e7620a2873c19108f943960a58306a1c700dc11f50e18a3a08fa86fc18300dd43762cb80bd0b9a42041f550db8332126286cc52707251e063c08826a1af086c09981d6a1ab43242d84735823206e22dac7350f9516be2da86bd0b5d434e05d8f9ea1a302ec85f50cf837643367fb84dca19716141bc83d4a193200c26f50c786f20e7a862d02100d5430e05480d888f7062c332847a90071f5c40150c18176099485fc5991f3d42f62d18f9ea177163c14750b98a3a411a840c51b0a91414e26d869520a31fec3e850419f1a03627c3c7d302863e1a81ac78d0e8540b63ac8744a04300cc01a820a9f1f1c243a148059f1e42da3f2c1ed0fc91c8e06b85b10e462012803c59707d53fe600680669fd7140c84d4fdd8cca3f9a7edc6ed1fa712d426d4fd18ef61bb425a87d709b53ece2cc82969f0f1ccc0b54cc78d2613fc34a4833816e3e1a418c22520a50b1e1b382c68e1b1284386482f86ce40b2416c369204120ae1cd9034904b084c7fc48238de2136a21ac4ff0869207e1888fb2903b3f747ed481789a24202408c01d198d202e3368fd290030da482047d9a0d641423e6c2a5200d1d862aa87608f930db47f5478380463f42159c2270565097e112825e84c708941314261844a0982179c36105e508c61118230845f088c117428f86c60a3a177c36105dd0ae611382b8856b089c15a473f8f061cfa39ac7830e691c8e3c1872283db1f640f647398fb21ce23c0c7d90f91002e3c0800a8eff1e043bf47198f021c623b4c7810ed11c263e687088f6b1f343da47ff90021ffa3d6c8010f591e7e400879e8f77205c3dd479d902e1e723fdc82510451f0e41287c28f4720943d14777904a1dda3f0c82d0fc11c2e416870a8f8320b43e047b9905a1ee23d3c82d0f4d1dd641687748ed720b43b547f98ff6202a3b9c7fb0ee51d7e408875e8e3b204438e4591903e16423b8c81f0ee11d7640f875c8fbb20743ee46fd903a1bf23d8c81d0f611b1641786c48fcb20cc36247e390621b123f0c82b0d8916463fc859089d31f8427447df8fbe13a23eec7dd09d11d163f284e88e871f8c27441ed8e8607b23a0c74103d91cfe3a281ec8e7b1cfc0f6470b8e7a07b2005c70b00151c26384800a8e0b1c1400547018e02002a37ec6fd00150cbe1af832e86570d7c195432d86be0cb27d8c4d11f6141ee1b2907aa0770d9481d504d86de413285bc2192021406e2aa901a9ff70db47fd4ffd86da3ff2800c5e920013f8e1b68fe29faf0d7c7eb4ff186da3fc27dac3691f693e961b28fa49f07130c7c1429786d20a5a14ec36905390fb626a83ec8927134424943b786da0eda1d8c36d07610ebe1b683ae87cf13541f343e589aa0f921f5c4d507d50c0e1b38302860f)) (q (ReplayFast.packedGroup 6 0x1d0a56bc427044e0d941b48367047a13ac11d800d04de1414276800f05ba0b645348aa5164a10cc216832516ea2da4569842308fe2d42529c91b044e0d941b4826f06ce175456b82d9064218d484d8427086e10c42158a4d14ba2964211847f14a628fc1928ad295af17b41b2836904de2bcc5488a4905ca10dc13e837523ee1e1248dc22706ca0da413782db05c60b7c5798a9116122bc42ea832515a62bdc1d983b5079a1fa43cc86ff0ed21e1415c837501fe10c457f879588fe2c0a202c227003a47b48e489e706ca0da41b3823d09d608ec006826f0a0a009410181f502b610145798a91030a0b8c16f8b0915e217541928ad315ee0ecc1e687e90f321c6402f8255155510160ad91ed2392279c1b48367047a08ec006802505b60b7416c8405149e483459c4405844e00741b284eb06d209bc2828405147e293453483250baa246c07f8a5915a6294c1d983b508fe0f3452e87e908621a34383879495a71554816901a92370d941b4826f147e089c15c87670f221c241c0807b079a0ecc529440582b60d9407d9063086e2a94592832512f50ac600e91ed23921e4c4f3836506d20d9c11e84eb04760034137850509da003c01291ef04b6487436b81fd15a62b3454782db05ba08945228aed086e0dd43c286ff07020e0c1e6844d07662b5c2aa807b0fba1bf42028add055f40e421284390931096e3c9921d239247b436783670dba0da4185823b047a47bc012800d09d6141412d8ad313be007412b82af1056056c0b187d914c22912157c30b040607d41b3863920d62ccc576425b86ca0da413789e70616080c0fa8367044e246c00e825724422d8c12d805f0e221c643f790230c7241ac0c2891305c60ac451b8b39154a09fc8fb425b84ae0074113830b06ca1b3c1b386dd06d2056c0b183110fb2408c47c89130cc21f9c15782e30dfa096c51f522186ce241a5b1c257003a089c185820306ca07d41b38b6300be1c4438c87ef204641ac0c281311226231c15780950df92d8e12b801d044e0c2c1b286cf06ce1b740ad816306221f6481189130cc21f9c15782e30dfa01cc51f491b93b2246c4e6836513b6094c5b1827d13ca487e192891296c70f244fc491b86ca1b84367827f04f6171c4fc89e513b616ac192825312352cce171818494c30b8c33049e7872e0e744f34793a43e2a7c8e489f5040e07d43c98b7904fa09fc5178ac301d6033c4358a2f239227d40678b1d06ca07d40fe825123de2c1457182db064a29840ea81af10bd1e4e90e921f153e08948f68b33239227d41cc802d06ce0da42a9823b047a47bc00684eb0a0a2b8c1dd8b4907660ed41e683810f261f7c2eb83c516c611fc5b6521fa3fa2d2413a83bb16f1487627e85030a022df45bc82dd243a09d454f521d89fa140c5be91c9160a27d4101836503ea0b5417082e315c62c745308185064a058c456521b89d615fa90cc611242f13c42bf52158ab63fc2909c6ab0c2148462ea87f90bf1483e23f841ca41b10dc6e1520b805a017a38dc71b013948260678073013947be1b2836706d208ec11e800f23dd481e016816300bd4816040826ea40713ac2828ff1079a0e02900c0e507f547fe1e687e8a3fb0d941b491fb8ace023413751f98b5614f28fbc50b0dfe1f743f485550aa60f341d98b4ca3eb457c29f51f389d60eca8f8c36706d240a28f7c4ed05911c360c886690e1947b61b3836923d7149c0218242a3d3156c7f151e780d2479600680a6a3c70f5c7d451e188fe3f8a8eec455151300e41c94a858b56249a53cc5dd0c2129d61b2836714e304442f482c894df156c2bf4a6d800600141318f93057128ee02c897a940f0fbc07949d582c6227a46dc6d706ca1b3c46d827304fe09ec5368a8514f2275453a82dd05962a243588a710d162626192898893ab236c13d8a7904e629b4537827f06ca1b843678369140e0b545388325129a244c14f82a104a222044ea8984940f29e45378a850dae1b84367836915121ac4345895f12560a7c1508251112626dc4eac9d501ca172a46dd1dd11b628ec53c827d150a0f2450350198baa03ec8f082b70ece03d43968807203204828f0c30d061e477e09090950bf128ee53a8a3b140e07d40fe8367068206bc0ea88c711ae0c34187889b11d22374234837111c1236e53791dd1476281c36b836503ea07f41b482d905ba0b2c53c81d5151229c40d788c711b6234c19282a114da239c13a8f13150a1a2c47551dd94de0b7c53c82d314e20b6c53a82e306ca0d9c8ee91df23c209d4536832512c60c340bd88aca3c329e453a8a890dae1b3c1b38a850d621a2c4b9830d02f622ea8efc2df14f20b4c53882e315121b5c1b286cf12260c945368275150a1ac4345892aa3bb281c10381f513aa03ac067825110d5476e19282b8a3b30e6c28591d7805a0e0a8eac3970a16408a8e9c4552079474622a91cf8a360e4a8e6c5d701fe101a8e5c5d50bf1428e8518452a3930d9c1b491c7806e08ea803c3ef200d47161af86670fc1470e27683912383106423051358bce44d28dfc6670d29458600b908f22c11c36151870c8c07180c80f5139816a44e28dec6c90db2171a8b7c219015e45bc26f47bd815e1ef43dc87ad0f9e0f5435e91ac9f3b082c0858f9ca377068c33d8496a0a31bb482851b9816e02e400b51b7832a064c8dac065002d) (q (ReplayFast.packedGroup 6 0x10dc215927314c549b60be866120f12dee26984d5249929865bd8a6123ab496c5a5844307722dba5bdca61250a2dbc2228b7a8e0f1c1c3c54b7ba50628c45bf8a63250a2dbc53084d109aa2d741f9926d0cfe02942664a6189a613445bd8b6506de4004530904524c22b9453185d116fe4a1c84ac4d1086e131c264867f034e140c2fd90950f052dee9418a3109a22dec5bf85d3250a2dbc26384c90cfe069c0e885030856298c011925f02492dee5bd91d5250f4a145b751d589a24752942d25b07722d2a224c6ab09a21124263525183ee07fc26884c924a20752941d25b077a2d2a940c4d309a213541d883af002649fe2788424a4fb0b7c35a527b89a2131a93cc4d109aa49de0468567076d49d633f84cca4e729845b247598eb211ca938c4430d6149be1ad86b081671af426e40b1816202cc37e526d884e10e45b280230a0603f42e99262a4d718d4239526989a6134492c526789a6134426a838d071e13ac00683b6a4cb134c23952638242497e84a85faa4b7134426a8ffd24aa28c41e48b7aa4af200c2d9524f81960fe2925c7f90fd5285626984d101ee03f407d8a29142a17a421251d58d56131a530c4d309a2497250eca312496287492784fd040a1b3436d8a61003a008c4e78a0524b605ec17182d31432198418287d894c328c492b924b143a493c27e925f143229841ba878f0f0e1cbc38191d50c6a18e451c82e305aa281450a80fb20c6048c0ad81b32092110c5164a618d9a1b6c2139263140a49945309048a4cb498c502842709a6134417181291472107c2158a28a4c7109c21b842d147228a4930c5dd2089497e9258a1d249e13f492d5257a496287492784fd24ae496c50c525d820e107a92dc2db05ba0b2c5028a39142a008c21b92278baa03ec1ba87850f1e1e2c07a872f244d49661b79000a497492c92c925784a62842925d24f09fa492c3c3870323aa495c92cc2d914312bce29e8af300b9495e31c82e11471492e92a924b145a4944213844506ea008c502525589a21354929c55b075d494626886ad098d493e26984d5073a0e5c4e78a1f249b00e41c751d589fa134c26a91d5143e0e54504850d0a7e0e741c78039139d492e1dc83c71445492633d81a3067d44be1a188ac991344bc64450d98086436231ec4ad0be6208c837863ca0770d3c81d4fc78dee3f1a923d00f057147e612a91f8a48b00c411752438cbe152238fc64f0e3d49063378492a47f156c1d9523d89d608fa91dc567076948e60678e7aa46f11d491686f90dc948d60c08175041548ce2638199099d48c626384cf245f066424d522d88ea1894236522b8a160e6c0168380a453142c1cd853e8f6f1edc3978120a33718c48cd474b84d6067c19c42a9845e0aa43af874aa44f1fe4912c2b90f060d0c2fd52238d021a14910c7e11026190290ec01304dd47de1dd8a32a3b70ba45834fc181fe175c2044aff80120ae2579c2a3045d2a6e3fc87f48e8b0ae43b48744805f088c03b802f001528de2788610944f03ec0118121201e0ada501c51b23b920268ed82d31f8229d412d822305a20b2c51b880914922bfc50b8af1086e174c07e827316c62a4440385530f621f7420385050a2a113457983bb071a2bec1eb8af6901328dc16891db05aa0b4c7e08a751012280c1398a3f15ba2902404c6cf0ad61b5c3588a27101203f42e98437004607d40fe8a1b03aa2d8c403880d0f621cb42048fbb08ee06cc2668a2a9013096c139880915262a3434582451255202612d8369101240b455648098aa603f421b80230d162d8c56e880d10121cb43f981210aea058c2d389db24022ae2513ca2704e62aec56e8a9a946f0b2c16a8a37161209cc8fb8aa49fff058c7ff51f795ba2b228edd1db14660b2c583827315422b1456ec25b048a0da456e51db84fe476c1658a16a3b709d4505825b06d2283c816c24515b93ffe1ce90629f83140c28082d5146e09fc5c04cd98026029a5b4c34312c52d8e21785d31f812d461b2836924092ce621585f8966718e42fc45b58b6a05aa56ec28511f12b5e1cb8aae94db0174818853c94a70c9453649e78a1614f246dc5dd2071096e46d836706d240a412d49d192ce0c444cc491b89e209ba3cac6530a851e4e7ff83748eb318d42fc4405803a0dd47ff805c855f16fc1fd425b91b6096c3c9921d239247b41b38369047608f48f78025001a003c27584ed0a0a0abc4f089df13ce0b6c16e89d113fe008c07d843714a60ac60ad9062855f0d941b48367047a13ac11d800d04de1414276800f004a47bc12d8793243a47248f689e7003a0ac4202891b14a62b5c27385d715ba2bcc5488a4916122bfc1708af1064a0abc3cc86ff0eb21e1466c901b06ea285c57b84330f2a3f8a56ec36506d20d9c11e84eb04760034137850509da003c01291ed05ba0b645348b39154a2c945b48325055e1e6437f87590f0a336480d8375146e2d442198fe308fe2dd2157c6d703fa0e041c183cd089a0ecc1574ad7844e0d941b48367047a13ac11d800d04de141401291ed15ae0dd43c286ff01ea1f7456e82dd05b229a45528b2501f6476a56ec36506d209bc5798a91070215541e683b315ed2b5e113836506d20d9c11e84eb04760034137850509da003c01291ed084e2b5c5798a91149210cc2168b0315fe40e4211847f089a2bdc1c185550f22) (ReplayFast.packedGroup 6 0x1cbc2958449003604542688ae50896272c94145098562109c37189d710221e2c3fc878f073a14ac22487e30a1229ec598843914fe29cc31b90630dc6275c295844902c60b2c53b4a7390221e143d880f5073a3ffc831815d14e529ee572872f084e045426984d1093a112c1b79001139618dc3c184b50bf5142615884270dc6275c1ce852b089214240b182dd14ed14263f19062856314ac22485090dc6275c40887870e060e7453d84e109a60ac423786352046095455842b18dc6275c1ce852b08921f8c1584a7b8a56112453d8ae515821b8c4eb811510221e1c3818ac720920b748274ac78dc6275c1ce84e10c6a195c811825714ed2b06560842d14fd2b0626984d1201529ee2f686cd0db614ac83c866109a60c7c2364a738bae0adc20391ab0c3e428a3f1c0fd01f629cc53f85e90c6d1b8e5bd8a7b006e1f8c10286db05ba0b5453b8305156208ec37182090d9a14ac129829904ea2cdc84f8a8494e7134c26880f701fa109453f47e396f61f8a4e5c4d309a2174c2ea8a7f200218da3f1c9cb0fc629da4e5c52b15ca1b3436d830b0cc218e44948253156127262e980fd09fa008c21685f9101a01b43968fc28edf10bc2fc463789a6135456344e18a16143458d84e1084e142621b842d15ca498453f44e19636142c2868ac10616142427084e509a6135431b8ae50cae27244e5839516f6275c3b782cf14e5272e58d802309c22b04285850d0c6e2b9432b89c906ea1e1407a830b0a1213942828a7b1396411c4eb876f059e2b523b7c02306ea1e143d880f509a603ec83182b702b60574179846f0ede10ec3df8a7f08a6101a4e5c2e705ea2b5407d82b69393142c2868ac1073a42544eb46378a161434560850509a6135431b839d071a275c3f1ca7b03062d2a31bcb1b0046142c2868ac10a12141c27084e50a0a134c26a909b0c6e1f8c1c68a7a8fc7008c1ba878b0ff217ec84d89c909a613541ca89cb0fc61db458782cb15a92c3e01183750f0a03d407d82b7233e418a4e5c4d509a60e5434182d9161d272626984d513960e544e44ac795aa0e545394ac18a1a142c53b84d3158e49a456089d7163604548278a7f01fa2c8a53fc4d309aa29fc1ca8b2c963714ac2244ac18d9a134c36d852b15822cd45608af989a611cc306846c95832b1c934850b16f62cb45608b6f085a2be407e850d14ee056c090872d101a2c6c16a8ae4963713842728b32958305ec5604af98a56008c2244ac78a1a142c5638a7b040a1b6c1828505208e2be458d8b6f0a16143453b8ac715aa03ec26989d7164711b427084271ffd2b1e2828ac69637081436d83050a161434282904f16f6411c53d4af98a560efe08a83be958f134c26a838c93af134c26a89e9072a275a560c4d31582111c2364ac18a561b3426986db166929de26984d515ea0e5453b4a5f8e8e1c423ccc7190f3111261df844914be09fc5334a5f877e135422484d11ffa0eec52a4a4794b64964523453b8bf2492c29d4a19888a13221dfc3bf0892074426884c9088a0efa508c6b10999251e2e383f08893112450282db128d201610c8804928f286450e8a350eb21b7c36686db1422094c2e385ab05c6198451c8639128d0efe36a86cd15f2297c93e8a5f15f20efc1718ac117062ddc3478b2695832b04344868d05be2c8a560cb730d160b7c58d43bf95f211243ac86df0d9a171c1df8ac109422dcc2d589b6958313444d943bf89a213545088ac715820efc7fe8ab494bf297c57c8a670892281426884d51ffa0efc52a4af988922be413f8a0495f32be413f8a2c95f30ee492a82df0eb21b5436686db09a22d1458882e305b61acc5a9866115f21a3431c89c589422712575c0ff0bae1d12531c3250e891126224925514c52a0e21f926094c70f243ac84fd0eb21124533928116ce49e45518a6315d6134426a83af0a9a0084541878506ea10ac9394a83844a2a0a5bfc28505512bae26984d50a1a142c8ea4a838fba175c2e98aeb05ae2e0a531d267072e2cda401c445100511265418b7f089217b42228a62a5170fc459f528981fe0ae2224ca8316fe0f2493983bd08922d4a593c2df164d49ce1718b82a4db069c2644a6194c21e1a92dc50d0056093c11751d5966e0e545435177873a0e5c5958b7b13dd4256269818308e52dfe1de8a5496df134c26a850d0a1628f41ca8a5095070f1c54147af8f5e0f4a5b2c0af22ed2d7616d8660969700dc0364ae589a61354545839516752a0e1de8b4494c71b3436d926d2511200e269817b08d916c640185b094c31c0c29c47598eb247549454a3189a213547fe4381806214541c0475989a613445bf925b0a062d2c1dc83bd16de28c43ac92730992131c0d381d10cfe298c01189f716ca0dbc800904515ca174484a49f78ba6497c7dd4759a4b62d2c1dc8b6f16fe140c530815b09a6109c21c8b650ba61d649478a6324b62d2c1dc8b6f16ba27dc21c8b6501fa2dfc2e9801d084e140c403880d101e1ec43c6840906ea0ea41cc8a82a51f496c5a583b9088a2dba5aed25b16962d7426a83bd14624a3607283f28f671ecc382500b883e411400784ed20154a2e530815b2513134c2364b358cc211ca541ca8316694a1e10b86f109b64a168378640a5073eec2fd9275834e49d2530d25b16960eec5304a8389a613541ca838f15060094111800aa4e7)))) (q (q (ReplayFast.packedGroup 6 0x1b7c9c1c07f00fa082a9c0c03d07214dfe29b8926a6e33e149b88016a6fb1054230463d842618f28abc1ef22ad4dee0fc8304a6f3157c7f85369802604e2996c4430872426a0b4c11909761bb40b451a983e24da2387c70f237d43ee257932ca19f12cc86750cd896a43348d447fd86221ff283fc20f21f52096259882483cf190c0f3907ea6ef18142f5507f823241fa942d32f0c324a12960c51f25814dce1bc937309bd4dd628b8546a6e745b487f537182520612857c319215d4dbe20a85eaa62b183c98a5151858645429b6c3050606054c11f536b840203ca9b4c20101e14d9e0a6846aa6cb13cc2d24aeb844e2baa26dc197069a0aec19e41b9a0de18fa0b4c20f09b61f4c3e887330e6e06e40b4526f8da61b2c937536385a21ac29b0c5170a852b962cf8ae4a6bf0b0c19e50ada15a059a38fc71f1e054d760cb903aa6b70b7435853598822124a9abc36f0bd213da9aac2bf06094d4e18c90ec85e3187c0a286d30db21eec3b682f0a15f0afc8764643842e0464857906c85e3114417883fd055a17aa31fc6430d7618fa9a8d26111f14d3e0cc8422a68f1bb49a3534d8be61a4a9a5d3310b914d26064820aa68f12c426b5345a2da44929a1c4a70f531ea48925341893607e423050a38282428a99fc21702824cb299ec0b507ab05141ea5159a2b246fa1eac3790c3e0f5299dc43909354cce239933308e94ce60a093378dda445299ac3a70fb93b3677083971d994cce205919aa163438c85850db8986436a998c59707e54cbe37884dea25344a4069510da21a06da996d0af09b14cae15d8fbea6530e74703532782ae0c22992c4af09b14c8e24d8439099d4c86259809919994c7e0a28450a63b0504399881502d60954954531b8282050c4865319805a47643cc805c8ffb14c43fe5317972e0e7466751198dda12b426d43d5a2320f52398c73102d54c5626286b2a627085c97f531183ce2092380c05d0e261c02987c4990926067481c530d8de6137a985c6f309ad4c260aa8242a60f14c497f5305805a40c44f353039f460562980c61b0622190297fc6f32532137a97ec10d04154bee3799114a5f33dec65483bb19414bde347868b1dd946468c88474a5eb068c0cd8422a5e71f9c3a39244a5e3055c18352ef8de24bba79acc5507323cd2977c21909be4bb67c680d2a48b145492252eb889611aa974cc0f07323b32973c76b05e54b967a583bd19b54b8e1f880ee83c3042c21141bf8f82129a0dec1bd03c206fa0dcc1e703714b8625a8fdb1fee06fa96fcc570086168c79652dd889a11ca96dc47508e610e423052d9886e0ba42ea8a26a5af3b8c2d58ee09b430c4c45b4bbf9b4230541248bbe9b4309541238da0a5ab3bbc1ce8c16a5a700d423052d18c364aea62bc043047d18f630d863c986730cc1cb8c56a59f010422e8392a59b2cd46bb4d639ac616ac6b052cb87ea2cc27e2cfc50ae94b2630d81410fc94b1e01b803506114b1637892c3842e137a7cac141222908be7ca822ea5830f743d5c04307211e763ce87aaa18f0de486392bf88a61ee43cd52bd88b2082a88fd11f09bd4aee37892b0a57342bc26f52b7840203aa818d03100b94ad60c48fb8a567042c21252b1a50a137a957c3d91f514ab659380bb0b494aae2218474a553186c32052a7859a0752952c03920554a8e2d183f0a54341bc26f47fd8dde1ff294fc61b24414a761ee83f08ffb186c2d68641102a1ff294dc0bb05294a663ea87ff0b594a5e32f854a995f0eec657471f877a32d204ec71f01394a560f781fb01d54a4e7a783bd19bd496e00e839d0056496c52f805ca52308740ea528f87b23fc2946c5d51fd54a0e01c8390a4fb175407d82b8a4e70874075526781f629ca579c02b0f0a1e3c3c387470e321c0c57951f9854614f28a0c193022520ce0fd883293ef10bc4fb4fff89fa3ffa885c217228113d610a910a858f13d41634b3389f62cca31ec6e90c79474e27c91f8a353084c8d4504ba392412a89dc5171f852b5610c8ad493af13f44eb4fc786ca3f1a892c0b5227544161a89124894f0644882447b894e11ea40fc6f1103d470631491c086570d0c1954353887a474a09fc353027d3f6e1098fda8ec308943b05007817a401a7c1c4d11f05498670382851b79492e0f781fb01e136be285850d1b5d481e23f83b4a3ab00e481751c38ca641da8cfc5170a321b928ccc08100fa3e7a8bdc4dd22da0f528b1c01301ce073c05350a380b20c348cc509b8db21b4c2f59074a09301041c7500b83f207c40eb5001801e05448e14fc38aae13da796c51f07213ca601e820a87a302bc1e84eff843a02e41054b35886210dc6b74b31966a2cc25bbc31b04792dbe79683971eb92cd61ce83991e512cc6620839718552c9e26a80bd04152c8e1e283bb1dfd2c6e2b3808d09860ed2572c59b09ed2b5615180ad22f642da563c0af158316141ea4a818116121c1da4a7f843e205c8da8a7b89a2458a53bc6f1232d29ce2ea82b693af0e5c85449cb81fa03ec56f47e389aa4a32371c7b9102518de00d92068a13075435884ca856313f4158863714fe10ec31b8a7f09aa134c28483950562109c37189d710221e2c3fc878f0a56112453d8439150118de15884270dc6275c29584490fc6272c539863693970b541fe850906d60ac421386e313ae20443c587f90f1e) (ReplayFast.packedGroup 6 0x10c468c5299a8460bc24e4cd8b1b1e33844e48d8681db511407689432532501c49c86d306b2243c9c39426a5335114076893926b5250e2dd80ee927316e4077490f86b23c4a480c939121e250c99e89009fb30b2c18449198316062448c40eda88a03b410f86e125313f0e7ec8fc3054251ec10988d29fb316c47e1c9b512de26b447389850de20d840a292b48b631bcc2d8930a8b4b02ec07540ed86b21b4c36580ed288d0bc64578997042e5022076d37506b2511436986cb0db250dc35980ed280e03bc95b929d25b503b636986cb06b250dc359830b01da0c6ca3483f10b46167c7ec931508c610e4178943d1f860b2c9bb42f1a74e1b4c36586b3093a15ac2c085a50ad6160426c94090fa625bc4d682f11f853f661ac943728d20fc42cf80bd0b464a7436986cb0d66511436c8fd9287a4adc9d093411f853f661ac943701da0c6c18586d30d961acc24e856b288a1b842c08fd9043a4a627ecd3a7267d03b636986cb06b250dc3598557288a11d4a1d836b0a3e4b7c94e8fd901d95216290823ca9071b6416a8304a903160426c90050fa625bc17889aca8ff09949ee547d828625b29ccc96f061a22da99fd0d512de22dc9cc933ea8f70a84802853312b9169686a884e81db03b42d254098de650227dcc89f120a23e446389271226247c1b081410de6062405a8fb8a53303bc94a92b727454016379929909b903b607686d90b3e40141908309057e13daa3ccbe31c6a093c6c04b9d80b222da5c3cb9d049a2e1aa3bd47718aa09345e4547784ae092c6e553638da61b2c16a9362a6b71b4c36582d926b543ee109811921f551d628f83dd0b4951ce1ce8b8ea8e3160449390d528df084c463546d9c6a0e745f1546b80b205aa5c9cb93072e2e7279bc39d07323cda4e1c5370a6a270a7d8cfb1247d51a6a2280eea8cf127c466546588623faaa31c0311f1d496e142925aa8c33e1483e50a58a064292a2fc0fd0a0610ac8314d359a7a10ac69a545d81fa10b4831545b88563faaa2cc521047d515e00e8feaa8ab10f49da525b849e496a773c437085a3b9aa29c5d30baa2ffa5d8d453176210ac5dc5453886e10b4626545188c211baa27c4412769513621b905ca897174c2fd54498c161522a12d42517d5511e35894378c1e50daa22c6d30d9609fc1ac86b10c16183c16e942785c6509aa10c3592841510e259910f8426443aa20c319029641f2a1dc439287550fe15088a8a87b20f442782a1107d50ee190919b08e550e65f5839d1cc550de3058474a34b11842364be7a34a2fc41cb8be6a34b0e748d2543588ea11ac0a68460a8671b4c36586b10c0a41d2a18c59b1fc64ebaa17cc0f073a3b8242bc857203d50b632b8474a6534ca45ea542b983e0e747844db1805a00ac6d85429804610dc7f5542788ea087c9b353d58bd24f52a12c3991c955066715839917c54df6728839917e54d06236937d09914af637086df0db211b42649419257a4d02a11ce4b072e398aa10c6d30d961ac43028ae4a83f1bcc92b511184264442a0ed16d2271506e3708f9709064d029b3d367030950660fc846d0992120c23054178216107aa0ac6e10dbe07826b3c42b1acd4e6645b939911cd504e36986cb05b20b7435953778da61b649bb541188c211ca98ac35b0da61b2c98a540f88563442a06c2132219502e082813899770e6465d50d58de64352a04c5b109b1501e36586d9280b182c33040ed83e20804076540388ea103c239540184ca0d460cb8351067d26c625389b0a7ff041c2f553fd86b21b4c36586b127f7181480f53ad833a4eb29e0c51527814fe620884cea7ef0ef476b4fe986ba3fa2655cc19019e32aa53bc6f1254229da9fad3e511254fce0fc8201011e3e129f8c55f07b20eba9dcc6e10dbe158413793b9010a082a867c219219d3d261098fd12241330e66183c71e914fbe8b684d8a19f026486753ed9946033c60753eb806208c29f4c44508e94f9e09b81dc8e6b12ec39a4fd38dd23f4a9f2c861068622029f1c573237d1c3e38791209d833b241dd8ec0a7c3083c43053df8aae15fa9eec34b067d4cbe10c932ea7b71b4c365827f04f61ac29ecc7fb0d214ef69de8016a5db4bb426e53d78da64e5483a52858de24a129eac11108454f4e1cc8c18a7a304c481f537b85764dec19e53cf936e0a8c4af53cd8dda45ea9e5c21925754f261c38044a2e31bac8b852898baa4a229e3c357025a07529a0c6d30db24d029e2c39713cd4f0e088919aa78300c41545159896a45629dfc34b05761d2a953c197254e0cf29dec6e10dbe042497e426b84d6023a9ddceef0792329a9dcc0892749447e88f839ea76f15cc983536586d64d924e2c4b113894ed60838138a7671b4c36584bf0c1e1aca177c14105dd4ec678585ab1e114eb69d6849aa6cb0db49b293af817a0f9a9d6c4990826133a9d5c0b900894ea628591d2a74f084c10b889aa74b158413753a3964e0fc29d0c21d014a03aa9cfc217116d4e7628f838ca56f07c495b539b8172054c02243d5933e256c05a83d4a73304644d35397936e239c1a18984a72b0d643028f12a6d707c49b5539385020cf413752e184264b829b2c4ef26c94e462af83b2a71f3da41cb8f32a71b313c797c3991e5d0f564cf89ad12de0f544cb538b817a0fc29c4c4cd08954e1e36986cb1e26110c35a53858dc2)) (q (ReplayFast.packedGroup 6 0x19cc33b84f6a9c302f41f554df81160ed21f0c6d907c21182a6ec0bd2049536e28c862909ed536622a843908fe481c278841ca9af156c27b54d58f6a2032a69c03900d953460078138a99f0f8c9c054cd88824132a65c083002d53261288000a98f119c03654c58dfe476203cc75100f2098c0c686fca987175c15b425d864a0a1412e54c180320172a5fc68b09fe15d2a5ec03700d552ee1b386270dc952e62bc84f6a477023491d54b787de02ec7da94b3808652caa5ac54109ed3dc6312866084873dc412154b38a4e0e42a58c4eb0a911ce60c48739224152be00680bf04823ed22f0c5e50bc21b92a56c6290dca179423054aba47e3ea405f8f9ea95340ac28d938100863ed2a53c51d0481529632f9080a947176c2ec86e4a94304b4847549f8df23f2285dc0b5217552762be85c88c43188c31084f68aef1be42bb86210bfe1982a4dc31f0a95526618e90e4a19343247f240638de646b2030c3ad07d90006031800100c1525e28187830baa497aa4ad48f124d24f649e892ea9270e349ce94918a461b929e9d19f0a853b569e98ed4a91f23e4151886aa91b436414d85a32739522e0938369211e082c0ca911ca913005c84780370535521e7b184372599520e1ab813103b952060a58184a5474a8c6b0547b8db20c1aa38ce610866343aa33c4ed0a8551262769380a56b4ad473a84371a255116035803300720faaa1dc393007a1e5aa10c03900d5507e1ce8bee927b24fc298893c95af2b5c5614e6b9cd610b468a541b9cd210b4689541383e607ec05293c72371501e2b183aea7fb1b4c36385c6a6cb182c9b1c3590d6d4c5636986c70b9504962a08ff4823f1be42e64005824a001408f530b8a36151a536c02d0b5613e412a850b073629b23cac5170f294c1e9199291099d4b5e0d881b51a114a8e1cb8d4c92fb237c4be834313453ee6463892b0686244a149c2932681272637986ed136d2396257849f11c9215e257946685e339c41cb8e4c83c309141298daa81db507c076817310ae1b2c369835913921ac4302860f0d6a0bc4a1d940700ca087c37086df0db20a049b185611f7203849ad820b08d650d4540941b03c13ee6078924b017602dc9c949019f0a29fa42bcfb901da039405083592876272488980dd0d961b4c358860505e2501ca0f8065043e1b8436f85810db205cc10588572546412c9d9942325ae4d94a10801704e6043c2308900a5af0bc44e4835928761b2c36986b10c1e501c36c944527f94a8e36586d306b2520c35848579d9a215a7dcc9c901da0daca108a6290af38bc96b8857270d3bfe10f8131236e07524e4c2f10db2507c07692a32682439410f86e10dbe3bfc0708173041605ec1ac80e500ca4d6c2bd857d0ad650eca03858107e20f642cf8fb927662724a1e91b7260e09141298c79077a36da4e4d43b280e4ecc2b586d919121aac1729357286a4c5495689c928e14ab664583bd1cb13ee677f857d07e2167c1ec82f10db2507c07692a32682439410f86e10dbe03840b9820b02f60d64072806526b615ec2b5943b280e1b4c3658581255a509ca1e8a7f236e13dc30286b305ca127426482c308ca3ee498352ada70e32041de8e2ca5473bfc2be92a29dff507c076857b0afa15ac17883592876501c032821f0db205cc13f924b255a4c2c77f851f060e504a480d469124e24042989350a827087c07880bb26161604a2493b328264c1ca34c24504a636f2983c92728de4c1c4944b6389fe2d8aa26c1d1289d4f8610a93e0a72b19ac9ca53558b6e4d82978c62b26a9454633d9150a1ff163c87f50018c524002857c62b215d436e33790daa51f18c49784c578a4e315a8e0c55f251d05460a891c09f3b0dac7ce4745844e1d1209ec141027951267669447a70e38baa22c36f06d650d2a0fc359283e50ee36986cb0a2e4beca2486b0a83f0d6417880ed280e507aa13ce35072e38aaa0fc6d30d961b64a1b847508e61acc21c941580da4b4e01c92d2a8271b64a11930b21ca4eca956c6e124964ab4078540fa83e4c324e4c24d0a6e27229d9c91d273f26641878966a5bf148496f535b87ba3cb297dc5b726e94af671b83c919014a7677183c9194542b610b90aca5330f1c651511381ca1722178c2f126b53f0e007806c85e315f41784eff8dc21b7c9488eff205d0bc6178935a9f733f0c0f2947b290214dc4da4e4f821a0692531c0391e590f5682684c327690bc616e80ed03060c2c36c82cb05b6504c16c806d04ea4b1c19086d3067603b401b929b0db24b1c01a80390172003c008849d23124dd42b580470dc21b7c2c082f1262a4ecc21c8463034a4ddc8108ae501d24a649c3929d1c9e0f52178c6d306764a6c076849d23124dd42ab856b008e160436c846d08c2481c7dc821d098650542e882f1253a298c72788b712de4e7c0a0911309b1393e29a82a1262622a2531ca630a6a4af2531ce791a2a39146ea8d8b1c9e396471182250a2a155428180fb14c54a7644f890502824bec49342f1a70e0bc27dcc49d26ea15ac2c0929d274e4ebc94c93871f724af429a92fea70f24744cb82a112a54af61b889a6a53b03b407080e9253a0fc41ec92bca68300dca2c533f8772330246cc08b091a069246ac8d9045623527b1cf63085a35da985d01328b142662818023086e42642fe505da89a503c82e52b58866) (q (ReplayFast.packedGroup 6 0x17320ebc03903ae01b21cfc2bb061109761f785c883cb148c3188a8883af1e6c37881d703ca02f412e821f298e011c1bb836b270e4dfc4ad8ac1073e267c469879f078225620ebc79b03ae079405e825d043e531c023837706d60a849c3937f0de256541cf899f04261e7c4d688e707831f5405294dd236e135c1eb83c11f2d29ee30d8c828f3729ec12e8b7b03af07943cd83d701ca02f412e821f298e29ec023837703ae4e1c493892926fe1bc454c839f133e51bc3cf8923032a1f547cb84d707832d241e08a2e9583084c54c426b833e09aa54cc6f30a62447a0ebc79b01ca097410f8a7b0072011c1bb836b270e24a49bf86f1223e0e7ca37879f236e44740eb87d5093a135a4cfc61926fe447c1cf81e3257d1e6e10f81e5017a03c412e94c714f6315c9c388f912524dfc139926083cb097453d804706ee2a649c38b7b0de2565429b81e5073e1e6c3d38ac112b643fc4cf4ac185422b044aa4b7b936a0a844ae4a9984ba29ec0238377270e23e4494891f26fe1e763ce90fe84bb09741f7924d153224741b8846512412a6601c825d07de0e4429184eb249a053407280e114c6087ca638b7b06d62a642e386cf0dee54fc7cb4a9981c217042be8a9904b60914acb4a99829a087c3728f9714fe405454c8fca84bb087ca6385c904ba02f413f80f084bb531c53d8c5700720e44276924d14c6173437b902f0306115423294fb04ba24a449589210be635942168f5284bb172413f827504fa0974129956cab332de41e48a2eab2f096c12481831609565629b911e91df128425984ab11dd564e05e83ef01e154fe53f9147075e1334661511384fe444aa63ca7b21012d361e483bd169929ee53d803900da4e1ca63846906e255d2a65c4b50426414aa63ca7b270e0dc4234892096b7148c3128a8896a3120433e4a7b94f60fbcac74b43878e0ef45a14a999f2e1b940cf901494f700e453d86f914c6173428d94c7151129ee985958f017a00e41b5938729a6119c10f846902e60e4c07884eb0a3e532c87c8797076a29ec12d8b5b16a22a641b882492a7d5646245844aab1f00e4a63924cab1b23e487f891e94c7165c531558b8aae156437240b5816a163c8bd54cb8026532a9a4d3832691562692484ccab0f227c152885a8abb407c27b855d1f3d56161ab81dcab071b1c2f54f079e0e0f1c65855678aae157486950f3a2ce4e44ab347318c3e050c39890f29daf0eec76b55679f520a5aa65c03906d6005ca659566ab031774211557f8bfe13daabec929136a0a94448557ba2ce3ea2abcc2a5124155de16c8280aa3f0f347d4515daa3e333a6dec47f099909766678dbd1e12381c1228ee105b60b741658d611eba3a9c0d7825d22ba1e0aabac9570542269aab9c6f92a0555c64ab829f1111464e8c984ceaadf4eb4266555189e25542ab5c7cd2ad6256aab6d5651dc155ae14f888eaad302f405b83b2aacf01f43cb556584923672ab1c0a326d155860d480f90245557e36486d90b992bfe1928aff04c5557662b8821217a3efc1ca555b8d5615faaacc0bb0535555e05e859707de1e5a865c0af2196018e8b68062a25b44b498650c98a6a1bcc864537f8a624dfaaaac14b0b9d08c62ea8230a0c3418400253278c624c9aaa9c47f27a95546134882caa9f0b7416a8fbeaa7710fca9d554d81d205fc7fc554b8886191c235523d876a550c91e55498b764dd2aa3c563090a0ed2aa2c3d72965550e91d90bd0761550604383db076154fe14288fca80f1214a03553d848240a401d8f9eaa771774a9cc47f084554de21b8f18a933189ca4c41bb83120d0c0dd55358b2e0e1c1f5553392560a9444955318b7e15faa97c4f1084544f6269913caa5b13b42a447c787de3ea23d6d135059119a61d186690322129c23e87c703ca1eb41e951df8ba603f48ef552b833a104c24a40db9b9a38541928e2881ab03540f280daaa530d840a0873e8be317c42b88690aa4f07e419e552589420e8c23e47c38c560afc184447d89ba1f0c23e535f8cea4d7a9f1c6eb27c5495e27e839d080945cea4290290b990bce8b982f29dcf0a8c2c386f324ae018a69acee71a695486a908cd2aa474f548cd54c381fe530aa90c3c91ebd547e1e48f5aa6831b649a08306aa3b156c1da5303a606082a59ec3bd1679546e3688460a7ef4fdc65155198a0213f42818f6caa2f13cc2bf551589d6150a97ec367029e4bf4a89c6270609544615e8300aa1f451c0ea550da0ea171a99ec1af11a14b9e3298548a5af0c6487252b18b1e4cf2641c6f10a6e0c3c11592a92562204c0f192e68e8f4b5c62e81b3190508c628682e9049a14fc3f3874701ea08c400382b696e7089403986fc968b112c2364a2daa1a2d145188a2d24aa0f245b9550daa1a0ef4516550d84fe0eec5b954638446518aa85c4d309aa53fa758c0fd085e10262e984089a573ac4695842b1a453ac621b842d1d6154260ce8112845f08bc130550798ae031ca595051896a084c8285505843a02940ed5503a0ea1732a80d413204953fe28d838ca9fb194c84054fb8df21bdc30854f987ca53b43cb54f7a9d60faaa77c3ab29dd46ee26791baa9eb068c33d833ca9e7146c54454f1838604e2a77c36d09ed535e1b694d6a9db07ec1f1849aa9d7080423054e983f6126aa73c66f093553960d0819d002d43f60d190fca9c7) (ReplayFast.packedGroup 6 0x48bc36386d1033243f42f6856b00223fb2033c4f306d6019c3488847200e16c2348c84d012e1a4441f4067909a0f4c3768097107e20dc10c84dd0f9e1e9c0339125108d019e35e80670d291af62d884f28d2b1a4c09f883b0cfe56740fd81f3098e0d5c8c5406787a61bb441b821909ba1f543908097107e02b4033469389e60f4c1e1868b027e20ec1b6835716450f4e09f883b093a128c8bd43c387860f4a033c09100cd16c62b9884e878713cc09f883b012e20fc1b685b1098221342b9884f078620dcaab88470d234d149a343c389e604fc41d85b10ae6213c260884d0dda0f0c04b883f043213743e787d10f4e1fec8928693108e0d04ace81fb03e6462c04b883f0dda086442280ad01224bb4332c057107916c6279856b0dda04fc41d83c3012e20fc8b494c7109a02443348837015a086456a92ed09ba213c3e787d10f4e1fec3498341224a211cace884503f607ccab6844703b113ce25885b1109e1bb409f883b0786025c41f836b09e645a442693470f9e1f443d387fb224a1a544238341200e567441b8845015207ec0f98f77043254fc0ec809102664bb402a883889e719fc3328477098e13cc9a384b10b62213c376813f10760f0c04b883f0f9e1f443d387fb224a1a5442383412b3a07ec0f9918a89e704fc41d809109e6029441b44f389621bb404b883f015a0f4610c84dd0faa1c84033c3d101ad004609f883b0cfe025c008836f09e64a440ea821b00ce56845d844f3802a13cc13782812a622d72332c13f1076213426083d28b6316c42d38097287916c6332849d012e20fc2c385b08cd304fc052883a8ccb169c09f883b0cfe45a442684a30cca545c05294c68ccb025c41f85870b4e20dc7ba821928110f0e1b6836f0cce569209fc67f027e545c04b883f06d60f0c803959d106e02a48be83d1853e20f209fc36b07a20f0c09f9007109d0f0e10986ed097a025c41f836d06de211c26e87cf0fa21e9c39b87fb224a44e442690fd108606ec1e195a687a3084c37684bd034e19fc00a836d06de20dc0538cc309ba13343e890fd0e6e02cc421413f84261bb425e81a70cfe025c41f836b06da0dbc2c38573202240143e887fb108a569c42190fd099a0e5c7984097827e0f4441d88550cca213c04b86691086199c2b994ca8cd3025c1e8813f10aa199442795a3108e20ec1b6836f21fa1e044264097812e04fc1e88855107602ec1a08343108643a413282950da60cec15d90588ccb04fc04b83d11076434412c88551e92430442145ef88da48b423043d1812e0f44421813f1076084cad188470966211426c87cf0f82129c23cc84d037e12fca9f43d181da43a209fc09707a204fc05294c7098a0f4e4248371108904fead1884707a215f442785850de604fa1e8c855012e02ec88288432b46211c42284b1268e1f3c3e084a7109a45a4260953e879f1bb48df437b8de2135a1b9c3bb1e7906fe1b6836f2481063e1328280816702640dd40978166568c4238097079e20dc008836b108a0fcc41e806b00ae30aa04bd321093a20dcad188470432063c42a86ed09ba1f3c1b7836d012e213487e8843015e4f348e281bf10960de442241bf837e2144990849d106e08640c788550dda13743e9873306d60dbc8cd8467108220e442290a3107906fe1b5836f0c361864420919b1095063ead1866907e6452a059d321093a20dc10c95a3108e02bc05986bd27de0f4a059c8372b46211c990849d015e086405984dd25da1f3c3d395a907a102cead18847106e02bc10c9321093a025c4268669106a0db41b78091013220ec86d84c1245e215442486630dda13743e787d10f4e1fec1e883d30a1e1624059856b280102ce2d3836d06de1a441b88373085617cc2f787dd1e8a3cec3f385bf0a723d0a04bd321093a20dc10c95a3108e19a4057883508ee0e8c0df856b01660f2c04980970afa215426386ed2362199421387cf0fa254943d387c10ff6063c1e883d308f21a4428785890ba6140c3a1878d0e120dec1ba40b38f421e943d387d501660f4a0dfd5a306da06fca00c3f31fd906fe41b82192b4619a400a80a7037e0fcc7e45321ab46211c1f99320837f1284ad188470dce1b1c26e94010f9e06fc4215321906e00541b691af109a45a441d80a7264145ee8b4884c8cd3213c41b95a3108e1614057836d07ee0864379917b027e2154a8b84b1279a3fb404895a925d904fead1884706de3e0c09f884d10861284334517b8de620dc10c8585015e20ec259809925da45ecad4c3991089569e1a191be900b026440255a38b46568aad2c8430cca43f442650f786f21ef487b55a386d60db406383ecab4320dc41c8053107955b61b5956cab3f3ba41ce8c12ab3b0dac1b6959b8b2e0fb2acbc27f0b8d55b61cc8f3287cb165c1f2553f86e221228b4c19922d153761b6857d1985531e1b68cc29edf031c7b7537f843604c40ec52bf8576544a930c4ed0a8254328c1c627060642449b64fcb832604b40ec4f538bca1072641c57328112dee10d91829583541c7cf4a99862622ea4d6c9131256267e87888c683af075c01c94210176267c8b38f2d0535267e1b4803900da508405d948d043e3e5c1b594b3104242f40f28319011246824adc6e50916148a3cfc6a70d3a1b92387c3430e1d1e6e18d951283af00e40eb806a8a47178421143c1a102))))) (q (q (q (ReplayFast.packedGroup 6 0x5aa4ac67928a60692a48c66f0d61238e46988d711be4ac4471548f8b8e522e36c86cb0cc152261ae81dca8c714742a3451f8a3e5242008c0112ae5240600889008abb00442ae5461802255fa930c01124c145ae008916aa7f700449fd545b80225542a29c01129c550f600894daa8670044a86543180225392a09c0112a1d50260089502a80b0044a4451478022451aa00c0112825049600881248aef00442bb4621802218829f9c01129414fbe008948aa203004488053eb802252d29ecc01129713bfe0088efea7af0044a3053bd80224ef29e6c01128654f2e00893f2a78f00449eb537180224dc2572c01115c94cb6008932c94ff004453f509b8022426a89dc0112275180e0088602a36b00448da51b7802246da8b0c01122c146e600891b8a34300448d0511d80224472095c0110255407e008901ea1f3004487c50938022424a83ac01120e920b6008882ca06f004481b46b980221ae2806c0112019400e00890029feb00447fa4f8980223e227c2c0111f0920ce00888329f1700447c540178022005a27bc01109ed4ebe2f284810849456636985cc894b07f42524723842645621b5c21306d512a63758722874712a41d147818c361e02864c21721911f363e6948ea57f0c6c95f5373818a54d29a2c14f2a21423e008908ea5930d84964531d861a4c72976c21925d9456637691588e470a8c391413d844e04f21eac44107a94a9ea1894e08e6b083c39a434d869a4a9a0f3c6f103cd4c661cd931895a7089456942c78c560b1a7e9c20f1fa54c860c993c6a57302f43cb473d82861cf2949d32708e5435e0cc84c121ad454e10d813303b13f4621384228f231bb426f45b38a6616ca3a7ce1d064a37423a6c59d05391626008821f0b1201948da90f922a5162600880ef213a02e487c43a5841e3f441954381aaf64a6a15ac6f125510636008950082cb168c9c8415f8baa0e6428a8503003a00ac11182e9012e1d3c3a687490f221c5c3b287df0702482c02e8a73056a16241d280af02ca057c0c687aea483115486c522f8046140c80c4a07817a281a8d8c6470ca21b928d7c1d122fb020c053517b805a14541238b7e83cb43640f290e4a2d3188c294516588d2131a894c597224b1be432f85cca23339541dc8e60a20b0ce433e4679802219d433c94b4a19b514c60385d7189942de28a9462a1171d1c8455083842612cc04c92eca0b355aca4a50358936125433784ce9fbb055c31892da990b32141e48e5a9f27269cabc88889f07561c45b4f7987320e5c6124f758a060dd27a2c275052d3cee37c909e9e6309cc8684f03803a174ca2d4ed198160e5c60a4e5787320e7476843ff8c3e0ffa6fac3791c9533267b8846c99071bd4a024c2fa1e24462615c51501fa518a5aec6d30d652ce61ce8df49647161c56ac4b119052156313830690a31b24359484f9efe3292426ce75085639a2425ce730776395a424c6d10d65211e07685ca908b3324949484396463c0c1dc8f16908315f42e348399072332a41fc0a705010ffe1ff931e907b3e64914483b8856359241cc42b19a520de6178397189d20d607695588f4b1bdc2be87a181da171a3c0c537061e4f2a3b4c21725711d0e27e89d70a1640d2386c5970b8d1af610e80a50b49163e2c793728d2b14d47f24693869a4592348c343210519a69ec87d08ccb38b41dd8e3681ff175c07f45b187e20fec279c0bd07d913be1bc90fe87470e8c7ee44a583fe1b9223cc5030baa530c3b4880f16710f4e313830281ff03fc1e8c32505723e4c80d43c3832e0ce21b6c21922510dae37690cc86ab03b4869428d85760c0c18086d12a4d06fea628784812f14549f540678da21ac200ac39919710046146883b042600540088855012e20fc1b5836d096613643e787a700ce21348928355108d019e0df801500222154277836b06da19bc03381fb01da0d641f683f10dee15f4789860b0a92171a146c36b002a0a34423836d002221541aac0bd01da0fb2146c01110aa00541e18843051a0d521e1c097107e0db4008885521b621341b7c4a126850d561aa81972a090a364228011051a21520dfc845002a004442a836b06da4ebc42381bf1076436c42691af051b1314a9f41bf908a0dac00a836d275e211c04b883f0022215410984b309b21f3c3d3912508f1034ea7583ec802b004442a828d037e21340698091012e0054427883f106e128456a428d81a6024400a884f106e025c41f849d15a9034e00a884f106e025c41f80d3093a2b5441b801110aa0dbc146884d1f060f0a146c83707a211dc04b883f002a213c41b849d216e1f3c3ad828d04b2004442a84c90e1a450c42143d18022215426283c3813220ea069c8370432025c41f8015109e161c7ba94c70ad6435200ac01110aa025c41f8837015a005424e8219108a13643ea872106e22124262883b01321994069406786da0dbca734015802a0044a6e8854802b004442a8837002a029c1ae857d00ce2124262813f8c1e1ada033c06710a20db4008885521b621342528091012e20fc05686f107a1019e00888550afa025c41f836f26ca182c0e8883d053e4172008c097107e04fc41d86ed09e615ac1e983c30d16135c3ea83570e4220f47bc80110cd220dc0568219053e035a008c13f107613cc349806707a60f0c260884906ae17cc428836d06de) (ReplayFast.packedGroup 6 0x2d9c2a68a870ba630aa270c803208a0adc22487e313d20f2428081f70dbe082426884d51472281450a8a23004649e45068f9f25020ec42a989dd145201c450485d3216d11261dd87e3077a28d215bc4d5298d01d60fb82b1145a134c03a82b7089211ac239817b084e110c21c815b13dd11261588a2d09a61f8c2358473088610e40ad84490a121384514945f14711426580945f16151386010844909a611cc2358427056228b421c815b09c21d6427e945d20c641844e581af05a22c5a270c1f709a611ac10286db09c111260fb84d308e605ec23582050db6112452584e1aa6a0c1c9d942b780ea42540fb407583ee13840c184e102b618d40fb82b1145a228c234817b00ea0ff415b945d085a140428189ef17061f8c92842b794d6295c2158a0080eb07dc27086db0d9a228c0bd84690cc2056c31a84d509a6493410284d1114a49a420f841d060a03dc00985d109e242e41db82b714d6540c5288a570a1228f452a87e3044e0ba40188a0514e6008403a42b789aa134c0fb924d004650a459d8b5f16162bbc5458b530fc6089c174803114720adc03ac075229122961588a2d09a22dac52d85032132008c21b867f114a4182451c4e102b60ac45168a830ca61d6427e8449114651743f18947156228a2270caf90c6a0ac451684d309c211b42138445087227ec52b8a5b14d628063f185d3140a00847f549fb83ee081436d8a012852174c4fd8b00940307dc10286db161627ee84389f196960c1a270c30b0c6a134c236865f084e1d6422484e109fa008c1ba87870e0614e418d81f7008e1bcc4578f9512cd27a626a81f7254a1f8c50f83f10b7e0f2459b49e38dfe1e144eb49dd806e4382401c1f70562200c51649478dbe1b3426a9255128d274e2768546939f14543ee47e38fc607da452c1a70995228e1588a2d28ba2d54541926916be0efc56d450989a6134452343bf8a0648320ffc0ad2a5107de1df81ff114607dc28489e316160ac451686cd09a61b6c21c844508e62c0452586350cc2174ca85942907322bd2451c1f7084e0efc0ff82b1145a1b3436d89cf087211144e989e90cc2542c4518251159618d44528a5b14a2174c1cc8fea914b18d4128850329ba2af2451c3bf0db607fc36689e90cc2542c0fb863513ba0ac4516844513a610e4284842709a6135445288a3114254fc1bc8a51165a140c8ef49ef94ae2d7c8528b5493d7140c83149dd83ee0ac4516844513a610e44e78509084e0efc0ff84d302c654942248a5b2a16174c4ee8a50939f0efc0ff86cd0db6273c33089e98a1249924e7c50909a611cc1df8a01056228b40fb843913e2174ca8589e9088a274c21386352aa227bc94585bf13f60eec1e489eb1462273a4eec39924d63faa36ac5d505d2499c7d08b328a1307dc0ff82b1145a111482741f7856228b426984d103ee142423641f783fe081426981f7030a11b2284c13109910efe1df90450eb10efe0ff852b077e07dc102818515f107fe50e89dd08921d641588a2d0daa1b3426884d5004607fc16c82dd0d62142421384391ffa13340d38a110246193c3c5881113f60eec4f54a1181f603f456c83bb16cd1426158927b145907fe50e8a1105b60b7416c82b1145a1b5436681f703fe13442844a1185b628741588a2d08860b645084a1d93ba11243ac82db056228b426884d524a60b6413f89d3143a290c2138439155220443c7872f16820ef45884b4189aa134492981af024603f4558c3bd16812aa61de89ea94870b6c13f82b124a228b24eec2cb05b20b7416d89dd04fe09cc36686d50d620ac451686df041208140fb81ff0db6134426a8ffd099a131c2b4905f087217ac089956c93bb0b640fb82db03fe075432f82cb05ba0824075950b24ca056c4ee95731421277652189dd15962aa455895798a060e649065573856228b436f86d50412134413a8f9f20b2243c2664a11856228b426881f703fe075436686d5142155b6a5a84f6aaa33fac5004af384920e745798810aa7f28041cc8b3aa08b0ac4516844320895496585952514d554d601b907708d201b2a93c27d05c90c46188830f241554960b18a0093a7008c00e89d2a4ff49fc1db50e389d6438a4f7c39913dd545e25188ccaa23008c830550f8306134ca86c65f08e52b6626984d115b249645a050458ca641e256fc5d10ba617548228adeaa07292c32f8448956b003403542b1956a0ee4158528b89aa0fc255ad2552a050ac615884d525150ac6a8786df0d9a17341dc84d509a254341d78ab52a1e1d6427085a7078e13f451183f3019603944f5839d003a095429e87ed0e2e0174015802d0561543e1dc84d509a254341d783c5169e16fc59f550daa1a13ac27893d8aa1b540c1e283b9169d540e26884d51ffa0f141e38a34aa03108c2ee866b0d6553ae2429590a2ab1bdc8aa51178dda445a897d12f11354c7e80f916a8c3f187c98f44a7894e1f043e79346a84f060ca1354e78c0213daa72c6f70afa4f1c2e554e38baa13fc34585530bf6201c3a880f515fd20f68ec8257107953760b191de880f03f42168406a9b7086406b40b3842212f405947a98f520e8a794c0411e5147a68f483b50ac61ad2a65c21b20ae0752a63c5bf07e153160628016a6ff0d6c0cc84c326fd09b613684f6a2a713040cc9152a973315c1f494b2a96b147428d94a1808a)) (q (ReplayFast.packedGroup 6 0x15a4945550394e2112aa74ca1f0cf9531e37b85c6a9773efc86c54ad8bc240e2a47c6f9291d1e8637b87a0a94707d410380eaa2b31b1c8ac549580ea0e4aa49ca7d04754acea3989e90349090e36d82428d3f1a7c959547381ce037c1054ab183e62ac47cd5461a5161122a2fc31b29ce1982a0ec369052e3e7c01d93d2a02f00ec1204cbb801a405a5c9cb93073a32eaa0bc075071d43f626784cd087243f2a08c6270636320a9f7c59906d21be43108448a7a71b6c120539390f217cc43b5383a806005a51cc43314713d8651c84371ec14dbe33a84f6a27b44f431684f6a69b07a48414cc9999211d230fc9730c3e26ba8cec967133246744575349842e216a253c4b1094d4cee2f0844aa66b5184a45483d8c7220f2982d45326dd4c0e6ba839d176d3356216843719a94bf60859038a5bf31c42158c68a5671aa42244fa7877a3562632cc6f077631926a8cd511ddb10cc21b8eec9aa33e9c5dac4311a6d2eb65d68bb5073235425d6c39d072e2eb2945c62f0c5613da940cf85041549ee2b18448a4f3118c50a50ada15a4b0a935c10b0895117e22f8472a4d3193432e84489f5f3ebc6595265825246e292fc1f304022ac40c252559fea4112928c7ad05c93afe60483991d7d48de5c78399193d48d60fa820701e5483694784729acf55346b351b1843607528cfc6cf0dc2171a8bbc9e5073a2c728a7cf09072e3bca79ad25f024530c61c5847297b73cd41ce839718612f4600e84fd26092ce65ed8b3917a12f6e1cb839917b54526a0194108fdf1fbc76451378df2539c89ac6210cc13ef60b8817904153de67bc8fbca23b51cc65342318c7213ec1185107a52a4a42862cfa91fd9425684a8cb0a16f4114854c6d119054296045923ea12b033c60f507983f607cc9f981d4a0c31bdc9e685c685ff08a412d880305fe287c27b504f899a133ca29933a8fdf1fbc78d504ba06a1322822c60b20871bd435850238336082a810c241228e3e241055017801e5012806c46321b140260fd8ffb83e607627fcc6d10d8e19827eac1cf038e082a1cac45507293f1e1cd930482b305641054fbd9dee0e7460d4f9784363e5a7d7c39d17213eb67798399183d3e8e31085b49f43087c0784f9d9ff23e460b9817f04153ca6a73948a9acf05cc1054c2ba28e082a5c1c6890d1e3922596d45316592dee5af830696d73e2c2304b6783ea081c0784b5f8d921b642e54b5591c623725a9c855060e14642a14b4f8542257a5a0d09b0b952cfe8729499167714642a44b37801e00342a09494965b158c1db4b2b891e1292594d4990a92146496b4b17826a0b92588c33305012c2ea29849896030cdc1374afd853e256233cc3650cf2112257cc2cb05b24e4a0cfc19f1507066c00b41778b2e4dd20b7c16f02ee27a454180a703821b9257ac3ef1f6d2bbea0e8fda95bf053c0894adb83e6441a56cc3670296082a565d24927a92b0628d92ce957b1bc410c80572b292ac6094908e9553087c05d820a95475384a224a8b875619dca7483ec950f0c649e84a8393d2447405344bb889201d49ad439189760e4253ec03f0076082a539c1fb1ff63df4535c59b07d5299e241958093af174c20347ef9a92309c12b830b1df200b41cd8a570e221c6437f878f0fde1fa48ec844d079a142c613839b022a13f44eb902313ce109c21b842d0c6a169c78f8f111e16177423783f72072051c83e4a57805a095c1cd8a5694b713ec7c84a5782c6006c02f4a55a51e1082528c5032151292e21b8783202e3dd2523cf750f0e1c0c81184e51fd5290e96f8ac118ad28f60e0820a947328e421484311ad928e66b38d72946b02241054a318cce0d0c8284a2d83460cfc19e8fa926ae43f203ac0751e51147e03a851e945301d48d84a2380ea4d2250fc0752b15256e03a895a8a4701d42914a1d80ea2dea3cfc0750f3d285603a9302942301d47d64a0d80ea48d23d6c0750f59282603a92fc940b01d4a0b4a0180ea52b24fdc07527a527be03a93ee93d301d49c145e180ea17824e5c0752945251e03a9492848701d4121493180ea4312496c0752975229603a919e914701d47e3480b80ea48da401c07522691f8e03a8f9c821701d4085475980ea44da372c07520411b7e03a880a8db701d482146cd80ea412a35cc0750d71191603a90088b6b01d4806450980ea1912270c0751f79135603a8fd489a701d47d744d180ea3e8a224c0750dc9082e03a820a874f0d740cc84c3229d0e46374934c86df0a7c44542b780ea178495942b1925a23ec48a836f1261082603a8f290721081681d861083ef050c2da4075840a01d43ac91770fc6135426981f7249a0e5c50f8947077a2ca2102c80309aa134c0fb8075249a0ac451684d104122cac52b904516be140c21b820508722d542e980fd056e11cc31a85f9100e1ec4a9a9189080e102453e837d04461f741d883a7167d0ade104880314ae0ac4516820508722d5407e81f7208a2d7c2e984370a06008c26884d502b611a409087250f6254d4a588549081229f41d7850504464cd459f42059006295c0fb950f208a2d7c21b850300462bf410284d30db611b483c815b0c6a477c5aa926915b60c1456f8a2721720ba453e420983ee135436f820909a21f8c401904513d20adc22484e1169e28d45338b8324f200842818aa31f3e4a041d7807313ba) (q (ReplayFast.packedGroup 6 0x2474491891f120a4ac447c43cb855205f40ba821f0822281c5aa830b1eaa17249fe91bd233e400404880a50142037ca3984cf04f609cc16e90d105960cec1e594350216069424684931f72210a249c49306e218f646e899b12ce18f44cc44939352255c4c88a7b12d50f2e9fe833b11e2133c8de846b06ee11542f594330dce135c3e987cf0fa220543d387a307960e8424989771ec224824bbc8f1099e129c70589a912ae29ec87f89769c17506c5d88255290d0f2e1e58f61124226a44c885371d6618fc78a94e31c1541a608590f8a0033d54154817d2002133c20882a9043e281c16c82811f52330a800c35711553d565aa82a9082209fc235817d02ea087c50394a3127243bc94a85a529260b2c8dc81132002115431693d8970b0d5c77f4b55863e0aa2531cf79094d25e64d7836b16a910460c182a985520c821a6d32309990aa632f834d0a76237c4bc86570df2427c2e3948527fa467c1a6853b05520fbc18580cb05b20b2ca19909b27f2298c07380df014209cc8e093bd0676210c5a1939d08da0114208813b135e44bc99b8b850d1639d49c78dc9048e0ac25c2cf671c1a39cc92d8dc696873e2c22a804494c70a049578cc294bb042c291497994c615e431082a90b7215ac1a6853b07de1be416c827505b609fc16594a3252a112419c866311be4e9c51d846312f229744d74979a74e13643e887fb0fa61ccc4d793a70dda414c89784ab12f20164ad3897a94774e9c2678a3b125629767dc905294774e9c26c87d30e6628ec45d89732146266a51dd3a720a644bc4bc8b85068628ea4bcc8dd2146235a46fc4b1096623aa29dd40127410d3632f834c882b05040a18978869b0d34154918901ca0fbc37c84150b8e498416585932722539ca19909b27f2330a20ac34d055216e446f865708c6298c26795f70df246242bc86210c6a169c8e3806d1f1600e4969916927b21744500841504b6463c55f8b6d14ba2cbc5ba84fb0a16092421b853a8cd31bb433448df91be298e13a90d091bf0aa4072834d0b720fbc8c4923f0af2188437c846d249a471c29493d905b6237c36b94531347133499d48dfa4d212947aa904f168628aa334c66909b90d36154918901ca03a437c835711be171c9fe909f0502164c1a6826e91bf0aa4072835711be118c16d88aa91bf0aa402383ef04ea434425548aba60e41a2154d1390cbe0aa2255c30b09550aa60c691290df2169c06590b50b9217348b98a63008e0c2c9d384ab08c6133c46f827f055112ae4d788ab0dda4cdc7ca947c855312ac1548e60895712c425589aa855313648b682a891bf268c4ce88b111be1bb40b651398cbe58327aac49d26b2463a6d7d18928a60ed2154cf551e4e33346dd8daf00620ef41249139055143ae81592a521d54f0614293c0ac3f0afc83a513d81d2038410546db8452096c37c917322b2557c00886db0cc2177c9b6503ba27a11221a7c6f924c10b3e37b834f0ce2270435a82cf0c1e40ec0d184c8ac3b0d0c391561b8bba044ab0cc5992909585e0928a10ac2b022c1d85613a5020b22b08c439088a2b7ab07d5cd198558362e4960b84fe03ba76acebf0d163b52a74c19929d1582609286531381581e33889c0ac0b1b4c35a45778aee42dab01c12d002d53a60fe84a5032e53a2b00cf0b079232c2affc129002d0e7e1cf867cabfb042c21155fb95b2022c8da55f986ca067aafbcfc3027115de2bb862319053ca62c985951e5157d6114823d2be7096c36d5049a092315c8d9838c8b8b1b1c36985c4ab87570c45755f1984a36ac1258ec6abdf3e8c2a448b580da22d400b419f80da067c7c84335866a043416455ed8cf65752af5c3671f12005c105810d061157a6a1894deabcf004c91f55e5a5a611b2af1c92b061a25ca4d7c99b134625cc4d792b112bd22ae45588aeabc33384a148d8eabbf1eec87a55dd89a204e2aedc2bb26a5576625984ab1195575e4e586108c5b18b429455d58932126c21c9038a5334a6476f53bda77a005c085909aaba7188433c55d1857a2b7aae7c467273923ce495836b118d127e24f88f29fb33f6418355cd9fba11ca202c2570809572e7c48f85064157262768610ab8f3cac1cb8f5aab8b02247c89188a9bb006ca6e4db5877636d2ae1c3131331570609a93d6ab7f00545cb4da5805a00ac6d255bd87663fb2addc36709ee4a2c401936cab733e848c455b7863656d2657c3c9195d56d637c9261237a171c330859329cd56ce3188157060e0b2c99355b1984e0e7478d55afa922133aad6c1f908ca11842478422ab5739141ce8be4ab5339145f2824f1b05569616882d90609568e95b82df05b2568683e87d925f1567628c8632a0b7087c9b849d193b60e7456149c18dee1ac24ddd35f20b5262e4e888ae894f263c4cd897b094e2652423c6f7108d25864c5896113824d0c4dd559590064faaac8d28b0609562e94590ecab0f156433e557fa02a55ce8c88460aaa34a2c18450c7a18e0de40f1911ea677272c99d554d8ad213daa9fc1f5040606129fcd3f9099954d683b91b2aa4b02e4a87c0b726e1542e3778640a6df30141cc8e969307020c1f6418b91c6443c888818b13054a061b2844909ab13549b750238da2542a769cc1707323b4a45acf852045027e06e80e3236e027c94048ab915622d445492b1116110960858424aa17) (ReplayFast.packedGroup 6 0x67e04e826b0c7a067c94a93fd030a0cf414095b501de0fbc7d492b705a65682135c19f01de0fbc95b9295030a02742d380cb1272170413e82750eb2492419f833927b2494c29d82d505a60b047fc907d237209ac00b87d9099a11cc1c589af1efe329c5c7911d17a2327a4d7c4cd1157463c6098e3304aa3ba20cfc18506ca027453188ab0b920384ada819f0fb122ae86091c706ca09d44d788ab0fb203840cfc065033d298e0c2809d14c6097431e82811f524be277fc6f90cc1298e86091c706ca09d445580e10b7226bc0cf806521fd26be13a88ab01c209f42bc83650c42298c01c819e9157456492593dc8c7b0d2c0c2c9af030a028405280911156027477f85c9233e18f43ec87a31f0a4f5ca398115030e237ca06897d91d20c3c46b47a38fb23ee449588c725c204549eb463d830a3bfc2e480e7237a467c12e89af014a22ac04e827b04e643444be8821292608ec0fc800f256618f47dc8f79123918f60fc8ec70c7a238c2308483081623c4acf463d8f4618f4ab94ec79d8e38a412a8c089dff09fc0c249afa2260612405ca7f20290616455809d10160614158cef50fb1061640592b7013a061415888ab101602744d7891d223a4eec1ce8bbf8792305a4d7c47508e64adc8de919f013a124c4108461280610ec8c88a71087a46e4172827121a20a6411e800d09d60ed4ad1480b856217248cf825d1156038440587d9170a05cc7c88a7f099a5854661480b91560ac440585c901c203a48de919f04ba02744c081731f2229fcb0a92f8930346247e1806d08e61b9496988d5a3220692405d3fd237a467c1ab8eff050246245a5806d210a00e401a93a510164b6c9f342b1915602742bc827d04ea43441588939252a03bca5192b70b8214ec46a897d0fb2061610f90ef24ca06124bec4931f722474763839d181123564109493047a087c391c47320761b44abf4493977e51e2158c27521a209f42bc856b1156471c7aa82b10fb24ecc10f80652b26124c2dc85c111aa3ee449588c70e46244a46ac7d902e6471c0f088d511c6237c232862d099e4f641788a01048a096a46ac17b238e075c1c7928308ca13b426788f10c22422c95a88d51b1107860f08d83049a3912249d1591f421624ab4956f22323c1c7dc88df048a36ea158d1c70af222ac04e82b107de16e42e090ff00ca124c0b991c7216a44a431e88e308ca18b426788f127b22c0c50048e392fa26bc47183430dda084c4a6858f130118f63d184650c7a2642894c17b238e075c1c78d81155638d42328455079614dcaeb905d135143fe036847308ea00e431693d90c52103496942b1a38e22ac04e8b6724960ac47c8956927ed0ac6aaf806d08e600e49b992d31d9a42748c882b0a1d7093456150b59b2e38a41248ec6a13b3b84ab28e2e9eab471c0c68eff0b7201b401c803508e611d431693e727b218a496d4ef5843e54948774493923a28ec232849294770dc449048ab813a56d413f8ef50b7215e42b586f9013a22ac7aa94a3256e188489a84490c1a0b8c331907d11e228ea800d5e311753d5677a85b907de15e404e8275226e43448e3958f22d122ae2bc86f906ae188489a9137280218349d088ab205e475401b85289deb1be404e8f290b99382e05b95c49bdb15f44234b5585820ce2597c2c3067529de13a909e94c71be453185b922d24a02531d24b26be0042503d04f106612924f9c6b7292213224ddc6d7041526c659b947292eb2cac22548338912133232ac0b70172005c419841708d510464dd91fa879f50c400b84cd24d50b3e83a954c855322ec1e788ac813b027437b857d15ea104405289f30f4a0aa432a82cf12c341dc84242cf8caa15f4167852b0dee0c2c16e94910d6e132424e846512c2238c10984d90fa61f3c40a87c112ea1bc494292a912d925d64c389b1134125864ba89608cab049432a8f128823104404e857d29464a5495b82a921de2aa405b89f305021e9416d865f220e52c4167826e93e70d6404e44a781ca211a208c09d03060aa21e5c91d12a608ac4b342a98afa0c840cec3590c161e8409289c0813b169c06582a9043e2d5404e94b10822281c53180a501423fc47c283cb0b76170c06f82730596152428d8519296a29dc25384a50336067480a44a782fa2834089825b23262cbc4f98abf22f62a721e5c09d16aa0aa45318411043e281ca588ff1014a0b642d380cb213a455c91a858921d602eca498a7704fe09cc1659315067255bc1e584a71f7129de24e918f2a5623c2531c41116aa0b6404e94b10552087c07790ef0b4a16fc05b94012ad20a0413790fd198525de4bb8979972a0eec5cf497787920ef461c49758de20dec3e988152552190430c897492e30224137494792ba08ac4b844a7987e36ec1238e608797390c77a8c231b5245ec6f6409d85520274052809108220f2c10f8a0716aa0c2c232960d04fe09ec13980df27fa467c8688a0d0596061c19d897911be129c3d18bdb135e238c1a1868b0426261c53b89808f4723744d7834312f5129e1bb89470dce135c3e787a7094e25f44d788e321fe0d0c4a644a792fa43fc4a9409d8552104494a90ef016e0f2c05c812b043e281c95b8465071e03bc213815b01960b6416591b901ee044c21c84132a82027413a8cc2813b0ce453184a717262eb459c801f035e0484039809c8927)))) (q (q (ReplayFast.packedGroup 6 0xebc0c585410931129e0c283af0afa129a24cc27b24a90ebe24c809d1dea195424c818b2962250ca5181850afa1bdc57a809d0f46112433783af25f11e8e23994b12879195624c818b1286528cb0b81848933062c0c2857d013a42e484281a10b7603a4070849929622cec45189af0caa3e444b88359050119568c4898104de0d741404499824a194c48741a19bda06120c5c7a5030b06847988499030a16540c5854889330614814818b034202840528091013a195424c87d9101624ac46384b128de23cc0728fdb27ae1e8c3e88f85022a0d9439b9473030e06da479c80b013a0684052818b118e1f6405080910b961b3c2c4800f20b6037448095f912323ee4479480b813a062c3ec821f034202840c2880b01ca037c5b893d71f0a1344484d4b50a91202e04e818b03421f6405081850b961b3ca588589001e416c06e89011fc6298a24cc1852052062c0d080a1013a126407280df0a92146c2078f85008a416a207c5190a3611d42398f8b08c2103ca5a44998342061432a818b014a027498a94b10a92146c40590070b123fc49d6956f0931202e0c2818b0a92146c0d08b5f0142029404e84731f16118496d91910933463c76f426b821a082a0c5c1a1014a061437c854103160da48688599210a09ac13c85cb294e173c4d893ee831706840c285410df202840528091013a195457a880b158a12642dd80e701be281c324893725023ee40c5846914ba133c4788b188317150437c864925023ee40c593a7210e194c508892b04b620244f28b21164a2b4437683990d120ba447b80b51211297622480df01ce0284052928128a6327a0c5c6d716b61b5c84386f92502514c52e918f0315281e0d0849901be039c0c285bb158a202c37c865515ea150405080a5013a2dc45ad864914221f2413d928128a6281c52e8843170a327e7c293d709a24aca5c2c8e3210d29762318f8b14ba11825b8c25b049609144ed4b5b8a821be4a7f902b0412189459b84a489332b1437c865515ea068405080a5262a172c8ab9391069a12648c783731ead2b1637c865515ea068405080a501ca4c542e59391126e41d45628273165e3ee478583bb1df92b160d080a1030a195437c80e50b962bd440593912052298e7f782451b6a36fa49bc27b0341202e37c865515ea061481481a10a82029404e893704f6202c2dd86492502298c7dc8ec115e21f245084a6395422844a298a629543096c555824713c1298e266918f067926ee7148c09048e365a405c1a1030a09cc13d86f90caa2bd48148541014202742e585932722202a49bc6f90caa2bd40c2902903421504050809d01ca172c2c9939104f609cc405d4e71d86202c4af8ee30d163b92405cde51fde0a146ce465584fe06860c2865512c2061481481a101de1954a5885bf0b86250c95b94a3013a152428d8519114a4eac4dd847508e61c8c49b846110160a024ddc21f2a1e43ba49bc1a12946061407785c30caa152428d94b112864adc1a587228cab06140d080ef07de15044a194a314221f242e185bf0c9214ec5038cc2867b304c71982471b3d09ae13490d08343061485c9085034209ac14086552962152428d90071f520cf43ec821f00ca2e140b98a0b19863f3407089bb06990cf604e826b03420cf4140480b887a0ccc21d82e48cab061413590b9210a06842a086550b760a0437c86492502298c137856514221294074880b15ea3ea46618a33140e24dc8c58a3b210d298e0d0826b05021be457a8fa9001a46248178469260e330a49bd1b5170a55ba405c09d0679195637c828116ce492c2e5907526be382c9d2426b8342061485c9085013a15ac2bc85b70b7e16f48d48b672496202c13587d927660f04a96854921ba06347d0858902f61464452866304ea195449b892b096251bc8298b551f7124de49b893a8cab2d6c23086550222441249bc46b126e0b04471493b9b4e091471f493786720b94221893684d706140d085790b6e16fc2de880b24962d9c8d490b9210a02742a0826b0c424facae986532aae178440192a508c20634172904f02f6421c49bc8e31e0d202e0c285bf0b7a15e404e880b21ba18f49fb480b830a16fc04e826b27ed06860d0818504fa011c29585a7019624ec3ec93b306960d5c10f9593296205cc50585c301c2298c49586ed28de447c13885491016096c49b88fc94c705cc2a48a331017202c4524a3384b6091447e4a0b8c7a3fb249dc1850a821be413e83570c9224ec6618fed0b76281a49dc18505a209c41ab827d0df22bd42a081a101961f2449d8a0b0b762844515ca2b078a0f1c5194a2b96e20f245154a0b95ea172c2c9863c9277011c29585a7099e11a49969087274e284412d88fd048a24ac376911f126f4f0455083c9141523f656283c9141d1f1e49d893712164ac447e41a1830a09f404e87c707de038453194b103412d6e26784cd08161194a0a41a1a5f20ecc1d79189034226bc6b34a63830a15043e385bb07de09f404e92f90f9228444d7cb070792285a3e3c27d013a4a7231ed5692b720eca19ed29d0f8e4be2135c5410b7e2d9c2bc956904d63e848038daf16b61382135d23f2ad256e20cfc48524a5061604e8185033e029405091130c7a0cf4135825d27fa09cc924833b1ffa1d643ec82d327ad1d66266918f1dd60e2e1dd8ed8867b0274ada826b84fe) (q (ReplayFast.packedGroup 6 0x47ea894c3f107da3bce91d94f523f524eea7a927691ff4e1c49d8fb91b4e3bcc6f5891f050a0de447f493ba25224ec761512991c64e1a88fd48b0b42539a889d21b0a8d25ae490896b061a22ca888ce39086e341a882c601291543fe32386511cd7287c2bf4d87a1da361c1268e6a9b0f33842168d86a1db341c2168e30a1bb03b49ef50d183ea07522aec6010ab94306537918ca17311d496d93e7130142167838e3ea0db29c4172502f95ca0faa803d01f05353c1e6438d0f035e3c1a318c06d08e618c49634fcdaace434c076857e9f433f0c7c48b4b28f650127cdd5c312393d568bc91609e7b14d429889289e67231c15088d29e6340546b34f079c3a399c5258d0e9dfb472401b91c701760a62771c23509ed3b6694591009daf3e241804e4f813a01ba530c4fd14c20dd2705d1011bdb18ac31793d9237936fe0f881d497a30e5c5e846798df219e26dac42f29b927be10d89ee9497008c5254b71886e48ba597c437292d2a865b88aa08ceb19d45974a8b8b362a2a554c36915512a1e0a58a869b2f1bc483643358bce0cd26b3c2292be5327e2928448970b1bbc8d14b7b885e477a03cc22500f12d6e04e92e28be31bbc2f8473986861ce259dc43b14f12bd69ec90750a512b1672a83bd190d2a6e1898890819303241054a639dae3b8a52ec28510c9281e4b589f1861e26a24b0d571124124e669984371dc924de442829f12a51e9655a80a6881b177cb0d43ef924a23e44899343123d0c1e0368fc3034a1b9212ec4452bed027604e83070c4e09741f780a10636250a1f7c307013a0fbc12e92b70f350fbe04e83070c4e097484687a4860f0274183825d07de15e4945935287df0274183825d127224da183c30704fe0c1c04e896113e20fbc12e8a07081924262dd85c3094910361b380a11f1251cc052847308ea2424993819b296643e48cd8239081a09cc7d284f6940f02744f8859922f252dc32a916093e3027418380a11f12097436d85c893632564942895c92c30c1c13b90d1014a097404e89390b920d2c484c0e706ce11cc0ab932718ae195448449439f120c1249cc3070142097404e8f890db5242699992b291e723cc49547a5a58e01b2183c307121202743d28579256e097418c9590860f1e9404e830704ba24de8de93528f4b242407783ef256e4a5412e809d06ce1e942be85791272170413e827525160ce4184844929660d9c2399333140219f23d2c90901de0fbc04e92b704ba0c1c8de830929660c1416c87a49213242449b8579013a09740c1958a926f242404e830704ba46f40c190ec92130c1c12e809d231201b45a58f89258e46cc8de862b27b1240637e878506e91e2679e83bd19990c1e12e809d060e4adc36dd5350a910c1e04e830712c22774594430784ba027418389dd25250c1e183809d0b7645e40364307a352097404e896113ba46cc2a4425d813a0d9c36d825d0c4e0c1c3c480a50142037c0738f890416043487c95b70df216ec59b84488f130c1c12e86db013a189c1b395b70df249842dd8449100613dc2b2849985a20a02183c25d0df21b6c04e961f0b950bde54d857484bb1b6c04e825d05ee12648de82bb043e0c1c07282d31f350c1e10f830721de02e405b82cb26e10c1e0a58367060e5694140449984ba027483b8b28860f038489e8a7f011246dc72742f784ba162415e809c84bb1264803809d0db609741f78b5f05ee0c1c62b90bd04ce010c8d04723990e0f2473243078a360c1c947815307250bde17a82f71fb11266391809d057a46e40508f890db60b2c24c89090f1123ce25889132222231a24cc0a11f120d9c072849916f51e26165809d0e4602847c480a50db60d9c2e491bd28e60c1c08694b305761e22391c09d05961c8c83b920c8e470b2c36d809d237a1c8c95b830729660b443d2c2811f52583a391cb4b0e451e2699981a48e47027436d82cb237a462488046db8e461e2404e83670af2202c37c87a504f243440508f8925160c1c89a86db0bbe039c06f93d9141208e487c480b8df216dcaca4723813a202c3d2809d01423e242bc928b0afa0d9c15e82bf057643e49ec9075047223cc2de851b0e4523ce6188528908f16dc2de851d2b75126607180dd006e126410547a5813a1e94405c21f029615e4945857d06ce42bc18c82bd05764f6483a90e50b1208e42e084490cfa205c8da905a8f4b02742bc928b0f12202c3d282d51dfd202e2bc928b06ce16dc2de85bf100646a49ec851d060d1e963c4809d0af24a2c2be8367057e0aec9ec90750f4a170440592b7060e149c391480b813a2d2c41747a5813a1e242bc928b235227c407747a3929a257c1a188d28f43308c72182551e291e2604e82f505ee15e49458fd88cab11cca01919a894f4a2c1834499821a43e2158c7890ae9067676783991825062e77183c51dbd0616799839918a502760c2857d033a1e844b081850afa02740c5819d0f42211c3ec82b10142039406f8f850caa4f5a158c1850afa02740c5819d0f42211ca5893b306b203b49ca87d905620a0403280e1167615244518fcd04de004c164817b1ace0b94519860f147506760c2857d03390ebe09281a186b241120c5c185013a062c1d780a10932129c0d08f8527ae37b406f86558a9204a4a5a41a1894e062c24c83af0142068406f840f881e152224cc1850afa) (ReplayFast.packedGroup 6 0x166c540416b860e02d403780e300da1b9401a809d169605ac32f865310aa09ec9ba841585ca0cd4508416b930201bc05a80a5060e01b401a803901ca02745a5804704fe09ec13990ab274e3d849c38f33229e12cc26c92a32b8e1f4c08c873322f2118c3068b6f0d1605ac42a8ecd23be40020b5c30b0c9a0c6c0b591390829278e799811922f1260618380b500de038c03686e5006a00e4072809d169609ec4c094230cbe194c32c864926ea215417283350891260605a8b4b00de038c03686e5060e09fc01a80e52312260416e864d1fde18f41da8a81091a4b4c5a2498190aa421c717430793c60c1c03780b5014a02742a5806d0072038c0728b4b08e64a3c3ec8ecd270e45cc81186d913010c1e03780b5014a0c1a812c55b1501278e05a806d007201bc04e854b01ca508c7cd80a5169611cc23a8307089a109c71a8d811c56341c4f18fce860f11cc05a806d007201bc0718b4b23120c84999932705760c1a811c26521551a6e34d88a49f8709ac1724fa794822b245258aa6839b38fc7338e1d1ba2538c73241c5839a07141054fa18db2408a7cad52308dd3dfe01190a69ec3227ca1f88b684d704241354a3994723d82650c6dd0d9e1982427cf7f109e0ee46504dafa6464b32632cc65199f0f247d34c8d88523442642cefd253531765c292c496cf21441da4563991a32122afc55f0ac61914a8a4a0b8dea1982428c55f24f51f269c887c88c7b157c2b192688c6311fc20f45618046008462e4381999e3cfa154d24d1512167c95c425d925a4f4a074c3670c4e287a05ac06f2172075c05a8e4f04ba468c9ba863101d2158415491891f862d2c8dc838100da00d442a83f107da0ed431e835906960d5c799932d135e28cc4939001122615ccb0e463d850247f4970891b227918c6a708a0a84bb02d4727856100de0aa485c91891f862d2c8dc8381270e075c0c683f104ba522c3008ae484bb393c85c81d70ac22d2c03782a900da00d48c48fc323720e049c380b5031a0fc48b483ed1b5e44f48bd86dd0d9e0a041708660831b3b348ae95c728d22a1205ace4f0ac201bc15490b923123f0c5a591b9070201b401a885503ae437413e8275016a468c2bf85470c42196432984ed04ba54741f683f1031909767e1866f2492422435982c904ba0b920c6c1d716ce53840c6863d0f3e47cc79940b5a1ba46e4208856b270e430405a44118c161bd42bd9134816b3b34a3480b4870350149ba9104855301b401a8fc300de46e45a585612172075c8c48e4f008e152c1c08851270e18c43ec93bb1d9a4be43ec854b07e211cc1ec862d05520a04894891b08210aa61ac82a90b5646da318c1d7260e4d041f6863090a30e04727854b00da3f0c03791b91696158485c81d704fa4e1c57c87d91d9a01bc86e81d7231243041f883ed2a3a19bc2398475286e464425f885125a52be6ad9847287032d2c2b0918900de3e841c0929b0fb209d497c40b5a9c20634493891f1e664e9c3798585096623e48028397016918c61f88fec8ac342e40eb8fc3231201bc727863105ba0b641658b4b237255dc9708fed19863e54abb82cb05b244a41f886d90da603b42b08ae515f24fe42f54f95a2ce0fc2476c4b311d918c685c81d71f8601bc727863105ba0b641658275169646e486e8fcd22e63e5432f857b0c421bd48b490371fea17ac3598371087245e27cac1d72182492c81292ae855327241a0834b06ae3ccc9d384b309ba1f443fd82a91f2a46dc4a482a112094a4e165929306414c8e29b8f3d13694b3679e8926966b4b3459a84331ed147ce2598788a17346240378e4f264603a485c9359191a321403691f323464dd41da88fd265b1b942488a10a3e74624037932301d24cb485c9359257a323464291f300da2d2c01a8855210e393c56b86e507e236be5a5918923e63f0c1ec91691b5e159c1d5828106960d5c0d24daf80de2d2c1c09189076a1884a7384f71b5e12340d185eb23f612629acc06f264642e407091891c9e534c86e827d00da46342ad951d14de188430586f50cde1acc23f84bf2bc94d0e37a9134a1734cb48c4806d169600d485c8c8d257a321498387d8a17301b401a803916964cb4037932301d203848c48e4f04fa09d486e918d0ab654745378ed9249219bc3ec8aab08e642e4364903aa65b4cb46468c8523120b641658b4b25c255da996d3232312393c996855b247e54741ec863105ba0b6416d82cb14de188433f86f50cde11245078ac9154e29045569337835e2cba318c2cb0c620c82996d4d300de4c8c0708e4f21ba46328f9c3d723e64a0a991c06f23122b14391923f1c9e534c86e94e0a60f3b64180856709314b8e1b39460a5c343cc7794ccf877a333a646c3bb077a32323e4c7c908914b1e2bd928b25513cce79988e6a55f15fc53788df09d6413c3c452a981da1e7a93bc4c303b9363e6c78e791a2a2dc4711526b8906108a48dc33112360b22932cf49122549861348ee2a45f0b4416f9508a3bf0d6485b51d58c4e4682882d405220a401a8dbc359139222dc7ca896ea35311bc7df9553233536864938da11369363e1268d7f9afe33845b88d8e946324d448a8a311191468e2758546a3270b544a1517b84e210428bcd575124145ce8c48fc3280a4e1a8b6c68b1cb944e6076852924a92be616c828115f2065c4b8493b9276))) (q (ReplayFast.packedGroup 6 0x21aa028ce2917c638e47188fb924f610ac02c8050831709ec0698759210e1be442e85bf0c9202742a085bb1422514c6f580910b6a19e4329819105ca062c7eb93a7200213d45e48fb9120e14f446688c305d236a227ac4f51b07392472386891c8513d693d93e50dda13d20ffcd8304962f920c8c2731f66400437c809d0f5a29c4169800f1b362f249a387db10d6244c47c889f120a249410c819103fd366e843905d12d6118c1c9937d077645b471e475984f6034c37c885d0c9202742a085bb1422514c6f585b50ca609cc7d98d9b05ca062c3ac4deb90a23f8a0c5c0a3025a04dc1f9801708da05560aa818a8eb316fc3ac4d9b8122034c04e85bb0a8216fc32485b50cf2194c37c87ad14e2200c169800f27d634d44288665126e2584231844b072612748b18ed304d63b546cd80a910f2229c02a836c90bb034c2a0809d10ba09fca7285790c42202ca7384e128a621bc8438f0b2a4e04dc6f54f0b86e225aa6f5c221099a038c929951d001a03040458bbda4f24da2437ce2f232202746ce886a90bb034c37c809d0b963edca4f86530b0241d45de94e5253a421c7f69001074224ec1ab82d12136369c6f2891f0dda45bc437885c9bcb509412882451785369e22a939c92770a048fd82c312752ef6069809d0df2172c83a8593293e3edc98a8b5f0a82539413d8bbc979728e44b548cd8a7a23325dec653177a48145e580a30766298c84390011fde30d45e48c0ba6b221aa5e5c0910ca608846059087200237945e48fb91f5a37ac7868f0b1b4e08243448285030e443c4604bc984a209145e48bc10d162f2a6f2d087284a4b3c7969381273a4e145a184630bd625aca05905c981738bc49b8ec31f7249ec02c8c0e977b0d2c1398674974709145d18bbd16e22f2a5c5cbf517c22dc45d249839f723eb2433c9e513fe1a2c4fc40d381a648343ec485999160e745c5481f80fa260a069c09d01a6207c6f2946d285e0fcc13f911d10b2033c60a839727060f5c6054859903e3794239928f01a6124c04e857d10ce21e443b88590c36461c258839d250d379640f88658926247240fc0d3013a14ac2df93a5232238bc239928f04ea3ecc6f28d9d10ce21dc42c8865050a207a9d2c27f01a54e0e06783bd181931ce5c7824718e54b8642e88792c3a21a2577c08d25c1034e04e80d3237a1724249840f07e6459c49b92d515de0f2488e4aef8926103c1f99167126e11cc577808307ae3e2c0c5938308c12bbe96a83bb15dd4e560e880a6881f51b448e40d381a6152428d8ca5257a4e5491b83c91da5034e13d809d01a60a0420785c30b7611cc1f9916725f2159c91d91fb287a077a9cac473013a52c42a48937287a146c7da820125b5103e069929c831703149e440d3831602741f980d301060f6c20740d3813a11d41f994b108e616ec1c584390a9250f428d80d283172d7c98a809d08ea11cca58818b14c610e45408fe31fe213042cb8fb7044253dc367845d29da082a776c68f10f12ed67768bb51a792efe5df8b8ea24f12c43344aef9db60e74606486f90ca2bbc437506d89823f8a819c087041532a640189cb05c9329665283c707923baa652cca9078a32924bccc6502c625e27ebc445099d3b762678496933f10ec836438b933e0f141c54af7960e0eec57b499f9dd60ee476e4919933e244a466d1270f9e1dd448388cd1fae2312483c91906d514f625a9516845b124c04e85a7126e23ec4838be31b0238d41169105003a00ac819853ca723028c880538f93d2029a9b9cff5121d24de49b891ca6bf0dc4503535980aa227a6cdcd9b1b454d0649088b3062626a254dca9b10b54cfe2cc8f54a65b0f147644d9b8776366a991c8f9015a4bba983c12d0d714b4e0219100856314041588374a59b069ca884d9b9c5a366c1238c0ca57316648b54d9d981e091c6ce4da3982e368c1238e36a55f41dc59f52a3a87653fa946c08f2796528293dd12f1175396e1dc8e5aa49f159433e51fd813a0fca8f9c3ed07e546de1f580c521c146469f68e2ea183229427b429d8b46031c14e4b87a1822e1c12b824b18f145ee28e953ca2e7112428f863286074a2c1815139a6da40a2886c3cd249d016e00e805aa20b13f42808eeea1ab00740118ba8a183329c5c7824f18e542e60fd829ca15709ac164405197c638e470a8051251917f60d280748bef0cc40d244e38bfa138c2fb508994fa4382811c58721a936fe22294f098db110c2674b4b8416042c9354425899a10942254b459f724e5c2998980893f12bc256849e930323a44c38343137123fe9df8a8306711e260d98c6c8b3726642998996895723844d5834312fd0f9e1f383928947266c251899481c7038c3c443e7a02a147a0b5c57f0df6287a071c3c7267d02d60fc8dbe80db02d4037806d16960274072803901c60da41b386cf0dc20d9436b8aa304fe09cc0b59387014a09ec1b8917909560f9c23188ff0c121ac2255c06f013a05ac0718369016a4e1c1b8917904f609fc036803901ca1b8455186d70d9e0d9c02382dd06421ac423184aa82d7038c05a806f01ca2ae2071c0b500da01bc071809d16960244372818702d604540e0859b04e642ac7b08f33041e12cc88643e78a960f9a2cdc0b500da01bc0b582d301c60b7c171827f0dca0704afb842701ca09cc0e643e78fb23b32183c3e729c2) (q (ReplayFast.packedGroup 6 0x1440cf88e5067e1bdc0cf93c70b8d0cfe0289057033e1714048827304f64ff48de833f21ca36a42498fb9265a3b124adc5530aa237a22e2c051033e171413f88e5813a029c03e807f233e3ef22e2c27f0b8a02748be45c5833e014482b809d11ca1714a4e834c91cb0fcc3d1c59727fa171c37b834c8c771bc495086f10c751a6e34d92e6882f02748f291ce833f01440cf82059b46302a0cfc20505be067c2df8051040a04d4a9685c305c6105c78986b729221b44a6690812869105e0cf85bf00a2081409a812925724abc2a4851b082e239428c85bb0b860274a1a895b0f4624747dc8d7f12c2231c435892b1226084c61747a396d21e8c33248e5954224747dc88a3961a0e644f2441780a204d4169851b0a3254b4a7a904d286908160288b3f04090cf604e89ad10d508160cf80510b76170c04e8205067a0d64028953f033e170c1a58adb20ae105a19ec34b06b254fc56d952d29621194ace84490cfa152428d82e129d647ca102c051033e081456d8fb52a7e170c295809d0a92146428d88a511460cf417285ed2b921a6433793b326ce0834588896111ca231c257892920e2186c48248e584a209144728bc496232c444638921095e267a588ca0711ca267e5f783991c99228e028953f033e170c2df8549114a198c28c820515b63ed482b94b10b76119445182e50bda183c21d8b110e962da44638fb920a224aa451c8a3133e1eb4009826b04de0a0416a91630895228e451867b0667496416a9388840b067c0288adb2a7e415c2e1820506b20d2c19984178a92146428d88a5202a09ec138846b286a122c20b928c866708141a58359033e014456d953f20ae54b4a5885bb0b861194ace84490cfa152428d82e129d609ec138928d2796104c9174205833e0144a9f90572a5a170c19985490a32146c452833d05ca0814ae486990cde067c0288adb1f6a16fca5885c3013a50d4a80801304de20fa19ed43514e219ec9ea4333833e014456d8fb520ae16fca58815b013a109c19982e525ce183c21d851b067a24dc75f84f50e962c467c28113296913d63d18fb886670144a9f819f0b76170c65484652b3a112456d8fb50b7e52c45888281066613d2588c19f29620144a9f84650b76170c654959d08922c4456d809d19b20fcc3d683ed0cf63f8a19ecd071c6e38a433294190a0254440d7891d28ba06cc6408e3123c20cf2588c5bf0b76170c04e91cf001a003c0538b110f5935fe5f283991c7526ee7fa86b080eb01d410582090182005a2f3c6f7279a172a0cfc0511376067c6bf8c0b0a92027428d93b31bca21ac46380992b7d12b62f384ac833f26ec71e82751f6609f42be919100a202740cf813505c638bc6ce896127263b920cfcafb0b7a16dc56d8ca927b2146c452902f033d302e1ab8c0a9c7b4a744ddc051012209fc13d827329ca35fc98a8fb31b36368c4dd8da996d223ce7dc88f296d32da40ffc1ff04a209145e04da382622f226cdd3dd06760b4c82b49bb813a38bc3d18fb91d851e8e4dd93f5053e1e8a6bfd0e50c5614649ec8b5e993b4a2c872419fa532067c9fb4c73a1ea248a61ec74b067207eca5a4c0b8262532a5b4c981061e25f45b489729793028c51acf85207d02160428a34977b0c3446b4ba397b60f245c94b8b878e567a583cc81078e38ca54dce571da127b6622842b187927862108d34939b2a6c43549a39fe2298a4bcc45712b5219e8fd828081a741d42e5405181a61be402889790af244d437c809d1e52539c30688670b9925e602880d312e31be448cc09d121f4d2c2e34867a2d2219c1f9440f8926103a483c3db0415233621390391a69230e2c985952669219e1c2846c90bb015410c904125851d6697b8ef10d1a3baa29ec8ad061a258a27ad21d0f59062e199924e82cf53d426340e99a8a058c611405181a6014442a820106ce15040f881f9251e525437c862707a6027415f93eb20ea03a442891f30b950146069809d00a22a8432981670316421c435889f00aa13d42df89ec89eb27e413d83c91399062e550836915562784605893682cf2a8404e8167210e21ac0c585bf26b227b20c5c6d7208a40049ac886682cf2a8436b8369013a2aac4f08b0915e224dc4878afb0b7e2c1c345887900aa229a028c0d30a821be404e885d0b7616fc3248653142216d4331945303160144843900102ce0d041ab82d1274e13d416f85e710d614f4829889f00aa1d649f585e11762268c4b5475990a20f244bc45e784a22e8a27ac0d310ba16ec0b386490cf2014416883570a8216d4800865309ea0b7c25644f5813a21ac3768919235912b66bf824b1715059e069809d10ba16ec2a085bf0c9216d40289001210e062c33c8a110ca61be4140856527d6178465481150bce47ec4b8826f010a13d409b896b0ac62f2425686ed09ae1f4c399886b0432227c02a8167188e04ec0e5820a89eb088427a45e7a2ce3ed4a5492b904022804097846c89eb25c4137800d010a2ef2028c18b01a602742a0885d0b7616fc50894530c9216d432986f900a20d5c27a82df04e23ecc97c885127d6178469a938912c113d671b83c5099a38ca028c18b01a6150442e85bb0b7e284432485b50cf21be4140856527d617842f38ca900a204b495c91fb25f1014606986530c6a027402881911f72368c1e48c728323327460489bb019e) (ReplayFast.packedGroup 6 0x3cb684782949e17084c26f49e18f422ecc845825513c13c1e7308ccd019e30fa778d563014d3bae8b3955907e93b967e682790b493b5685e923b1edd3b46219941a93df27bc4cd4cd584ea3352761c22904b613b49848a009d7f070ca684cd584fe335272bd2172436535c9ef83ec9c9b08a412d93069b3b3ccc4e4882499ab39346ce82db04fa3f34883856b270e33524f7c9ef11b931d62158e409617486c537904f16152bce65b8b91196631d427d801d15e539367268d9c99ab4e9c66a4e4d81de4adc94a94a303024e8a71ed0bd16b5367616e827d1b3938ee22a8420819329f417c80c89b3b36746f6c91d110a0a944cb4de5a72e3ee4a9982a527c9367616d82cb1b3936a63e9888b2bbe21fa6d1d0bd296620b4a2482949b3b0fec78383fb1c7d321e73083c7190d366e0fd81f303a935fe14b882d052a1b64369908f020a4ffa6b7d08f1f3d35a6043923e9aa349243a583b499af266c4bd834311b933564cb902312a5311e62b823b290a00ec1f64c3d867207e461e49c78de21bb437989c698670304a624c2f82665222605cf5d073a31125aec6cb16b92f2613587ac90931b244244b9ba3660c825c3cfb124a518b61c2862c96d3107481c95e7261d2d466b39036920f2a044834b11899e48cc57bc17d2361070e0e581c304152b2e34e85e516a128b628c879e940f0d9c96349efac3a25ea4a0cbb312820e744f0cd6f035e335a4d0cf31047d260e2f0903c9283308c1ce8f14897312e425b88ce927749ec7dc891780b2014c44248d9a4924f5419d83390bca4bd2465d5371a8923262998fe4916347bc11e9493066a359a451c10f11b121be04c80d490af318c1de8d408cf31b4436c86dd207519a62ad94de8ccb2b2c538461faa3a132407145cd877a0f247a544ad846612b22bbc2bb2bb61b4419d44ad829627bc81f433d8452096c0e781c714fa04a2116c9a1062622c2094c1cf038e288a069cbc9299502ce7b18437085635a2028c05104fa04a2028c4ad00a20814069833d01661be42bb81290af244d423485ed045a28c2256c09d00a20814069833d01663ca437c8365069615dc0948579226a18842338469145231b40ef8f532bb212b41f991670b9a247427a941b124117360bc834b1e521be432382d725021d2c8b4838926e112b605980d3093f3ca408f43af9e6e30ca19ec0d30166027479486f900a2526410281290ad615f42bc827d04ea44d489b85cd1542119c23485ed0c020b8c16a91690a3e0fcc82b83390cc60f5c33e833f11e240d426c866907fa1f4c3dd861e825302ccada80d381661be406985b70af2574c028857d040a04a4234891d045b0dc4256412981660144069857908d21504a7386f90b6e574c31093d90afa08b455084e10bc2514c1d740d3867a02cc329805108d21504102937301a616ec267881c81a702cc329854126e6014410280d3067a19242348679095a199416f812922d6127a332c65308d2119ca9f8a1128a63d4c4d6449f8502133c24f44ad813a232c43889412256245a24fd1fb1985105e48a89351e922322069c0b30ca61924028846908ce15041168aa101a616ec33c8a1128a63d4c2da83af840a12b426581ff093e12aa069c33d016608b437c8fb71f92034c7f684ad12750cf605983af0cca02cc324805108d2119c2a0827304f6081448e886f0b76105c33c8fb91afe0cf4a2988a314210cf67d9809d12c2215c19e486f80a202cc48e82050df2172c98a8fb72b9e366c4c1433da8de0cf426c46658166194c324805108d2119c2a0822d0df22a84139827b137607fc10286650b7619e422484ab28a63d4c265849f893e311c128824b1b11199604e8051045a02cc37c8fb32932172c7db95cf1bca24dc207c3cb1b0908b604e822d0cca21bc1f9840f0926459c49b8a9b18164472437c66510dd126ea29849a845b08b405986f900a215042df85b70afa15e4310866515f611242349453098e4a62332c27f045913d61b88960845b08b457b80b300a21504973846708d227840bc817102524ae427a82df05020b4c36985930b2e4ee484d8a2d083d13d64f08051016604a457b809d040a4ae416f82810a824b9c9b986490cf247ec33284f503212786028820500a22b6c4f08fb5068202cc234854125ce02741ac8a07099e35424f0c0b300a22b6c04e846908ce150497389e11f6a281a57bcaf7045b02cc37c822c95ef0144059809d0a8209cc973827b1f66119c2348a0713c205e40b88b1101062bdc4f44b11813a014410280a693c327841724a0793222484444896100ae2f8a116d09f0166014437c949902b6171c11685972b9e2a6a059c051040a02ca386cc1d073a3c020cfccd525bd02ce0cf80b3293a15f437b870c91cb25f44634865940e2482386c09d0e1a0fca19fc21304322182160c1a329ea0b04af64333918e026443540b3833e219419f809d066621ac49588c709623f6c04c87d117264c5c39b83f301660f5c48990fd11c90cce0cf8051173630bc432833f170e4d7c2568b11026a2da413a9057067249242328332985f21940cf833f013a124ca36942f223a2a6c1f98c0b90d60f5c9c1486580a2067c5cd93b310c92e6e6f690e490cb067c4324b11879251da256c2df05c20b4425645fd87ce003400785fc935b132c51c48e599ae0e745cd45c5912612d4430433f84fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb942a588090d9a2b0c54f8a3395ba2c12366c02109fa1b3436e8a2b9b5e4eca36ecaab20e22922366cb2515e22c54526863916f50a4e8778173031a4cb410f828105260d9c53f85f72b1609a48714293831a0a0412c821f01e24cb404e846921de152c03295f902e6119414986070c1e0b5437d92df0d9a07848038b4527721b740eb91288d9b47248e386cd14fe09a433e4293831a0a0412c821f01e24cb404e846921de152c03295f902e605ec23282e5060228ac37d92df052607845a284cd277628cc53f4293a3920a4c5e44a2b813a03b425f83f124760fb40eb85628dbb322c1e48e768603540c17241f986020c1429290b0831b09f493f81f9043e063456c91b902e60d9c89e881d05a258420c6d27f03f205cc554806504760274234854b08ca4cb410f86dd040e03841048723031a4e1a36ed27f03f205cc554806504760274234854b043e3e4436e86e10dae03c41f888fd03ae14a41f68a2b088610e41ac82d10bd653bc26641f984fa07e409a929505c207f40fd8a7f00ca0d6426683cf0116330a9a4c81708954cd6234854aa65b060c93f4e079eba381c7ad8ea729c63c22657c4872c291c7e657871e8e0f140c383530f8b3636bc48e53098d162f6a471c10f11c549fe10f80eb813a03ac07748e38116123493f48b191624e1c47181e0a1c741cc8719590a5bf027496f891312563d2447245f786ce2b6413585f6a60f3ba4609839b1d9d4bde2598f328bef02242fb52dfa5be2472075d38b01d54b7ea3792dea5eb19d427b52df924624a46d792848b3736bc2cd5279a1f24ada5b6c365155a2d145614307964e02f4183890707d92c661b28b19168a2db240bca7524b2087c20988172369243687c80ea856b137c94287d3121a205415a48ff867207ec0fc8fa511fe413c02249e19cf638945258d168e8f390c73a8e731c42538c6e9440b8e8e2782184c40b28a649e2064cf8901920c22963cbcd17ca2fd4a718be09ea73d4c12a82491789300662c83c518a52e1e60283c518012da65b48b86a56708649a452af898e48cc91884552ba94a8621884291cdd4a1e85f9017052d49e62f09172a49f1b647cf50cfa69a433a917c29f12b9218e258886296a3311466980cf1ccd1a8635086970af6562c64e85df16a1487611c91a0936712844d95205984a091c6d54a7994f2044a541c3390e962a0a43ec36f10f9327e11e9485202a327a3c4c2db24091d1e3c4874694fb29f400b48f5896212cc47a5219889214a4a29520d85fe562a902ca3912411ae609386b8a3e73b9472451ef8c423bfa48bc91724f547a626093e6856f492419c81fb056d3e8e2bd8fa2a1ff43fc90c51d58af61a9c89a4a5b849a296a617c4c5185d36fe0818dbe9237022448d50dd813a43728d9c31b23a91a5637986948c5b167c3164acb8ab22b2a1e7c1ef079d467697d95ee916b0d9445a518d931646728c3c0e7256545be36895aca2db087cafd50b58c4e517a798d42717cd38ee04191e883c3078485a4ce79a6a02cc1268ce68f132ecc12a8f310f1232ca44cc89917dd10f621e8e3aa26f04442f49122a06719a4819951c94b718e452d462b89da18ac9b65123a11e43d680f8f9e8e9f1d3c71f40ff9c6238a46e68e2d01fe385235cc22904b61ae233cc6c90cf1427e83394671059226612b8e7082bf092c0af4805918a217c0298898832b12cc402408f832a023a84ad1991f3e40240534bed979a2fb45f080ff17d141461278ce0988f20847b78c46a09f19d447f823909ed3f66733868d1cc13d2ea9989b69dcb389c7378dd701fe39720b5caaf02d539ae9dc83ec99ab0a5c14d82791b35317661983ea9863099c7964af99a2a39e41df8e22937f26f429989be955f060c03649db93b60e645574af79ca60e645fa416ba52e05aa104cb27282d05ae13f8f4b02d61974104864d294639aa104cf4b2946082466a816b0c9a2bda0b5c20919aa05ac0ba8f4b04fe3f64a1c416b84fe082466a8be708e6116c57c8f4b17ce528c239845b02d52be67a594a30412335457bd43917ce15ec82783f128ea0f5c3cf8c8884133d2cb0582090cbe152c104c27d04fe2bdc7a582092946193432e8e6a95ef08242bd862119aa3d2c13a8e3d29460fc405e927305b64aa435ecf33096625022d2cc0307323a52104c27d04fe3d2c35e821f186233542d28af7252a087ca5192b7164e486c10446bd84fe30c435e8f4b19aa0c8429d8f3315f23de45c981af05b62eb257ccc5715f11af613f8f4b0d7a33542b5830b252a3b9462e904f1ef13b968748265224531764c0939724f614c462e4c3186b230c47a58cd520a2087c772827f15ef05f45d68f79252a2bdc5c99071835e3cca772cee51e9541466188f4b19aa0c84503905104fe3de494a8b932a0a3ccc0da8daf271941467a582751f9930c68278f4b18ae30c40ba827f1fb3087ca519295274530c62bd832125163f6405080e701be572caf587c3186240da7ecd2b71fb1413e13a8da2a0934c9c8244f4ba52e3d2a820cefb073230a2811d3cf11250e3ea4680c3018e0e3a7f2cd61073a2eba7a5ccd507f650e413a8f4b20b13ec6a0f8e709ea7313c1238dc49e9742f41fc8da3166129e621f8a789b83425471f46e3988a091c6e0445381be46320a2c61b028a114c37182b49e6f233c46284b127c53cc60d881b51a8d) (ReplayFast.packedGroup 6 0x3940bd84670c6a056c53f8a05099223bc24b86470ca212ac170860105022b9404444ab8ca2191c50f900321fe167c34b8a28892f28e48bc85611ce239d46898e6909fa2dea183c25b06d209148bc8a49086e2c220c3c2b508ce05f4095821f013a03ac04880a127ae061c1f8863506d207f45508809123a0c1c4e98653207a125c264903507ae2be44ed449784b61b5c0fe849711de2c0c5708b6116ea0ba423c430786d20dc48bc89d0830f02741f8821f01d6061c13bc2732179061e04e83f1017a087c0be80eb01424f5c26881710b3609dc04e82b507e202f40be821f01d602849eb8fbd030e024417182d305be09fc1398ff920860cec1838cd728862372183c21f056a03ac0be827f014204ac9eb82e31ff2410c04e8467155243641b884aa84ef027415a83f1017a05f410f80eb01424f5c7de817108ce12e485e838f0b460e047b7825904ee09e41348265060e12449b28a111f723de420b44b9843e0ad4075809d07e202f40be80a102564f5c26890f91f7a061c0b881150122247425c859b93a6468cab644b98972133c51591de89732aa41ee838909723e8c8ef44b9924212e46ce8fb0856b166c07082b502960d9c0be812b043e11ac0e68fbf14fe1edc2fb8a4295532be45f3459b82fa087c15a9481025611ac1698fbe856b2c0415a80e102e602740be83f11552166c48e4b01856a05cc070809d07e22c04554c369217a459c53f923b188d0ad60be809d15522a8410f83f101d609cc85e82b50b352c560be8ef4960b02e482d4aa9923a04ac10f809d07e203ac235814d0a962c041b48aa9217a459c2d1827704f209a41328821188e0c1c7bc88a31f7244fca1a4b01825605f404e85fd86e222d215ac21f01d60284048812b02fa4d9c08a846b029a02741f880bd0a9651cc268818720b60e1c0aa8be70bfa1b9c15a459b8a964ecc9c3859a916b152c45a886522f238d236ecaf10dba285a212c3d9084912961f68425811610942524a2b8d564752497c479184112ae25595f10a6a269a3e3c7c7125d05f618f817c853334548288ba4811302242528565160105f616e809d02d64cb413d812b02ea0a64554809d0a9605f45829473261e28aa582c6cf0dae1ac45b684cf25ee2c62515ce631ac23d7421b91788533060c4e1929504e6455c04e83f1217a09ec048818702fa0a6458282cb14552c16095809d270e2be61b891789457152c9878dd51cf2388c73b8d1513d310dca7142998532152c9878e44938702740b549bf97ee0e6473f49b198b20e6479c49758a4a50d249ecfb12836264245ac8b51279209610f8825017646e4a8391c7278607e2412d1c900ca29fc4ba8241104213b4292882508c125d68e4812b043e3efc3db826b22da52e245ac9c3137d2096095821f14fe57f22cdc59b1c691edea918fbe8e5702742a5470d8d461a6425246fb8f6e1caa2fecc57290a57d4761916e8b4b194c2a5442589220ed20e6d28f293211aa099c67908c104ae09581cd00ca087c09980a5079f0d5ca094381871e3b520e6c12b014a49fa0c6c9d11f4d04ae10f818d02560d9c0a589e9039a019406e80e5002e09ac139818306130c1492781f8856b209479941cd826a0732154c923250a24a214ccf3325ee443a149c6c90da249c489f41cda88204ae04e9335031a09cc0e6818d052611a4072809d190a04ac9d99446825706340e68c851dfa01941c080a102560a4c10f8f8508ca037445a90f901220a640fe880916090a6607280dd00ca087c04e820b14fe0aa495394231d9a4bdca3483ee8527060c0e64209a58e2fca0e6c18d014257040c68273070202740b582090526087c7f982dd084e4e1c16581cc85270634139809d07e208240be846902b642f416e938705960a4a104c46908ca06340508f85043e02742a58299246a082214cc09d08d2152c0b5817d061611940c680a107023e1410f83f104e60b7438682cb05321b3c1b286d704b627446d786b113ea091c7dc4299813a0fc485e80df04160ad44108299188e08f4a42800f09d614943c98307076a1bec4ba42b5841602741f890bd0a96109c15a85a50df60f3c9d5838907ae0f746d78a2b084a17f418489b0884b068c33a84248b4b0fc485e854b084e04fc21c8daf145626c41eb8b39075e538c2d249b195f23ccc1dd8213136236dc1428dfe95f33b946ea94e31c4528ae73b8c55048e372a15ac09d056922c67d292f4856b249ca3786f31b5e0ad4494470d813a152c0b58f792b620f5c1dd870c902f0e646a647938d6e41ec25f91868413455c1048b3085532a2415484eb2bd1016e02d86cd803a1e4a1c0c27b03190a4e2a5930f15f1063610f932d0526080405b80b9017604ac83e80e1236a063415e81f8831b02741498201265a063405c80b70256087c234854b20fa02f4232924d236a038405d81fb140e09d45aa8b05102e0b5422583810df61b349d99423229e22c47dc46cd9d9a1b321c0c54b097e494c9fb8a2b07012c1658b843b0225281e86282808d9b4e1c66b8e2885270634996821f013a1194877817b02e60a4c07886cd06ce29fc5038b0526920b92503ca0709991b3610f80f1052643bc232809d0d9a2c1630783f124362a2472b46cd843e0a4c99690ef031a0194afc817302f611a4232815b013a0b941808275102e3f3486e86cd14fe2f2435384cc8d9b)) (q (ReplayFast.packedGroup 6 0x1aba36ecc0517ee1a2c603467d8bee5082332c06507f5196e32f90768cab056c03646478baa03ec79a462d828651aa30fc06d01dd17f62a982628bef0194036459f969a47dc51045898c4a2daa0bec51502f90dce1e283728ac30eec790453f84422852297c6cb2c0913d67c680d4891f02749984425813a21aa209c00d081701b4032806a87e3196c1e5c5c30a950e7e8fe83f085eb2954332418da84a42120a2c2f504fe05140fa81fd04860b6c16e82d905960754557839f1482283c55681af03190e7e12d836506d224dc8bb8fb9048e09244fa438986d20be627a8936828b051417ac5bf02d50ade007806a848715f40b54145a1be0b7413f814483033dbc1f681fb03e60804a8d824282eb112ca1a415986c2259a0a2c2db02d617042dc857902b20c6418f818102ea051441083f3188e0f6c4839033141a1294246867925d505160ac831f06320b6c0b5857d06160b6413a82cb028a561415b891d11be250446342b788160adc46f8f52856f23747d88f3111ea218c1bb8abc828b0fcc8b381750302056c2bc85b90afa0c2c2b589071622109c2328439056e069c6cd941307da0e241bb93d90ba205144358929265e1f4c14cc7bb0831051614c8937028a0a7c55e895c828b21f44488537028a21fa14cc5612b520a6477280050c9e1cb43c5880d1eea4ab429b852f0bf10ade8b384cd21fa542461983ed06ee0adc48e8fb906663eba15bc2b7126e0bd44c08abd27e90ade2c495a913022af466b415985b605ac2e085b90af205642be82b70636193493483f3188e109416c8275059642f46a89493193e08842429584856f05ac0ac82b70b8216e42bc857d06424b8c17c84732666195450093d90cfa08e49df8016856f09d452141df930214dc7dc415985b605ac2bc85b90b8215f4185815906ae3354ac280b5093a0fcc0ef831b24d209d416583c315960adc23684b9098d0ade1e1863508c647a433e85d1056e21ac48e892b113e4c6c88b42b7816a366c15b8937073e0ddc0229413041a0f2c14f8afd1152257c0a191168797216c43e84d900b23e1a1cfc39f053e2bf402b88a912924acc398439f90b621f495980590e6221fa15bd5a9056e0f2caf042b797ce0ddc1eb82b700ae2fb215bd2b31b5213620efc3210a7e4b8c94587c3073d056616d816b0af216e42e0857d0b4e077c949831b0c9a49a416c827505960a5c1f9822102b211b4478862d27b217843c48a392ae224f20acc5790b7217042be844b2676118c15b93d915ea19f41ef83890826123c0ac41df86160fcc26784cd0442459c213853f0c6a193493481df243220cc242945307be1414105813b05b2167c49b85f715e60bd419945f79f724fd493d829f222e257a2cfc5610b3e3914ad58a608b3f335c49d8859077a2fa22c4d2e127ea56a229fc32108e64b8c25cc62d28a5106e4108c4712f211820dbc211013206da20ccc7312090bee4639265125502de05b80a506ae441a17ad20504aa09245e040b785f60b6405b82cb00ca0c84abb8ef305ea12e466142fb8142039c06f82d900ca0c84ae59473059609cc17a93271486466c47f810b11a902de0328321016e0b2c71e929516b6459c2d192611eaa2b7c20c841b070102de05d80e704e64a6c86982fb0da602da25ccfdd18ae4c9a24bcc57209102de05b901e88b32fd41ce8e78879f30a41ce8f1c83b71b24ac140f3843a076c09680f2872715cc6e382851c190c262d58c4e85eb019423942b588b24bf2117c68d170639ea10fce730d1639d20c5c803031611220fcc02d0e0105f61428031045d059e5c683c9180904aead784c8811340c429f4065811204c403281fd011204ac05291b082570d5c04440e18862357a04fc54b23464bec88986210f3d019604480e1013e03840bd80e100ca087c1e7808881c3038404480a501dd038607080a5011104169ae816681e746e40e140f18d961b4c35840e1811202749c5927281bb4ec471f40b98a3e0e4a05bc2f5046641a42f54089825605f404480b704b62bec55c824501c102de044817d043e041405b80bb202603cc2c48a0904e6321205bc0b9016e0374050817b00ca0414044817d043e03c415a865304f63f0c2c440f18256038205bc105025602e4032808902fa087c04e924b01e202dc07082b523464dd4ab48a1103f23fb43378b0a83f3132430f881c817302240be821f01de03cc05080b8820b02240be821f020a02ec80980f30b1205cc1358273017603cc1848c84820b125c0be8089013a152c08284b8817302e49b841058142087c7c2810501ba46d40c3826b03f2471a082c0a11f0a087c9eb9157030e1624a49810503f112e604e812b02fa12e40b9808908d620940e685fd1239166e9d98e2e8973125c050808902fa087c58280f2892f02240be812b043e11ac0a68b15104a492c0e68b27043e03c404e812b116a0c1c1b893b2860f4a746b493f6856b061c8d991c6830f4274a348e63049a3612044c17d0256056c04e82b50c6a119c0c3817b01ca022407084970ca60c1c5558ac9148215842818b7116f62a9c2108aba892f096c1b48ca105c21b7412290ea81c328ec48e4089813a0ad41f8818701c205cc233808914fe0e02044c09d056a0fc40c38173043e2c9c07084670112468c324865929e64dd42524089813a0ad41f8818702e6087c593812b01c2) (q (ReplayFast.packedGroup 6 0xfe46e0886a825f416417182db025a45ac2d085472915040617182df05b60f54220827500ce416416989cb046e45ac080812f276a09a4a68826703b613dc230851b2349118616d83d508820b8c16f82750d6e42dc9f4423788820b6c171905905be0b4c4e5812f26d2534403693b503b608dc03391a10272040c080836910420a44230853e88830b6c171905905be0b4c4e5812f26d2534403693b503b620fc11bd05905c609d481b8ded217a35fc6d1851d2595076e33582c703b61ac413a941c825f0b4c16f812f22d635bc8b0827504d208dc35b89bb09ee11040ed49cba03e2d74a2793769003409c40049799d8e094c1288c248edf174c3b749418afa418247fc60b0dea27ca10ec5bd09c222943108548811f01940bc8171271d017602e85f717a5017602e82d31bba023c6bd82e31c060b6c6f188ff046237fc04e8a9502be087247fc05d05a637741718e0305b6378c0478d7b013a2a541ce815f1bfe08769858df080bb33dc10e8de305ba380c04e88ff0036023c6bd802b0196093c1ce805d0e321e3c49ec43714a1087667b830b1281023e04e808f28c637fa047c08f1bd2087416f8cf6843b0e740478de905b20b846f18e0305a2058c1df8ddc811f00741a0893d18fa272c6f189d51bfe0e740478cf7035e25e2047c065152e0b8c1698e031bba18e42ea8feb28ca109c2158dfd1bf636fc9da8107280208740478a7c93ab0274a3149cb868202740b5828092f333dc0b1806509fa095ca88945d112e109c21b8dfb043a4a448ca81dd14ce380a49ec9d51c0625e416d8cf7086e24f24bcc9cb13aa380c13f8e010d16373c0528979003a01940658de32aba25041288df1125633dc536835529a243846ff49d585ba0b8c4a08cf6939725e403280a5281633dc4a0893d05ba10dc7014979884e09fc700893d19ee0f142228dfc927b09fc7008941127a0b2c6ee49419b9e01946f1825113a924f6280809d05ba380c34585d50bf620343c6881111ff4a5c6ff48fb8a96235683b80508f2700b41cc94c08ebb00dc20547538c4e282a153c267058e49820dac1b51d7a0a9c1e48c9a854f0a9c75580df01ce235473e8e2700ca01b460382510ea602740da8ebd15da0294139827b05ca1344aee892721f215cc01f879312551d4e6ca82a711aa39f41398e271bc24a6c81642a791aa39f4139827b1c4e378417282a71b2a35fc81642a7836a3af4139827b1d16235473e8e2705ca2bb47268753180e09441538283014e00343a590e120b241847dc475382de4152153c2e51c9a39f47138de104a245f475087610ea61d7415385a70b56518c75d41b5836a09fc64d41b591f609d446a827d1c4e0b940da806d00ca4164a5e8d7e836b389c46a8e7d04fa3a2c172827501222bb460380cf04a221ac0329295256e0ce407988c71f7206d42bd80ed1d6e56443cf86210fb123ee13a88d51cfa027413e8e2711f6301c0678251084923ee15b806d297a3cb458b82f891ab23544e188d5028a3aaa46ac8d519360f2475e48f588fe48ea46acaaf180e235475d827311ea529474c48f59bc2389c1cc865f20ee152c6ca8fb3048e23c614288fa91ab389c75e85ab155e301c12a82db05b23a2c57683c507763aac75b8ea12382020caa382730676235405381c7039e49a4ae5820b2a8211fc2608d2b1241235604e80b7014a410c9cb408b81163e7243ed03b01711ad632984430d6a1842431cc99165e31ba42ccb670026148a426c66d220504a605281288b4b1d443be43d587aa13142d243d586ba06e409f804507a9169602281b907ab477c23a41b984fe15f40dc948905c621320dcc57d008a05ac2bd84c52ab61a9c66440f181e2531a093c51b286903ae0dc92c480d7049c8a04045808a09fc03585a501d5019e364806681d701141ae80f1014a01ac07583d520b2518c14b43d5808a3f84052806b2346072e1fd8fe31fdd03ae1398045808a0d7426293e6808b01ac1ae80eb03ba080c02285f7013e072c078854b0dea518c82286d10ce201bc15b949b25ae4942022c35d01d602d46cd806b008a086c81f905f232a197ca5a8544808b01ac9858044840707f4868404586ba03ac05a927700d6080c9ea80450a8a1464a28404586ba49dc10193d5016a366c0ee806b28c60114a0981f5013e411436891a4840701ac1ae820320ce1474305925504860b92101c35d03ba02d46cd806b008a504c0fa81cb05ca080c5cd85448407197c17241cb8d461a6430589fa81d701ac1ae82e3025a04c442681cb040603c42a389d30a96146c1ea846d0b12462407583fb18ba281a101c13100d6151c4e9854b2616027c31183d504064692426c35d1fbe3ddc5ae82751f3e01b493983fb20b2321a35ac6a30d32272c86045e7ab22090402843f38a3250d2035c09d00d60fcc2be835d0bcd01ae426857d013a19fc0d385970d6a131442c81fb03e6081c06380c5211201ac8aa805107be0f6c16e82cb05f2218c1dd937d13c1218e72e8e1b165e343242cc35d109a165c35a88590afa1bdc7f485492962146c1f68b1b1fc60a0242cc57d2c111076319841d2ba11ad62cb857d0dee3fa41ae86b529123fd471d851b20120fb2426c2e30afa0d744e0812505b604c4419c09d20ee209603780508f8705ec03647b78776347a3c4c0e512611cc6950884c8e030404a3946af9ff2) (ReplayFast.packedGroup 6 0x4f1438d850b0fce1fb41e687dd0dfe1e341d891d906ea11fc2008d6c8e730f5c1cf464b8106167453482731aca170c39c851b07ae290c2a487c90c96014239cc083013a196c6bc859d177235942e191c104e634645348d5507320f146b99547114a152449b892d250d196e68c87390b3a2ee4123825504a233ac6bb865b1a791ce631487390b3a2ee468c80cf04ea33ac68c809d1a063ecc52e47398b3a2ee468c80cf013a21b413a8a430732355238dc4fd04aa48ac7cc93c48dbb020c8be834d1f0a3f52359c3d7280e21f22cec6b31a3216746bb81d7072e355235cccbb08151ace68c868980da019449b806d00ca52f415b86888b3b16746b24689a57237b2314c27f18e116762ce85b58bee1994037459d8bee52f42fb82b7257216fc6bc8d190bee01bc55a82f907760f241e284691ab631c46b994b120da029a2c2c3d72429148e2ad847f240e4fc400985230d4e1704537422f8b7e08ba2a1c4b111d912e625c903a88f34d542a18a2d24350d3603491e7006600d47ea43298452096c8f2803b007e3f52182c62108e50c0e314930485db29042168aba85133efc17f928e845f027473082890cbe41dc6dd822f21be30fc2db85bd07823c9c1cc886d1e0e09e4702829711e10a2604e85790b6e45547308b59043a198c17690771b7608bc1448b3f10650a266dd8e6116ae21ac495821909b21bb43e789051252186c3f082891e8a23e2176cb590af24fac176827d0b6e16f465482750f8645ec02842ed8b6e2d642de857927d617847a8880b1d4a194c7ac863505ce11e2117c245048e3b7c86f8c3e843f177415a420984020c1480b41339f1604ca0b7cdf307322f62097cd83045e087a080c3c51cb503767218e21064a374a057c59d1099013e0b7827304fe09ec171822d05b60b4c02780af01fe037410481011bca0d34097420981ba09ec13982db05a6013c07f80af045a01b47148be305da24ea06ec27b04e60b6c169804f01fe02bc116806d05c605bc13f80dd025e08241768fb9122e2f844c48bcc85db09ec13f82e3045a0b6c169804f015e4d8c0338943088a4da2104c0ff015e0b9c70b8e471c92175427f82ed084e08242fd9363100e513407a94c31c810bb60369563027253449a291b320ce06f2104ce491c8e13fc70b85d5084e17ec40380f529863904a2686b8825f04047a540dd84f609cc16d82d3009e03fc057822d05c605bc13f80dd0c4e250c9b4812f20b246649ba948a825f19fc222820881bb19fc13d827305b60b4c02780ff015e08b4036816f1b4204bc06e8de51f722d1448b8bf081bb05bc16d82d3009e04bc13d8273045a01b4171827f01ba06f48ba9058825f419ca8a830281ff3e94827828c815f028c7268ed6809f0b4c16d822d00da0b8c0b7827304fe09ec35980ff025e040482c8f83104242f40618de51e960d340278c2904a221ac02a8dec809f3e0c05782eb0baa013c6118f1704a215cc493404fa0d61a24613825110d6013c02a946485d73a243448e84815f41ac08a849d289a02bc36e8e83137e3c0a057d06b1f064f842da886b124e247c3758585015e241448988c706c20bac17686670fca0ca439c45b584a20c34497434d8b6a46bc76040ff84fe0b8c13d8273045a0b6c16986b301fe4d8c2228ef081ff01b407f90011c522f8c71c8dcd1c6e3854a7184270272040c5aa893a81ff01b407f8a8311620cec0078c3d1ff21f6485081bc81ff08248d7944d23e60d3407f844512d50d361a6868b18e9082610484271de1082603682090e8e2e0c49d8e468d7301b4053917d26d2210c2138fb9122e0822359c2db045a0b8c0b7827f04f6074472681371fbe04bc35985b512d612dc10f8e428d67400471b83c51c650d362158e6c845b098c098808e837b2f947148e451c92095c31c892881872a0c061880082df0b6c0de826302de014435c808e837b06f416d806d1c9a01420dec2db05a609cc13f82e3037a56d48be86f900da515484d805122f61acc8cc9182837b01b413d82db05a609cc13f8091022a029c66c917d23ca1d2c03e807f00a242fcaae823b21c251640ed8fbf27fa41842e383ed0dce4e9c1a689cd11be13743e887d50e6e1c841168fb9037a231a116c22d015e453412892ec869b01b41a695d5115623ca38bc26302dd1ace7d0894284c7098c0e886b306b23f5a359c263088a098c0e882e30d9e09fc09546b1888a04e2131c26304e6024440482e304b61b5c1b286cf06d20b6c16f86b30d622aac5848af115222b343468285064a2542358c27304b60d941b386b115922a9c5468aad05d20c9434689648d6309cc12d83670e2e0ba43588285154a2a4c34689728e2f2b7454746b186ce0da4258894a84c709cc54e8abf05b62b7458140038fce1fb43a8871704c6000c02f466b84b60d9c55385eb85d224122dac7591d963b143448ec88acb10e423a453fa6c2177483a40f3a20e4a5495b80f288c3140c2fd444180e6007c07d81af16e61c6a11bc8ad0626261a0edc2bf0c5506462b292cf0b6a514c0c59590825f076c82c82e31afe0994133827302020b6c169945b06063e0c03682df022a064409693f322d64c7c00b86d90da617ac11b8493025e519a11bc9c90ed22d0c98d419180da37940c841dba0b20b8c6bf826504e6040416d82d328b60c0c8b3806d05be1f640978de503fe)))) (q (q (ReplayFast.packedGroup 6 0x10042ea823f014a0e241f186a919da338468583250a2a0f42354c4c7138241621c4cfd5071229022d9c27307e60bdc16e82db0802169467c94e3107635721f9c2dd05b6100417b85d5044e0b64139821f0742169434584ff061616cc24e83f329c617ec51f880701ea1ec40858cfb2512530c7e091cd08ee439c7fe8fe30f8a0f5c2a6876d19ea1f7428a91aa87e70b6c16e82d90b4a087c13982f70b66100421583f3147e042c67d43f385ba0b6c200842b01060b642d2821f04e60bdc2d9954723821754113868b09fe154c19283f323c211fc2788ffd2a82483c21183d107ae3e2c8b1810f0416096c28a8a4e87e70b7416d84010b4a1a2c27f8d1114b21ce49348d4f07e602cc28585ab1f890fce1f992428b671004345856b0d6e157c51c88d9086233f419283711319157ea7185b285ef0b6c16582f7078a349217bc2db05ba0b2c10f8d210d5234148e0827319de154c1128a450106551c17b810b1a450bde16582db148a0b7420085a50d1613fc2e9944b05ee201c2d385ab0fba349c282855f0c8a519c27b46a9948a100469584310216349210fc4270b4a0b7416d840104e6087c38094e30d5228fc67f85a70abe1ac467c470185b60b2c16e84010b4a109c139821f0d1633bc69385530e0252fc3f887f50dfe1fe4271863505b60b2ca528aaf1a3a15245d38399005a480a380ca450b4e157c69086b19fc64704a7586450a95087e1658273084e169416e82db08021ac410f8d048d630b2c139842705ba0b6c20085a50b561aa46778553297e1fdc3c68aaf10222e9a354c4270d1613fc2ea94e30bf60bdc403854d0f623f8c23b8fc119f611fc2d9c3c519f9169616e82db08020b6416585a5155e0eec6a085b30d52351a17bc4ff05ee17ea354cbab1a36175411386a90aa609cc67946a99a8613fc68482550b561ce469f850b22be051a2d9c5a505b20b6c1dd8d41078a35146a180832a8e29348e086450a920fc445245a585b20b6c2cdc3c918c515d62fd909710210f4611384e90e8a1fe407b8fd108c10db637785b2860f0c6c42a429d87a209d4a31827f02d60a7433c8aab06d90a7614e829507ea0c1a1e8c5f704ea518c13f929b294605ac33c836d813e2c1a1a6d4390b350ad627690af0481087ea718cec8273003c2054103820604e20e9c0fb0baa498a017c3bb005d047680d85a50689044626284c327a9017607d85d507a100be2b5802f0b9a3312017c02f1e7e0f147a3805d034e01940ad82731bfe04447a6844304e637fc2a986b11aae008c280856b073e0fec2d3859703a63d0c21680fd023a1ca43f985750cfe4ff491841d388861774a7d85c68223074c78081a70d62355c0118501169210dc34594e313ee3a747a1839f022217a421c8c33056901761e28f471e7e00bc032821e805f3cfc1e28f47005e017410fc56b014e01fc1cf87a307f5050e16e82cb1e9a27a474e405d878a3d1c0178f3f0d62355c5a4805d1e9a0d3461b82dd1db6058c72c8251113d01761e28f471e7e074c78081a7005e1ac46ab80230a0202445a48b47086e1a2c4fb8b2f1e863a7421c81110bd2108c21082b521b611540548895117e3c8c10a84d906da0e643e7815d1efe03e4385402f9e7e0f147a386b11aae039c06f805d014a00ba02ecb49084e10dc2168f4d1e86177410f8b4a805f3cfc0728c37078a3d1c3588d57169215ac3808399073e3c8c1ee87db1e9a1f9421c8f430ba600bc02e86f50d5211cc780844d16c65354203402f9e8e15ac5a487e508723d0c3ed8f4d005e017626684771d621ec44038b6304f63c02017cf4d0ad600bc13d8066805f19fc07e80231e8e14045a48b470d3e1124780866316c64e9c4fb8807101a203c0d487b10e5a3ac44eb81211fce11340a187cb21b21cfc6db8273005e01723f2c7db099e132423a922d0dea1a7ca4847db888631b43518699245a1122380cd5701963cfc0728c371cb2140401183750f1e1c643ed8edb0f161fe438047db82c65322380c0e5169215ac16e82d9016e3d3478086350d16138a358cb4903a21f6c358810382061c0466c47db83a22d2404742b5839e0ad47ea47c980ca41620a3c4fd278901ae0a3806a80c30304030419b83362d523b4c10d12351a9612084ed21ea08ea131c1c904c628f219fd3a700ca0cfa34dc6a50d351d667d28d50860713b418147478a364a8a160d151058119ee0d1867b27b90a3e3e7875b0fb60d8c39f828f0276451233cc937013a4e1a079c0a501e5196e7ed90f112f5192e438890b127e03449684211841e084442d43058cf20c12314c06500da4e8230fc0650c3d1676378899889f3459c293917e8217478423f84f12a82108c8b1810a880335940fcc1f91af2100453483c907760f146388d5b1ae6470404192012a8e2ee439c8d5509f235dc508854a89f307e46bc84011a32134e00e85ab14da443438d44039fea134a0fcc40102d618a40fc840114d20ef41e38d5b1ae629bc2ad869d0d4e22948ce41f98b3a2ee468c8d3d04a200746bb839d04fe09d46388d03019e0894039925b1aca33ac1de83c71ab635ccaa28d55005a4c640fc9257089a03dc20184270c6235b2200c65b1af210041e48c708803196c6bc84010776356a200c65b1af2192c2e482731a06154c11280831aee13e42ce8bb91a3209542d3801d073a0f146b987391aaa) (q (ReplayFast.packedGroup 6 0x1cbc3c587f90a9e3abc37f839d003610e4354859101ee40e42e8942901c218d433f846f099e056c96645919efe418c0d3815b02561974237454f803603f42048fbb289611dc93a452d85960b740da852d0d16001c2a78aaf028a006416d859118062b8c00d86fb0c6a02dc38083c9192d1c0657181b50d1613fc0178083014e069c2fc89f71d591bee84c83991d2a1b6e39c802e8b230b2c16e81b50a5a1a2c003854f155e051400c82db0b22277c0b386c5016e18d484c839707762fe439c8bfa8d8b008c4ef81b50d1613fc1dd8bfb0106029c0d385f913ee2ffa2fcc4390215164629682cb05ba06d400c843700360e7427f83750f0e1c0c345857509ca474c2e980071c3e10e44c8452d85960b740da8aaf028a006416c8e891d0e2fdc1ce86c50bf21644296891c8b2310dc1ce801b1d1213fc2c883748bf310dc1ce801b09fe0dd43c587f90bf213942b98a608d8b006455782cb05b22fdc00d82dd036a051474484ff1d0e10dc2ba839d06ea13942c8c7870e06474c70b40078596051416c80071d120f14742400785960b740da8145000e1a343458eb4800f0b2c00c8145155e0b740da859105b62e1c27d801b0d8a10dc75a81b3078e0e241ce837510c6139c2728f7f0f0a1e1c1398009000e1d443818e251bbe095413091f924ad1b161e2801b09f610dc2ba839d06ea13943c3870323a638822c8ceb3078a3ae22a7c2cb0a9e051475483c51d49153e00c82cb05ba06d45578591127a1e143d881452a32153c2e9945d2852056c31a92dd13ad16462c88ea68a9f0b2c2a784391d45153e16582dd036a006421b8aaf028a17247548ea70a9e16461ce8bfc8a9f26f42d58e1c8a0f10e4318801329b102c652583bf041e03d493e818924ce175407d8227086e008c058832d0aa61f7414584230a0e4b22145c02700ee1bf2058c61b06c2050407d822700461de43bd87770eda20540f686c5161e4c0405885070b52153c14585908d6306248df873b0e1e209c5b9802703d91aa6226845523b23a5a326c0f524f918f6192807b0bf9063621b818c8b673a240d78c988b4b3c547b4868b1ecd125e07e86fa884754a440d930087e70fcc991892887e70a7c4ae878112910f464af892b053e224a1e0c8c710c223a43c088d6868f064c246952f1ef9077e0d7801f01f6175419292470245063628180fb0baa48920b5cc2914962fda0a2c16b138605120b5c27f0c3e09d40c6801905b20b2c16e816b034e437c5fe8c45183e2f541928783201e49f20b5c2cb05b2063413f827502d600640ef86d30b320cec557861f17fa2fac60f8b9717aa0c940d7885f11a20a7c46241df85960b640c6827f04ea090c0b58019224a0d1c8ac833b155e310460f81df19ad0d1e892854920ee2abc0cd8bc3052e2ff45f58c1f172e2f5414283252679080e66b867917c9063600c82d905960b7416d8047068e09fc13a816b048615e405a9107028a063452195510782165c10143c19b3642fc24b82031b4e426a101cd9b217e07740d3801b224a0f0419085bd02b646c49198427000a1ca438e82030cf24212101c047262e50e49049328831b011c88381450786366c85f80b5040607740c6867916624bec2de821d0cbe54b41f586d1159641dc36d940729d2044c9468320868f0b6413a804705960d1c0b58243013a05141f9865f294a15247d683d10337066c61e43f3813a011c16c82cb22b250ac19d83d19f72015c9fa434782d602740a282d904ea09fc02382cb04860d1c66b8dc111090d1e3ac80c30cf22b12070c7071ee9006616c801901c209d40cf82db05960c7c036816b013a05141a340e185ba0b6c20080e1059634a42ea8019063e01b45db819f1aea299416c8d490c6a4c0c1c494571ae2109c215864d0cba35ac1e883f31ab218f48f043f39aea3524694827308450f466ba8bb71a2e09545328c6f019e0fcc667847f27e221621c4c4fb07a1006600c82db155e03841c48bb7033e35d416c8d49059634a416e930304e6345c6808255064a108c6ac855f8eb22452211cd01064a100427d85d515a6142c2868d53148633a200cc2dd05b61004070819f071235d427d8aaf176e299463780191a2e095406783f3016e4c0c66787391aa600b43c98fc70e22169c37f91ff07ed0fce2e480ef1ac621d21e8c68d086215d21c4c9c3155e067c16d82d9059605140b58275068f35848ac833b19f2350c7f28d0f1a422ebc19282f784aa24520cfc0e105b6067c5578bb7294a354c1cc865f0a9641dc674809d1a2e091c43680cf18de09cc6808fb311e1067e16d94a50cbe2abc0b585bf033e41dc6878275043f3ecc33c419f902e2eba070c3c905b60b2c0708c5f05ee0b7420085a50d160e2462d855329c60c9410f83c5084e067c3be8c6b068e11fc936438985b60b2c0708c5f07120bdc16e84010b4a1a2c91d83d1033e10c423f8c6a87a311dc20084ff0bf6201c3d88fc118d211fc1e28c6a8713038416e82db08020b2c2ea83c918bd0bde07082db0ad63192070c0e105ba0b6c20085a5059609cc3db82f70aa60c94345821f0efa0d1217bc3bb19ed087e3a880f50baa2bfa070c2dd05b610042d2827305ee0fcc10f80e10abd087e10f85b308fe132417b82d904e60b7416d84010b4a1a2c27f856b010611fcaa191e109e2108c007920f1f163ff4275854d2a8e) (ReplayFast.packedGroup 6 0x529477c401f886e175400d80fb044e292c1df893d285203840b087850dd203d4145926724fa0624211400b85b2006400385d5016200240b3800b023252940d3801f0cbe13fc00d80fb044e05ac83b854b0a0a369404e81f6803f32b41cc801e83ef09cc05380710106256c7c7416ba48602c20b3c0b102ce002c0d380070baa0064004801b01f6051416c82dd05b6089432f908101ea499c173801b01f6089c0fb872b02d508963928807024210d421388cb07e204aa0fbd579195905ae05391e500e2529c6d286fc82cf02c4005816b000e2abc00c82d902cd05ae16c8009000e2abc00c8119294a3eb400f4167a94a3eb41df40b1803210dc003801900122abc16c80b102ce007c1ce86da82cf50ac00f40b19ef2007e27f85d50036038449e94290d0a1a043c280b10f0d002e00582590aa6007a02ec3d71fe1007e27f80070baa00640048227028a0b6416582dd086e1e0c52587250e5a0e741cc87dd101a14148e586350a9200bc77b87391c0d002e00385d50032002400d830b086e42cc1b084ff0baa006c1138437165e1e0c52590b30d0a1a04392864f0e5a0e742b780f509d2203493e861d23964884320851110261dac3ba82f280132abc16c805d0012002c1e482731721002e02e82d900122abc5e7855305ba30a400c8007078a308c0a2850313ca0b2c16d83c90776307c5c88c1d2382020caa3800b184249a400f80b7014d007e61484370baa279411381a7039e071c0b587830e4a1ec43ee91cd0a0a11341be94951835002e557800905b201741e28c2313ca17e2004c05d0032001c07d8aaf028a0b2c16e82db0616059c00489ff18022f7c011855300160eec61d83c9188a2e8400f81230e4a1d4407a8aff0bf2433200fc3c9003e2e82005c00900160eec61d400b835e2e8460081a70016007e213801f1761002e600800b036b11fc21c84c880172f7c19289fd01f6433462682b90ece1ed400591cc8013175427f868b004610dc1e28077165e538c00481d308c2069c0d68bd913b22e2440380f50f6249f41dd8323064e2f4c5ea8083014e027406f80e7036a2f5c7e091cd03ee3f9a0dac083114647843f191a31671059e02e8019000e2abc0a282d905ba0b6c0b38c010d162cbc1398bb282cf017455782dd02ce09cc1e48ba082cf01740038aaf028a0b7416d85d509fe1a2c0b388070bf62ec447a827312ed059e02e8aaf00321ec413983c907762e5491d88f508ee3ac45cc405d800e2abc0a2801905b20b7462c8c2700ba2f740b38b2f0f061a343928c510f6209cc4bb923b11ea11dc7588c4a80bb0b740a28aaf18b2006421b8503000e27e416c8c2705b60c940ef927d173e1d9c07a872d100e1e0c8e581a70c6a017461c8083014e02dc6214167835e09cc5cf4077804610dc070405b88fe132200fc9ff077631140858c3a801703ec15c87630eaa1d9c396855314a617f409081232ac201dc107873c8013007c0d78646800f2abc165800913be0b740a282d917ee002c003801902ce2e1c1dd8bfd0d8a2fec04e80a12382152caa3864480130b2c16e81b5003210dc00482cb05b2001c005822500b6529432f854b0a9241dc2d38505055209846c983bb0056091c7468b7f15de376a130c399001108960038aaf05b20b2ca5289be80b7002402a8057000e0b2c16e82d9028a002c13083f1036a1a2c112805b0a360aa61cc8e1884c30e64a528e8e844b002402a8057000e14ac44f80d100ae032c185831f0632192c23282a880b715244dd831f114d002600c82cb05ba06d4005800705b20c2c004805b294a2b3c21b801b09fe0dd43c286ff0a5639fc016837f23ae163427285132852488c070405b80320b2c16e81b5086e006c00584ff06ea1e143d8800913ae1bfc003868b2132038431a84e709ca016c8eb8e910792324c15883bb078a169c7468e932a2a478202dd4a5000d002600394a505960b740da80190036002c004868b05960b740da8019086e038427390990c6a002c003854b0b4e0ac2004c009034e113416582dd036a006421b801b001613fc1ba878b0ff21e143d8814505b239fc02d8e8301fa1024a2584770cfe1334175405b834e0b2c00582d9044a001c32f802d05b20b2c56882dd036a006421b801b001613fc1ba87850dfe3a042a583f10a9202744529203078a0eec66c93af1d35002600c801b0016001c29582cb05ba06d4185805b05960b740da8019086e002c27f8f7f0012006c1ba87850ea2001c16c865f044a09cc6ec8e170aa6098414290771b2108961e48c9080b713fc21b951106ea1e3c3978fbb0d1642640708619234e139c3dc88132a160ac2005c0070a560b2c16e81b5155e051400c82d906163a246028ae7003652949b78e970a0610dc1ba802d0f0a1bfc02d8383089a002a02dc43709ca144c287942901c21ba4341922080170514165801905ba06d400382d91d122abc602801b294a4dbc74b802d06923ad421b850306ea1e3c38c87850dfe1d4432f854f034e16cc1398ddf1c4a08942a2800b01ee03f408b8eaf00b6482c21c829f0c6214b22a2c07100f6029c74f809d240615122a7c4370036140c1ba878f0e5e3eeca888eaf02b610e42374349886e140c1ba878f0efe1a340d983488a5b1d8474f400785960b74557814500320b64003852d1d7230140da84fb086e20443c287b10f1e))) (q (ReplayFast.packedGroup 6 0x2de431a80a7016e3d6a03dc04b000e000c2ea800b0012051400c832504e6383c1ce80490686292a02dc003003210dc00580090036001c07d8227028a016c03c802b00f603d4933927d05ce0c941398df7104235f203dc43700361c943c28121009a24f203cc0fb044e1bf43828725100e1d940c6405b805a0e64480404b800e000c005801900122abc0a282dd2a32012c02d81af01f610dc7bf81df17b60e748ae85cd23c6383a02dc5d5003603ec66d8437073a0e247bf8375009206b43c286870e761932025c00b00061a2c0038aaf0032012c99b868b0baa01dc5c986db262d012e00580030d16001c2ea8009003201261ce8076803f1154283400380160064004800701f6051416e8003003e01240258f6d19be06bca8c8845073a3dfc1e38427085a3dac02d8f648097051416e8003003e337c16c82cb02c22112024c003028a0b7400f82d905b6077400c800b19be06bc004800701f601247b69519073a3dfc2168f651ebe48e466f88450e7223d479c8e13005a1102024c14505ba007c16c82db1b360b2ca5295210cbe152c1cf90772aee16ec57783ec803f000c0058009000e2abc0a282d905960b74066801f016209cc70983c3064a39ec02494a51362012c44140499eda0e7417b401f819a01e4001814505ba007c5c0800b0032002400d800701f6089c16c82cb063e197c7b69519073a3dfc213842d08663d947b5810b020a3d3c1398e13064a01ec052901b1cf61d5c12a8709113a012443440cd80f2007c16e81450006002c00482d9059609cc066809d01be02c473d865f1e663db41aa880104aa3ee2066c00b000e0b74001814504e6384c19280791702002416c82cb014e01fc03e8a0d0e962012058c01f05ba05140018b81155e0b6c05b40798006051416e8b810032001c004801f001606cc7b581a704e6384c19280b105960b6403c84cf12fe10b47b2810b1e9e19fc08e40b1803603ec21384391eca175c15c87670e5a1ed43c68121080e20440ad844d2a1a3db203cd4f520f6133200fc2dd028a3d7c001c0030032001c07d82dd05b614041e28e7500f2007c0588f7f084e417456483bb079239740858c8e8163000c55782dd08b2529457b401f80060b7400f800b0032069c0d78c8f014e020c1dd8e5c80f3000c16e8e66803f007c16e80030776397439c8e66803f0b7400f8aaf028a5464001800b000e0b647298ac91cf20f142858e7500f209cc6eb80f3064a154c1dd8aeb1cba06d473740798792323a00fc09d252d000e00f865f0e56007c32f94a50a56000c0058009155e051416c82dd061601e483b80b1048e0e646d940b190ee18fc40c87d7016212741bd40b18d6e3bb40c24079800621b416e8009003e197c2a5824704b601e42e190770a92146445283c507920eec6e48c7b1b7212146f54079803e197c55782dd20ee1b8a00fc01f00120e7416e801f155e302c36d83ae803f007c00180190012001c07d814505ba0b6ca8c827300f202c406682550b5603462128874819b00bc1e280831ed23d7405381a70bf23d8c7bf40b185ba0024001801f04e601e4557814505b6027405080b1005e0f147b48f5d2a8e02dc8e09268816309542d5893280f3096c5be925b1549007e0018009028a006416c82dd0502007ca9091e31089007e00d83c919ba29b465f400380160024003814500320b74067801f19a6140403c8cdd0b560e744228739197e000c38d951f18fd01e60a282d905960b7432f9077108a2bbcabb401f801600240038aaf05b20b2c16e8273003e529432f807900ae15240cd921f073237e203cc01f0cbe09cc2a59077043d012e32f8aaf05b20b2c2a590770a923ecc0cd894f053e245200fc0cb0032001c07d814505ba0b6ca8c801f16fa3d7402583bb1e9a020c05381a71efe109c59a810b1ec5012e16e82731c22002c00c80090036001c07d8227155e012c1d7873900f2050a00fc009073a007a03cc63d00f6456a00fc00904aa051416e951904e6002c003801905b20b2c00f8325000619e46d1807907763c9203cc2730abd007e704839f217a19e2001c553064a16ac12a80cd01a2006c01689e70fce000c3a886ff00f2057431e825f24560d8c14387ae8017002c16c82dd155e007c1e781451e3e14045928019000e03ec16d83c9078a0eec7868cb71e323c1404191c12a8e49a405b80a7034e17e46a58f7e803f0b6416e800b0162007c72440b185ba0b640058aaf294a410200fc2d9028a0b740058f1f0032002400d800701f6089c16d801f02b6529432f8efb005a02c43c286fd00e23c3432f8f1f164a0fc42a483c50776229478c95471e0902c62808375078a352c2b288ca803f0b640a282dd00163c7c28080190012006c00380fb05b6418c21384331196529432f8efb003e1c54327811b034e02c4786401fa416091c83b8dac8017002c1e4801e82c3024432f907715de0a02058c3cb0255007e0058009000e2abc0a2801905b2007c52580b12b61007e04883c72c02175407d8227034e025438f801f0e7219fc77c839900ed007e78b801b0e7236f42668ef91e2211dc01687b31d61002e16c814500162c7c00385d50032002400d80fb155e140c21b801f1e3656c42ba881114960efca1486e90f0a05840ae80f524fa12f4358401f85b205140058cb50012001c00c852b04e637bc00f80b18732) (q (ReplayFast.packedGroup 6 0x574128814682bb05740a382570496362a0aecbbb17e209340a3c00309250516010892d04ba003c3d682d106a2562208ec3731e820ee47ab410580060b92078c9d3200e416204fc59722fe46da018c145175600c408e94bc806334240a28bab19ca05746a380f1013e35242d58249072e00c40828147050a1f9c67986ff0fd20eec1e6816082bb05145d58aaf02b905867d48d4082bb33946848d2d048a088c0a28bab013e3524280867d1a7e14540ae828328b649143a4816109ee17443ef85530aa233ccabd8d4082c3145c35c415d804205145d5806d19ca34246968245023a41646a185c302ba102c59488a500663e4419a890505d2346a0aec021028a2eac03685bb0816152459480331f224b9c20a41458006027c08e80471a1205146a483c918c60f146a283bb1a82350c8e080210106029c0e381cf04e6050c1948017247a11fc0ae9059292646f48d0415d9f3e42f410083b3022613ac15e8240828b3424023811d013e35241e283bb079235146a08d4318c6020c8e08273014e01140e781c7033e050c026832922f64584aa182c723660af4260861105c9050e879813980a24162091d0f30cf10476065809f1a92048c6a38d090b5617dc5d582550239048e04f8d490b361cac010809f1a92350c05083c5077635146a091c12a8e284208ecbd11a7e350c04f8d4907761ce46a040f183ae34fa04fc0f11756048c04f8d45078e318c9008d42813f027c6a1811d0d56050c09c93db10ad050e010811d048628ac3558d4705ca15ec353869d024634243cf92e32076200c8b986331a7e14941cb8eeb0cf104e61ec839e824715f408ec0f11756342408e8d45078e0ee46318d411a8609e42ad85852382039484a95311a7e351c1cb8678823b09fc010809f1a8e03c45d58d0910ae156c5378d430b4e02742dc85c104ea52f46798ce504920a140828d3f00721aca082d2f3028d027e01080f1175617dc13f867d013e4bec55a82b710ae16fc62e923e81e7059486940f19a1209d413f88571a861ce41cf8d3f217a0e6433c40df8afa03c2066c5970e8e0f92061c9ab0ae6269a058c2650185024e731850b1c95022624783fa80f718e4200407182c606c4002402180e2008412d800315562024049402180f6096c038800315560934295808913a2008456482d50cd5022612d807100062aac044802115920b54049c07b049a19aa010c02100e2000c555807b09fa096c1188a5b154e1fb453a82d30f1a0bb41ba408980f614ac038867d15ad01c60018071011201ec29586e10d9e0da413f85c720b101c60448091101201ec04e827f04b609241b38927120a16ac0384089800602242fb8003011201ec12d82490a560d9437086cf03ea07f41b4905903ae171c2be827d0d120e5c17c8b0d23163ee2044c25b04520da402894a320b101ee1b2836900f62b0c0448a2f077a2d248fd8a9f000628ca044c07b1586037c12d836506d202441398809153e2b8c14280f280f7037c12d836506ce01ec044809104e620245468aa700060c9455582e912c5022603d88fd01120abc55c407b80f60d941b480cd0126219c2cf40938006024c066808906d202c482c4093819a202404940cd81be096c1b28369012209cc4048003019a0a1456e8acd01e70c944a640df80f6096c1b38369155a037c048827310122a4c5688003050a2bc412282e911ed037e03d8b1d0112286c1e48b21055e2c4a049c0031426024c50b40cd80062a3c0498a9081630244044825b04521b8410380510b7e075c55a8b3d07d648fa03dc07b04f602c4049827d05a2284c1e48ae88163000c13e89ae8127096c1b382450bd501ee03d809304f6283a049c09111fa2ae42df83c7077a2afc55986ad14dd02262fb94a280f701ec048827d2b3101ee13d8a2e80f310dc36a40778056007427e850d073a0222038c25b23b62ba202dc09d104901368f890888097110c39c839f07ba0f7c026954b08d611b486c804b0ca6194432b866500a22a247c884ed0dae171c3558139255d01361cf83dd0e72110c22a845b070a012c02692ab00b628a434c849b098d016e22186d7286e48c2026c4430e7211541cf83dd08b6012c82583df00ca0fec7cb86d723da48c4355867d00a252948cf404b8e1a48ca024c6990d46359a00cc51d2271002e83a85990c565862004c63904ae48a2003c16313d5000e024800300160064004801b000e051416c82dd0a0610dc0389297013a012c59781d3036606b40d4805500b20134438887900f21adc25f9609138221cc43b866307521bc423e404b8092006400380090036002c0018071252e027421b80fb00961d9c396812100aa0164435404b8016000c3438683028a01240258019000e002400d8071252e169c1cc84370a0614ac2ea80fb044e0c2c933927d064a0d0c09187290c9e1cb43af880d239618d483b85490a0a146c2748df71b6209cc02d80791ca232f42c58093055501c621b8503244d016e1b0929e809700640038009000613fc005868b0092175400d843708c2074c403815b01ea499c173865f0641012600380030baa002c00c800900b61a2c024800b0006016c345804b000e17545578019086e01dca71802f04e62ce439c932880b7012c0018009000e2abc0a2801905ba0b6ca8c843700b601c403d927d0ece03d4396878d100e1e0c40891cb034e) (ReplayFast.packedGroup 6 0x2a02101c0030122080a0fbc1f71f122152101c09d13a6468ca31824d1db207da0dec0e901fe029413f827b00ca027400186f5216e182ca489463143206f20d0d249099a19c40d040e9804a03fc2fb80a5014209cc13f827b00ca02749b28203200203a433a824d1e6612f4107821f124e0e4c47c421f84a209145e2420f813a3ccc25e92490bee20848149485047a13ac7f184f3041e09441298c4e841f23e448f87a9124903a62fb809100ca027400180e905c6083c10f90d328c6522a10fd0011e6640a40ee84bd0b4a1e845428f16841f4a6c0fb40e980ca400404e820f020a1834300896b049a12dc0748f60841f000c16a8a7106022f2a101c0030c4e3e248d992bf2202250c11982d31ec24bdc074c0e91f724e5c12881fd0ae6314206ec1630061009607f85f7014a028413f827b00060274065820f01ba189c7c491b3257e44044a180250466010c16a946317ce087c2679519084e335c10184051c89087e66b85431c85037610780ff0bee0294139827f04f60194800821f044a04bc17182d50c1a25ac25b941b17de344c73880dd11b2058c12b889c844b17dc032908728722f9cad58a430e72051c87e8fb8843f019413d827f01fe083c80082250142087a112c653025d087e04e85470a3600842fb8065013a4dd48438a11284a551c229420f81fe028413f827b000603b485b81a126ca4954aa3851b09e60e7c7f740ff814a028413f827b000601943ec80ff041e091c10f89431f7e0a4c238421f8142019400187d904f609fc05280ff041e091c04e85f705aa0af403390f92202010c8338224841f09cc00180a100ca1f647c492f1049a087c1398003014201943ec8f8925e2093404e8da1014a0924107424da03e434a124cf33097a07f207fc27304f6000c15d80fe848f019404e8da1274e237c80887d50ffe08dc2b98e47168a16ba11bc92b153226e2112cbe71f35083e00180a100ca1f647c492f1013a3684052827304f60244112894301fe1b64869820e844b36843ec82bb057a448c107cf611e6607f410785730dd61cec11b8912843f02847c4800300ca09cc13f827b042a087c149910118ae4b6a10fc0ed0006076c032821f00ce440462b82071fea13dc8d48568843f0194aa7846e842b09fc13d800326c644fc8c942078a4a48720fecb4f125507de04e8f3300ca400425e8f61041e01b40ee81ff124e45c448941dda0020d0c29e8fb8837b01b413d827304fe0f5437a90b703424d94305949100a21b44369866d1fea19c424e82e51fc60a5c28d81dd014213cc880839f037a3fbc1288c3483bb41641fd8fee837b008436987ad19b213cc1f74143828e014405280a3012209ec027827f04e628d41ea8143037a07dc0ee889e83ef051ca368e391c6e1a2c49a41dd8fb236844e69345042a24ac79684a911f1050e05180a5146a014482c814322ce0a5c36c93910fb20fdc53140b59b3602d40ee806f056e46c450e92330592110c58b41f5804228420f0c6d109a9040e010810283bf3b541cf41d38c0a13da0dac021043630aa0d8c0131861067e85e839e8337000c47d418d8b321ae20b2c6f7108105761cf808907d9051e0a38aaf02ba459c0a3806d00ca0adc95c8164830b0adc164416b804201940bf893082cf47ec7354161850247ec2b1415d82ba05840c385b5028d05960a3806d00ca0fe40c34161828e01b40328165009e05740b5818d02c2059c2f48ce682c300840ae816504fe05aca47814700da0194027818d081600cc2e49421237a43949fe827302c22194168817f1f220614855830109e20e7c540959a830b0d448f241618042051c0368065056e058471a8d811c72341c71b8dcd1c56088c2a98743078a17442e98e33059238c47c881a308724f520b5c14700da01940b2827f284205748de90e504e6013c0b0815b05c20b54ada906102d606146838e15220a3cc46e141858b9246f49fe816110ca4ecc3039075088614a417884f7059e0e7c25883ab136505960a3806d02ba05840b2907302d61f0c0c682e103c2061433e819b2b6a3ca48b4860127b1066e432844303ba422c4be418580da019471a8c811a0e385427e81af01f606147bf418d82c2051c036806502b6363c71c8d071c2a0efc0c2d4211e6105ae0a3806d02ba05ec0b0816b02ce17746c3416b82c2363c88841678042109c0a3806d00ca508415b840b006605ac0b38f9082d753eca19857d27b22bd4311861082cf109c0b08ce724d64ad20b2c021028e102c019806d02ba3e440b291bd105e1da424c41658042051c205803300da019415b9421156a057413a8e0b030e16e42e087ad0cf654741f6839e82c3051c0368183028e1a240108165028e05840eb806d00ca2ad415b840b1f0a00cc0b5816704ea3cb4ab58579030a329c76683bd078e05fc7c88edb1dd2241c85241858042051c205803300da05840b5816702ca091463c83bd078e36dc6e290251f2105ae0b2816102d609141e48c7882d715ac0b281612775059e77782451b950596010814700da09fc0b08165048a3bbc032840b00660eec76d86dd078a3ba20b2c021028e01b4032827f02c2372c55a82b7030e05fc3c482731e5a09ec6d5905920c20f443478dc5038e029a0b0c24904a6051c0eb80030d120e5c6cc415d955e051e0ae816104a6051a0b0c16102ba2f1c122814682c3))))) (q (q (q (ReplayFast.packedGroup 6 0x4c410d9483040a46c4082905f230a46540888017006e00e41fd81cd14e60b247f685e3145650d201dc003080e013c01d835b080e041413f8fdf24de09cc26181cf228601f41938f9f07721bdc82c84f1039501f613f8fdf039e071c20383d5048a2b6a01dc35b080e054c0fd81f30402032401d810503b20af4619908f008a04a419e8753028500ee03e835b03a2580c424803b220103260a9807d03e607ec1ad8407036a074409682cd27e6212461980c8836b0c6c18c815300fa07cc0fd835b020a076415e84c3098a005c01e8f9482a7054c22081b507a9110618c81b901463f7c7c4832082a7054c190827f1fbd10ee7688c8d28350f7e1ef81a0886b1664315948500a110ce379931121f50e2621d88da84c70e24072c0e522623e1405383cb073d01d6020800f0382072403a406984c601a2214c065286d0e2603e807f0711108e3ae81468837194c47d4415a17a52aa1d9ca370765103e2ad9207002654ea1c1c2610c21082e2e1820b0449098e01a803304c50d460e88445011e040a123c0e507060f6c1cf4225845615220cbc445048e0d44a668457090206f20c0c2c707261214a2984810a4e0602045c0512615021e043808a8303466c0c04129839e071c1128128816b051c203830b00da086c1ab867d008a04c482f8245167e065c0cc8415081e0f3c8b2952d016910562a393750a9640540fa440f833207ec203840f01120e7c2e183ed1efa0bcc32494b0881f29cc08e440780ca01b429d4405977a49ea201c065013a4e620efc4bf03bd0ff689d81f487e316fc2da43ef8f8623ea1f5c02f1eb506d60a581b487cf0a5482c43d9903a0d8407143cf838e09121e5c3df007206d21d1c35702090d568bc8f930506030a136c359215e09b42bb43098a56051a10bcc5106122fba061c3cb1352255c05d862911c2030c2d190bd21d209644bf82171e9226aa10bc2172179030e1e589a912ae02ec31480c306aa085e1ac827511fd030e4ab80bb0c5223844d584b500ca22cc04e89a7042e4c343e787c10185063e1a5818e8187069c4d5809d133a0e7c06184cf074658747ab89a512fe09d433d43cb8c6a02744d389910a62019445989911242016404e854b268217dc0018c14821707ec6578a6b15010086010810a878700843f240b7804202da1dcc021215506460108190875300842914393804212e21c4c0211f390e0e01086dc86ff0084201437d804211e2047c021011d04a6010812881170084045437b80421e221bcc0210d690876010821c8173008405c43738042106a0c0c02103010da601084aa831700840c540c9804203221b3c02124310d960108fa286c3008481943518042260a1a4c0211d7d070e01081c2864f00845e443258042241a191c0211bd50c860108fd480eb008403a4301804232a217cc02107cd0bde01094ac85e700845b3426b804209aa0e2c02103890bb6010885085d7008495442d98042202a165c02122790b1e010903a8573008434f42b180423ef2155c0211f210aa601093d285270084a49428b804212ea142c021204109be010851e84c30084514425f8042288a12ec021143d096e010879e849b00843d6424780421782122c021126108ae01088a4844b0084372420f80421b7a105c0210a1107de01084e083c7008426841bd804211220d0c0210415016e03781a108d2016a0d0c06f02e621ac2958891296206842f681bd10fe0c3c31f88190fae07dc0f1420380421bdc33788a483ef008444286f11e164d1c1b888611126222434d915283c7223437884a109ad06862958aaf10d601bc83b81a10f86078c225820308ca53cc2a581f70b2e52c415b8ab5076a30cc1f64203912211944458619097e446c4498861067e3f6c3e792bb0eea0c3c43f9073055a0aec195888083c701bc0d08465111641dc448886b155e14ac1fe820f0c321bc432088190f7e11440f192ba834306842a541f7a0ee54b4448806f0f860adc4358aaf0a56011c0fb888904062334107c30f167e21fa101c0470a5601bc44881f7111241dc3e1886b155e4a3c43f830f073e24e20fbc887110a119444586f10c32431a0decaaf2386129a0d0c09d00b722241b8888480ab1be47db85c9293e068402a81f700d901560d085c90df2172c83a8fb7293e4c54107805511f2015c02d88a9215e57d44a484670379016e47c865f181e0c340ed894880ab083c0d085c90df2172c83a8fb7293e14ac5af8203123e089444f80550f3a194c32f83791246118c49089ed00b617a400c42258432247c233892306f213bc2c787a70f7a1aec3e78469089e13642148920841f068437c85cb20ea527c98a8679123a2fac02988af215e57d42074203853e015c5f541f7a54a27742339499037a24144b6894912ce25a414f8df4837b06f44a9895921ee25520dec1f7037a247c87b891c837b0a7c0de41f792462bf40dec22b1b09068604e85c9293e1be42e59075110a06847db888710f642bc233887f2562222a0d0c86b00da216c02c865f181e0c340ed887e828b197c02d40ffaa5a1842074c4b504263f6c7fb81ba810b0084042826e814b0ebc9848f78804b000c032809d012209ec13f8273014202942fb80ff004a03a40d081bd099a080c267860d1ff2522c7eb843921a60b94799867903ee315c0a28b311ef21b24073839f08a607748d08f731516) (ReplayFast.packedGroup 6 0x34cc68393a90369048e0e083c918c234cc0919463002623ea091c1c117520eec69881b9079231846838083024506e60dc8d3283830f246308d3303220eec1238d3083730e640dac7391a5d06460c88c61078e34da0c8c27f1a6e0f1469d415584fe34ea039c15500e601b20aac3f11a6501ce69c815500e634ba0aac1d71a0d01ce0328d0704fe52f413a8c6119c6051c678807302fa15546988397010e048a064c3bb1a61012e280837502aa109c20083c907760f146308d311a6e34cc04195472382012c13082471a5e2ea40648d390ad6341c2d584d30e36531c1e683b28193082c06441558bda109c69a8bb507920eec6308d31004234ca097c119095e10ca096c1fb09490206185807d025a56d4185807d025a1be42bc91350bda188413f856b0076127c79483570c1a1804130808129d2198cac28f811eee068416b820d2a26449c800412d80da0c2c028812d0fb201b4097830b03b6315c03e803b27b2081c11c8f9b277e2cc42e09333134104be03e85c9237a0644096830b013a27343ec806d007606d40c0804f0106250c8d0835705aa0ca4097806b02aa12c42d282530c72227c629816303f104be0978236836b06440c0807d27fa064418587d9025a076c0518207059d06463ec812d18ae01f4139827527fa136c8fd960e825b0c2c3ec803b06ae08cc2cc82a7267e451c7cf814f025a0af4088c1111ff501f6185807d1065055654c892a80fb06e4036830b00a2147401d8155038206d4119819104ce01f20c8c6f9125a189c28e8f9f04120bfc0c89314836b189c0da801883830554185806d00a241d415f800a837301b41858051007607c40aa95132c3e06d631386f90a3a24b417f9453262a062c0c8c01303030d5c14041558df204dc185806d00a2147411e961922f609a41ab830109ed04de036830b00a241dc036830b00a2147437c8137025a424c0aa823d2c32529c2e7917b295e0d2472682690c424fbca29827505e6330a0aac06d06160144313812d267e0b4c00c4125824a07d20a2c27521a5044e731825717d5040e32f805081cb02742a340b9813a4dd2047c00d25a5021627a932e81030e7c23684c70cee060201ad1e5006a0212009c00304fe56d41cf80130b76207c13f834f0df207d43249453027e3b541f681fb03e60dec026805080ff09fcada407586960b0c0824069846646ca02ec6611ff2189cafa4013813a1be4009806900ea01740e481c105161b4c03f805121b252cc22e83de80ff09fc37c865f0b8d017600983510df2027403a805d00d209fc8f2808f014e040ca2a808100fe118c9b2849521b20be4028834b059a2a0a03ac623017201d48f24013802609fc37c809d08c611a404490d9028a171a009c27f013a0554009800f19b203949ad86f9001e02e40de9147069e00ec2e392cf0cbe4744a2980510226062c521415582aa1be404e935b017206f413181b50a8240ac32f91cf259e01441b98191148506d637c815526b6565a0aac0390086014418f81548093010c01c804882ab010c01c804908d9054e83a961280bb0bb402e40b98da2189405c414380660fb209fc1bd28a60bca094c6f10c81044653c810480d31c5c03491e681ab1304a7c94ed0442121c0d040858066071202dc2e10ca6470c0888443088e4b9c094813f155e20cc0b9817f013a52c416a840b048a00cc02d94f51f6a021406a821d0b7e09fc24880e281ab102c04e91e50501016e32981110886111c9738129027e016c8c7822e80b7102c01991c31f6a194c088844302522abc4198b3f013a17b429580d500b6050c378863f10321f5c8d641439252251c03589c51b110356205803323863ed404e8ab5155e194c419817f048a0444221844725ce04a409f82b7034a2cfc28d8595008e23940a18337050202440a9805b01aa1c843ea8fdb265e26e20a9d3b3008e0fcc02d4143813a2ad415b81a505aa082c19d8aa304e6431209fcaaf106605fc28d8519013a2ad4a58952d22a61a4c0ec9009202a2424817821d076e0472094c60f0223027432992e7056e03fc28c851b04065604a1a40df834a0912064c6530f2a5454a33837880d748bc494404982aa0e7a022ce2f1a1e024c5f58e4b23ae1e6431b403b80060f5410d806b008a0d7401d840701920b8c069905f0c0a41849bf90592a86407ca0280af264209cc7e584f7009220b2064c00307aa086c1ae803b080e1aac2be827f07f60e9c7c083d880d701ac00183d480d70324022835d080e01ac1d38281247641841fd8fec80d70d7410d813120be032406f811100d6071c09f80c9008a0d7406f81310436417c088806b038e14bca6381992a860d1c094406b9f0a086c01d81d90342130c26286a31fc60bcc1d884eb09e230cc16a806b08ae1072088c35d080e086c098905f0222076400183cf14690446064835d038e04fc064804506ba071c29794c7022213b401d82730326448c86d821b0262417c06f95810253000c10a843b1169044608881d300750446064835d04e6101c10d813120be3e1427584f10cda02bc16785690a5e2b940e3832104be03141fb8fee81bf182c01d40c98076101c35586970afa06e41fd80c90c1217fc1b4846716d24462064c57d080e01141fd8243007606e435086ab069a2ad488c937f2a3901f614882848077101c1ad803b000601141ea80df185e)) (q (ReplayFast.packedGroup 6 0x10c40e78e6080130b8c73385d5044e398c31c8079022613ec0148107000a109c5f58e4b01260e6c41e800923ea11343f587f90bea0b7c71f8fd90d1618c47328e5504ea15546e84005830e0014687807917d6007403886350ca6399c28181a105a61e2c9088e1c80e301c400283ef1a1d01c600282db1a1d001603c8beb000a058c0018e2e800b0384327807917d6006c00282d5024203ec70e4005805201e40e88e63011601e45f5801b1cce06843c286ff03a2398c01494251c960efc70e8005084222f422684671f9e41dc6c2400580f204540e88e631cce038432787f917d6006c01484391cc203d407c80031c5e23ec31a800500e2138c0d9836a8353113421040e18f1601e45f5801b01c2399c0d0c02900f207447ba8e63284a022e92094a50115038616e80790836061a014c0790052109c0708e6703a2398c329819a81eb048468740e18bda00a4213807903a2398c0d78d0f088a39841e28e6504fe321a014c1a91a1e00a42b5872305b638bc012804e8053399413f80291cce06a468780791cbe10ac0e88e6305b638bc5f5801d0ba6038433f81a1284a392c7ba94570f0a1e3c07a87190622530c0e941a18a361524324865904ba15fc081c27502060b64aae40e19cbe399c2e9807917d600742158c8701de038456294250ab6146c9678a81299e068415881c3044106a601481af0052399c72f842f030d00a672f802905c610b46874029800600a472f807917d638bc08982e30ca6343c0b182d505c6343c7178e1d0bae27c4513402980520b8c687418780f2074473140299cbe03f403c8beb0036000c717816302421c9c38980291ffe398a014c07929fa00a45f54079955e38bc3e18d0f0352398c0ee8e1d030e399c03c875d1b09061e3e18d0f035201b4032817f030e109c21694711cbe0adc5338244830f398c01181cd297a061a0eec1dd05aa399a0eec7c31a1e06a47318023086e07343ae818683b3115492c935714e20e3416883ab0581074e1698e1c83a32fac295801d000638bc08981cc839f1154083841f090618c421e8e1d1cce14ac71782311b0a0e5461982b10f2e522c237401f803e0ba46c241cd8a56073468781cf287219f4a1141cf89fa000c71781cf1cce0b5470e80fb20c63ffc0ad806d17d5073e31c8a46839b13f40e683750f161fe416982e31c3a399c2ea8003166638ba0e6c52b0f8650e20d7ce5f03522fac7338503035e000c72f842d01fa2fac7178007210250920d7c6350cbe36d471741a9804606a472f81ad1cce140c0d786350caa2dea0d7c1a91cbe06b4733842d0bee008ca58806d156a056c0bf849708ee0ed488c8ac5079e1e920d4c1a9035b194c02d854a8353280c5578e2f0bee399c21b94bd081601b40258b2900662194a96902f055610e423288e3223100a6a12920b1c95009e7318beb02c6006c70e830b01f60454a1c84fd1ffe0efc216842728e2399c72f85dd003e0b9c01380451c961134415920f0c6a484c7f74027872a11548f5920f07d1007e70e80fb1ffe109c08a947102c60efc733842d1cbe17741708e3f00362adc000811b0e4a1c9c07a87130ee20acc31b83170e9e392c31a9213003e09cc7f6400182c6006c0d681a9035e000438a87730629000602f8001004e00a43a041cb884e4ad4826873081cb1a7435380e5038a15ec51581cb05d5039611580e48397019494587d8838b07140e3c0650af60c1417541c5838a071c1fd41c99daa19e20e2c1c5038e37b471741c78d5a1aac34e8f12838b1a9c34e81c5044a071c766869d0d4e09bca1792830af62a2416392cf23ba0f8413f93f6838f15f41cf83fb038e0f742fb8a9a838f096c1fd8065038a11d4239845f097e116c54d85b10cd20b2a0e2ca2b25f61a740fa41c18b6e04920dcc233054d03260fd908f081a03220dac06d00ca09d415b8f2c836307742028fb8832300fc7d582010a3a43841209463054e42fa0acd00b207d05560fa822482a71964324813e829f07d42a44123894212c44a2410f821e4d3a067d39b00ab053c93c404b8ca6000c091806d167e033c04e82b70a82192402a86f902a64f640258b4080ab048c3e180cf0df2015400185cb04fa0c0202ac0cf25f60152091c0cf01e3000c02840cf819e1f0c09180f11a1e194c09180f100ca008c15b815b13a618d4733850316f6012c72f40cf824603c42a3851b08ce000c59f89d326ea05540678adb205e11a43298e2f17d636147338d0f049610dc3e340cf81e2000c59f85470a360b4c171942502b238bc5f58e4b1b0a033c7334155a4be0a6a078c06526ea000c3e480f10d72497a091c5470a364dd48d1812302aa41648b381b1052e09d413995bc82ab000c30f94e1004a09fc4d141238006048c30f80251c5d048e2a3851b00da50940018ab71c5e2fac7258d850496228443681631a1e013c16982e316a2033e0af8e1c81930b140824073831207b43bd832c809711a42339038805b34cc0258d3b005a16fc0918c6100e62ea41de8d3103720a72016cd391a0e03240258d3b00e62ea40918c611a6606440678255077a34c42ad955b02aa495c01681b482ab34cc0c8804b1a76109c1d48d348193048c630804b1a7601cc5d48d330b4e341c0678255077a2f44064412380960552064cd2f0e7234c2025c0c90246070486a8ba91a720e7402587870e06) (q (ReplayFast.packedGroup 6 0x71c1e142158bee019404e835512d650644c8420f8172522a106c20d1cee095c5f9420d84a6094462a420b80ca02745ce8996840f3bbc60b82551c6d080e01792e483f34984aac41f79e9600120f7d015070504e60eb8c57027107b600d805083c721ac9ac891c8003416400041e19b8e16ac6e241c583ba078491b851b19461ce4aa492f9038a54c42ac814e83c307741e481e3038a078497493f70a3642042ad8a6f05b2014456080430bcd07860e285bf2a620df490b81e083c74a747bd87391da507862ac83fc83bb329494c819d055e07840ee8b8b223907860ce8ca5109e4a6458383fb0b7209d420a8678833b2c1c4278ca50ab655a413a809d03ba4a645ad8e3d24e60f5c33c92f70339077600d8ca4834b0adc1228ab50349074e2b3874c812f025c52f863683a3231c14f8860839f08247cf41ad8ca606b40cd41cda27e083a0e0c43f004104761fb811c81bf2b6c7cf405ba9ca070406f805b0399037e0e0809d007616fc37b800300a22ad415b806f02fe0d64a48960701bd073616e8050838341dc0dcc5bb024906d660b865f18a906ce20891de827b04f419741afa49219a419c41a980362f9a086c1fb03de078c0868104834704940b2411fa0ee40a437c81db20ea24b2008c0030b92006c2e48051093e00449ec8527006e047c33c8004823f08d400293b31dc2303c078c255123900462e4801100a2127c04e80f1006e42bc41040f1923a09fc4429191215e4e7a008d55f00da000c0788011023e3bfc2ef843481e303c4001806d0b92027413f80371f36055e8c8888481e301b40788c571042290c86c94b904ce49840ab9543057e4bc41818607285906860fd913282030404425413f8eba16d4025854a819b1d7402786c70d9209ec3d282732302068400182b7105e0334a9681ad027d06863ae80470122051ca1183fb0df210940428928819b1b2c37c80cd07f62a8a0c3c34b04ca15da084c00d0466440206ac1eb222900dea118b310816042406a8b31006e00cc13f82730b920f9a084cb31021200cc036801b05563fb4085881c8213102c59840d58bee2cc2045c475248203542254041813a249c032806d04ea368c62b8377013a15ac0d088f90b0e1bcc96193130f9e4c3c3d3958d017a061c42a808b03e20104084418784ea368c1bb86f30ad6068496187cf0f4e563447c809d07ba1f4c3dd858726264c3c20c838506ca061c51d4109821224320d0c065113d061e2c3837700ca24ac44f89050ffa4d1c49487d308c60a620bbd3070cf238ca033c84901ca019a0b5c16b007612c4495416b8966231a0a8c30b0102034e09880d282870fec000413f8592041209bd19720de208a099c693079e4612093d0590199033e06795da82431bbc464411b8d8e0782089c16b00d901de127807681ff088c4e740358bee00d2057c57b015d03ee423902881eb000c0dc40e38dea1aba00fc599250d006e0368065056e1d7455a8017003603d40368065156a0adc0bf817b0306038c13e82750eba0b94a1082451e5a001400f90590af23b6419a821d23de051c5b789290c724d4207cc43905e903d60368065056e05fc0bd818301c609f413a875d05ca50841228f2d00ca38bc00f90591d9a15e410e8b290669038e07a80e30eba09fc13a840b0c3e003c7969059000903d62be806d0306016c071849f0af2027455a805b01c61d7459d94210266557c235860715e9038e3ae806d0816006e2da85b903060e7c00d857d010f01442ad8087076a038c10e805b0f861b44339848b28a653ac9f5812681c7027403780470ab6021c1da85970ad6027464e817b02fe05cc07183d707b61704192836705560e4c0a386210332068c246846b12524b847dc844b0de217b451890cf0781038e2cb809d2889021e04e808700a1038613091ee819f18bc13640cd87f20012049c3fb0009022ea5d83d280f324447a4890280e3099433c40458b6a00f62fb86f90a820adc55a806f0f86194c324803d0b7607d49409453008a09343ae8b28808b0e8c0d2816a807b19242fb806f08ce2ad42a086f9007a01142e585932b7901163248541038207dca298b2d22ca038a01ec597027e033201cd47f04ca42e2014c0cf10a9009e9a385731709007e0da8678803700e40a140098872115492e848306a613b496791d1007a0ac41a44005800a00a421380010012006c73384311cc210dc687801f004e196432f8467032e38bca2a813726e9009e0028029084e0004004801b1cce10c473084371a1e54b42a594b1209a54e4240821d1fdd006e32992e701fe5604101854a801300a400f8005084e0004004810702a2343c00d94b128e210dc733853f06f1007e0148005084e007c083846b00370004329801a803f001421380290842000403c90390bca54b44e981f50cbe10d2004c51b08aa47441c6800f20721794a96817703e9000600284270052000422a84211c3a00246878e6300f22fac00d82dd287238bc9208113003d00060048e6300f22fac00d82dd0002095c717401b9a1e001421b8e6680030014004807917d6398c725839b1a1e006c2138029156e0b74717804502c6295c22687150712108432780f71c3a046c1708e3f00020ba40138d848013000c73182e31cce13ec0028427005201e45f58e2f00e2392c004883d03523872038ce671cc6109c01480792872) (ReplayFast.packedGroup 6 0x514011852b0a6a00a42d48ad5133500a61068076804f006420380230b5614d41cf899b11ba168cb0e90e912f5008e011839f013a00644e4840700ca4e9c46f84dd0fa61ccc45d9167217a266c85180f512e5008e011840700ca00649d3802711be15cc80286c10b02414c0a290e9225e335c0478980804f101c0328019274e02ec46f8573200a1b042c0905321d20a6c86980f50361008e04e80191392101c03285330046009c189889b1fb61f543ff85732c3a16b4456858121d1009e2998027004714cc00c8283080e019454c88bb10a623ac96280eb170a1f4c3e784ff0e6620543ba81290d7e185430b856d0fba1df440385fb03ce04bc83f8345013602540d588310279006620380290032008c3798065274e237c26e87d30faa20543ff804d016e0a844ae8533004d02de02680b71646257205bc53302521b0c1b6404d937204844af4023880e237c0328407005200649d386f309ba1f543ff8023062625744dc82a11645008e45481211171006601180190052101c032804d117643244cd404d80ca4e9c5914023809a0c2c2038065274e00a4469895f11520c344a48627004625349df82bb1285008e7ed87d10ff61cdc25a802280330134185840700ca4e9c014809d054207f47b08f3304920c347ed89490fa21cdc3fd8019129a008e1a1961d0cce06241d28691203a15c439a802320310066313834b05760a3400c803e809b101c0328029009a030c05b84b5095e26aa061c04d080e01949d380290de6027426e87d50ffe032c79980c30cf1032e01486f3080e01949d384dd0faa1ffc02680b7018622bc4cd89531322032c2c3812f0c8605a418d8627035607ac14740c38de6019434a88a9018601640b640cb8de601949d384dd0faa1ffc3e9873301962c8c4a940cb8d2a22a48518948809b0194014804d0962266c45d90c912bd02de44d88d321922372026c40700ca4e9c01486f3013a13743e98733016e3d840268678816f00a4379840700ca4e9c26e87d50ffe02dc4548695115d02de01486f3080e01949d384dd0fa61ccc02689531646266a026d0c90c5a118c4ac4029805207c404e80b71392101c03293a7009a00fc26f87d30e66518c18380dd214625ba026c09d132d00a605b803f016e02748d180b9005240a462b804d0c4e0e7c32c812c8053027407280b70bee151c28d80290806032a072c0b70cbe00fa065c0dd013a26dc04e896f04164ce205bc09d0a96271c2fb80651b4203744da930f041603ac8858c15019617b408a80b681bb019404e88b68197000c8898c14811f17dc29a8059036901de0018e36808314ac01fc003007e0104aac945b223d010604e85f7007e051c020807701c6045c1cf80bd1cad01de5f3891c808317dc04e803f028e249c071863500ca032c06e8003025601dc0479001210e15cc02080e480ef038c2fb853b007e051c06e80030c6a19e40208076811f189c9a28307011e49e203bc09d028e249c0fe86eb00ca4e9c26f87cf0f4e3ccc25a8f6106ee17dc06588f92b1a161c1eb85732626587448990fd03c201dc10b412b813a249c2fb891d00824b54a36857303f9037601f81470bee14ec071929b04b2099417d403f807e4b0486c8c571486208422e831b25e207e201fc0e3025600fc00185f717ce05bc29d816b031e335c48e81c517ca391412b8ec6807f17dc0958be70a76038c032816316ee08fc11e803f0c4e4db495f8cd7123a22bcad282d317ca0374763416381c604ac00185f717ce05bc29d8177047214941cf80bd02c64afc3cd82bd21f256940b041778a4213ac2fb8be700ca027411d9087007e0e7c2d88543257a05dc073832482df17dc29d809d02de486c2b5823f047a00fc95f89ee8257038c095816f0392027453785b083931b2c2ab94850a4242d20b7c00301760514a4585a10ab904ae001812b0bee14ec071806502d6063c0e2828104b203d40b7908719ae3b1c20b41c585c209c410790d282df2a6c59c827101ea06c47bc416b84ee0e7a0b1c5f7256e00fc05091b304e61a92095c003022f17dc33c8bdb0a76019454d8117175a515409583af088e11b49b485888257038c04e89c900ca17dc29d93a709be1f4439b8f611e6619e40958251124e07f425a868b0d223de409dc34b122504ae33c8bad28aa42b409d85ef088a237c41b4117813a01942fb8f610a763ccc33c8a9b01c618d44f181630232045c3069519075e4bdc41b84cd087211dc0958c49072e30b2095c76f29aa1022072ce7717e601dc6c640e381c6000c0d940e3838a027432f80ed0bee249c032803b274e038c41a852b039615ac13a930b01ca247409592f702de4bfc14388f8825705ac4cf40e381da0274071851d06fd038e37a80ed0c16038c0018f71073e436405e83ed0ab64d0a071c12b0006038a095c0ed00ca1bd4305922d26c600ec09541c580060712095c2b90255071607685f7013a072401d80e3028e20d418481cb0ad609fc07292b716a6077c0e28065274e17dc04e8403261a1f543ff85af25ee087a0efc065013a421c14e41cba61607d4338866f0c921bd49b282b90b6247ec191828081c7118c076860b013a4364a3186f500ba05140ef80e283931bd4076860b06b2019c0de866f013a320c4e985f70076518c9858029042a087435b81cb04fe0e7c47781c9043e071210ec03b00ca)))) (q (q (ReplayFast.packedGroup 6 0x94169801d035a334c2188ccd10720b7c6588cd10d1641dc28e865924aa065c00581f6803b06b466987c3172e007401582d3192a017c406878d1eea0e6483b9463197219640148fc918ad017e28191cb0c6a41da015cca3035a334c28187c3172e00740328c77049600ac033878f0f161c643fc805f073232e4840863523960172033c7c300a206b46698b97003a3dd41cc930b19710056840801480cb19540018b9719460194128800480cb056c5cb8061804a078a02ec2d31929016e01485ca80ab199c1c840418b0620c2003cf9b27660c2c02a800721b207940284007813a221410c859d1332015426f87d50e421f4439b87d30f76264c9d98f9b123a01042cb800f000e23745438047156a11ac06c8085015202b404883ed12a6435caa140078c32086404c84b310de035c12b81e903d618ec0db845101fa10bc0034055a7663e6c2ce809d110a0864185800f251e4cac4bd84df0faa1c8402a84652336016c46e8099004e035c056895280b742bc10d8a87021e011c8618ad880ab4cac4bd928f18ae009c46e867d150d009e04e88852256009a020c98f013a221410c800f09be2d943e7804704961d6c85d89530b322ac47cf80f51f6900fe0988158805315f402d80410b2e00fc01483ed040201542e085bf000615e4182805d1866041c8a485ef088e44d202ec27d00520104001805500b601b40288c4704fe165c01f83ed03e607ec7b785c10b7e07540308c6d00ba5732030c27f0082165c01f802907da07cc0fd81d500b6015403685bf00c2237c0264061801e322202dc0410006165c01f802907da031406095ff00362b6a014c01b008201542df803f005206a40018a9b013a09fc13e82751726054485e88df0666013412882531fae41940e888d28053156c02080550b7e165c04e80030ad6003c01480e11ff2198c2f6805b04fa0b8c032815118da150c44c405b90da24d410c91268053010402a800300a2156c2e08597007e016c0328f9b276600a40a592e3251656440ed95bb2bb6561c15e823900c2005a032c04100aa003c2df83cd007e000c5f18e351c56435427e922b0dfe09fc3c2837503ba444420790ec80b7010402a800f0b7e0f3401f85a70006016c5f18e351c56007427e922b0a161bfc13e827505a60b8c3c287e701b606bc71c83750a7217cc4c6405b808201541ed855b0b82165c7cd817902e20ac49d9836109224b8a02ac041007e000c1f28055013e016c0434055809200fc01b404d906e0e747974049801e0012020c01b0af200fc001827500a201041cf8b310b6e16f40aa851d01f645ec36882ff039d0106007839f000900fe001803f296607b201fc01b0b2e00fc00185bd02aa42042ac8102807f000c01f8c5700a100fe2cb8003071e459c1c2882100221704144401f806e003e01280031bda003c3448050801f37b433c801f001e009e01f899a801f19fc442800f003e4acc0378229004e52cc7cd859d09be1f4c3b6891d08e622bc8c680531fba4ccc2518c12804f003c00f8f9b00de19e485e891d04ea09cc4578053177d007e6f686790df2009c00f8010804f19e46f6800f0b3215040fa81250236266c0138081110a196c46e40279bda19e42cc81f50a82514c092800f00de009c2318381073e4c5413f8156804f1be426381dd0026009a007cded0cf2166402081a31bda010437c8679001e18040d69409003f29dc0cf400f9bda010423489910df219e42cc90912aaa0124007892d215e3fe49f5875d04d22ac487a400f8df2424423484670b32090400f9017001e29dc17b81f5166e514c15889ac80931a249e840419bda0124232814d0cf200fc2cc804d00821ae49e8404d8cf237b4038834b2656368c00f88d912e90126344846b1bda19e401f8ded0cf2166409a820515b620a4020c88511ba25ec895899a807f166483b8164805308d4906402784fe3f22012c019004a011c07780250032019404e800504fe09cc014839d0732009c01f80371ec2315c02c9350807f006404e946300960274012804700324dac001946316a600a403285490fb2146c9744029804a09fc1398019000a028404e8679253603cca3180f107d5009e00c8da321a642f479593790ac100962fb801901de00640018025181d008e00e837480330064214801906b2000c00c80290046071c13f819c804700a400c802700ca11d41cf80bd08e6027403385f70d6e008c01f80e7014209ac4868f8b00924b6a01fc54b261e4eea014c019004e01941cf8473013a152c20393a71b421f640128f9b261a3efc79e87d505a61ffc01486b704060f5cae64029803203b420385f7013a15ac0a281c70d7a16ba013c0e30031008e35b844502090066013803f00ca101c00c8029112e008c379804101724b0c87487d11f721fec79b404180ca233c9d3809d1e662c8c4604029803224ac00c8023073e15ccb0e89130052168c8744029804e0064032889f004623e42c380412625009e0118019080e0194494892b274e231c48e8573276e58742c08587122643a447c4023803202744934019880e17dc032809d0032008c4db88b711ce3f6c3e987cf0eda1dd40138029130a0d2c13280b125360ab415d822905de25ba014d61d079203a2013c065013a0c2c2018da10c4e042402a879b257e0ab419589848047009c203806500324e9c2fb839f0b46) (q (ReplayFast.packedGroup 6 0x5240a6890512461e4487b87d3123e1eec20c83770736039c49380e30012165c490936707da0ffc00986f9124a00fc02883ad2a8e0aa2073c08501cb169c77388f9006245fa071c8c7008e0184071830b0409038e042891d0dda011c0308465124646b43e987bb043211a4543892908320e6c942407b80f600b2070c09521c1036e16d80db0cb21f0c02885cb0da6166408f40dd8322070a06dc7c311a9036686c809f0069024e299950a804b009404940d7804a04e206ac02503a1022e012808a8113009404440d1804a0f42066c0250421032e0128328818b00947a5404f804a013a061c02525650306012917c817b009481140bb804a379205cc025066502de01285c4816b00944e640ab804a4fd2053c02512c10286012836e813b0094abe409b804a55aa04cc0251f05025e0129058812b00948f2408f804a3362043c025014d0216012886a80fb00944404077804a21ea038c025110901be012888880cf00944474065804a21fa02fc02510c1014e012885a808b00944484043804a0fda019c0251125006e012888c802b009408e400180da102c01985f7156a006c02281830eba000400a800b1f6a051c7058425123a243c37385f7008e0f040219082802b0114029875d0bee41648b383f90029014e2fb80450285000620580330bee006c02281830eba56d4029829b07f60002029d48b0c02401c5728126808b05fc0c1817b0eba19f45948053008a002c09f40538bee09140d6854b0a92002c2ca85190012170c484805300be19c40d240538a3216540d685c31212017c19a901506960412022c40b0eba17dc02591e5008900660298b91183e00641e48c2700520fea029c06500a60eec60e405380063024029802f183e00640418be5014e16ac4bc8151124d019613f8c2680a7014c2d38c1f28c600641fc8be522ce1f32029c0031812014c00180510052309c60f907700260f245c84053924e518c0ff4027800625e2003c0270616001c7cd800f0052009448e888500ca22bc959807d07aa014c79d899b12a61bb40569108800f009c1858009004a017444288dd067e001c84680670f9e11a423387c11322264c210806f133644ac23d897b23762652037c1b911860592013c02700e201bc4574071804e00944428219123a003c029803b13361bb48848025110a247402980d480df0c6402e402791ba0cfc03280270e421f54033859d1e15019e23493251321009e01a88dd004a2214007809929b602a405689530012003c0328025110a237404c80670b2e459c414802712f5019e009831d1901019601288dd110a247400788af00a621bc45788dd00121c843ea8fdb258a266c4cc81b9282101760a5800b27a101260188048805f017478483c9005e32ca02ecf1b00523c24018c02507f500be033802f078a3c54018873900b900c600c8067078a3c540178083272a00c4280809100ca3c740e08f0f01fa10b405381a71efd019e78d8029003209e41fa8e45217a4162032ccb300ca09fc78d4065803209cc027802f078a020c78a80a72a8e460400c8083014e069c01884370a060e7c1eb83db06423e2402e8a4b1efe3a1c07e8a711e1d01761238f7880171d7404e8e4f056e04c410d813300162ca402e80668017393c10d809d048a06642058033284204c40998173056e00a42d380470022051c01d95b501a24ae449486f1006a022409181a102ce01942a6818101220c8400592ed1b3e3b3c6f380ab02f9019e0d6952d05920e8a032c0110eba051c72781730052027401a85970b8e01941e58357123a03340b0406582fe02742cb875d028e0adca108245123a069461983ed090e0bc202fc1bd165612240ba405d806a165c02e80130cfa2a8a02ec03d005500d61cf8008801700ac04e8007006a5084205800b0066057201ac09d000e024401480472842102c3ae800b006600d41cf8089022606640d081cd03a602d449481230de221ac9768043815a23e2015c02912e100560eb801e801300440d68003002a00a498a80090022010c0158273230100ae00a8011001200ac02180a300522d7c98a809d00ba041408f804b22020144a96818480bb00440148599293e1ae447d4043813a479466c840b00a243842cc91608057005404e804e8013004413d8008802b0044004c029001200540018051262a047a00ec05111f640a437c9182802b0024014949f033500260c6867d00523fb43e1800905a20a048fd82c320ea2a8c7d4400980da00a47f6881d013a06b408283a3069605fc122848703490016002861f001e002498b800ba84200da004c00300161d740d68cd3001600246338ca3172e0054665800504a2007465c804323a1002e00581ad19a5002e63b800918ce328c01582e700ba2e5c0058cb90a362b0442a854880bb2cfc036402b80ca328c0048c6718ee4b6464a802b172e19f41688cb100ba174c6658a710bee01946518c7725b2325400d806d02fe091419880f91039017665c85f7086e140c00d806d02fe3344122868b078a1184666880701fe15440858cc080570194651800918ce4b6464a824b002a332c00e8cb90a36076200ec4370a060e643668636802b328c0048c670a0601946da945d0c6a0052005c24b0732025a004cca3144a1f0c5cb81ad19a6007441c8431199a002465c800b18ee057c02e400b8a3a002c01485468017) (ReplayFast.packedGroup 6 0x7c85e801d002609ec13f804f007a427c062800129660294007401380260034303827304fe03040479123003e110c0804013801a181c30682d504e609ec0278013003e0022009d12321ea064c1008110801b09cc13d827f009e003400480130076028c16a801f003a0b7485e803d2b9228dc3088ff10bb200ac4a186a5208e032c01f87d90715004e004827304fe021c06080130012003400f93fb2331004e00384cf00320052006c007001a0092008c0311fdd0036003801d003e0084008827304f6013c0018105213e003489b809900aa004c08c807b01650086003801104e609ec13f804f003a007c0018105007a427c01093db0b42407c03a82bf01762084823802e804335bc7cf810d0226497a009c8c7000e239c152805e8023007423a804f0002000c034400d800e0d52005c00700610026012800780060004006800b0052014400382030072158a003c00d000201440088009073e311c1ce800680230034014800b000225da006c0010006014401a800d07ae315c0088063104243641f181ad000600042cb90bf2296011c02680132475003601a80030022027c1ed851d0002165c00690bf011a0082006c011006a147400180010b2e4384006802182a623ea008c0350b2e012c37c8003001600a4008800f000e0082008c0010022002c0148ba280434ecc95e4011806a0f5c0084017810a01640294013a2fe08d49679241011612b482b84651db9002e0098413010e004c001800a8027000c00b80130df2016c01086d30b32047c028402180fe005e01480210046007c71b801701060eec7164017802e081404340238086005a010c02300a2005c010846521b200d4044881f0059008e00880170042014423280d8802f014483b8017003e09dc01a401788e601440108427089a005c1398a42802f00a45f380071316005c71b8e351c5614040df8022804311d4021822d20ae017402880e1008608b40288c5720ae01740108be7012a001c11d405d80ba086c149805080871664139804f01bd00b6043803f0101008600f85992332021c00f8599233200fc23a4017802e305c01080290086303a010c017182e09d45f18019a17a007a00bc06b009e01ac01683bb078a30346098c0f002e109c21680211821005e00c83bb181a303c04183c51826032c00b80f72382551c0398087034e43540168501214d01ceaa28a9b0a3a053a00cc051003230640d68072803301e400c827b00d501e602883c90d162e3c1dd8c0d17c6020c043803f21e60f5405e4073982a2f8c0a38a8480d715ac5df406984364d9a031c02901b5015600e809c809b00a4a4f404b8052171a023c029262900fe0988a34804f00a413a8025003e42f400e800f0a96368c0218036803f000c0238027053e007c151892700962504495800f0052000402a8001008e009c14f801f0546249c025803f128224ac0078029003a035c0288bdb1ef208f434795c90886013201fc047004e0a7c15189270052012c00f9061008e009c14f803f1255015606b80a4807f011c013829f003e0a8c4938029009646f49fe937b1226007449480ad000244ac463803f01a605449778c17003211cc048868b2a9e32aa025c01d0095009e00e80270097000447d4027803a01140428047004e019453d800e804f007c025867f013600a40008027237a4ff4374804726f602ac0a8805d0186081c029868b0d1e03ac09b82550142553c60c404b803e021404d89410065011e03b80030002011c0288096808f00e400e806b012e00a462b88f9003e003c48c80570a6e1bdc06884b106e2255c3ae80a50886313a01cc01d20ed007e023801f00720d64068401f803e0d5c4634047803e04ea01cd12b010a007e1ab834b06b2007c01c88d301a244ac4a6403980ee007e1ac834b06ae007414f80d101aa01f402286e90072028430c801f0f9e084c05b882280730d5c06a829f06b2034401c80dd019a007402286e91fa61f4c00182d1263a3efc0324039803a0a7c022835901a20d2c03e835701aa0d0423280a700aa209c3eb8d96803f199c1b187750fc20a1c890401d803a025c001801f0072180480f8260803f00e402386d3003e516c025916929cd012e00e801f22ce011c0a38377124e247c0428063158d007e023801d0096007c80680c8803f012c00f801d008500be0178027150a1fba00fc039003e0d2c16a80b0803f01cc01c804700d2012c2ed86d303de1eac00f4073808e00e433b94e70a4e007a025c039217a09a402584f929cd01a602390a88073011c01c801d08ce0e3c034866522fd01a600e80e28097007401840398072011ca45804b217a3e7c05f806910420e7c00f404b803a00e407a8821008e012a01cc01d008e06cc062814729163fe401c89130cce0d7c14d820110aa02a414b8259013209cc1389079274e3ee44638079028201ca071c467071e0326021801e809700c400f4047803a518c00e91670086012a01ec295105a00ae10080c8803b00a437c834f0012004c01581b90b7600f400e80030c9207d40289453008d00760048013005616ec0d6803d037200a41a786f90cbe19240fa801d00a2514c0c5902905020bf4ad240dd80a60a7c4544047835a16ec0148047041242fc1338271020a0bcc661844501ba132a023c18b093100fe02388c7010a086448e80610262086c81f8adb2902))) (q (ReplayFast.packedGroup 4 0x5e00f8015000a011400b80030846081200bc01300e2009c002833f00be4c343e987cf0fa21f5440a87c10e6e1fec3ff802b0d2a019403b818700fa06240108359004618ec2f69363004a127400b801a804b01c425f837100dd008e98687cf0eea184c35f9353055a0094197402180fa017c00986f3006602dc055802c802f42bc067807d21ce0e84057928b1dc64b5a006c00500ae005a002c035125600ec010800d01720012010c029124600840188635003e247401a892b010a3b9c47c8219073e008c1bb8387070a0f5c89680af00c213dc15a9166805300840188635003e24740428ee711f2432c48f85a3018e113414d90d9005100d601080310c6a007c00a80270ae6002c7ad403180320022011c91d010a1bcc01180191252119c44f885d015a00c2011c91d010a008c0724031805223e2017c00b006d008e31a8022805b199c01681bb2b4e3d2466386170c2a20c2016c7750de606ec333832b2b4e47141a18f490be240742ea8040804b0964012402b8c360c3c0494029801645fa012c00d0501008e29b8f3d0041001e00380488043001c493401f800e4c3a00cc00700a90056003854a8027001c0334011800e26d2006c01304fe00ec060800d000e0042006c0130076023c00f8013001a09cc6b7860327b5004e00382730012) (q (ReplayFast.packedGroup 2 0x440034003800201b400f80150006003c006800a80070004036801f002a001400180451332004602b800a80071bc400080c3003e137ca0787d30d862054a858f9b000602d2005c00b1881000600b80050002006c00c8011133223a402b81948037001c00b8003802a001455e8377005d000600180010409) (ReplayFast.packedGroup 0 0x801d00110006000806d003e005400280030026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37243 : (runProg 6 (evenMask 217) (s37243,get4 s37243 0) p37243).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6317 := (m.poolC false [20, 36] [30] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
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
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h34 h38 h40 h48 h82 h86 h88 h90 h96 h100 h102 h108 h112
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u98 := (R u34 Z1712 34)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s37243 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z751 79),Z6028,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2086,Z6814,Z2086,Z2086⟩,⟨(R u90 Z2995 90),Z7466,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4838 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u86 Z1126 86) u88 88),Z6280,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2327,(R Z6947 u88 88),Z2327,Z2327⟩,⟨Z3182,(R Z7581 u40 40),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z434 65),(R Z5220 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,Z6472,Z1388,Z1388⟩,⟨(R u49 (R u34 Z2547 34) 49),Z7080,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3319,Z7709,Z3319,Z3319⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z5657 u32 32) u96 96),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1788 u33 33),Z6710,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2806,(R Z7308 u88 88),Z2806,Z2806⟩,Z3613⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3873,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R (R Z810 u96 96) u112 112),Z6070,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z2133,Z6833,Z2133,Z2133⟩,⟨(R u127 Z3045 127),(R Z7497 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4927 u84 84) u100 100),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1189,Z6342,Z1189,Z1189⟩,⟨(R u48 (R u38 Z2350 38) 48),Z6974,(R u48 (R u38 Z2350 38) 48),(R u48 (R u38 Z2350 38) 48)⟩,⟨Z3214,Z7611,Z3214,Z3214⟩⟩,⟨⟨(R Z483 u26 26),(R (R (R Z5261 u32 32) u84 84) u96 96),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1445 u84 84) u96 96),Z6526,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u113 Z2633 113),(R Z7100 u40 40),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3395,(R Z7769 u40 40),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5730 u32 32) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1871,Z6730,Z1871,Z1871⟩,⟨(R u127 Z2850 127),Z7340,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4428 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z6114 u88 88),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2169,(R Z6866 u40 40),Z2169,Z2169⟩,⟨(R Z3096 u44 44),(R Z7516 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z341 79),(R Z5058 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1267 90),(R Z6388 u88 88),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2381,(R Z7009 u40 40),Z2381,Z2381⟩,⟨(R u63 Z3238 63),Z7635,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z5297 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1500,Z6608,Z1500,Z1500⟩,⟨Z2678,Z7120,Z2678,Z2678⟩,⟨Z3464,(R Z7801 u40 40),Z3464,Z3464⟩⟩,⟨⟨Z702,(R Z5781 u100 100),Z702,Z702⟩,⟨(R u38 Z1933 38),Z6768,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2899,(R Z7382 u40 40),Z2899,Z2899⟩,Z3733⟩⟩,⟨⟨⟨Z166,(R (R Z4757 u32 32) u96 96),Z166,Z166⟩,⟨(R Z1046 u22 22),Z6158,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2241,Z6889,Z2241,Z2241⟩,⟨Z3119,(R (R Z7548 u40 40) u88 88),Z3119,Z3119⟩⟩,⟨⟨Z386,(R (R Z5141 u32 32) u96 96),Z386,Z386⟩,⟨(R u90 (R u82 Z1332 82) 90),Z6434,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u49 Z2509 49),(R Z7054 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3261 127),(R Z7670 u40 40),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z576,(R Z5471 u100 100),Z576,Z576⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6658,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2739 113),(R Z7155 u40 40),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3553,Z7839,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z726 15),Z5982,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2015,(R Z6793 u88 88),Z2015,Z2015⟩,⟨(R u113 Z2952 113),Z7422,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3845,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z755 79),Z6040,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2108 u33 33),Z6818,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z3003,(R Z7473 u40 40),Z3003,Z3003⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4852 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1136,Z6290,Z1136,Z1136⟩,⟨Z2331,(R Z6955 u88 88),Z2331,Z2331⟩,⟨Z3194,Z7586,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z446 65),(R Z5239 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,Z6490,Z1393,Z1393⟩,⟨(R u49 Z2596 49),(R Z7084 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3325,(R Z7715 u40 40),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5662 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1810,Z6716,Z1810,Z1810⟩,⟨(R u63 Z2820 63),(R Z7316 u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3879,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z917,Z6080,Z917,Z917⟩,⟨(R u34 Z2141 34),Z6838,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u127 Z3056 127),(R Z7501 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z300,(R (R Z4955 u32 32) u96 96),Z300,Z300⟩,⟨(R Z1205 u22 22),(R Z6352 u88 88),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u38 Z2356 38),Z6980,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3219,(R Z7616 u40 40),Z3219,Z3219⟩⟩,⟨⟨(R u90 Z488 90),(R (R (R Z5266 u32 32) u84 84) u96 96),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1464,Z6572,Z1464,Z1464⟩,⟨Z2645,Z7105,Z2645,Z2645⟩,⟨Z3415,(R Z7779 u40 40),Z3415,Z3415⟩⟩,⟨⟨Z677,(R (R Z5736 u32 32) u96 96),Z677,Z677⟩,⟨(R u38 Z1880 38),Z6736,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2860,Z7349,Z2860,Z2860⟩,Z3682⟩⟩,⟨⟨⟨Z146,(R (R Z4528 u32 32) u96 96),Z146,Z146⟩,⟨Z977,Z6122,Z977,Z977⟩,⟨Z2181,Z6871,Z2181,Z2181⟩,⟨(R u108 Z3105 108),(R Z7521 u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z349,(R (R Z5063 u84 84) u100 100),Z349,Z349⟩,⟨(R Z1287 u81 81),(R Z6398 u88 88),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R (R Z2396 u102 102) u112 112),Z7015,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 Z3249 127),Z7641,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z5432 u32 32) u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R (R Z1526 u22 22) u26 26) u32 32),Z6618,(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32)⟩,⟨(R (R (R Z2697 u84 84) u100 100) u114 114),Z7126,(R (R (R Z2697 u84 84) u100 100) u114 114),(R (R (R Z2697 u84 84) u100 100) u114 114)⟩,⟨Z3500,Z7813,Z3500,Z3500⟩⟩,⟨⟨Z708,Z5890,Z708,Z708⟩,⟨(R u38 (R u34 Z1943 34) 38),Z6777,(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,⟨(R Z2908 u88 88),Z7394,(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3739⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z4772 u84 84),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨(R u86 Z1053 86),Z6166,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u108 Z2284 108),Z6895,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u63 Z3140 63),(R Z7553 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z397,(R (R Z5146 u32 32) u96 96),Z397,Z397⟩,⟨Z1343,Z6442,Z1343,Z1343⟩,⟨(R u49 (R Z2524 u33 33) 49),Z7066,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u63 Z3265 63),Z7682,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z5600 u32 32) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6670,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2750,Z7160,Z2750,Z2750⟩,⟨Z3561,Z7850,Z3561,Z3561⟩⟩,⟨⟨(R u15 Z732 15),Z5996,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2027,(R Z6798 u88 88),Z2027,Z2027⟩,⟨(R u113 Z2958 113),Z7436,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z760 15),(R Z6048 u88 88),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2115,Z6823,Z2115,Z2115⟩,⟨(R Z3012 u114 114),Z7487,(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨Z247,(R (R Z4857 u32 32) u96 96),Z247,Z247⟩,⟨Z1167,Z6302,Z1167,Z1167⟩,⟨Z2341,Z6960,Z2341,Z2341⟩,⟨Z3198,Z7599,Z3198,Z3198⟩⟩,⟨⟨(R u65 Z452 65),(R Z5246 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1404,Z6504,Z1404,Z1404⟩,⟨(R u49 Z2607 49),(R Z7089 u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3351,Z7721,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5710 u32 32) u96 96) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1814 u100 100),Z6720,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2829,Z7321,Z2829,Z2829⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3883,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z941,Z6092,Z941,Z941⟩,⟨(R u34 Z2153 34),Z6854,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u127 Z3063 127),(R Z7506 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z5004 u32 32) u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1248,(R Z6368 u88 88),Z1248,Z1248⟩,⟨(R u48 (R u38 Z2362 38) 48),(R Z6985 u40 40),(R u48 (R u38 Z2362 38) 48),(R u48 (R u38 Z2362 38) 48)⟩,⟨Z3225,Z7622,Z3225,Z3225⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z5272 u84 84) u100 100),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1490,Z6588,Z1490,Z1490⟩,⟨Z2664,Z7110,Z2664,Z2664⟩,⟨Z3432,Z7792,Z3432,Z3432⟩⟩,⟨⟨Z689,(R (R Z5745 u32 32) u96 96),Z689,Z689⟩,⟨(R Z1919 u102 102),Z6742,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2883 u40 40),Z7368,(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3697⟩⟩,⟨⟨⟨Z155,(R (R Z4548 u32 32) u96 96),Z155,Z155⟩,⟨Z987,Z6136,Z987,Z987⟩,⟨(R (R Z2212 u44 44) u47 47),Z6879,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u108 Z3109 108),(R Z7537 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z370,Z5090,Z370,Z370⟩,⟨(R u90 (R u82 Z1319 82) 90),Z6406,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7020 u40 40),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3253 127),Z7657,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z551 79),Z5453,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u86 Z1534 86),Z6626,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2706 49),Z7142,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3517,(R Z7819 u40 40),Z3517,Z3517⟩⟩,⟨⟨Z715,Z5958,Z715,Z715⟩,⟨(R (R Z1999 u40 40) u47 47),Z6784,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨Z2912,(R (R Z7404 u40 40) u88 88),Z2912,Z2912⟩,Z3759⟩⟩,⟨⟨⟨Z194,(R Z4777 u84 84),Z194,Z194⟩,⟨(R u86 (R u82 Z1107 82) 86),Z6242,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6900,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u127 Z3154 127),(R Z7561 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z403 u88 88),Z5177,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1364,Z6450,Z1364,Z1364⟩,⟨(R u113 Z2534 113),Z7070,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7687,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z5606 u32 32) u96 96),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u38 (R u34 Z1723 34) 38),Z6694,(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨Z2764,Z7168,Z2764,Z2764⟩,Z3582⟩,⟨⟨(R u79 Z743 79),Z6008,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R Z6803 u88 88),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨Z2976,Z7453,Z2976,Z2976⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3863,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u48 (R u15 Z767 15) 48),Z6056,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z2125,Z6828,Z2125,Z2125⟩,⟨(R u63 Z3024 63),(R Z7492 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u38 Z262 38),Z4909,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1179 u88 88),(R Z6322 u40 40),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2345,Z6969,Z2345,Z2345⟩,⟨Z3209,Z7604,Z3209,Z3209⟩⟩,⟨⟨Z472,(R Z5253 u84 84),Z472,Z472⟩,⟨(R u90 Z1423 90),Z6518,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2622 113),(R Z7094 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3359,Z7729,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5715 u32 32) u96 96) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u34 Z1822 34),Z6725,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u127 Z2841 127),Z7334,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4080 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z963,Z6100,Z963,Z963⟩,⟨(R u108 Z2163 108),Z6861,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3086,(R Z7511 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z5010 u32 32) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1260 u26 26),(R (R Z6374 u40 40) u88 88),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u38 Z2366 38),(R Z7002 u40 40),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3229,Z7630,Z3229,Z3229⟩⟩,⟨⟨(R Z507 u66 66),(R Z5290 u84 84),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1494,Z6598,Z1494,Z1494⟩,⟨Z2668,Z7115,Z2668,Z2668⟩,⟨Z3456,Z7796,Z3456,Z3456⟩⟩,⟨⟨Z694,(R (R Z5752 u32 32) u96 96),Z694,Z694⟩,⟨(R u38 (R u34 Z1929 34) 38),Z6747,(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨Z2888,Z7376,Z2888,Z2888⟩,Z3716⟩⟩,⟨⟨⟨Z161,(R Z4734 u84 84),Z161,Z161⟩,⟨Z1023,Z6146,Z1023,Z1023⟩,⟨(R u108 Z2219 108),Z6883,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3114 108),(R Z7543 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z378 u40 40),Z5120,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z6420,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),Z7032,(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩,⟨(R u127 Z3257 127),Z7663,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z562,(R (R Z5458 u32 32) u96 96),Z562,Z562⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z6638 u40 40),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2731 113),Z7150,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3525,(R Z7829 u40 40),Z3525,Z3525⟩⟩,⟨⟨Z720,Z5970,Z720,Z720⟩,⟨Z2006,Z6789,Z2006,Z2006⟩,⟨(R u113 Z2940 113),Z7412,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4783 u84 84),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u86 Z1112 86),Z6250,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2316 u47 47),Z6929,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 Z3165 127),(R Z7565 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z5211 u32 32) u84 84) u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1375,Z6464,Z1375,Z1375⟩,⟨(R u49 Z2542 49),(R Z7075 u40 40),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3295 127),Z7703,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u108 Z604 108),Z5642,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1770,Z6702,Z1770,Z1770⟩,⟨(R u86 Z2783 86),Z7172,(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3593⟩,⟨⟨(R u79 Z747 79),Z6022,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6809,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R Z2989 u26 26),Z7460,(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3831,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z752 79),Z6030,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2087,Z6815,Z2087,Z2087⟩,⟨Z2997,Z7467,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z227 65),(R Z4839 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1129,Z6284,Z1129,Z1129⟩,⟨Z2328,(R Z6948 u88 88),Z2328,Z2328⟩,⟨Z3184,Z7582,Z3184,Z3184⟩⟩,⟨⟨(R u65 Z437 65),(R Z5235 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1389,Z6478,Z1389,Z1389⟩,⟨(R u49 (R u34 Z2549 34) 49),Z7081,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3320,Z7710,Z3320,Z3320⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z5658 u32 32) u96 96),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1789 u33 33),Z6712,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u63 Z2811 63),(R Z7309 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3620⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3874,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u49 (R u1 Z827 1) 49),Z6072,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2134,Z6835,Z2134,Z2134⟩,⟨(R u127 Z3049 127),(R Z7498 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4929 u84 84),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1192,Z6344,Z1192,Z1192⟩,⟨(R u48 Z2351 48),(R Z6975 u40 40),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3215,(R Z7612 u40 40),Z3215,Z3215⟩⟩,⟨⟨(R Z484 u26 26),(R (R (R Z5262 u32 32) u84 84) u96 96),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1447,Z6528,Z1447,Z1447⟩,⟨(R u113 Z2634 113),Z7101,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3399,Z7773,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5731 u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u38 Z1873 38),Z6732,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2852 127),Z7341,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4472 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z969 u81 81),(R Z6116 u88 88),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u108 Z2174 108),(R Z6867 u40 40),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3097 u44 44),(R Z7518 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z343 79),(R Z5060 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1268 90),(R Z6390 u88 88),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2384,Z7012,Z2384,Z2384⟩,⟨(R u63 Z3241 63),(R Z7636 u40 40),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z5301 u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1510,Z6614,Z1510,Z1510⟩,⟨(R (R Z2694 u100 100) u114 114),(R Z7121 u40 40),(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,⟨Z3465,Z7805,Z3465,Z3465⟩⟩,⟨⟨Z704,Z5850,Z704,Z704⟩,⟨(R u38 Z1934 38),(R Z6772 u40 40),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2902,Z7387,Z2902,Z2902⟩,Z3735⟩⟩,⟨⟨⟨Z167,Z4767,Z167,Z167⟩,⟨(R Z1048 u22 22),Z6160,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 Z2271 108),Z6890,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3124,(R (R Z7549 u40 40) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z390,(R (R Z5142 u32 32) u96 96),Z390,Z390⟩,⟨(R u90 (R u82 Z1334 82) 90),Z6438,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u49 Z2511 49),Z7056,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3262 127),(R Z7671 u40 40),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z579,(R (R Z5587 u32 32) u96 96),Z579,Z579⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6662,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2743 113),(R Z7156 u40 40),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3557,Z7841,Z3557,Z3557⟩⟩,⟨⟨(R u15 Z727 15),Z5984,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2016,(R Z6794 u88 88),Z2016,Z2016⟩,⟨(R u113 Z2953 113),Z7426,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3847,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u79 Z757 79),Z6042,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2110,Z6820,Z2110,Z2110⟩,⟨(R u90 Z3004 90),Z7483,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4853 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1148,Z6292,Z1148,Z1148⟩,⟨Z2338,(R Z6956 u88 88),Z2338,Z2338⟩,⟨Z3195,Z7587,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z447 65),(R Z5240 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,Z6492,Z1394,Z1394⟩,⟨(R u49 Z2597 49),(R Z7086 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3327,(R Z7716 u40 40),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z622 15),(R Z5670 u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1811,(R Z6717 u88 88),Z1811,Z1811⟩,⟨(R u63 Z2821 63),(R Z7317 u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z922,Z6086,Z922,Z922⟩,⟨(R u34 Z2144 34),(R Z6849 u40 40),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u127 Z3057 127),(R Z7503 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4980 u32 32) u96 96),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z6354 u88 88),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R u48 (R u38 Z2359 38) 48),Z6981,(R u48 (R u38 Z2359 38) 48),(R u48 (R u38 Z2359 38) 48)⟩,⟨Z3220,(R Z7617 u40 40),Z3220,Z3220⟩⟩,⟨⟨Z489,(R (R (R Z5267 u32 32) u84 84) u96 96),Z489,Z489⟩,⟨Z1470,(R Z6576 u40 40),Z1470,Z1470⟩,⟨Z2647,Z7106,Z2647,Z2647⟩,⟨Z3417,(R Z7780 u40 40),Z3417,Z3417⟩⟩,⟨⟨Z679,(R (R Z5737 u32 32) u96 96),Z679,Z679⟩,⟨Z1911,Z6737,Z1911,Z1911⟩,⟨Z2872,Z7350,Z2872,Z2872⟩,Z3683⟩⟩,⟨⟨⟨Z148,(R (R Z4532 u32 32) u96 96),Z148,Z148⟩,⟨Z978,Z6124,Z978,Z978⟩,⟨(R Z2187 u98 98),Z6872,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3106,(R (R Z7532 u40 40) u88 88),Z3106,Z3106⟩⟩,⟨⟨Z353,(R Z5066 u84 84),Z353,Z353⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z6400 u88 88),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R Z2397 u112 112),(R Z7016 u40 40),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3250 127),Z7642,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z544 79),Z5442,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z6620,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u114 114),Z7127,(R (R (R Z2699 u84 84) u100 100) u114 114),(R (R (R Z2699 u84 84) u100 100) u114 114)⟩,⟨Z3501,Z7815,Z3501,Z3501⟩⟩,⟨⟨Z710,Z5918,Z710,Z710⟩,⟨(R (R u38 Z1948 38) u40 40),Z6778,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R Z2909 u88 88),Z7395,(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3741⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z4773 u32 32) u84 84) u96 96),(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨(R u86 Z1057 86),Z6168,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z6897,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R u127 Z3151 127),(R Z7554 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z5147 u32 32) u96 96),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1344,Z6444,Z1344,Z1344⟩,⟨(R u113 Z2530 113),Z7067,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3266 63),Z7683,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z5601 u32 32) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6672,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2753,Z7161,Z2753,Z2753⟩,⟨Z3572,Z7851,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z735 15),Z6000,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2028,(R (R Z6799 u40 40) u88 88),Z2028,Z2028⟩,⟨Z2961,(R Z7437 u40 40),Z2961,Z2961⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3858,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u48 (R u15 Z762 15) 48),Z6050,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z2116,Z6825,Z2116,Z2116⟩,⟨Z3018,Z7488,Z3018,Z3018⟩⟩,⟨⟨(R u38 Z251 38),(R (R Z4858 u32 32) u96 96),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1168,Z6306,Z1168,Z1168⟩,⟨Z2342,Z6962,Z2342,Z2342⟩,⟨Z3200,Z7601,Z3200,Z3200⟩⟩,⟨⟨Z455,(R (R (R Z5247 u32 32) u84 84) u96 96),Z455,Z455⟩,⟨Z1414,(R Z6506 u40 40),Z1414,Z1414⟩,⟨(R u49 Z2608 49),(R Z7091 u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3352,Z7722,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5711 u32 32) u96 96) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1815 u100 100),Z6722,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2834 127),Z7323,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3885,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z960,Z6094,Z960,Z960⟩,⟨(R u34 Z2154 34),Z6855,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z3068,(R Z7508 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z5005 u32 32) u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1256 u26 26),(R Z6370 u88 88),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u48 (R u38 Z2363 38) 48),Z6989,(R u48 (R u38 Z2363 38) 48),(R u48 (R u38 Z2363 38) 48)⟩,⟨Z3226,Z7627,Z3226,Z3226⟩⟩,⟨⟨Z498,(R (R Z5274 u84 84) u100 100),Z498,Z498⟩,⟨Z1491,Z6590,Z1491,Z1491⟩,⟨Z2665,(R Z7111 u40 40),Z2665,Z2665⟩,⟨Z3434,Z7793,Z3434,Z3434⟩⟩,⟨⟨Z690,(R (R Z5746 u32 32) u96 96),Z690,Z690⟩,⟨(R Z1920 u102 102),Z6744,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2884 u40 40),Z7369,(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3703⟩⟩,⟨⟨⟨Z158,(R (R Z4549 u32 32) u96 96),Z158,Z158⟩,⟨Z988,Z6138,Z988,Z988⟩,⟨(R (R Z2214 u44 44) u47 47),Z6880,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u108 Z3111 108),(R Z7538 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z5091 u32 32) u96 96),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z6414,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7021 u40 40),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3254 127),Z7658,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5454 u32 32) u96 96) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u86 Z1535 86),Z6628,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2707 49),Z7143,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3519,(R Z7822 u40 40),Z3519,Z3519⟩⟩,⟨⟨Z717,Z5960,Z717,Z717⟩,⟨(R (R Z2001 u40 40) u47 47),Z6785,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u49 Z2920 49),(R Z7407 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4779 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z6244,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),Z6920,(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨(R u127 Z3162 127),(R Z7562 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z404 u88 88),Z5186,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1366,Z6458,Z1366,Z1366⟩,⟨(R u113 Z2535 113),Z7071,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7698 u40 40),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z5607 u32 32) u96 96),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u38 (R u34 Z1729 34) 38),Z6696,(R u38 (R u34 Z1729 34) 38),(R u38 (R u34 Z1729 34) 38)⟩,⟨(R u38 Z2767 38),Z7169,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3585⟩,⟨⟨(R u79 Z744 79),Z6014,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z6804 u88 88),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨Z2977,Z7457,Z2977,Z2977⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3864,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z785 79),Z6058,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2128,Z6830,Z2128,Z2128⟩,⟨(R u63 Z3025 63),(R Z7493 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u38 Z265 38),(R (R Z4910 u32 32) u96 96),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R Z1180 u88 88),Z6326,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2347,Z6970,Z2347,Z2347⟩,⟨Z3210,Z7608,Z3210,Z3210⟩⟩,⟨⟨(R Z480 u26 26),(R Z5255 u84 84),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1424 90),Z6520,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2623 113),Z7096,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3372,Z7730,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5716 u32 32) u96 96) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1828,Z6727,Z1828,Z1828⟩,⟨(R u127 Z2846 127),Z7335,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4148 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z964 u81 81) u84 84),Z6106,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u108 Z2165 108),Z6862,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3092 u44 44),(R Z7513 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z5011 u32 32) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1262 90),(R Z6378 u88 88),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2367,Z7006,Z2367,Z2367⟩,⟨(R u63 Z3233 63),Z7631,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z512,(R Z5292 u84 84),Z512,Z512⟩,⟨Z1495,Z6600,Z1495,Z1495⟩,⟨Z2669,Z7116,Z2669,Z2669⟩,⟨Z3458,(R Z7797 u40 40),Z3458,Z3458⟩⟩,⟨⟨Z695,(R Z5766 u100 100),Z695,Z695⟩,⟨(R u38 (R u34 Z1930 34) 38),(R Z6765 u88 88),(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨Z2891,(R Z7379 u40 40),Z2891,Z2891⟩,Z3719⟩⟩,⟨⟨⟨Z163,(R (R Z4740 u32 32) u96 96),Z163,Z163⟩,⟨Z1037,Z6148,Z1037,Z1037⟩,⟨(R u108 Z2223 108),Z6886,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3115,(R Z7544 u88 88),Z3115,Z3115⟩⟩,⟨⟨(R Z379 u40 40),(R (R Z5127 u32 32) u96 96),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z6424 u40 40),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),Z7034,(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨(R u127 Z3258 127),Z7664,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z565,(R (R Z5461 u32 32) u96 96),Z565,Z565⟩,⟨(R u90 Z1545 90),(R Z6642 u40 40),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2732 113),Z7151,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3536,(R Z7830 u40 40),Z3536,Z3536⟩⟩,⟨⟨Z721,(R Z5974 u88 88),Z721,Z721⟩,⟨Z2007,Z6790,Z2007,Z2007⟩,⟨(R u113 Z2943 113),Z7414,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4802 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z6260,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R Z2318 u47 47),Z6931,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3166 127),(R Z7566 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5212 u84 84) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1376,(R Z6466 u40 40),Z1376,Z1376⟩,⟨(R u49 Z2543 49),Z7076,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R (R Z3316 u96 96) u112 112),Z7704,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u108 Z606 108),(R (R (R Z5653 u32 32) u96 96) u100 100),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1772,Z6704,Z1772,Z1772⟩,⟨(R u86 Z2788 86),Z7299,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3595⟩,⟨⟨(R u79 Z748 79),Z6024,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z6810,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R Z2990 u26 26),Z7462,(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3832,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z753 79),Z6032,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2099,Z6816,Z2099,Z2099⟩,⟨(R u90 Z2998 90),(R Z7470 u40 40),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4849 u32 32) u96 96) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1130,Z6286,Z1130,Z1130⟩,⟨Z2329,(R Z6951 u88 88),Z2329,Z2329⟩,⟨Z3188,Z7584,Z3188,Z3188⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5236 u32 32) u84 84) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1390,Z6482,Z1390,Z1390⟩,⟨Z2594,(R Z7082 u88 88),Z2594,Z2594⟩,⟨Z3323,Z7711,Z3323,Z3323⟩⟩,⟨⟨Z612,(R (R Z5660 u32 32) u96 96),Z612,Z612⟩,⟨Z1808,Z6713,Z1808,Z1808⟩,⟨(R u63 Z2814 63),(R (R Z7313 u40 40) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3632⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z6073 u40 40),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2135,Z6836,Z2135,Z2135⟩,⟨(R u127 Z3050 127),(R Z7499 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4931 u84 84),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1201,Z6346,Z1201,Z1201⟩,⟨(R u38 Z2353 38),Z6978,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3216,(R Z7614 u40 40),Z3216,Z3216⟩⟩,⟨⟨(R Z485 u26 26),(R (R (R Z5263 u32 32) u84 84) u96 96),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1452,Z6530,Z1452,Z1452⟩,⟨(R u113 Z2635 113),Z7103,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3412,Z7775,Z3412,Z3412⟩⟩,⟨⟨Z669,(R (R Z5733 u32 32) u96 96),Z669,Z669⟩,⟨(R u38 Z1874 38),(R Z6734 u88 88),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2855,Z7344,Z2855,Z2855⟩,Z3675⟩⟩,⟨⟨⟨Z139,(R (R (R Z4516 u32 32) u96 96) u100 100),Z139,Z139⟩,⟨Z975,Z6118,Z975,Z975⟩,⟨(R u108 Z2175 108),(R Z6868 u40 40),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3099,(R Z7519 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z344 79),(R Z5061 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1271 90),(R Z6394 u88 88),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2393,Z7013,Z2393,Z2393⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7639,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z5306 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R Z1522 u22 22) u26 26) u32 32),Z6616,(R (R (R Z1522 u22 22) u26 26) u32 32),(R (R (R Z1522 u22 22) u26 26) u32 32)⟩,⟨(R (R Z2695 u84 84) u114 114),Z7124,(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,⟨Z3467,Z7806,Z3467,Z3467⟩⟩,⟨⟨Z705,Z5868,Z705,Z705⟩,⟨(R u38 (R u34 Z1941 34) 38),Z6775,(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨Z2906,Z7392,Z2906,Z2906⟩,Z3737⟩⟩,⟨⟨⟨Z172,(R Z4769 u84 84),Z172,Z172⟩,⟨(R u86 Z1051 86),Z6162,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u108 Z2272 108),Z6893,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u63 Z3127 63),(R (R Z7550 u40 40) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z392,(R (R Z5143 u32 32) u96 96),Z392,Z392⟩,⟨(R u90 Z1337 90),Z6440,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u49 Z2515 49),Z7057,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3263 127),(R Z7672 u40 40),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z582,Z5597,Z582,Z582⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6664,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2744 113),(R Z7157 u40 40),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3559,Z7842,Z3559,Z3559⟩⟩,⟨⟨(R u15 Z728 15),Z5986,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2024,(R Z6795 u88 88),Z2024,Z2024⟩,⟨(R u113 Z2955 113),(R Z7427 u40 40),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3848,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z758,Z6044,Z758,Z758⟩,⟨Z2112,Z6821,Z2112,Z2112⟩,⟨(R u90 Z3007 90),Z7484,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4854 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1153,(R Z6294 u88 88),Z1153,Z1153⟩,⟨Z2339,(R Z6957 u88 88),Z2339,Z2339⟩,⟨Z3196,Z7597,Z3196,Z3196⟩⟩,⟨⟨(R u65 Z449 65),(R Z5241 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1402,Z6498,Z1402,Z1402⟩,⟨(R u49 Z2598 49),(R Z7087 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3335,(R Z7717 u40 40),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z630 15),(R Z5671 u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1812 u100 100),Z6718,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2823 63),(R Z7318 u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z935,Z6088,Z935,Z935⟩,⟨(R u34 Z2145 34),Z6850,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u127 Z3061 127),(R Z7504 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4991 u32 32) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1235,(R Z6358 u88 88),Z1235,Z1235⟩,⟨(R u48 Z2360 48),Z6983,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3223,Z7620,Z3223,Z3223⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z5269 u84 84) u100 100),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1471,Z6580,Z1471,Z1471⟩,⟨Z2656,Z7107,Z2656,Z2656⟩,⟨Z3418,(R Z7781 u40 40),Z3418,Z3418⟩⟩,⟨⟨Z683,(R (R Z5740 u32 32) u96 96),Z683,Z683⟩,⟨Z1912,Z6739,Z1912,Z1912⟩,⟨(R Z2880 u40 40),Z7352,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3684⟩⟩,⟨⟨⟨Z150,(R (R Z4536 u32 32) u96 96),Z150,Z150⟩,⟨Z979,Z6126,Z979,Z979⟩,⟨Z2189,Z6873,Z2189,Z2189⟩,⟨(R u108 Z3107 108),(R Z7535 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z359,(R Z5068 u84 84),Z359,Z359⟩,⟨(R u90 Z1317 90),Z6402,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z7018 u40 40),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3251 127),(R Z7653 u40 40),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z5443 u32 32) u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 Z1532 90),Z6622,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2700,(R Z7138 u40 40),Z2700,Z2700⟩,⟨Z3503,Z7816,Z3503,Z3503⟩⟩,⟨⟨Z711,Z5954,Z711,Z711⟩,⟨Z1977,(R Z6779 u88 88),Z1977,Z1977⟩,⟨(R Z2910 u88 88),(R Z7399 u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3756⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),(R (R Z4774 u84 84) u100 100),(R (R (R Z191 u66 66) u84 84) u100 100),(R (R (R Z191 u66 66) u84 84) u100 100)⟩,⟨(R u86 Z1058 86),Z6234,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),Z6898,(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨(R u127 Z3152 127),(R Z7555 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z401,(R Z5156 u100 100),Z401,Z401⟩,⟨Z1345,Z6446,Z1345,Z1345⟩,⟨(R u113 Z2531 113),(R Z7068 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7684,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z5602 u32 32) u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6690,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u38 Z2756 38),Z7162,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3575,Z7852,Z3575,Z3575⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z6002 u40 40),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z2029,(R Z6800 u88 88),Z2029,Z2029⟩,⟨Z2965,Z7440,Z2965,Z2965⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3860,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z763 15),Z6052,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2121,Z6826,Z2121,Z2121⟩,⟨(R u63 Z3019 63),(R Z7489 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u38 Z256 38),Z4888,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R Z1176 u88 88),Z6317,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2343,(R Z6964 u40 40),Z2343,Z2343⟩,⟨Z3201,Z7602,Z3201,Z3201⟩⟩,⟨⟨Z459,(R (R Z5248 u84 84) u100 100),Z459,Z459⟩,⟨(R (R Z1415 u26 26) u32 32),Z6510,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u49 Z2610 49),(R Z7092 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3355,Z7727,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5712 u32 32) u96 96) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1817,Z6723,Z1817,Z1817⟩,⟨(R u127 Z2837 127),Z7331,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3930 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z961,Z6096,Z961,Z961⟩,⟨Z2155,(R Z6856 u40 40),Z2155,Z2155⟩,⟨Z3071,(R Z7509 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z5006 u32 32) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1257 u26 26),(R Z6372 u88 88),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u48 Z2364 48),Z6990,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3227,Z7628,Z3227,Z3227⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z5276 u84 84) u100 100),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1492,Z6592,Z1492,Z1492⟩,⟨Z2666,Z7112,Z2666,Z2666⟩,⟨Z3439,Z7794,Z3439,Z3439⟩⟩,⟨⟨Z691,(R (R Z5750 u32 32) u96 96),Z691,Z691⟩,⟨(R Z1922 u102 102),Z6745,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2885 u40 40),(R Z7370 u40 40),(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3704⟩⟩,⟨⟨⟨Z159,(R (R Z4552 u32 32) u96 96),Z159,Z159⟩,⟨Z989,Z6140,Z989,Z989⟩,⟨(R u108 Z2217 108),Z6881,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3112,(R (R Z7539 u40 40) u88 88),Z3112,Z3112⟩⟩,⟨⟨(R Z376 u40 40),Z5095,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z6416,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7026,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3255 127),Z7659,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5456 u32 32) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1536,(R Z6632 u40 40),Z1536,Z1536⟩,⟨(R u49 Z2719 49),Z7144,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3521,(R Z7827 u40 40),Z3521,Z3521⟩⟩,⟨⟨Z718,Z5966,Z718,Z718⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z6786 u40 40),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u49 Z2921 49),(R Z7408 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4781 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z6246,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),Z6921,(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,⟨(R u127 Z3163 127),(R Z7563 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z405 u88 88),Z5192,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1369,Z6460,Z1369,Z1369⟩,⟨(R u113 Z2537 113),Z7073,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3291 127),Z7701,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u108 Z601 108),(R Z5611 u100 100),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z6698,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R Z2775 u22 22),Z7170,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3589⟩,⟨⟨(R u79 Z745 79),Z6018,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6805 u88 88),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R Z2987 u26 26),Z7458,(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3866,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u79 Z786 79),Z6060,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2130,Z6831,Z2130,Z2130⟩,⟨(R u63 Z3036 63),(R (R Z7494 u40 40) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4925 u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1181,Z6334,Z1181,Z1181⟩,⟨Z2348,Z6971,Z2348,Z2348⟩,⟨Z3211,Z7609,Z3211,Z3211⟩⟩,⟨⟨Z481,(R (R (R (R Z5258 u32 32) u84 84) u96 96) u100 100),Z481,Z481⟩,⟨Z1430,Z6522,Z1430,Z1430⟩,⟨(R u113 Z2624 113),Z7098,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3375,Z7731,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5725 u32 32) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u34 Z1834 34),Z6728,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u127 Z2847 127),(R Z7336 u40 40),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4212 u32 32) u84 84) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z965 u81 81) u84 84),Z6108,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u108 Z2166 108),(R Z6863 u40 40),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3094 u44 44),(R Z7514 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z335 79),(R Z5014 u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1264 90),(R Z6380 u88 88),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u38 Z2368 38),Z7007,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3234 63),Z7632,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z5295 u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1496,(R Z6602 u40 40),Z1496,Z1496⟩,⟨Z2670,Z7117,Z2670,Z2670⟩,⟨Z3460,(R Z7799 u40 40),Z3460,Z3460⟩⟩,⟨⟨Z696,(R Z5771 u100 100),Z696,Z696⟩,⟨(R u38 (R u34 Z1931 34) 38),Z6766,(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨Z2896,(R Z7380 u40 40),Z2896,Z2896⟩,Z3721⟩⟩,⟨⟨⟨Z164,(R Z4751 u84 84),Z164,Z164⟩,⟨(R Z1044 u22 22),Z6154,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u108 Z2224 108),(R Z6887 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3116 108),(R Z7545 u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z380,(R (R (R Z5138 u32 32) u96 96) u100 100),Z380,Z380⟩,⟨(R u90 (R u82 Z1329 82) 90),Z6426,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z7035,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u127 Z3259 127),Z7665,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z567,(R (R Z5462 u32 32) u96 96),Z567,Z567⟩,⟨(R u86 Z1546 86),(R Z6644 u40 40),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2733 113),(R Z7152 u40 40),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3546,(R Z7831 u40 40),Z3546,Z3546⟩⟩,⟨⟨Z722,(R Z5976 u88 88),Z722,Z722⟩,⟨Z2009,Z6791,Z2009,Z2009⟩,⟨(R u113 Z2946 113),Z7415,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4807,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z6268 u40 40),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R Z2319 u47 47),Z6938,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3175,Z7577,Z3175,Z3175⟩⟩,⟨⟨(R u1 Z415 1),(R Z5215 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1381,(R Z6468 u40 40),Z1381,Z1381⟩,⟨(R u49 (R u34 Z2544 34) 49),Z7078,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3317,(R Z7705 u40 40),Z3317,Z3317⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z5655 u32 32) u96 96),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1773,Z6706,Z1773,Z1773⟩,⟨(R u86 Z2794 86),Z7305,(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3598⟩,⟨⟨(R u79 Z749 79),Z6025,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2083,(R Z6811 u40 40),Z2083,Z2083⟩,⟨(R Z2991 u26 26),Z7464,(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3842,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z754 79),Z6038,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2107 u33 33),Z6817,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u90 Z3001 90),(R Z7471 u40 40),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4851 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1133,Z6288,Z1133,Z1133⟩,⟨Z2330,(R (R Z6952 u40 40) u88 88),Z2330,Z2330⟩,⟨Z3190,Z7585,Z3190,Z3190⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5237 u84 84) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1392,Z6486,Z1392,Z1392⟩,⟨(R u49 Z2595 49),(R Z7083 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3324,(R Z7714 u40 40),Z3324,Z3324⟩⟩,⟨⟨Z618,(R (R Z5661 u32 32) u96 96),Z618,Z618⟩,⟨Z1809,Z6715,Z1809,Z1809⟩,⟨(R u63 Z2815 63),(R Z7314 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3878,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z6078,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2136,Z6837,Z2136,Z2136⟩,⟨(R u127 Z3051 127),(R Z7500 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),(R Z4936 u84 84),(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨(R (R Z1204 u22 22) u32 32),(R Z6350 u88 88),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2355,Z6979,Z2355,Z2355⟩,⟨Z3217,(R Z7615 u40 40),Z3217,Z3217⟩⟩,⟨⟨Z486,(R (R (R Z5265 u32 32) u84 84) u96 96),Z486,Z486⟩,⟨Z1454,Z6532,Z1454,Z1454⟩,⟨(R u113 Z2636 113),Z7104,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3413,(R Z7778 u40 40),Z3413,Z3413⟩⟩,⟨⟨Z671,(R (R Z5735 u32 32) u96 96),Z671,Z671⟩,⟨(R u38 Z1879 38),Z6735,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2859,(R Z7346 u40 40),Z2859,Z2859⟩,Z3680⟩⟩,⟨⟨⟨Z141,(R (R Z4524 u32 32) u96 96),Z141,Z141⟩,⟨Z976,Z6120,Z976,Z976⟩,⟨(R u108 Z2178 108),Z6870,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u108 Z3100 108),(R Z7520 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5062 u32 32) u84 84) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1277,(R Z6396 u88 88),Z1277,Z1277⟩,⟨(R (R Z2395 u102 102) u112 112),Z7014,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u127 Z3248 127),Z7640,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z5310 u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1525 u22 22) u26 26),Z6617,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R (R (R Z2696 u84 84) u100 100) u114 114),Z7125,(R (R (R Z2696 u84 84) u100 100) u114 114),(R (R (R Z2696 u84 84) u100 100) u114 114)⟩,⟨Z3498,Z7812,Z3498,Z3498⟩⟩,⟨⟨Z706,Z5872,Z706,Z706⟩,⟨(R u38 (R u34 Z1942 34) 38),Z6776,(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,⟨(R Z2907 u88 88),Z7393,(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3738⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R Z4771 u84 84),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨(R u86 Z1052 86),Z6164,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u108 Z2278 108),(R Z6894 u40 40),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3128 63),(R (R Z7551 u40 40) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z394,(R (R Z5145 u32 32) u96 96),Z394,Z394⟩,⟨Z1341,Z6441,Z1341,Z1341⟩,⟨(R u49 Z2518 49),Z7062,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3264,Z7677,Z3264,Z3264⟩⟩,⟨⟨(R Z587 u44 44),(R (R (R Z5598 u32 32) u96 96) u100 100),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6668,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2745 113),Z7159,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3560,Z7849,Z3560,Z3560⟩⟩,⟨⟨(R u15 Z731 15),Z5994,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2025,(R Z6797 u88 88),Z2025,Z2025⟩,⟨(R u113 Z2956 113),Z7430,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3849,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z759 15),(R Z6046 u88 88),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2113,(R Z6822 u40 40),Z2113,Z2113⟩,⟨(R u90 Z3010 90),Z7486,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z244,(R (R Z4856 u32 32) u96 96),Z244,Z244⟩,⟨Z1154,Z6298,Z1154,Z1154⟩,⟨Z2340,(R Z6958 u88 88),Z2340,Z2340⟩,⟨Z3197,(R Z7598 u40 40),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z450 65),(R Z5245 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1403,Z6500,Z1403,Z1403⟩,⟨(R u49 Z2606 49),(R (R Z7088 u40 40) u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3341,Z7720,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z631 15),(R (R (R Z5709 u32 32) u96 96) u100 100),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1813 u100 100),Z6719,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2826 63),(R Z7319 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3882,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z940,Z6090,Z940,Z940⟩,⟨Z2146,Z6852,Z2146,Z2146⟩,⟨(R u127 Z3062 127),(R (R Z7505 u40 40) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z5002 u32 32) u96 96) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1247,(R Z6366 u88 88),Z1247,Z1247⟩,⟨(R u48 Z2361 48),Z6984,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3224,Z7621,Z3224,Z3224⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z5270 u84 84) u100 100),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1473,Z6586,Z1473,Z1473⟩,⟨Z2663,Z7109,Z2663,Z2663⟩,⟨Z3420,Z7791,Z3420,Z3420⟩⟩,⟨⟨Z688,(R (R Z5742 u32 32) u96 96),Z688,Z688⟩,⟨(R Z1918 u102 102),(R Z6741 u40 40),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2882 u40 40),(R Z7363 u40 40),(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3688⟩⟩,⟨⟨⟨Z152,(R (R Z4544 u32 32) u96 96),Z152,Z152⟩,⟨Z980,Z6134,Z980,Z980⟩,⟨(R (R Z2210 u44 44) u47 47),Z6878,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3108,(R Z7536 u88 88),Z3108,Z3108⟩⟩,⟨⟨Z365,(R Z5072 u84 84),Z365,Z365⟩,⟨(R u90 Z1318 90),Z6405,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z7019 u40 40),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3252 127),Z7656,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z5444 u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1533 90),Z6624,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2701 49),Z7139,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3505,Z7817,Z3505,Z3505⟩⟩,⟨⟨Z712,Z5956,Z712,Z712⟩,⟨Z1989,Z6782,Z1989,Z1989⟩,⟨(R Z2911 u88 88),(R Z7403 u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z3758⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u84 84) u100 100),(R Z4776 u84 84),(R (R (R Z193 u66 66) u84 84) u100 100),(R (R (R Z193 u66 66) u84 84) u100 100)⟩,⟨(R Z1075 u81 81),(R Z6238 u88 88),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R (R u108 Z2291 108) u112 112),Z6899,(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨(R u127 Z3153 127),(R Z7556 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z402 u88 88),Z5173,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1362,Z6448,Z1362,Z1362⟩,⟨(R u113 Z2532 113),Z7069,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3269 63),Z7685,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z593,(R (R Z5605 u32 32) u96 96),Z593,Z593⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6692,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u38 Z2761 38),Z7167,(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3578⟩,⟨⟨(R u79 Z742 79),(R Z6004 u40 40),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2066,(R Z6802 u88 88),Z2066,Z2066⟩,⟨Z2971,Z7442,Z2971,Z2971⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3861,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u48 (R u15 Z765 15) 48),Z6054,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z2122,Z6827,Z2122,Z2122⟩,⟨(R u63 Z3023 63),(R Z7490 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u38 Z260 38),(R Z4904 u84 84),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R Z1177 u88 88),Z6318,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2344,Z6968,Z2344,Z2344⟩,⟨Z3208,Z7603,Z3208,Z3208⟩⟩,⟨⟨Z460,(R Z5251 u84 84),Z460,Z460⟩,⟨(R Z1418 u26 26),Z6512,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2621 113),(R Z7093 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3357,Z7728,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5714 u32 32) u96 96) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u34 Z1821 34),(R Z6724 u40 40),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u127 Z2840 127),Z7332,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4008 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z962,Z6098,Z962,Z962⟩,⟨(R u34 Z2156 34),Z6860,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z3082,(R Z7510 u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z5009 u32 32) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1259 u26 26),(R (R Z6373 u40 40) u88 88),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u38 Z2365 38),Z6991,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3228,Z7629,Z3228,Z3228⟩⟩,⟨⟨(R u90 Z504 90),(R Z5285 u84 84),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1493,Z6596,Z1493,Z1493⟩,⟨Z2667,Z7114,Z2667,Z2667⟩,⟨Z3452,Z7795,Z3452,Z3452⟩⟩,⟨⟨Z693,(R (R Z5751 u32 32) u96 96),Z693,Z693⟩,⟨Z1923,Z6746,Z1923,Z1923⟩,⟨Z2886,Z7374,Z2886,Z2886⟩,Z3706⟩⟩,⟨⟨⟨Z160,(R Z4580 u100 100),Z160,Z160⟩,⟨Z990,(R Z6144 u40 40),Z990,Z990⟩,⟨(R u108 Z2218 108),Z6882,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3113 108),(R Z7542 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z5116 u32 32) u96 96),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u90 Z1324 90),Z6418,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),Z7031,(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48)⟩,⟨(R u127 Z3256 127),(R Z7660 u40 40),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5457 u32 32) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z6637 u40 40),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2727 113),Z7149,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3524,(R Z7828 u40 40),Z3524,Z3524⟩⟩,⟨⟨Z719,Z5968,Z719,Z719⟩,⟨Z2004,Z6787,Z2004,Z2004⟩,⟨(R u49 Z2932 49),(R Z7410 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4782 u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u86 Z1110 86),Z6248,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2295,(R Z6925 u40 40),Z2295,Z2295⟩,⟨(R u127 Z3164 127),(R Z7564 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z406,(R Z5209 u84 84),Z406,Z406⟩,⟨Z1370,Z6462,Z1370,Z1370⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z7074,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨(R u127 Z3292 127),Z7702,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z602,Z5625,Z602,Z602⟩,⟨Z1765,Z6700,Z1765,Z1765⟩,⟨Z2781,Z7171,Z2781,Z2781⟩,Z3591⟩,⟨⟨(R u79 Z746 79),Z6020,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z2080 u102 102) u112 112),Z6807,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R Z2988 u26 26),Z7459,(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z789 79),Z6068,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2131,(R Z6832 u40 40),Z2131,Z2131⟩,⟨(R u63 Z3037 63),(R Z7495 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z275,(R (R (R Z4926 u32 32) u84 84) u96 96),Z275,Z275⟩,⟨Z1188,Z6338,Z1188,Z1188⟩,⟨(R u48 Z2349 48),Z6973,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3213,Z7610,Z3213,Z3213⟩⟩,⟨⟨(R Z482 u26 26),(R (R (R Z5260 u32 32) u84 84) u96 96),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1436 90),Z6525,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2632 113),Z7099,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3376,Z7732,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5729 u32 32) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1843 u40 40) u44 44),Z6729,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u127 Z2849 127),Z7339,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4328 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z966 u81 81) u84 84),Z6110,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2168,(R Z6865 u40 40),Z2168,Z2168⟩,⟨(R Z3095 u44 44),(R (R Z7515 u40 40) u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z340 79),Z5041,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1265 90),(R Z6386 u88 88),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2380,Z7008,Z2380,Z2380⟩,⟨(R u63 Z3237 63),Z7634,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z5296 u84 84),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1497,(R Z6604 u40 40),Z1497,Z1497⟩,⟨Z2671,Z7119,Z2671,Z2671⟩,⟨Z3463,(R Z7800 u40 40),Z3463,Z3463⟩⟩,⟨⟨Z697,(R Z5772 u100 100),Z697,Z697⟩,⟨(R u38 Z1932 38),Z6767,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2897,(R Z7381 u40 40),Z2897,Z2897⟩,Z3722⟩⟩,⟨⟨⟨Z165,Z4756,Z165,Z165⟩,⟨(R Z1045 u22 22),Z6156,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u108 Z2225 108),Z6888,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u108 Z3117 108),(R (R Z7546 u40 40) u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z383,(R (R Z5140 u32 32) u96 96),Z383,Z383⟩,⟨(R u90 (R u82 Z1331 82) 90),Z6428,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),Z7036,(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,⟨(R u127 Z3260 127),(R Z7669 u40 40),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z573,(R (R Z5463 u32 32) u96 96),Z573,Z573⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6652 u40 40),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2738 113),(R Z7154 u40 40),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3547,(R Z7832 u40 40),Z3547,Z3547⟩⟩,⟨⟨Z723,Z5978,Z723,Z723⟩,⟨Z2010,Z6792,Z2010,Z2010⟩,⟨(R u113 Z2947 113),Z7421,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4827 u32 32) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z6272,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2326,Z6945,Z2326,Z2326⟩,⟨Z3177,Z7579,Z3177,Z3177⟩⟩,⟨⟨(R u1 Z426 1),(R Z5216 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1382,Z6470,Z1382,Z1382⟩,⟨(R u49 Z2546 49),Z7079,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3318,Z7708,Z3318,Z3318⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z5656 u32 32) u96 96),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1787 u33 33),Z6708,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R (R Z2800 u102 102) u114 114),(R Z7307 u88 88),(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,Z3604⟩,⟨⟨(R u79 Z750 79),Z6026,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2084,Z6812,Z2084,Z2084⟩,⟨Z2992,Z7465,Z2992,Z2992⟩,Z3829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37243 ok37243)
