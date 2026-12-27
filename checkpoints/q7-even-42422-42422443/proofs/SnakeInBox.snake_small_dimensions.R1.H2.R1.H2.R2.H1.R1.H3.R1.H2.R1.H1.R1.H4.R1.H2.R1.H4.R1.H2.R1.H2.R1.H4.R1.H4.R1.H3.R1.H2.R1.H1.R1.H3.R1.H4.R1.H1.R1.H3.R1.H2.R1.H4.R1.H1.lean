import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s34857 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211601) (lf 108858899480612) (lf 57349)) (node (lf 1466531) (lf 6420223621556246741008) (lf 1466531) (lf 1466531)) (node (lf 44535120453641) (lf 954876376337989704) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129722695761) (lf 134153237332048) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1138699) (lf 3539325) (lf 909834881834975280) (lf 1138699)) (node (lf 10994736881380117200906) (lf 927827290380009496) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102157552558725185994768402) (lf 12818087944) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880279) (lf 1044932977064558600) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187982) (lf 1116982328255512604) (lf 103361341423676) (lf 1187982)) (node (lf 12685090965) (lf 6715398554930970476572) (lf 12685090965) (lf 12685090965)) (node (lf 1794261) (lf 1044940126843371540) (lf 1794261) (lf 1794261)) (node (lf 1007711) (lf 909804095509233676) (lf 1007711) (lf 1007711))) (node (node (lf 6107127819) (lf 131948912115747) (lf 6107127819) (lf 6107127819)) (node (lf 1548349) (lf 9298122875837170237480) (lf 1548349) (lf 1548349)) (node (lf 15503777959) (lf 882803389875388466) (lf 15503777959) (lf 15503777959)) (node (lf 3162407) (lf 846758101054357524) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3359067) (lf 91266713255974) (lf 1335435)) (node (lf 100617059377319) (lf 8043564121643404345360) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053962173398212802) (lf 1117012562409111624) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1990771) (lf 846753699786227720) (lf 1990771) (lf 1990771))) (node (node (lf 13624500363) (lf 783715955024183312) (lf 115455969345584) (lf 13624500363)) (node (lf 1433647) (lf 981880382318559256) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 6375997448) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130793) (lf 107757508788232) (lf 16712130793) (lf 16712130793))) (node (node (lf 14161240211) (lf 1116985074618228776) (lf 107759387934788) (lf 14161240211)) (node (lf 11437512781245968695318) (lf 981870486714122268) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 106994141370981130044981282) (lf 6375997476) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056881) (lf 846753703007846412) (lf 1056881) (lf 1056881))) (node (node (lf 18143888187405) (lf 1135020368882270286) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564855) (lf 9297996778346138517550) (lf 1564855) (lf 1564855)) (node (lf 136904835915945) (lf 1044940129259290680) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162419) (lf 9002920916466635718676) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10000375941) (lf 3342697) (lf 91266713518118) (lf 10000375941)) (node (lf 22542605918217) (lf 8855274904083629555728) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495254455284170764) (lf 9150666037728258162766) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 9224480056519836713138) (lf 1044916484389896200) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301739535) (lf 1134986279256612880) (lf 7748515317645549535288) (lf 5301739535)) (node (lf 1071961176664260750) (lf 113254932742168) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14295802005) (lf 860288693293219852) (lf 14295802005) (lf 14295802005)) (node (lf 16980599003) (lf 134148203872264) (lf 16980599003) (lf 16980599003))) (node (node (lf 14295408787) (lf 981891932828155950) (lf 1098987168515063878) (lf 14295408787)) (node (lf 3825655833) (lf 6862972514117985091624) (lf 3825655833) (lf 3825655833)) (node (lf 1876069) (lf 105014501179430) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 1044912086343876620) (lf 3457297) (lf 3457297))) (node (node (lf 12684861589) (lf 1117012562409111587) (lf 12684861589) (lf 12684861589)) (node (lf 1614019) (lf 9150548926545760272430) (lf 1614019) (lf 1614019)) (node (lf 7181262891) (lf 107764957970500) (lf 7181262891) (lf 7181262891)) (node (lf 3375425) (lf 97859890708516) (lf 3375425) (lf 3375425)))) (node (node (node (lf 891803995751956615) (lf 3252619) (lf 1098971775352045610) (lf 891803995751956615)) (node (lf 57727649128457) (lf 8043735258429244735504) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436465225) (lf 105012756471820) (lf 5436465225) (lf 5436465225)) (node (lf 16712114405) (lf 891803990382395400) (lf 16712114405) (lf 16712114405))) (node (node (lf 9346855575561) (lf 119859854393368) (lf 9002956965054864048184) (lf 9346855575561)) (node (lf 11289920815357025861650) (lf 1135023662652096536) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16711868629) (lf 105013292859412) (lf 16711868629) (lf 16711868629)) (node (lf 14020102025499227619436) (lf 747674506507878412) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 31337759301641) (lf 1116992774085738550) (lf 1098993765584830546) (lf 31337759301641)) (node (lf 32439015923739) (lf 9150422822457658785832) (lf 32439015923739) (lf 32439015923739)) (node (lf 7449944167) (lf 105015708942384) (lf 7449944167) (lf 7449944167)) (node (lf 3440925) (lf 747678905225494548) (lf 3440925) (lf 3440925))) (node (node (lf 1237135) (lf 981863889643962384) (lf 1237135) (lf 1237135)) (node (lf 98531217821735768226848834) (lf 9298113876334496874550) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449731119) (lf 1098987173548294214) (lf 7449731119) (lf 7449731119)) (node (lf 3293511) (lf 1044936275599491108) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 155659) (lf 3195219) (lf 127550328799268) (lf 155659)) (node (lf 10773348921001831055364) (lf 7600815242275805528080) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 57729259970569) (lf 1117005965339246664) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454063665) (lf 115461539594322) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5033287691) (lf 3441023) (lf 107759387836464) (lf 5033287691)) (node (lf 12550758539) (lf 783718697226534936) (lf 12550758539) (lf 12550758539)) (node (lf 133605092925651) (lf 105014769303560) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577650871) (lf 101160438923272) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812111379) (lf 878297596123529256) (lf 7453376426261984362564) (lf 1812111379)) (node (lf 103366442500244) (lf 7895990175650529263644) (lf 103366442500244) (lf 103366442500244)) (node (lf 2072789) (lf 1098983322371915796) (lf 2072789) (lf 2072789)) (node (lf 2056439) (lf 6789203536828359393292) (lf 2056439) (lf 2056439))) (node (node (lf 10537361547) (lf 136350381572168) (lf 10537361547) (lf 10537361547)) (node (lf 8389107741) (lf 9298239969427482083368) (lf 8389107741) (lf 8389107741)) (node (lf 66528037642313) (lf 97862910869554) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506473) (lf 882786896194338836) (lf 3506473) (lf 3506473)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 828753596270444582) (lf 7158066364012550996100)) (node (lf 127005875314855) (lf 6863008529720864587792) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436432453) (lf 1135043453861691464) (lf 5436432453) (lf 5436432453)) (node (lf 7852679219) (lf 76973061799944) (lf 7852679219) (lf 7852679219))) (node (node (lf 1946296333) (lf 107212047974416) (lf 134148204101680) (lf 1946296333)) (node (lf 26941189316623) (lf 100060390408216) (lf 26941189316623) (lf 26941189316623)) (node (lf 14295916741) (lf 127550328922120) (lf 14295916741) (lf 14295916741)) (node (lf 136905641238713) (lf 1098986069003108360) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15944596496403) (lf 878301994572759086) (lf 9003056050843736145988) (lf 15944596496403)) (node (lf 135802102669491) (lf 7822347314543632957468) (lf 135802102669491) (lf 135802102669491)) (node (lf 1876163) (lf 127550328922148) (lf 1876163) (lf 1876163)) (node (lf 3260675) (lf 8560172032700990390284) (lf 3260675) (lf 3260675))) (node (node (lf 10477894764999764770828) (lf 1080980466318344259) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 3825606689) (lf 1080959575597318190) (lf 3825606689) (lf 3825606689)) (node (lf 136905372803241) (lf 882808887433527356) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326259) (lf 1098959680724140052) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1105927) (lf 3285391) (lf 9003056034351061729318) (lf 1105927)) (node (lf 57727649128487) (lf 954842291477479440) (lf 57727649128487) (lf 57727649128487)) (node (lf 100948774286038799349235726) (lf 8855419056655101018196) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727597867093) (lf 3221520392) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5301985295) (lf 107214061027352) (lf 7453376419664914595896) (lf 5301985295)) (node (lf 3288719377) (lf 131948912115736) (lf 3288719377) (lf 3288719377)) (node (lf 1761367) (lf 891817738975625228) (lf 1761367) (lf 1761367)) (node (lf 16846250203) (lf 1099005860212703240) (lf 16846250203) (lf 16846250203))) (node (node (lf 954848892909928580) (lf 1116999921649516590) (lf 1098989367538090058) (lf 954848892909928580)) (node (lf 8120639529) (lf 8855220874082240544808) (lf 8120639529) (lf 8120639529)) (node (lf 7047258149) (lf 1098983323579875366) (lf 7047258149) (lf 7047258149)) (node (lf 3195157) (lf 945832894810177548) (lf 3195157) (lf 3195157))) (node (node (lf 270359) (lf 1117024662070427760) (lf 270359) (lf 270359)) (node (lf 1613893) (lf 9298276001523035996206) (lf 1613893) (lf 1613893)) (node (lf 16846250155) (lf 1044942878508122180) (lf 16846250155) (lf 16846250155)) (node (lf 3506497) (lf 111055640854564) (lf 3506497) (lf 3506497)))) (node (node (node (lf 40133852209159) (lf 3449251) (lf 882806686598234160) (lf 40133852209159)) (node (lf 128105521160359) (lf 8043744265628499492880) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535523123217) (lf 12818571312) (lf 44535523123217) (lf 44535523123217)) (node (lf 9298276040563618513108) (lf 101158828245000) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 26939175837705) (lf 138549404860440) (lf 882808886426894396) (lf 26939175837705)) (node (lf 12550824083) (lf 1117024657037197336) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 860285395295158292) (lf 1794139) (lf 1794139)) (node (lf 14020088513050675347516) (lf 882782497342259212) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 84626873552489231146975240) (lf 107214866546746) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11585104750433446215706) (lf 963862685005971496) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 7449927719) (lf 108864469516336) (lf 7449927719) (lf 7449927719)) (node (lf 3359007) (lf 945837291111579668) (lf 3359007) (lf 3359007))) (node (node (lf 2214830097) (lf 6198808649475800924176) (lf 2214830097) (lf 2214830097)) (node (lf 98531217821735768159698950) (lf 9298239977124063477814) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194319) (lf 945866978798223434) (lf 16175194319) (lf 16175194319)) (node (lf 3457353) (lf 891816085010481188) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 127550597431332) (lf 1204357)) (node (lf 56628540153895) (lf 9150341744470226436112) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663051) (lf 1080980466318344264) (lf 1663051) (lf 1663051)) (node (lf 111225898279995991998988336) (lf 127550597431391) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 9597722763) (lf 107214061027363) (lf 108858899480624) (lf 9597722763)) (node (lf 8633913991695749628042) (lf 954855485616750616) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206034056162730178) (lf 105015708942344) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 66528306077753) (lf 1098979471933243400) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570453523) (lf 107213658587176) (lf 891820485607211076) (lf 5570453523)) (node (lf 134153036513428) (lf 819740898920677404) (lf 134153036513428) (lf 134153036513428)) (node (lf 778331) (lf 105015306240036) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 7231952416195958210572) (lf 2023615) (lf 2023615))) (node (node (lf 14698111123) (lf 954876383787122766) (lf 14698111123) (lf 14698111123)) (node (lf 16980091067) (lf 7822239238048180518958) (lf 16980091067) (lf 16980091067)) (node (lf 108807751488355205487820872) (lf 1098983324385181746) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326251) (lf 891794095449096212) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483101701) (lf 3162467) (lf 8560172046994641551398) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 7896026197850478526480) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5033730061) (lf 9150539936938691559502) (lf 5033730061) (lf 5033730061)) (node (lf 16577896691) (lf 801722100888010760) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731940485) (lf 954870333050617872) (lf 909824986633027634) (lf 9731940485)) (node (lf 11142049619144025096206) (lf 1080963973643681816) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 16443416787) (lf 860268902083624972) (lf 16443416787) (lf 16443416787)) (node (lf 2056315) (lf 1044943972181000200) (lf 2056315) (lf 2056315))) (node (node (lf 46731190542357) (lf 107214061240366) (lf 8560199086184591867974) (lf 46731190542357)) (node (lf 135801968320663) (lf 9150512887853136592924) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892547) (lf 860280998456541222) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 8560181039900245147660) (lf 3350935) (lf 3350935))) (node (node (lf 10478020867438799912972) (lf 1135023667417153620) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1441222253529727008) (lf 8855364992568851546158) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1117024664621465768) (lf 945860937725395004) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3277113) (lf 828753594659684388) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2617368583) (lf 3457393) (lf 7453313361573549899818) (lf 2617368583)) (node (lf 31339370061861) (lf 1134986279256653840) (lf 31339370061861) (lf 31339370061861)) (node (lf 113813078204559) (lf 9298276022413756923988) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724936103172250681428) (lf 108856349065224) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 13892722831) (lf 10939334680) (lf 891813888537444408) (lf 13892722831)) (node (lf 7583703081) (lf 963883575726948376) (lf 7583703081) (lf 7583703081)) (node (lf 14430134471) (lf 76972189941772) (lf 14430134471) (lf 14430134471)) (node (lf 2072701) (lf 6936642381429482881036) (lf 2072701) (lf 2072701))) (node (node (lf 5838921751) (lf 107214598111286) (lf 1098989367538319434) (lf 5838921751)) (node (lf 12416639145) (lf 7600878305864728363048) (lf 12416639145) (lf 12416639145)) (node (lf 7852564549) (lf 882810541734133802) (lf 7852564549) (lf 7852564549)) (node (lf 3375385) (lf 747678904554389524) (lf 3375385) (lf 3375385))) (node (node (lf 221199) (lf 756683904919994384) (lf 221199) (lf 221199)) (node (lf 125908377182341) (lf 954863182198407222) (lf 125908377182341) (lf 125908377182341)) (node (lf 8389533805) (lf 1098986074036666436) (lf 8389533805) (lf 8389533805)) (node (lf 3195205) (lf 7248150564) (lf 3195205) (lf 3195205)))) (node (node (node (lf 40133852274697) (lf 3187075) (lf 1044936275599491120) (lf 40133852274697)) (node (lf 127555698237606) (lf 8855419019271705673744) (lf 127555698237606) (lf 127555698237606)) (node (lf 7583965201) (lf 12818571344) (lf 7583965201) (lf 7583965201)) (node (lf 8121147447) (lf 5369102344) (lf 8121147447) (lf 8121147447))) (node (node (lf 82209907356971112272592904) (lf 878297595318222876) (lf 9002893916859104002108) (lf 82209907356971112272592904)) (node (lf 133602945163411) (lf 6715371533333206204444) (lf 133602945163411) (lf 133602945163411)) (node (lf 12765696389844702937114) (lf 882786897200971796) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16980549821) (lf 76973061996556) (lf 16980549821) (lf 16980549821))) (node (node (lf 10330428900450345598984) (lf 981891933633462330) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138001260109995) (lf 1134999473396187176) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040927463) (lf 127556167467056) (lf 16040927463) (lf 16040927463)) (node (lf 3490079) (lf 801722102901522452) (lf 3490079) (lf 3490079))) (node (node (lf 270353) (lf 702640711539064848) (lf 270353) (lf 270353)) (node (lf 963883583311200390) (lf 1116994970222919738) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911055) (lf 111057922941002) (lf 16040911055) (lf 16040911055)) (node (lf 3457357) (lf 909834881834975268) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 882796790993518630) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 783705504831881232) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7181393995) (lf 1080981565829988424) (lf 7181393995) (lf 7181393995)) (node (lf 16175186152) (lf 666609712007053320) (lf 16175186152) (lf 16175186152))) (node (node (lf 11476787339) (lf 107212047581200) (lf 115454224498736) (lf 11476787339)) (node (lf 1392780) (lf 819750793317302296) (lf 1392780) (lf 1392780)) (node (lf 1744981) (lf 108864469516296) (lf 1744981) (lf 1744981)) (node (lf 13872496543863466164280) (lf 1044938474622779400) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14161191059) (lf 981891932425502760) (lf 909834884116725828) (lf 14161191059)) (node (lf 65424767508531) (lf 7822257242551085383708) (lf 65424767508531) (lf 65424767508531)) (node (lf 942181) (lf 107758515421220) (lf 942181) (lf 942181)) (node (lf 8658067569) (lf 828739304498331660) (lf 8658067569) (lf 8658067569))) (node (node (lf 8043618171440365453450) (lf 1080977171206242382) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 2072765) (lf 7822257252446690033710) (lf 2072765) (lf 2072765)) (node (lf 108807751488355205487591464) (lf 891817741928415288) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3506479) (lf 9002902902068126203924) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630618117) (lf 3342691) (lf 909818389563260966) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 837748700360425488) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315529741) (lf 9150548944137946316878) (lf 7315529741) (lf 7315529741)) (node (lf 16577880243) (lf 891794094777597960) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171471) (lf 1116982327450206224) (lf 1098976173398786098) (lf 1171471)) (node (lf 96218744414351) (lf 954865381221548056) (lf 96218744414351) (lf 96218744414351)) (node (lf 1745093) (lf 860278797688422412) (lf 1745093) (lf 1745093)) (node (lf 8255266875) (lf 111057922768904) (lf 8255266875) (lf 8255266875))) (node (node (lf 10182981044251920580612) (lf 954870335063883822) (lf 1098987168514834502) (lf 10182981044251920580612)) (node (lf 9076653869361651826838) (lf 8855419025868775440412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925283) (lf 860290894061338662) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 8560199054298754662412) (lf 3293449) (lf 3293449))) (node (node (lf 10537361549) (lf 1117010368419266646) (lf 10537361549) (lf 10537361549)) (node (lf 565315) (lf 8855392014166615818286) (lf 565315) (lf 565315)) (node (lf 7315742795) (lf 891820491177246788) (lf 7315742795) (lf 7315742795)) (node (lf 3506491) (lf 1044926379994693668) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355835527) (lf 3178869) (lf 7748524317148222898218) (lf 13355835527)) (node (lf 57728185999397) (lf 8855364976076177129488) (lf 57728185999397) (lf 57728185999397)) (node (lf 113813011087502) (lf 9150666044325327929434) (lf 113813011087502) (lf 113813011087502)) (node (lf 16712114419) (lf 134148203511816) (lf 16712114419) (lf 16712114419))) (node (node (lf 13892706439) (lf 116559171977240) (lf 945857082321141816) (lf 13892706439)) (node (lf 32439284424723) (lf 1135020364117164056) (lf 32439284424723) (lf 32439284424723)) (node (lf 14430036119) (lf 105012756578316) (lf 14430036119) (lf 14430036119)) (node (lf 70926889558125) (lf 666609716033650700) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14429642887) (lf 963870386754863158) (lf 127550597431376) (lf 14429642887)) (node (lf 136351858475176) (lf 9297978760649094119464) (lf 136351858475176) (lf 136351858475176)) (node (lf 15638241477) (lf 1044940128319766570) (lf 15638241477) (lf 15638241477)) (node (lf 3522841) (lf 945837291111481364) (lf 3522841) (lf 3522841))) (node (node (lf 10551960966120767406094) (lf 79169669234704) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1026937276495052932) (lf 1116992771199664182) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584211047) (lf 945864786217418822) (lf 7584211047) (lf 7584211047)) (node (lf 3162439) (lf 97863783039012) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79791760605864921497911300) (lf 3416479) (lf 103359462211632) (lf 79791760605864921497911300)) (node (lf 32438747488267) (lf 9298239956233342550032) (lf 32438747488267) (lf 32438747488267)) (node (lf 50033618231379) (lf 105012755791880) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986667575) (lf 134148203610120) (lf 7986667575) (lf 7986667575))) (node (node (lf 82209907429036952849055752) (lf 954870333855924252) (lf 909830484191166524) (lf 82209907429036952849055752)) (node (lf 16443187379) (lf 7895963154052764991516) (lf 16443187379) (lf 16443187379)) (node (lf 16846119115) (lf 105013293219860) (lf 16846119115) (lf 16846119115)) (node (lf 1056879) (lf 765688907835981836) (lf 1056879) (lf 1056879))) (node (node (lf 3959660571) (lf 113262784528456) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029098) (lf 9150539916047970631720) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16040911047) (lf 134153237332016) (lf 16040911047) (lf 16040911047)) (node (lf 3227941) (lf 7748461254658811691028) (lf 3227941) (lf 3227941))) (node (node (lf 352291) (lf 8043483056850111528976) (lf 352291) (lf 352291)) (node (lf 44535120453701) (lf 9150539925943575281722) (lf 44535120453701) (lf 44535120453701)) (node (lf 1974385) (lf 127556167467088) (lf 1974385) (lf 1974385)) (node (lf 3440975) (lf 107759387836452) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 111056043720740) (lf 155653)) (node (lf 1315073083908046852) (lf 6715371526736136437776) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 57729259986953) (lf 963883575726948424) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129722695729) (lf 134148203995216) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 2885787659) (lf 3359103) (lf 107757508788272) (lf 2885787659)) (node (lf 12550791339) (lf 954848888546885656) (lf 12550791339) (lf 12550791339)) (node (lf 102158438002440724053245970) (lf 6375637000) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880247) (lf 882806686598234120) (lf 16577880247) (lf 16577880247))) (node (node (lf 1187980) (lf 1116999920441557020) (lf 1098981670956695612) (lf 1187980)) (node (lf 16443220153) (lf 783712101901647900) (lf 16443220153) (lf 16443220153)) (node (lf 2072795) (lf 1044916484390510612) (lf 2072795) (lf 2072795)) (node (lf 974959) (lf 76971183046668) (lf 974959) (lf 974959))) (node (node (lf 6107389979) (lf 131952334995528) (lf 6107389979) (lf 6107389979)) (node (lf 4094124061) (lf 8855419032465845207080) (lf 4094124061) (lf 4094124061)) (node (lf 9076870068535266164902) (lf 891817741525762098) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211559) (lf 9002857866071852417044) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597579) (lf 3391835) (lf 1098969576328527910) (lf 1597579)) (node (lf 96218610196615) (lf 8855220860888101011472) (lf 96218610196615) (lf 96218610196615)) (node (lf 981897982089117834) (lf 1135026961187029064) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986913395) (lf 882782497342062600) (lf 7986913395) (lf 7986913395))) (node (node (lf 1155085) (lf 878297594512916496) (lf 1098993765584617520) (lf 1155085)) (node (lf 26941189349415) (lf 1080959575597105176) (lf 26941189349415) (lf 26941189349415)) (node (lf 1531287650685304900) (lf 115461539381256) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 136905775456441) (lf 945863679390810120) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161436819) (lf 1116999921246863400) (lf 1098986069003206724) (lf 14161436819)) (node (lf 11437512781245968597014) (lf 1080949679992668188) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1892581) (lf 115461539381284) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 7453367388276404027404) (lf 3162371) (lf 3162371))) (node (node (lf 33537319477269) (lf 963886881576763476) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564847) (lf 954858784151896110) (lf 1564847) (lf 1564847)) (node (lf 136905372803301) (lf 105015709368376) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195187) (lf 945837291111841812) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13221601413) (lf 3244397) (lf 1098969576328790054) (lf 13221601413)) (node (lf 57727112241189) (lf 9150422809263519252496) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695823) (lf 9298239990318203011150) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 81371108376584) (lf 2007157) (lf 2007157))) (node (node (lf 3154239499) (lf 1135014318145765392) (lf 8560172056890246201400) (lf 3154239499)) (node (lf 1071961176664227982) (lf 116553870278680) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443416725) (lf 860290892316508172) (lf 16443416725) (lf 16443416725)) (node (lf 16980598971) (lf 1044950569250865160) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537312389) (lf 1080959579020197934) (lf 945866977925791818) (lf 10537312389)) (node (lf 8120639543) (lf 783718698971414568) (lf 8120639543) (lf 8120639543)) (node (lf 7315726437) (lf 945860936248999974) (lf 7315726437) (lf 7315726437)) (node (lf 3490065) (lf 76973062357004) (lf 3490065) (lf 3490065))) (node (node (lf 12684861581) (lf 1117012562409111619) (lf 12684861581) (lf 12684861581)) (node (lf 1630403) (lf 9150566940944269787182) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 107758515519556) (lf 16040943819) (lf 16040943819)) (node (lf 3408193) (lf 101158828245028) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13745036271623) (lf 3375481) (lf 882803388063301680) (lf 13745036271623)) (node (lf 57728185999369) (lf 8855391997673941401616) (lf 57728185999369) (lf 57728185999369)) (node (lf 7583965263) (lf 105013293342740) (lf 7583965263) (lf 7583965263)) (node (lf 16712114389) (lf 91264834125832) (lf 16712114389) (lf 16712114389))) (node (node (lf 26939175854093) (lf 131954482479128) (lf 1044936275868319800) (lf 26939175854093)) (node (lf 12550856883) (lf 1080981565829988376) (lf 12550856883) (lf 12550856883)) (node (lf 2040023) (lf 860278798225293332) (lf 2040023) (lf 2040023)) (node (lf 114852675792889672658419772) (lf 76969035464716) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 18143619751945) (lf 1116999922186387510) (lf 1099005860212736104) (lf 18143619751945)) (node (lf 67623924949035) (lf 9297996775047603634216) (lf 67623924949035) (lf 67623924949035)) (node (lf 7986815079) (lf 105015977410608) (lf 7986815079) (lf 7986815079)) (node (lf 3473693) (lf 882786895388868628) (lf 3473693) (lf 3473693))) (node (node (lf 1564815) (lf 1080943082922508304) (lf 1564815) (lf 1564815)) (node (lf 98530627489893313900199942) (lf 8855419040162426601526) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110620845065368920025317422) (lf 111063492853834) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3342663) (lf 101162317971492) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277139) (lf 7248412708) (lf 77978150488493595035746308)) (node (lf 1315106069256880132) (lf 7822176171160722800656) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 57729796874249) (lf 1135020364117164104) (lf 57729796874249) (lf 57729796874249)) (node (lf 111225898279995991999184976) (lf 115455969452114) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 2885902347) (lf 3473791) (lf 1098986069003108400) (lf 2885902347)) (node (lf 15772115115) (lf 819747494782369816) (lf 15772115115) (lf 15772115115)) (node (lf 133605361377491) (lf 12818186248) (lf 133605361377491) (lf 133605361377491)) (node (lf 2039929) (lf 945857082320945160) (lf 2039929) (lf 2039929))) (node (node (lf 3422724115) (lf 878301994170105896) (lf 891820483728162884) (lf 3422724115)) (node (lf 134153036562610) (lf 8855220867485170778140) (lf 134153036562610) (lf 134153036562610)) (node (lf 1745053) (lf 105014500835364) (lf 1745053) (lf 1745053)) (node (lf 2056431) (lf 7231925394598193938444) (lf 2056431) (lf 2056431))) (node (node (lf 12550643867) (lf 136352529055816) (lf 12550643867) (lf 12550643867)) (node (lf 1423205656064114716) (lf 9298275998224501112872) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 66528037642281) (lf 945860937054306354) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162411) (lf 8560172037099036901396) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1089541) (lf 3539291) (lf 828753598149492774) (lf 1089541)) (node (lf 100617059360903) (lf 819734301850910736) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315529803) (lf 7896161339924160348238) (lf 7315529803) (lf 7315529803)) (node (lf 7986896947) (lf 1098955282677071880) (lf 7986896947) (lf 7986896947))) (node (node (lf 9887580933094851559428) (lf 927831143100301328) (lf 882803388868755506) (lf 9887580933094851559428)) (node (lf 25841409253391) (lf 927841584031383576) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443416787) (lf 12818677768) (lf 16443416787) (lf 16443416787)) (node (lf 16712114361) (lf 909835981346619400) (lf 16712114361) (lf 16712114361))) (node (node (lf 46730922074131) (lf 837765199141748782) (lf 1098986069003436100) (lf 46730922074131)) (node (lf 101717107859607) (lf 7896134290838605381660) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876131) (lf 12818677796) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 882782500026875916) (lf 3285391) (lf 3285391))) (node (node (lf 10478020867438799962132) (lf 1080980471888609364) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8657510449) (lf 1116988373153153070) (lf 8657510449) (lf 8657510449)) (node (lf 1117024664621465828) (lf 891817742196850748) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359031) (lf 1044916484659019796) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1006706695) (lf 3375473) (lf 882798990016774186) (lf 1006706695)) (node (lf 31338833174537) (lf 981863889644355600) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929465358) (lf 9150566961834990714964) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528306045013) (lf 101158828146696) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 9731956875) (lf 100066497314840) (lf 891813886658396216) (lf 9731956875)) (node (lf 7583703087) (lf 136347495497752) (lf 7583703087) (lf 7583703087)) (node (lf 12617996332616565440534) (lf 891789698409218060) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16846250171) (lf 134148204101640) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237015) (lf 1135002774548742190) (lf 945866979670638666) (lf 1237015)) (node (lf 8120639513) (lf 9150368779262130241576) (lf 8120639513) (lf 8120639513)) (node (lf 7852630117) (lf 105014769352746) (lf 7852630117) (lf 7852630117)) (node (lf 3277077) (lf 1044912086612508684) (lf 3277077) (lf 3277077))) (node (node (lf 270351) (lf 1135039060579942512) (lf 270351) (lf 270351)) (node (lf 5704851525) (lf 7822257256844736544822) (lf 5704851525) (lf 5704851525)) (node (lf 15772246187) (lf 1044942872669577284) (lf 15772246187) (lf 15772246187)) (node (lf 3522881) (lf 5369102372) (lf 3522881) (lf 3522881)))) (node (node (node (lf 22541666164741) (lf 3473785) (lf 891813885987192880) (lf 22541666164741)) (node (lf 12349415590) (lf 8855401004873196158992) (lf 12349415590) (lf 12349415590)) (node (lf 62127843434513) (lf 105015306608690) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023543) (lf 103358119936008) (lf 2023543) (lf 2023543))) (node (node (lf 44531361882121) (lf 138551552344088) (lf 7748515319844572790844) (lf 44531361882121)) (node (lf 16308986035) (lf 1135039055815114776) (lf 16308986035) (lf 16308986035)) (node (lf 67626072694859) (lf 860288693830090772) (lf 67626072694859) (lf 67626072694859)) (node (lf 14020102025498824900668) (lf 891789696731217932) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 10330320810210796666888) (lf 927848738104918074) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 103916399648939) (lf 981877083783888936) (lf 103916399648939) (lf 103916399648939)) (node (lf 7986798663) (lf 111063492804656) (lf 7986798663) (lf 7986798663)) (node (lf 3408159) (lf 1044916484390125588) (lf 3408159) (lf 3408159))) (node (node (lf 270365) (lf 6420169578360718196752) (lf 270365) (lf 270365)) (node (lf 127008023109831) (lf 927843783054786618) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194287) (lf 1044946177043005514) (lf 16175194287) (lf 16175194287)) (node (lf 3539273) (lf 103359462211620) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1099005860212703268) (lf 1335429)) (node (lf 30239724199943) (lf 9297915697060171284496) (lf 30239724199943) (lf 30239724199943)) (node (lf 6107553867) (lf 1117009263874179144) (lf 6107553867) (lf 6107553867)) (node (lf 111225898279995991730552880) (lf 1099005865245966440) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10403029131) (lf 95668450910254) (lf 111056043720752) (lf 10403029131)) (node (lf 12684976269) (lf 1080956277062172696) (lf 12684976269) (lf 12684976269)) (node (lf 8043744303020015894674) (lf 105015977410568) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13872528070710259515496) (lf 882808885621522440) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10134659219) (lf 927848736896958504) (lf 9002902928456405270596) (lf 10134659219)) (node (lf 134153036562580) (lf 7822239228152575868956) (lf 134153036562580) (lf 134153036562580)) (node (lf 778327) (lf 105015708942372) (lf 778327) (lf 778327)) (node (lf 1958079) (lf 7305739392490930634764) (lf 1958079) (lf 1958079))) (node (node (lf 12550627467) (lf 963883583041880142) (lf 12550627467) (lf 12550627467)) (node (lf 12685107357) (lf 8855256906177794457646) (lf 12685107357) (lf 12685107357)) (node (lf 108807751488355205487820840) (lf 860290895269298232) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359023) (lf 7748524305053594992660) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630585349) (lf 3195235) (lf 882796793678037030) (lf 4630585349)) (node (lf 8486322024707362447522) (lf 8855256889685120040976) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7315480589) (lf 9298113889528636407886) (lf 7315480589) (lf 7315480589)) (node (lf 16846332147) (lf 828743699054886920) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537279629) (lf 963877532305375248) (lf 8560199075189475590194) (lf 10537279629)) (node (lf 11142328842871013457958) (lf 1116992771199516696) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 14295916693) (lf 666609717040283660) (lf 14295916693) (lf 14295916693)) (node (lf 8389615731) (lf 108858899480584) (lf 8389615731) (lf 8389615731))) (node (node (lf 46730922074117) (lf 927837191689322542) (lf 945864778902536262) (lf 46730922074117)) (node (lf 7010591510958326464662) (lf 8855392004271011168284) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892515) (lf 105014500917286) (lf 1892515) (lf 1892515)) (node (lf 3178761) (lf 9002902897670079692812) (lf 3178761) (lf 3178761))) (node (node (lf 86322065875085) (lf 981902379597906006) (lf 86322065875085) (lf 86322065875085)) (node (lf 1441222253529661472) (lf 9150512897748741242926) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 1117024664621449384) (lf 1044940129527726140) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3359035) (lf 846767993437601828) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617434119) (lf 3482023) (lf 828755795293700138) (lf 2617434119)) (node (lf 26940786647049) (lf 7822347307946563190800) (lf 26940786647049) (lf 26940786647049)) (node (lf 131405532717199) (lf 8855419057754612645974) (lf 131405532717199) (lf 131405532717199)) (node (lf 13724918087124272316500) (lf 5369004040) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11745222795) (lf 13086818328) (lf 9002902921859335503928) (lf 11745222795)) (node (lf 7583703057) (lf 981897974504865816) (lf 7583703057) (lf 7583703057)) (node (lf 16577650899) (lf 945860934504169484) (lf 16577650899) (lf 16577650899)) (node (lf 68727732084845) (lf 7231790286609372577804) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12282159251) (lf 927848737836482614) (lf 1044950569250865232) (lf 12282159251)) (node (lf 16711622839) (lf 7896026211044618059816) (lf 16711622839) (lf 16711622839)) (node (lf 7852564517) (lf 909832139498405930) (lf 7852564517) (lf 7852564517)) (node (lf 3408153) (lf 81367081975828) (lf 3408153) (lf 3408153))) (node (node (lf 778267) (lf 783705503086870544) (lf 778267) (lf 778267)) (node (lf 125358554259650) (lf 963870381587365942) (lf 125358554259650) (lf 125358554259650)) (node (lf 13429788193594314408036) (lf 1098986069003329604) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3260741) (lf 134148203610148) (lf 3260741) (lf 3260741)))) (node (node (node (lf 40134926016521) (lf 3219847) (lf 101162317971504) (lf 40134926016521)) (node (lf 127555698237606) (lf 9150566924451595370512) (lf 127555698237606) (lf 127555698237606)) (node (lf 62127843385361) (lf 115461539487826) (lf 62127843385361) (lf 62127843385361)) (node (lf 7986896983) (lf 115454224236552) (lf 7986896983) (lf 7986896983))) (node (node (lf 82209907429028706310520840) (lf 878301993364799516) (lf 891816085681651772) (lf 82209907429028706310520840)) (node (lf 8929061901273685835922) (lf 6862945485923151052828) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14698569931) (lf 891817739512496148) (lf 14698569931) (lf 14698569931)) (node (lf 139105000128700) (lf 1098955282677268492) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 10330428900450345582600) (lf 1080971125435793466) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 138001260109979) (lf 8855364989270316662824) (lf 138001260109979) (lf 138001260109979)) (node (lf 16577798375) (lf 127550328922160) (lf 16577798375) (lf 16577798375)) (node (lf 3522847) (lf 7231952420594004721684) (lf 3522847) (lf 3522847))) (node (node (lf 1335331) (lf 7600761199080276983824) (lf 1335331) (lf 1335331)) (node (lf 1035941177349128326) (lf 1135009369000837178) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911023) (lf 1098989372571549770) (lf 16040911023) (lf 16040911023)) (node (lf 3490125) (lf 107757508788260) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335431) (lf 3473751) (lf 891803990382477350) (lf 1335431)) (node (lf 88859811120685952419553314) (lf 7600842263873569800208) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 6107521035) (lf 1117010363385823304) (lf 6107521035) (lf 6107521035)) (node (lf 1974510) (lf 76968229961736) (lf 1974510) (lf 1974510))) (node (node (lf 13624270987) (lf 734172510832263184) (lf 127550328799280) (lf 13624270987)) (node (lf 12617859212) (lf 95662343831576) (lf 12617859212) (lf 12617859212)) (node (lf 64327135158341) (lf 108858027065352) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872528070710259417144) (lf 103361341259784) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12013723795) (lf 1080956280485314600) (lf 9002920942854914785348) (lf 12013723795)) (node (lf 30239992635415) (lf 8855274910680699322396) (lf 30239992635415) (lf 30239992635415)) (node (lf 876647) (lf 108864469516324) (lf 876647) (lf 876647)) (node (lf 1056893) (lf 9002839847275296391180) (lf 1056893) (lf 1056893))) (node (node (lf 1286173) (lf 1080977173353726030) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 7896044228741662457902) (lf 16980091037) (lf 16980091037)) (node (lf 108807751488355205353373736) (lf 105015709139000) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3178801) (lf 909808493958610964) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483200005) (lf 3178857) (lf 909818391442309158) (lf 2483200005)) (node (lf 1384489) (lf 7600896307069098344464) (lf 1384489) (lf 1384489)) (node (lf 7315431437) (lf 9298122896727891165262) (lf 7315431437) (lf 7315431437)) (node (lf 16846315731) (lf 909808493555515400) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140973579) (lf 1116999919636250640) (lf 7305793459875714990136) (lf 1140973579)) (node (lf 131403384971431) (lf 1080966172666970136) (lf 131403384971431) (lf 131403384971431)) (node (lf 2007253) (lf 860280996711710732) (lf 2007253) (lf 2007253)) (node (lf 8255135803) (lf 115454224498696) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182981046450943836164) (lf 963865988708352046) (lf 8560235114981610897478) (lf 10182981046450943836164)) (node (lf 9076653868811560468630) (lf 9150666010240467468316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990851) (lf 882810541465698342) (lf 1990851) (lf 1990851)) (node (lf 3293453) (lf 909804097791148044) (lf 3293453) (lf 3293453))) (node (node (lf 12684861595) (lf 1135024766928781398) (lf 12684861595) (lf 12684861595)) (node (lf 581699) (lf 9150539919346505515054) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 891820484734795844) (lf 7315742763) (lf 7315742763)) (node (lf 3522875) (lf 91266713174052) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208417415) (lf 3277173) (lf 9002902914162754109482) (lf 11208417415)) (node (lf 57727112224777) (lf 9150512881256066826256) (lf 57727112224777) (lf 57727112224777)) (node (lf 130855776895118) (lf 9298239996915272777818) (lf 130855776895118) (lf 130855776895118)) (node (lf 16980549875) (lf 91262686642184) (lf 16980549875) (lf 16980549875))) (node (node (lf 13892968591) (lf 116561319460888) (lf 1044936275599687736) (lf 13892968591)) (node (lf 63225878470707) (lf 981901273039798296) (lf 63225878470707) (lf 63225878470707)) (node (lf 16577650839) (lf 76973062479884) (lf 16577650839) (lf 16577650839)) (node (lf 70926889558077) (lf 8559955859918876213260) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14429905047) (lf 963877534855512118) (lf 1099005860212703312) (lf 14429905047)) (node (lf 1531963) (lf 837761894499958824) (lf 1531963) (lf 1531963)) (node (lf 16443547845) (lf 105014769844266) (lf 16443547845) (lf 16443547845)) (node (lf 3277083) (lf 1044916484390027284) (lf 3277083) (lf 3277083))) (node (node (lf 1269911) (lf 927820693310210064) (lf 1269911) (lf 1269911)) (node (lf 1026937276495052932) (lf 1135007169977581622) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584211023) (lf 1044943978019749958) (lf 7584211023) (lf 7584211023)) (node (lf 3211591) (lf 882806686598234148) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79791760605869319544422404) (lf 3441021) (lf 1044938474622779440) (lf 79791760605869319544422404)) (node (lf 10994520702000933650442) (lf 9298275985030361579536) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 63227757764691) (lf 76972189384712) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712130803) (lf 909824986230177800) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731948684) (lf 963877533110681628) (lf 909830486070214716) (lf 9731948684)) (node (lf 12685041813) (lf 8855193845887406506012) (lf 12685041813) (lf 12685041813)) (node (lf 14698504347) (lf 81370236452884) (lf 14698504347) (lf 14698504347)) (node (lf 1056863) (lf 828739301008605196) (lf 1056863) (lf 1056863))) (node (node (lf 6107144219) (lf 116561319460936) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150620029082) (lf 9298113868637915480104) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040911015) (lf 860288695843356722) (lf 16040911015) (lf 16040911015)) (node (lf 3260709) (lf 9002839851673342902292) (lf 3260709) (lf 3260709))) (node (node (lf 417827) (lf 8855139796094808195088) (lf 417827) (lf 417827)) (node (lf 57729259987013) (lf 9298113878533520130106) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856946281) (lf 127550328922192) (lf 62129856946281) (lf 62129856946281)) (node (lf 3457359) (lf 1098986069003108388) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 90119) (lf 3342673) (lf 111057922768932) (lf 90119)) (node (lf 1315106069458231330) (lf 6862945479326081286160) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 57729796874309) (lf 981897974504865864) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129722499121) (lf 1044950575089516626) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5033271307) (lf 3383707) (lf 945863679390810160) (lf 5033271307)) (node (lf 11745452171) (lf 1080949679992307736) (lf 11745452171) (lf 11745452171)) (node (lf 102158438020455122562727954) (lf 105014500835336) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781975) (lf 891813885987192840) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 1135014318951071772) (lf 9002956967253887303740) (lf 1204243)) (node (lf 16443187349) (lf 7600842270470639566876) (lf 16443187349) (lf 16443187349)) (node (lf 1794205) (lf 105013293449236) (lf 1794205) (lf 1794205)) (node (lf 974943) (lf 1044912086343614476) (lf 974943) (lf 974943))) (node (node (lf 85232590957988797898440714) (lf 131948912115779) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8389107771) (lf 9150566937645734903848) (lf 8389107771) (lf 8389107771)) (node (lf 1908841) (lf 909832140035276850) (lf 1908841) (lf 1908841)) (node (lf 3326247) (lf 7305793440084505690132) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335443) (lf 3440987) (lf 7231952430489609371686) (lf 1335443)) (node (lf 127005338443943) (lf 9150368766067990708240) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053955576127045770) (lf 1117024657037197384) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8255348851) (lf 76971182751752) (lf 8255348851) (lf 8255348851))) (node (node (lf 15944059559947) (lf 878301992559493136) (lf 127550597431344) (lf 15944059559947)) (node (lf 26941189349391) (lf 1116988373152940056) (lf 26941189349391) (lf 26941189349391)) (node (lf 1531287650685304852) (lf 115455096930312) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16712130745) (lf 1044942872669356040) (lf 16712130745) (lf 16712130745))) (node (node (lf 7748434236364146507923) (lf 1135014319756378152) (lf 9002956971651933814852) (lf 7748434236364146507923)) (node (lf 11437512780695877238806) (lf 1116978477548503068) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1925349) (lf 115455096930340) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 882782498147827724) (lf 3187075) (lf 3187075))) (node (node (lf 33537050976269) (lf 981901280086278228) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094107697) (lf 963865983540854830) (lf 4094107697) (lf 4094107697)) (node (lf 132506789388457) (lf 1098983324787834936) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227955) (lf 1044916484390387732) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13221666949) (lf 3309933) (lf 8560235097389424853030) (lf 13221666949)) (node (lf 31339370061863) (lf 9297996761853464100880) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535523139655) (lf 9298276019115222040654) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528306159701) (lf 1098959680723648520) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5301723147) (lf 107213658325016) (lf 882806689282687032) (lf 5301723147)) (node (lf 8781505959233624260750) (lf 117653516124184) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295802005) (lf 882810539720867852) (lf 14295802005) (lf 14295802005)) (node (lf 16846315739) (lf 1098993765584617480) (lf 16846315739) (lf 16846315739))) (node (node (lf 14295474325) (lf 1080971124630487086) (lf 1044946171204337738) (lf 14295474325)) (node (lf 66524279136281) (lf 7822203205952626606120) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852597349) (lf 1044940128051331110) (lf 7852597349) (lf 7852597349)) (node (lf 3522833) (lf 1098955282677628940) (lf 3522833) (lf 3522833))) (node (node (lf 846763051944411276) (lf 1117012567442522202) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1663171) (lf 9150666020136072118318) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 945863686705791044) (lf 16040943787) (lf 16040943787)) (node (lf 3440961) (lf 103358119936036) (lf 3440961) (lf 3440961)))) (node (node (node (lf 22541129293831) (lf 3408249) (lf 97861903990832) (lf 22541129293831)) (node (lf 89464347826477860678582308) (lf 9150539902853831098384) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 5436465169) (lf 105014501302310) (lf 5436465169) (lf 5436465169)) (node (lf 16980549861) (lf 1044926379994693640) (lf 16980549861) (lf 16980549861))) (node (node (lf 26939175854089) (lf 136350381572120) (lf 7305793462074738245692) (lf 26939175854089)) (node (lf 12282388627) (lf 1080983764853276696) (lf 12282388627) (lf 12282388627)) (node (lf 2040021) (lf 860280997248581652) (lf 2040021) (lf 2040021)) (node (lf 14020102025499227619388) (lf 828739301008506892) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 31337759285257) (lf 1135007172595253302) (lf 31337759285257) (lf 31337759285257)) (node (lf 11585104750433446281258) (lf 927833887450136616) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 7047274567) (lf 107764957872176) (lf 7047274567) (lf 7047274567)) (node (lf 3490077) (lf 909808493555744788) (lf 3490077) (lf 3490077))) (node (node (lf 104463940632718) (lf 1116971880478343184) (lf 104463940632718) (lf 104463940632718)) (node (lf 98531217785703672605851654) (lf 9150566945342316298294) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194347) (lf 111057050402890) (lf 16175194347) (lf 16175194347)) (node (lf 3375433) (lf 1098979471933243428) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1106053) (lf 3293523) (lf 134148203872292) (lf 1106053)) (node (lf 1368103) (lf 7895963147455695224848) (lf 1368103) (lf 1368103)) (node (lf 12101532530700077023300) (lf 963886874261880904) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 111225898279995991999184944) (lf 1098993770618060882) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 5033385995) (lf 3506559) (lf 108857020432432) (lf 5033385995)) (node (lf 102816082649227) (lf 92363808899096) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410953375891) (lf 105015306240008) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528440393833) (lf 1044936275599491080) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5570207763) (lf 878304193193394216) (lf 7748524331441874059332) (lf 5570207763)) (node (lf 1098981675520901268) (lf 9150368772665060474908) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 2072733) (lf 105014769303588) (lf 2072733) (lf 2072733)) (node (lf 2056383) (lf 801717704855011340) (lf 2056383) (lf 2056383))) (node (node (lf 14698127515) (lf 138546787188803) (lf 14698127515) (lf 14698127515)) (node (lf 1548475) (lf 6863008546213539004462) (lf 1548475) (lf 1548475)) (node (lf 62129453998121) (lf 1044940128856637490) (lf 62129453998121) (lf 62129453998121)) (node (lf 3244331) (lf 882786898073387028) (lf 3244331) (lf 3244331)))) (node (node (node (lf 872488965) (lf 3318163) (lf 7453367402570055188518) (lf 872488965)) (node (lf 127005875364007) (lf 7600878292670588829712) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436432397) (lf 8043735292514105196622) (lf 5436432397) (lf 5436432397)) (node (lf 8255332403) (lf 81366276538376) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731940491) (lf 927848735286345744) (lf 882803390747803698) (lf 9731940491)) (node (lf 61026049810471) (lf 954863182198259736) (lf 61026049810471) (lf 61026049810471)) (node (lf 14295916693) (lf 7248535560) (lf 14295916693) (lf 14295916693)) (node (lf 16712016057) (lf 108857020432392) (lf 16712016057) (lf 16712016057))) (node (node (lf 46731190509587) (lf 878304193596047406) (lf 909835981749305414) (lf 46731190509587)) (node (lf 100617327796375) (lf 8043708243428550230044) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925351) (lf 7248535588) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 9002893890470824935436) (lf 3293443) (lf 3293443))) (node (node (lf 10478020867438799962124) (lf 1117009266760155220) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1441184869865881632) (lf 1135002771931070510) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1080992019110461608) (lf 105015977574460) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3424567) (lf 1098959680724369428) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617319431) (lf 3408241) (lf 93463857463338) (lf 2617319431)) (node (lf 57728185999399) (lf 1080943082922901520) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929432590) (lf 9150666041026793046100) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 112434676557187077582389332) (lf 103358119837704) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9731956871) (lf 107214597963800) (lf 7748524324844804292664) (lf 9731956871)) (node (lf 62125695688721) (lf 138546787188760) (lf 62125695688721) (lf 62125695688721)) (node (lf 12618104422856248672278) (lf 909832137485139980) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846119099) (lf 666609713080860684) (lf 16846119099) (lf 16846119099))) (node (node (lf 3691192343) (lf 1135014320159031342) (lf 9002956974950468698186) (lf 3691192343)) (node (lf 66524279021593) (lf 9297942731852075089960) (lf 66524279021593) (lf 66524279021593)) (node (lf 7315693637) (lf 860285396771553322) (lf 7315693637) (lf 7315693637)) (node (lf 3293461) (lf 9003056020057410568204) (lf 3293461) (lf 3293461))) (node (node (lf 778273) (lf 1135043458626453624) (lf 778273) (lf 778273)) (node (lf 55531042054213) (lf 8855274924974350483510) (lf 55531042054213) (lf 55531042054213)) (node (lf 7584194667) (lf 107764958199876) (lf 7584194667) (lf 7584194667)) (node (lf 3547567) (lf 115454224236580) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40133852209157) (lf 3506553) (lf 101160438923312) (lf 40133852209157)) (node (lf 127555698237606) (lf 9150548910053085855760) (lf 127555698237606) (lf 127555698237606)) (node (lf 7583965257) (lf 105015709261880) (lf 7583965257) (lf 7583965257)) (node (lf 8121147495) (lf 107756703318024) (lf 8121147495) (lf 8121147495))) (node (node (lf 44533509398541) (lf 878294296783290396) (lf 8560172059089269456956) (lf 44533509398541)) (node (lf 16308920467) (lf 1135043453861691416) (lf 16308920467) (lf 16308920467)) (node (lf 50033349713947) (lf 860290892853379092) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599029) (lf 76971182948364) (lf 16980599029) (lf 16980599029))) (node (node (lf 10330428900450345598996) (lf 954870335869190202) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103916399648923) (lf 1080956277062434856) (lf 103916399648923) (lf 103916399648923)) (node (lf 7986798631) (lf 6375997488) (lf 7986798631) (lf 7986798631)) (node (lf 3440927) (lf 81371108605972) (lf 3440927) (lf 3440927))) (node (node (lf 2214797329) (lf 6715317483540607893520) (lf 2214797329) (lf 2214797329)) (node (lf 118211393151111) (lf 954865381221662778) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943823) (lf 1044946171204460618) (lf 16040943823) (lf 16040943823)) (node (lf 3162443) (lf 1044938474622779428) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 134148204101668) (lf 1597573)) (node (lf 56628540203047) (lf 6715398548333900709904) (lf 56628540203047) (lf 56628540203047)) (node (lf 7181295691) (lf 1135023662652096584) (lf 7181295691) (lf 7181295691)) (node (lf 111225898279994892218925104) (lf 134153237332076) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 11476770955) (lf 13086818339) (lf 111057922768944) (lf 11476770955)) (node (lf 12617859212) (lf 1116985074618007576) (lf 12617859212) (lf 12617859212)) (node (lf 8929188018558074372242) (lf 107764957872136) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 113643749955258445950943288) (lf 891816085010481160) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10403094675) (lf 954870334661230632) (lf 909834882237677636) (lf 10403094675)) (node (lf 1499191) (lf 8855256896282189807644) (lf 1499191) (lf 1499191)) (node (lf 778319) (lf 105015977410596) (lf 778319) (lf 778319)) (node (lf 137455464202430) (lf 7453313345080875483148) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 14698111115) (lf 981897979403911246) (lf 14698111115) (lf 14698111115)) (node (lf 16980091067) (lf 9150404811357684154414) (lf 16980091067) (lf 16980091067)) (node (lf 108807456308923179341512744) (lf 882810542673657912) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440943) (lf 8560181044298291658772) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1409392645) (lf 3260771) (lf 9002893904764476096550) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 9150404794865009737744) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7315529797) (lf 8043744299713359953998) (lf 7315529797) (lf 7315529797)) (node (lf 16443662547) (lf 846758097832804360) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537246853) (lf 981891930814890000) (lf 945853783786258482) (lf 10537246853)) (node (lf 11142328842871013457934) (lf 1135007169977434136) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 117112149942421) (lf 105012755988492) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389615707) (lf 1098987168514752520) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182728842672787832836) (lf 927848737299611694) (lf 1044943972181082182) (lf 10182728842672787832836)) (node (lf 9076653869361651925158) (lf 9298113862040845713436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990891) (lf 860285396503117862) (lf 1990891) (lf 1990891)) (node (lf 3211529) (lf 909804095912099852) (lf 3211529) (lf 3211529))) (node (node (lf 103914386186389) (lf 1080981571400237142) (lf 103914386186389) (lf 103914386186389)) (node (lf 1441222253261226016) (lf 9298086850338686091310) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 1925227) (lf 1044938474623066172) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 882796790993436708) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4765048839) (lf 3506545) (lf 7305793452179133595690) (lf 4765048839)) (node (lf 57727649128485) (lf 7896134284241535614992) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405532684431) (lf 9150566962934502342742) (lf 131405532684431) (lf 131405532684431)) (node (lf 13724936101522781798484) (lf 127550328438792) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13892706443) (lf 113260637044760) (lf 909828285167910968) (lf 13892706443)) (node (lf 11216124826914795094032) (lf 1080977167783411736) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134423) (lf 945832893937762316) (lf 14430134423) (lf 14430134423)) (node (lf 68727732084797) (lf 7305577262904345001996) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14429642899) (lf 954863187500105782) (lf 115455969345616) (lf 14429642899)) (node (lf 136901614297257) (lf 8855256902879259574312) (lf 136901614297257) (lf 136901614297257)) (node (lf 6778560549) (lf 105014769614890) (lf 6778560549) (lf 6778560549)) (node (lf 3424537) (lf 882786895388770324) (lf 3424537) (lf 3424537))) (node (node (lf 188431) (lf 819734300642705424) (lf 188431) (lf 188431)) (node (lf 116561454579844) (lf 981884780365283382) (lf 116561454579844) (lf 116561454579844)) (node (lf 1957999) (lf 108864469598278) (lf 1957999) (lf 1957999)) (node (lf 3293509) (lf 909824986230177828) (lf 3293509) (lf 3293509)))) (node (node (node (lf 40134926082057) (lf 3375485) (lf 1098979471933243440) (lf 40134926082057)) (node (lf 15570763945) (lf 9298140877041540218896) (lf 15570763945) (lf 15570763945)) (node (lf 12396716465226540187664) (lf 127556167467103) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7986798679) (lf 127550328537096) (lf 7986798679) (lf 7986798679))) (node (node (lf 82209907429036952849072140) (lf 107212853280796) (lf 7748524327043827548220) (lf 82209907429036952849072140)) (node (lf 12685090995) (lf 756690504137375772) (lf 12685090995) (lf 12685090995)) (node (lf 16846119123) (lf 909832138022010900) (lf 16846119123) (lf 16846119123)) (node (lf 1056891) (lf 747674509326467084) (lf 1056891) (lf 1056891))) (node (node (lf 1269787) (lf 1116999922454822970) (lf 1269787) (lf 1269787)) (node (lf 138001260044443) (lf 9150512894450206359592) (lf 138001260044443) (lf 138001260044443)) (node (lf 15638257863) (lf 12818677808) (lf 15638257863) (lf 15638257863)) (node (lf 3178789) (lf 7305739396888977145876) (lf 3178789) (lf 3178789))) (node (node (lf 303139) (lf 7822122127965194256400) (lf 303139) (lf 303139)) (node (lf 1035945575395639430) (lf 8043735281518988918842) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040714415) (lf 115461539381328) (lf 16040714415) (lf 16040714415)) (node (lf 3359055) (lf 945863679390810148) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597575) (lf 3490135) (lf 91264834207782) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 7822203192758487072784) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385788735498) (lf 1135024762163740744) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175186152) (lf 76969035268104) (lf 16175186152) (lf 16175186152))) (node (node (lf 11476885643) (lf 878287698908119056) (lf 7248412720) (lf 11476885643)) (node (lf 12617859212) (lf 954858784151683096) (lf 12617859212) (lf 12617859212)) (node (lf 46734814781461) (lf 111063492804616) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710125199416) (lf 891820483057057800) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14161207443) (lf 1080971124227833896) (lf 945863679390908484) (lf 14161207443)) (node (lf 65424633258023) (lf 927827290380369948) (lf 65424633258023) (lf 65424633258023)) (node (lf 942183) (lf 111063492804644) (lf 942183) (lf 942183)) (node (lf 8658034801) (lf 7231970430594467725324) (lf 8658034801) (lf 8658034801))) (node (node (lf 15944730714125) (lf 1117005968225271886) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091037) (lf 8855274920576303972398) (lf 16980091037) (lf 16980091037)) (node (lf 136905372803303) (lf 101161445752888) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244337) (lf 7748542319452104507412) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630683653) (lf 3211625) (lf 9002920926362240368678) (lf 4630683653)) (node (lf 26940786663461) (lf 7822257235954015617040) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495254455284219972) (lf 8855419053356566134862) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 16846315699) (lf 81369229328392) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140973575) (lf 1134986279256350736) (lf 7453367412465659838520) (lf 1140973575)) (node (lf 855780147877691534) (lf 1116994970222805016) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1745045) (lf 105012756086796) (lf 1745045) (lf 1745045)) (node (lf 16980599027) (lf 127550328799240) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182981046451145187332) (lf 963877534318641198) (lf 1044943972449714246) (lf 10182981046451145187332)) (node (lf 1515577) (lf 9298239962830412316700) (lf 1515577) (lf 1515577)) (node (lf 1990819) (lf 891817740720455718) (lf 1990819) (lf 1990819)) (node (lf 3375377) (lf 9002920912068589207564) (lf 3375377) (lf 3375377))) (node (node (lf 103914386137229) (lf 1080983768276009050) (lf 103914386137229) (lf 103914386137229)) (node (lf 614467) (lf 9298113871936450363438) (lf 614467) (lf 614467)) (node (lf 8255266891) (lf 909834889686761540) (lf 8255266891) (lf 8255266891)) (node (lf 3277117) (lf 93461709930532) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13355901063) (lf 3309941) (lf 1044928579018293290) (lf 13355901063)) (node (lf 31339370061833) (lf 9298086833846011674640) (lf 31339370061833) (lf 31339370061833)) (node (lf 130855776862350) (lf 9298276037806919712880) (lf 130855776862350) (lf 130855776862350)) (node (lf 16443662549) (lf 828753594659684360) (lf 16443662549) (lf 16443662549))) (node (node (lf 7600842263877932630150) (lf 117658683621400) (lf 101162318168120) (lf 7600842263877932630150)) (node (lf 11289668611578869858322) (lf 1080980466318344216) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1108003719927611542) (lf 1098983321835044876) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 70926889492541) (lf 666609717912698892) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 963870385950048390) (lf 981891933365026870) (lf 134148204101712) (lf 963870385950048390)) (node (lf 33539064487979) (lf 7822257249148155150376) (lf 33539064487979) (lf 33539064487979)) (node (lf 134155989721284) (lf 1098983323848310826) (lf 134155989721284) (lf 134155989721284)) (node (lf 3375389) (lf 81371108507668) (lf 3375389) (lf 3375389))) (node (node (lf 1269903) (lf 954842291477086224) (lf 1269903) (lf 1269903)) (node (lf 1630279) (lf 8855392018564662329398) (lf 1630279) (lf 1630279)) (node (lf 7584210991) (lf 1044943972181205062) (lf 7584210991) (lf 7584210991)) (node (lf 3227975) (lf 891813885987192868) (lf 3227975) (lf 3227975)))) (node (node (node (lf 79791760605869320014209030) (lf 3473789) (lf 103361341259824) (lf 79791760605869320014209030)) (node (lf 10994736881380318601250) (lf 783712100156669976) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 63227757748243) (lf 105013292728328) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712130791) (lf 97861903990792) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731948684) (lf 981891931620196380) (lf 945859281344397372) (lf 9731948684)) (node (lf 16443220147) (lf 9150341751067296202780) (lf 16443220147) (lf 16443220147)) (node (lf 16846119067) (lf 945860935041040404) (lf 16846119067) (lf 16846119067)) (node (lf 1007735) (lf 882782497342357516) (lf 1007735) (lf 1007735))) (node (node (lf 3959644179) (lf 117660831105096) (lf 3959644179) (lf 3959644179)) (node (lf 9224227824150619963546) (lf 8855401018067335692328) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16577781959) (lf 860290894866645042) (lf 16577781959) (lf 16577781959)) (node (lf 3309861) (lf 7231970434992514236436) (lf 3309861) (lf 3309861))) (node (node (lf 1368227) (lf 9150287701274697891856) (lf 1368227) (lf 1368227)) (node (lf 40136939708425) (lf 9150566947541339553850) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856946225) (lf 12818677840) (lf 62129856946225) (lf 62129856946225)) (node (lf 3490127) (lf 108857020432420) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 155655) (lf 3162451) (lf 115454224498724) (lf 155655)) (node (lf 10773348921001831055364) (lf 756683907067609104) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535120437257) (lf 1080977167783411784) (lf 44535120437257) (lf 44535120437257)) (node (lf 70926084153393) (lf 1044950569250971730) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 2885804043) (lf 3408255) (lf 1044942872669356080) (lf 2885804043)) (node (lf 15772016811) (lf 1116978477548142616) (lf 15772016811) (lf 15772016811)) (node (lf 102158438020456222074355730) (lf 91265840758792) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781943) (lf 909828284765110280) (lf 16577781943) (lf 16577781943))) (node (node (lf 1543675923) (lf 783718705078321192) (lf 1044938474891575356) (lf 1543675923)) (node (lf 16443220117) (lf 7822203199355556839452) (lf 16443220117) (lf 16443220117)) (node (lf 16980336853) (lf 81371108990996) (lf 16980336853) (lf 16980336853)) (node (lf 14093889000144529899614) (lf 76973062094860) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 10537361555) (lf 131954482479176) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860061) (lf 9150666016837537234984) (lf 68723570860061) (lf 68723570860061)) (node (lf 66528037642341) (lf 105015306485810) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424553) (lf 7453367392674450538516) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1597587) (lf 3473755) (lf 7305739406784581795878) (lf 1597587)) (node (lf 100616656707719) (lf 9297942718657935556624) (lf 100616656707719) (lf 100616656707719)) (node (lf 1053962173196812426) (lf 1135039055815114824) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7852679251) (lf 1044912086343319560) (lf 7852679251) (lf 7852679251))) (node (node (lf 1946263563) (lf 878304191582781456) (lf 1099005860212703280) (lf 1946263563)) (node (lf 61026184060971) (lf 1135002771930857496) (lf 61026184060971) (lf 61026184060971)) (node (lf 1745107) (lf 127556167467016) (lf 1745107) (lf 1745107)) (node (lf 16712114409) (lf 107759387836424) (lf 16712114409) (lf 16712114409))) (node (node (lf 1220629) (lf 819750800632234030) (lf 1044942872938086468) (lf 1220629)) (node (lf 101717107957927) (lf 1134992876326420508) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990885) (lf 127556167467044) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 7748515293456293724172) (lf 3219847) (lf 3219847))) (node (node (lf 85835946946058649289785356) (lf 1080980469741125716) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8657543217) (lf 981880382318772270) (lf 8657543217) (lf 8657543217)) (node (lf 136904835899561) (lf 882810542942093372) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309875) (lf 81371108868116) (lf 3309875) (lf 3309875)))) (node (node (node (lf 107762072780933) (lf 3211631) (lf 9002956955159259398182) (lf 107762072780933)) (node (lf 26940786663433) (lf 927820693310603280) (lf 26940786663433) (lf 26940786663433)) (node (lf 61028331806791) (lf 8855401042256591503444) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727329415253) (lf 91262015537160) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5301723143) (lf 95668450738200) (lf 9002893914660080746552) (lf 5301723143)) (node (lf 3288719401) (lf 119852807815192) (lf 3288719401) (lf 3288719401)) (node (lf 134704470204565) (lf 882782499154460684) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315707) (lf 127550597431304) (lf 16846315707) (lf 16846315707))) (node (node (lf 14295408773) (lf 1116988376039227438) (lf 111057922818122) (lf 14295408773)) (node (lf 3825541145) (lf 7895990182247599030312) (lf 3825541145) (lf 3825541145)) (node (lf 7047258181) (lf 105014501408806) (lf 7047258181) (lf 7047258181)) (node (lf 3178773) (lf 8560235083095773691916) (lf 3178773) (lf 3178773))) (node (node (lf 270363) (lf 1135026965952036954) (lf 270363) (lf 270363)) (node (lf 1728707) (lf 9298239972726016966702) (lf 1728707) (lf 1728707)) (node (lf 16846250187) (lf 945863680263340100) (lf 16846250187) (lf 16846250187)) (node (lf 3473729) (lf 107756703318052) (lf 3473729) (lf 3473729)))) (node (node (node (lf 22541666164743) (lf 3424633) (lf 846777889042399280) (lf 22541666164743)) (node (lf 89464347826477860678582280) (lf 9298113855443775946768) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 62127843434569) (lf 105014769737770) (lf 62127843434569) (lf 62127843434569)) (node (lf 16980549845) (lf 882798990016725000) (lf 16980549845) (lf 16980549845))) (node (node (lf 18143082815497) (lf 136352529055768) (lf 7453367414664683094076) (lf 18143082815497)) (node (lf 16308953267) (lf 1117012562409111576) (lf 16308953267) (lf 16308953267)) (node (lf 16644751572) (lf 105013292957716) (lf 16644751572) (lf 16644751572)) (node (lf 14020102025499227553852) (lf 846753699786424332) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 31338296188937) (lf 1135014320695902262) (lf 31338296188937) (lf 31338296188937)) (node (lf 11585104750433446281242) (lf 954855485617012776) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 7047274535) (lf 107758515421232) (lf 7047274535) (lf 7047274535)) (node (lf 3522845) (lf 81369229557780) (lf 3522845) (lf 3522845))) (node (node (lf 2214830105) (lf 1134986279256260624) (lf 2214830105) (lf 2214830105)) (node (lf 98531217821732469624815622) (lf 9150666024534118629430) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175194343) (lf 945866985240674378) (lf 16175194343) (lf 16175194343)) (node (lf 3424585) (lf 882808885621522468) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1138821) (lf 3342675) (lf 1098993765584617508) (lf 1138821)) (node (lf 30239724216359) (lf 8855193839290336739344) (lf 30239724216359) (lf 30239724216359)) (node (lf 12101532530700077023240) (lf 981901273039798344) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 111225344864161882050265136) (lf 127556167499880) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5033517067) (lf 3539327) (lf 1044943972181000240) (lf 5033517067)) (node (lf 129205167055019) (lf 927833887449874456) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605092909203) (lf 97862910623752) (lf 133605092909203) (lf 133605092909203)) (node (lf 70926621122665) (lf 101162317971464) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3422773267) (lf 92369916067880) (lf 8560181070686570725444) (lf 3422773267)) (node (lf 134152768077972) (lf 9297942725255005323292) (lf 134152768077972) (lf 134152768077972)) (node (lf 138553096568988) (lf 12818186276) (lf 138553096568988) (lf 138553096568988)) (node (lf 2023663) (lf 9002812825677532119052) (lf 2023663) (lf 2023663))) (node (node (lf 12550627475) (lf 138551552344136) (lf 12550627475) (lf 12550627475)) (node (lf 12685107357) (lf 819750794525327406) (lf 12685107357) (lf 12685107357)) (node (lf 66527500509225) (lf 105015306715186) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309867) (lf 9002893894868871446548) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 882796791798988838) (lf 1409359877)) (node (lf 127005875298439) (lf 7822239221555506102288) (lf 127005875298439) (lf 127005875298439)) (node (lf 7315480645) (lf 8855392031758801862734) (lf 7315480645) (lf 7315480645)) (node (lf 7718199347) (lf 81367081844744) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537246859) (lf 954852740864573456) (lf 7453376416366379712562) (lf 10537246859)) (node (lf 61026049777679) (lf 981884780365135896) (lf 61026049777679) (lf 61026049777679)) (node (lf 14295916741) (lf 134153237331976) (lf 14295916741) (lf 14295916741)) (node (lf 1121531563521933496) (lf 945864778902454280) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15944596496389) (lf 95668450951214) (lf 7748542346939895201862) (lf 15944596496389)) (node (lf 135801968418983) (lf 8855364982673246896156) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990887) (lf 134153237332004) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 891789697402585100) (lf 3326211) (lf 3326211))) (node (node (lf 10478020865789331144716) (lf 1117009268907638868) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1441222253529727024) (lf 7822347324439237607470) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 1117020816129425576) (lf 103360469008444) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3506487) (lf 91262686642212) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4764803079) (lf 3441009) (lf 7231952432688632627242) (lf 4764803079)) (node (lf 57727112241161) (lf 1116971880478736400) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532717255) (lf 9298239993616737894484) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936103172250681444) (lf 107756703219720) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11745239183) (lf 107214866432024) (lf 8560181064089500958776) (lf 11745239183)) (node (lf 3288670225) (lf 954876376337989656) (lf 3288670225) (lf 3288670225)) (node (lf 12618104422856248573974) (lf 909804096918732812) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9298289549712696230074) (lf 666609713886167052) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838675991) (lf 878304194132918326) (lf 1044946171472969802) (lf 5838675991)) (node (lf 11511308765289750265880) (lf 819747495990444072) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 7315693605) (lf 860288695306485802) (lf 7315693605) (lf 7315693605)) (node (lf 3326229) (lf 1098955282677858316) (lf 3326229) (lf 3326229))) (node (node (lf 221207) (lf 702640708586242064) (lf 221207) (lf 221207)) (node (lf 97926681115941660810297348) (lf 927841584031531062) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8389501035) (lf 107759388057668) (lf 8389501035) (lf 8389501035)) (node (lf 3178821) (lf 127550328537124) (lf 3178821) (lf 3178821)))) (node (node (node (lf 22541666230281) (lf 3539321) (lf 945857082320945200) (lf 22541666230281)) (node (lf 15570641062) (lf 9298122862643030704144) (lf 15570641062) (lf 15570641062)) (node (lf 5436416017) (lf 107764958093380) (lf 5436416017) (lf 5436416017)) (node (lf 8121147479) (lf 108856349163528) (lf 8121147479) (lf 8121147479))) (node (node (lf 44533509398537) (lf 783715955829489692) (lf 882808888305942588) (lf 44533509398537)) (node (lf 102816619585683) (lf 6420223628153316507676) (lf 102816619585683) (lf 102816619585683)) (node (lf 12765696389844703002650) (lf 882810540257738772) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16980598973) (lf 1044912086343516172) (lf 16980598973) (lf 16980598973))) (node (node (lf 10330428896601853558792) (lf 963877535123947578) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001394393243) (lf 1116985074618269736) (lf 138001394393243) (lf 138001394393243)) (node (lf 6912794663) (lf 115461539381296) (lf 6912794663) (lf 6912794663)) (node (lf 3473695) (lf 1098959680723877908) (lf 3473695) (lf 3473695))) (node (node (lf 270361) (lf 6862891436130552741904) (lf 270361) (lf 270361)) (node (lf 1035945575865442498) (lf 1080966172667084858) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943791) (lf 111063493083210) (lf 16040943791) (lf 16040943791)) (node (lf 3375437) (lf 891820483057057828) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1138823) (lf 3408215) (lf 828753594659766310) (lf 1138823)) (node (lf 56628540137479) (lf 6862972500923845558288) (lf 56628540137479) (lf 56628540137479)) (node (lf 5302214667) (lf 981902372551442504) (lf 5302214667) (lf 5302214667)) (node (lf 16175186152) (lf 134148204101727) (lf 16175186152) (lf 16175186152))) (node (node (lf 13624254603) (lf 89619861536784) (lf 1098989367538040880) (lf 13624254603)) (node (lf 1540266) (lf 1134999473395925016) (lf 1540266) (lf 1540266)) (node (lf 8929206032956583854226) (lf 107758515421192) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13872528070710259515448) (lf 103359462211592) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12013707411) (lf 963877533915988008) (lf 8560199085085080240196) (lf 12013707411)) (node (lf 31339772796967) (lf 837755297430192156) (lf 31339772796967) (lf 31339772796967)) (node (lf 843877) (lf 107764957872164) (lf 843877) (lf 843877)) (node (lf 8658067577) (lf 828739302619283468) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698373275) (lf 981897981551394894) (lf 14698373275) (lf 14698373275)) (node (lf 1548445) (lf 9297978763947629002798) (lf 1548445) (lf 1548445)) (node (lf 108807751456828358694338600) (lf 882806688410271800) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457327) (lf 891794097328144404) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2483134469) (lf 3309923) (lf 8560181054193896308774) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 9297978747454954586128) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436383245) (lf 8855401038958056620110) (lf 5436383245) (lf 5436383245)) (node (lf 16443662515) (lf 882786895388639240) (lf 16443662515) (lf 16443662515))) (node (node (lf 702640716170477700) (lf 1080971122617221136) (lf 1098976173398556722) (lf 702640716170477700)) (node (lf 11142328842871013425166) (lf 102259413696536) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 134704470319253) (lf 76972189581324) (lf 134704470319253) (lf 134704470319253)) (node (lf 8389615675) (lf 111056043720712) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182981046451145187346) (lf 954858789453594670) (lf 108858899562566) (lf 10182981046451145187346)) (node (lf 9076653869361651925142) (lf 8855401011470265925660) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925315) (lf 860288695038050342) (lf 1925315) (lf 1925315)) (node (lf 3260681) (lf 7748542315054057996300) (lf 3260681) (lf 3260681))) (node (node (lf 10537361557) (lf 1117010366271782998) (lf 10537361557) (lf 10537361557)) (node (lf 1597507) (lf 7896161322331974303790) (lf 1597507) (lf 1597507)) (node (lf 7449976939) (lf 105015977803836) (lf 7449976939) (lf 7449976939)) (node (lf 3440955) (lf 91264834125860) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208351879) (lf 3539313) (lf 882798990822244394) (lf 11208351879)) (node (lf 31338833158153) (lf 8043708236831480463376) (lf 31338833158153) (lf 31338833158153)) (node (lf 130855776895174) (lf 9298239994716249522262) (lf 130855776895174) (lf 130855776895174)) (node (lf 13724936103172250566740) (lf 7248052232) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 11745222791) (lf 113262784528408) (lf 909828287046959160) (lf 11745222791)) (node (lf 1466419) (lf 1117005965339246616) (lf 1466419) (lf 1466419)) (node (lf 16577650887) (lf 1044912086343999500) (lf 16577650887) (lf 16577650887)) (node (lf 68727732019261) (lf 7453151215494289850380) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12282159239) (lf 954870335600754742) (lf 1098993765584617552) (lf 12282159239)) (node (lf 16711622825) (lf 9150404808059149271080) (lf 16711622825) (lf 16711622825)) (node (lf 16443580645) (lf 945860936517435434) (lf 16443580645) (lf 16443580645)) (node (lf 3490073) (lf 81369229459476) (lf 3490073) (lf 3490073))) (node (node (lf 778263) (lf 837748699420622864) (lf 778263) (lf 778263)) (node (lf 125357547602052) (lf 1080963973643829302) (lf 125357547602052) (lf 125357547602052)) (node (lf 7584211051) (lf 108858027147334) (lf 7584211051) (lf 7584211051)) (node (lf 3342661) (lf 97861903990820) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79790579942186610048679940) (lf 3391869) (lf 882808885621522480) (lf 79790579942186610048679940)) (node (lf 1400875) (lf 9150666003643397701648) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 12818677855) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 7248150536) (lf 7986798647) (lf 7986798647))) (node (node (lf 82209907429036952849072136) (lf 927848736091652124) (lf 8560181066288524214332) (lf 82209907429036952849072136)) (node (lf 12416606357) (lf 7600815248872875294748) (lf 12416606357) (lf 12416606357)) (node (lf 14698569883) (lf 909808494965243924) (lf 14698569883) (lf 14698569883)) (node (lf 1056887) (lf 747674511205515276) (lf 1056887) (lf 1056887))) (node (node (lf 1946378251) (lf 1135014320964337722) (lf 1946378251) (lf 1946378251)) (node (lf 7010609527555859234970) (lf 8855392010868080934952) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15638257831) (lf 7248535600) (lf 15638257831) (lf 15638257831)) (node (lf 3195173) (lf 828743700665794580) (lf 3195173) (lf 3195173))) (node (node (lf 319523) (lf 7895909104260166680592) (lf 319523) (lf 319523)) (node (lf 8486466157489704943750) (lf 8855392020763685584954) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8855513644349823500462) (lf 115455096930384) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3408207) (lf 1044942872669356068) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204363) (lf 3539287) (lf 1044926379994775590) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 7895990169053459496976) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410416439435) (lf 1080983764853276744) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974504) (lf 828739301008310280) (lf 1974504) (lf 1974504))) (node (node (lf 13624369291) (lf 878294295977984016) (lf 134148203872304) (lf 13624369291)) (node (lf 1540236) (lf 963865983540641816) (lf 1540236) (lf 1540236)) (node (lf 64327135158293) (lf 12818448392) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130805) (lf 909834881834975240) (lf 16712130805) (lf 16712130805))) (node (node (lf 12013756563) (lf 1116985077504344104) (lf 1044942872669454404) (lf 12013756563)) (node (lf 11437233557518980268054) (lf 963856087936204828) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 942187) (lf 12818448420) (lf 942187) (lf 942187)) (node (lf 1056889) (lf 846753701128798220) (lf 1056889) (lf 1056889))) (node (node (lf 33537051025429) (lf 1117005970372755534) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564859) (lf 9150422825756193669166) (lf 1564859) (lf 1564859)) (node (lf 132506789404841) (lf 945860937456959544) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260721) (lf 909808495837659156) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630814725) (lf 3309929) (lf 1044926379995037734) (lf 4630814725)) (node (lf 31338833174565) (lf 7896044212248988041232) (lf 31338833174565) (lf 31338833174565)) (node (lf 1495239061718728716) (lf 9150566958536455831630) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 16309182643) (lf 945837291111350280) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154255887) (lf 1134996725959720976) (lf 882806687403638840) (lf 3154255887)) (node (lf 1071961176664260774) (lf 1135009369000722456) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443416773) (lf 860285394758287372) (lf 16443416773) (lf 16443416773)) (node (lf 16980599019) (lf 7248412680) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537312403) (lf 981880387217866798) (lf 9003056051943247773766) (lf 10537312403)) (node (lf 3825655849) (lf 6715398561528040243240) (lf 3825655849) (lf 3825655849)) (node (lf 8929278100447367282850) (lf 909832139229970470) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408145) (lf 945832893065330700) (lf 3408145) (lf 3408145))) (node (node (lf 10537312397) (lf 1080983770423492698) (lf 10537312397) (lf 10537312397)) (node (lf 680003) (lf 8855401021365870575662) (lf 680003) (lf 680003)) (node (lf 8255266859) (lf 909834883244310596) (lf 8255266859) (lf 8255266859)) (node (lf 3350935) (lf 93463857414180) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3342709) (lf 93465736773674) (lf 13356032135)) (node (lf 57728186064937) (lf 7896161305839299887120) (lf 57728186064937) (lf 57728186064937)) (node (lf 1071970524325265550) (lf 12818571272) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16980582645) (lf 882796790993436680) (lf 16980582645) (lf 16980582645))) (node (node (lf 1187857) (lf 117660831105048) (lf 1098979471933440056) (lf 1187857)) (node (lf 11289920813158002606098) (lf 1117009263874179096) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1761493) (lf 1098955282677751820) (lf 1761493) (lf 1761493)) (node (lf 68727329366077) (lf 9002677717688710758412) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 13745439023113) (lf 1080971125167358006) (lf 1044950569519480914) (lf 13745439023113)) (node (lf 33539064422427) (lf 8855274917277769089064) (lf 33539064422427) (lf 33539064422427)) (node (lf 1892455) (lf 105015306240048) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 1098959680723779604) (lf 3391773) (lf 3391773))) (node (node (lf 1564827) (lf 963849490866044944) (lf 1564827) (lf 1564827)) (node (lf 47834058006599) (lf 9150539923744552026166) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449960527) (lf 108864469827654) (lf 7449960527) (lf 7449960527)) (node (lf 3260743) (lf 101160438923300) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79791760605869320014209028) (lf 3506557) (lf 891820483057057840) (lf 79791760605869320014209028)) (node (lf 10994736874783047434250) (lf 85766739034136) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102158438020456222141603906) (lf 81370235961352) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130743) (lf 945853783786012680) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731948684) (lf 1080971123422527516) (lf 1044938474622943292) (lf 9731948684)) (node (lf 16443138197) (lf 9297915703657241051164) (lf 16443138197) (lf 16443138197)) (node (lf 1126020317460381850) (lf 945837291984273428) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1007727) (lf 891789696731316236) (lf 1007727) (lf 1007727))) (node (node (lf 3959644171) (lf 119859854393416) (lf 3959644171) (lf 3959644171)) (node (lf 9224227823600260169882) (lf 9150548923247225389096) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577781927) (lf 882810542271004722) (lf 16577781927) (lf 16577781927)) (node (lf 3326245) (lf 846758099175309332) (lf 3326245) (lf 3326245))) (node (node (lf 1400995) (lf 9297861653864642740240) (lf 1400995) (lf 1400995)) (node (lf 57729796874311) (lf 9298239979323086733370) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129856716849) (lf 7248535632) (lf 62129856716849) (lf 62129856716849)) (node (lf 3539279) (lf 1044943972181000228) (lf 3539279) (lf 3539279)))))))
set_option maxRecDepth 524288 in
private def p34857 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20cc2904773906214823b8c8390a411dbe41b852083b31dc40ec476d8ede07623b4c77303b11d6e3b681d88e5f1da40ec41858eb60612005c72f00151cb6396800a8e531ca400547238e46002a105c1f50a96082a277c51109dd133628984cc8997144c26544cf8a26133a224c5150891113628a844c890b0efc2425245873e49121edc3c107b548c61cf9230a4730f1c91c51f18b0247c2909c5c1242547b61e291eca39b0f148e651af8a9e46ba8f0c3c523c1470e1dd91c287af0f041eb519587464652936c043230146162ac91848f4701143d142bf87460afa162c3a305890f561e083d487a70f041e94423878a108a210c3c508410cd61d0833486730e8419c433b87420cea248c3c709210dfe1cf837e86f30e7c1bc4377873e0dda11bc1fd046d08ce0fe8232847307f411c4493878e124a118c1fd04610fd61e183f486670e84199433787420cda179c20105e50a460ff829087ef0f0c1fb43f387860fca1f7c3c307dd0fc61e183f0884b0f142124427878a109a24bc3c7092d45ce1e29172a4ab0f0c92a51a78742469a263c043098d46360fe918c87b301141ec526b8202015c11a475590d21d523b5c76b03b149a601e83ce8f0f21a43c352678f5e2076417881c8f5b21a43d6526580ae0792931c5eb0c3149861418376a4bf062c0e2525d8ca60f3c3ea885ca4b7042c87852598e9a217292bc57f0aee1aba92ac05f0b020fda929c2010d861af4179525181ae034c01443cf87720f3a927c531003a08d2916d22d151a0d045a7522d868e48b224ac3c7092949361d180cf2329492e0f58383249305e40d547678f9a1d9a923c1830d7611e427752458d860de2921c5770b5d48f62f385e50a7d219e4348866a4770d241a58343151544161a4834b118943c61dc803d0272483c1e744958c7e1252851d23d247506260c480af03893e0e7c19105093a43c27b7d08b1ede1274851449582461252920c0a913c948fe1c18abc9247248c1a388e686f70e7c1bd47918b76020c290827f10721efc3c8523d868e0d045ab523b95660cfc54a52398232125a91bc57f0af61c5291ac28306f10b7e0fd82dea4670f1c08c8494a4631b0c1bd522f878e1252916c33f155120fe41f8739905a1ce2915c913068e235a914c3c30aea0fca913d11322361114891522583fa15dc1195223817e0ada1bec39f06f948861cf86c306f9487e05980fe85870e8c161521d8a8e165a90dc2bf243317cc2f7853ea42f10242a383cea42b485473480eb1df5485607680ef1c3d484e0fc808f05011f5641687d4a423043401d849f2346467c09c474d905a1d32907c7d70e9f1efc3a7520d8a5a14bc36751798b0245e2905c0d108b548262ee82cd017e0ad2426c7190d6a1744373861110ee21e44265207819e03fa902c71b07611e1605980af0f0a015c0145203806246aa900c78b0ee947fe8f487148d471a8c38a51fd811e09fa3d0c8710f4147ee06880fca3f347e42a9854f225547e67fc854b1ff53ed612982471f6947de7e38241203147d68fa91210aa245728fac54b0a9a448a8f9c7350fa147c61939178a3df00a48be82f1066d47b604b8422830f45fc014818703c947ae3e08793910a1e4a7b0cf5304823d823afc8790ebd47a635f86bd0a7d479e0678100a3cb3f2c80e82411ce1478e2e185f6846b07f411a51e1812e10928bcc1fd22f1477e84e842f212547768ed9121239e44528edd1db086210bc7a151dba28e10ec79a51d98b8e109421080210d8a14fa8ebc241201547567508ebf085e3ada8e9c1d101e947460bd84f0a39f10cc2178f24a30f036c8c351cd812e109a8e5cea11d7e10ec71251c98d76060c1b351c7873e1b3438a43d7808a0f5a8e2c4a1021604ea104c5490411470e2b7805507cd470612091bf840e46f603c91bb8eee1cd64398734a37317ac30d51b783ea1dd410451b5902a22143a851b384aa081a8d8c5290a460fca8d7c1f5006e082a8d6c19b027546ae0fa820a9087218442151a98dbe1952395c72b10b619528d3c68902b60cda8d2c49f021a04ea8d1c5530415468609d919f8ef61d2e424874aa33b053c337919b82e21a6c8ccc757105e21b28cbc5e90c3546562f582c2a327053433883230d3646463d5888510c5463e3508714a3170f148c5518d8aee09a4195805b046d462e2e580a10849462629f85f70c661c5208ac115022607928c3c5f508b50b061d182c0a2cf17d422f4785836602bc0f2811303fa02dc01481b322cd1cc639887848fc320b43f047ed8e0e184c441888510951f6643887ec8e4b1c943ec47f190a61fc21ecc3c107b11e2e438878a90171cac405483d8aca0f92393c72710791f6e39387da8f470f0426083d48f071e0c43987a287b3156c1ec44c7878215641eb43d9898e0f6215ec3a305794616260918387820f62777cee90ab23bba3c0c8710f0146061e083d68f1b21843c6474190a61d028bfc15502b200a28bec15702a600a28bdc0bf059203da8bcc05f046d45de0e886b706d21b9c8bac7b3110a21d2871c6090c0a438a8b9c189031a109a8b8d17121ae10ec85e5171886610c4862516f83fa00742988238840f07d4103516ba2d6251416488b6a2db0b2c1698a16a0fb41f4302860120f541f683e8609220d45ae16582d3114545a602b916780b607928b2c2cb05a628921edc04307b5) (ReplayFast.packedGroup 6 0x1eda9c1c77f0ee14e0616b864306214dfe57692af15794df68528ec704a640429bdc2571f9d4de62aa83cea55f0e1c9574fe1a6f24dec7f0825320e14dee130825b1f854de67348e8d04aa392a9a5c38726954dde8be802905ca0cda9bac2e906f51a5633883450d294dce1a2814d0ce20c8a9b8c179070e1adc9ad536f8b1e222a9b6c15b09b94dae33786968243048408e81e4a6d32d7c5c492f315f54d9e0c5838f03894bae38d86b525d54d961cf818b03c930269b29367184a11ac604536788d211cc620536594ee296c2338a4ea6c701c498b536184420b129afc5f501b611729a1c15126854d763da87c2a6b71ecc1b453598d764a9a98ac1f124121c843c987c1076916ce41993148b6316c429185b2a3a707a43a1876523a54d5e141837c8edb035c11582c281cb1db407a40e382f207a407281a701c603a43ad875502d103963b0875d0eaa1cbc0728168a6ab013410f53458bea4d129a9c07102e14d4635a86e6a69f0b34308534da67a06aa9a5c5d1255d4d2606080bf17654d1e92882c2a68b036c16153438cf20c82971d2e30ff14d063b487fea4f749ec07b533fa55a06b299ec7650f714abe0bc86b7255e06b299dd2ad0dc94ce614282c0a66f1ecc397836702960b5c19b533584420afc15e870f03c20ce2999c28324eb036c93a50a3a14609aa967c71b259e0ed2998c6cb05160df2997c1dd02014cb63aa87c507694cae02e84d90afa0fd2994c75f03594c9e0cb837aa64b477c84150a3820209d4066859f047214fc34190a2a5fb4bf422552e19f4e457425092e0a64704c40d4532187664c7e0d6931d8eca1f2296cd2d9079d4c6e38592b4a63309dc978c179070e4bc298bc14d02e11db63a0876c8fef208c3fb531590961842989c6810e294c46209930f8bc2112a31cc6390e294c362cb930b8e4e1dda984c6290ee54c1e0a68322a5ef062c97b53058e461dd48d551d9817e17748ec530385064ad40ee9220a60305e41c181aca5ff0e2438d83b2a5fb49ec07a52fb817e0b2407a52f98b4a186297bc28325eb4ad4385837ca5e705e4978c6b706d14bbe1e59114a5db1c6c975c3b325d31b9c973c8490f854b96110833903c24652971c819099d185605c81d10c294b8689092df80860f5296ec20d04dd4b6e0e892baa5b31dfc3eb52d78f261cf296ac6bb082613c2969c0b102054b461d892cfa50205c2966d17d06714b2e064844ca5931b3427f52c7826205b2962c0b1015a00a2961c151099d4b06060844d0806184a95fc2c9017e4aea95ec041016d4aee1d9928f01e94ae60668100a567177416592b2a56f033c95ac28305814ace94992830c214ac62e8871902f61ad420986e7252a13c2957c6e7255b1d9c44052ab81a20402954c1830d760da2953c18309e14a9613b8298a547033c90f51d3a3a606b2950c6890e294a7e2bb8234a53b053c0b8529b893e447294cc58107e94a5e35a84f0a52b1efc43f4759826206aa37cc759105518561b482770581183e30a86f90c1d4a4e0f592918e420eca947c7430f914a3606782c0a517155c2d7528990a2184a943c4351df94a162ed83df08994a0e3e58856a5031d5c3e4527f88260f7c896440f87be103a93ec47909dd49ee3fa873ca4f3033c14192778bd60b0293ac5f5058149ce2f082b6a4e309dc937c0a3053149867368e79094238ba92ec55907a51d1607b87450c25491e3a08762a46b202c3e9521b8d6a13ba90bc24f1f9d48463ea876ea3fb053c0b651f78e5a1dba8f7c1d9106d476607a86110e8b1d1442b51d18bd211728e7c55124b9471635a8868a38317a430e51b39f8e15447e951a389363d8a8c9c5eb057d45ee372854b0dcd1e160208784a20b15448db479183f21e42851c3a123dd3ed61d1921a924700c48e0488f9f6a47da446c5532351222e1a2919291130e7c93048878a22491a442c033242d220e882892290f30e8c91a4877a476428a439c1f5242121c62e091fc90d314448e8483d877620f2430c03b234508260fa820890a710ac8e7482f878a4762416c03d238920a62a491b285bb07ec16e420383ea080a13ec1f904f90a060fc828084ff07e413f441d877a10723e6c1f122f50f861dd83e087cf0eec1f3421f83ee087a10dc1f7043508760fb821c843307dc10c420583ea081213dc1f904f50b860fd82e089070efc24143e387760f8a1f2c3bb07c90fa61dd83e888ff0efc23f4487877e121a240c3bf090113c628884f08897145422547698f9a1da23e5c7cd0f951eee3e687ba8eb31f343ac47458f9a1d120ecc82f03b1204e41788128ecb20bc3b247f3905e1fca3fec82f0ff91efe41788288e8720bc3a14757905e1d5a005c7bf00151dfe3df877e8f531efc3d4472d905a1cb239dc82d0e752036416880c90a3214c42847fb90a61fea3f4c8530fd11e5e4298796902321a4408481990d220623f3c8690fcd212643c8876904721e441147b590f21ed2419c88510651cbe442872e904322144104815910a20523fac8850fe91ece44287b28f5722143d541859092061242dc84910b51ef642487bc8f6321243d8480390c2200a3cec8610f39178e43985e2900321cc400477390e21dca391c8710e45201e43888068e0f222c3834847911e1c1a41cc8870e0d20de4468706906b2224383483391061c1a2f1c8470bc5148641a85209063)) (q (ReplayFast.packedGroup 6 0xe7c1d083a3046208cc00c93de8b9b00fc0fa83fb0aca0ee410391050efa1ddc3ea8727079e4f0c2ca86450b9a1dca1f0cd41073e0e841d193f7281e504ca0b83e100320bcc2978637046637446f08caf1a5e385411d803327f10f86a0b83a1074608c411c823b0abe0f8468b8dcd040a4ffe3bb87270b2a4fee3018d64993b013c0b2807a87c30e7c1d083a3047214bc1798117046208ec9eb8d4127f60f8468d8dd9193a33ca9fdcd2b1c12341464ec03f0412127496c447b8faa0f3a1f0c39f07420e8c11c852f05e6045c00f855f0a5a08c411d93d707c2348c670849d007a0f3c3e887270b2a180c68743e1877207d401f82090eea1df43bb93fb0e4a1f54393842f079e165464e85cd084a4ffc3b9844308f60f82a0bcd411afe360c6888d8f007e323412d93f8a8270e7c1d083a3282637446bf863705e60bf400f8019047214b4a0ac291052d504e6a083fb0812360c6f08ddf085e0bf464e9411a7e60a5aa07cdc91bb6349c7098d8d007e4f5c17f8e051a0212748d58df98efa1f541e783f91bf14fde9fb8e0f1b91502e04a8290a803070c14b4e0f9c1e10d46fc53f7a7ee500464a940b195550363788296a81710bc64e93f3281616ec644540b885e3274a0386210c5e0e841d193ff047608c411980170a5a328ca04c4f3084d4ffe01f8d4107420e8c64c8ca307f6081c3be87d5079e10ec24c93ff18f1501e217803f077250140fd88310ee21f6c3bf940704760822a03cd4107420e8c11882330092005c2968c99193a10941fd8443107950166a085651931500664093f783f635041cf83a107464fdc11d825b046208cc68b8d1b1a5e34ac02480170a5a14bc2af83b908120a4468685bb085e34742128443107a1f6ca008830a7ef35049fb8db91bab377c6a084351ba94fde9fb94039a2e34ac68fc4351a3d50063178d2307420e8c21d8cb509624ffe2798097092e109c00c93fd8a5a08e29fdc033086a10ec21792fca7ef1594201804f00624fdc10487750efa1ddc39287390e4e20f403c859508d637029f6c03127d94fde01893f727f310d421d842f04124bf62b28403009e1dd43be87770e4a1ce4393883d00f601e42ca81ed0182180c2fd92fca7ef00c4201804f27ea1c9441e82090efa1ce403c84651bf94fd6018877504114fce1cf83a327e3172c0508290a7df180c2ca53ed8fae1dfc10453eb806208229f1c56507764f8a9f4cc651a8a0e8c1d08523047200349f2c4b907a94f8e3928773107a17042dd8443084a37ba9f0c3090de219a29efc52f05e54f6e086862709054c362a4930d04114f668dd807aa7a3145406481d8a7930d0c4ea53bb82164f226a4c7750efa1c8c3a680a70275351e406877c9a8b12e41e94d438e5a1df26a0c3a1074634f62c0805f047134ee01d8165279134e61d083a30842108c2968017047134de00b80b699c71dfc8d54c65a7c631943d18ce29a6713441fa4d0b8aca0f8265cc041190b06fc0a44c6598ca126465c8d490942127c69d8d431a661dd439293d91a8a342c29383d50022321469e922e9a6b13cc8e64d318ab60f4a65cccb91a17351c63284991a824eea65cc55b27c531969ed8d0b00760e8469987750efa1dec3d0874d10b604ec09c93e527a2352465c8c651a721bc418193df1a6e0d041a58bdf0cc24fa2632ccb927b634cc3ba87a10ef6216c685803b0efa1d3409d813927ca4f446a48d471a621de44218c65073e0e8c1c183890ba61c849f08d3705f234d416e862f0c5a18ac0a68d43064612c43d68b990bba20d29f0d3db1a661dd43d0877b10b6342c01d877d0e9a04ec09c93e527a235241cf83a1068212ec5e54cb9a7b634cc3ba87a10ef6216c685803b0efa1d3409d813927ca4f446a48d4727d634e40d28cb927424f829f5c30305fa34dc69a834105bd4f460f593d10caa194c1c4871b069634e41d88d370f8a0bd43d68d3526e60b7a9f4cc851a1600ec9ed8d330efa1d3409c813b0eea1e840b28d3706060be425d86ab1a7234d433483830c420b829f2d3e51a1534ce6428d0b1a664e929f3c77b10b6193a9f2c54f1a8d4f8e6a393e19a76350621a8d40a7bf0bf469a862f0956350a9eec6a70c6a19a29e8c62927a234d29edc10d0216350c9eb8d34a7b31264250925d1a754f5e1cf83a127ab048c31f82f2a7a715641ed53d1873e0e84310862705e6048c6a151858eba06ba69fc045230934c62dd8d3f1a614f3e42185d2a79b13cc28753cb827249643294d3f873e0e8c2da85b90522028469f53c98272467c1044d3d8992134469e93c78806159402783e6a78b00ec09c919f040d4f0e1fd8565243948ce2689232a78313449dfc57507e94ef6317811109054eee1e98d3aa77346ac9dbc653276b216c3bd53b38c52194a699c2531a654ec631a9238a69f17749a753af8d6e20ca95dc72103e20b4c95d53ad8f96211a9d5c52f07e6123a9d4c1ff03fa0afa247c48f09b918f62d486188c7318f431c53a78d6e1b9a99cc02924a24ce29d2c03b04054e8e05481e903594e862ad926ca73f0b041618287044a14fa9cec66f0d254c3e064930ea7371c3c30c53998cde053c26753978062095c2a9939580f64e4e8dd8206a723032c0668028a71f4a3c1da4177814e05dc0d6538d82f24e2e35b8366a4430e5491053898cf205441915387829e19bc26653858f5a) (q (ReplayFast.packedGroup 6 0xf8412182090efa1f541e786f9880a33e220cd3fb007e0ee41f0856704864f5c0fb82090eea1df43bd874d0faa216ca0284a1110a0f3c2028df5100e043431391a502721dcc24184850ca619540f3814f08321ad443486910df205c2a10c3cf080a3552a02c03f07c2090c10493d7280a1ddc39383e10ace50842ca8df50c1235baa10c4051be950163be87d50772127444283cf080a380417e82f91922324c1d28c8aa7f70f8412182050ef61ddc42d87271b9a4fec6e683e10ace090c2c994051ba20bf417c8da71b2a0e946b2541f9aa2503e1518d64a80b4f5c6e286910c4e365417a82f71b4e33bc24f888ca7d3102c2b2804f0b2a01e423583e49a83013c6a04de1880634e26ecc5650c020ffc2ca4dab80f220fc2ca4d41888a0f9265dccbb27e63332655c6030b25327e2b28594993318d49174c858aae12fc8c14c65821a04e239bc61b0b550f8663293e907c250146558737283e321401f8033190132166428d0f1a5e0c1c1d28d14990b15541d083a30aee08e4024922504763504103877d0e7232146b48c8b1af20ff403d86a717b30d041a58bd8990b15541d083a3244a08ec103877d0faa1ce41d083a30aee08e400b8049001a489411d8d41190a3264a0781bf1bb132663be87d5193132166428c99995e0c1c1d083a31a8232642bb82390032003464f83cf093205240df829e990b0e841d1857704720064024800d244a08ec6a08dab1bc20ff403c83cf01d212646428cdc9b573504a1083fd060e0e946d5542187420e8c2bb82390092489411d807907420e8c1a082c906961a9c5ca541f8e6e32aca028d651ba20c1c1d28da6a7c314d41484737995650141d083a30aee08e400c801700920034912823b04d21cdc68b8c951aca4f84a0dc54f1b99504e35385aaa7c3345c67781650062081c3be874d0e7201dc06f80e9198a02dc0cd8397026a0c2463ec10d28351cde1d083a3244a09a42bb82390032005c024800d0476350439b8555007e4f8463e8cf319ce0ff4103877d0e7201e40778cf8a7c300fc2aa82070efa1d3439c87d527c20f3ca098139027a042c086819b28363764646541382ca327c64c53e189321274a0d941302ca4f82a0dc39f07424f5c17986371c19504e01f8555040e1df439c849d09324f84a078dd903860c229f0cca327bb0c2418785570de24f726ecd40f00ee037c05b473787420e8c91282690476350468d8c8119c234bc1fe803302ca155c69c87370e96344409c8499093a348c35393d70c6a4f82688c10b021a34449eb8d22995750141d083a30aee08e400b8049001a489411d82691a823764a0985511956346c6408ce107fa00cc0b284a11a7247ce8f983ce99571544321803f040e1df43ea8cab283e059467983fd079e126ca0d8cfca83f154464c8c7d09420f3c64fc3f9193d50763458652a8374f5c1874cab8aa200fc103877d0e721d3465580df00ee31f425081390216043464693d7194532ae2a8803f040e1df439c874d283631f4250813d1956066c05b541b80f6503c1fe80b719e6066c250813ca827345c64a8d6519de154c0188165040e1df43a6873900ee037c0748cc5016e066c43981351b8a042c9eb8d7e9bb350141d083a30aee08e400b8049001a489411d8d411bb236e468b8c951aca154c01882070efa1ce4a09807908023702a09c0df01d233140df80b69bb30e841d1857704720064024800d244a08ec1348d411bb2504ca0cc1bf097a0522a0bc033282d504e2a894131a36343c6408cb500660ff40749417879e47cc03c541383c603ec2a883a1007e081c3be87390faa0f3c655940f00e212f41a08a2e995731e421d8caa9bb3154432184990936501c0a481c1282e00fc103877d0e723764a098ca29bb30c2c9eb8cd31ade376407483fd00f1503ea07807aa82f348ca09d3d70615503e03b83fd1ad203a4664540789323212a02c3a1074648941348d9507420e8c9128269192235046cc83fd1a2600fc2aa8d610aee08e4024823b280a1df410354058e7201e40778d9aa7ff1cac3ef53f98e7234e21f0d3e907c24fde9fb85490a8e345a9fbcdc90aaa349a1f0d3e907c231929fac7ad0eb54fb63fd881aa7c70c2c0e08148908321049e1c77f0409496e0888722a4230e7c1d09105822e0bca707c14f26d637e68cc816c9bbf13242734ddb89e612426eac4a124b5347e01f8d1f040d34e6027807a991300ec0b282572729173631a8119096e48ba1f0cd4107c236e46e48d171b9a159464a840304b600c49ff820687c30f846a08ddb1baa383c2e68d2b191232aa68fc7770e4e4f0a644c03f07f6159431481fb0772013c12d93f527da1c943b983cf07ca126c22184151c1237bc2798d388b9b383c68f8629073e0e841d185cd0476096c1188233280e005c29685bb052232226edc3e11a82377c6ed8d271b1a00fc9eb91051c0a08ec24d8df9040d377e1dc8d412422346c6c18ddf03ea00fc9eb91051bb208ec313849b040e1dd43be877b0faa216c4428655280a173c3b9521187f6505c9eb9105047648446958e09007e126c9efd2d9040d4846882823b27ae0fec2b283b9073e0e841d185cd1a46189c24d93df047214b429782f3003e045c1488ce11a1a00f40fc85bb24220f3a9efc3fb07720e7c1d083a30092005c00c82f3190214d444282910f9e34340fc93e2a20b) (ReplayFast.packedGroup 6 0x33941ae8b9919c30a8c6734cc38e3e1a5c1da8cb58f9621ba653c2e10f521dc2651c3e1073e0c6c0ec87c9157a31f638f83b498f31cbc3ae81ac80a307dc04380510015211608c81488f3f149429a86688c9b059454544198436147416f42a98552106469782f905fa345468983a51a1d10661548d17083234349f98c7888330aa469582a927ae348c3138419196a345c24d864d242233841cf83a105e60044082801f0032211432a8653007a0f848d48d1505ea070c68980b71a1e091406f82a30f3e1d2c1a581388f3f1e7ca1e4c799a3a10bc69548458936189c1dc83e103ee216442d878b100e120c24284c909d221148e68d1d18f221c2422c3e103ee16d4296852107ea15bc68d464d9a5614d4a028d0d27ae348c24d862707c216ec32680091a22338417d8d150dbe195442c878b18f209fa326c535280a34342dd85270a5e4f5c691849b0c4e211467082fb1a2a1b7c63e864c908b14d49eb8d230936189c651885d108a1952651c6271945211629a94051a1a0f8410683a30dbe345417a8d131a1e09141518c8104d60594544464d87720f840fb884510ba1dbc2e9864d0ace17e434585ab1a4d328e24e8c7d901a1214274842f239a347263cc2a31a1d10661548d170a9a34aa154c2a90aaa506a154d3d707c210646619423007e36641548cd31962043424e8c7d19ba0be4660823f040e1df43a6813902ca31e263ed423198610646cc82a919624f5c669849d021a318401f862718fa081ca14943498fb0f8411e8cbc85534f5c1f08ced055238146518c7d047a35c263ec49d021a31d401f820718fa50d2651d3d71c0a1274086803f07c2384c17c8da1047e081c63ec77d0e9a04e40b28ca685530f84154868b1b6231f411e8ca305f235e263ed3d70df231f401f839f0742081c3be874d027204ec0cd8d0105e618dc65781650d5a36926d8c03f27ae0e7c1d084a11b62081c3be877b0e9a216c329862105e604148d68d009b6300fc1f081f7047a08fca1688608df312743538e0c85534f5c1548499093a128470685570c6e19a43788e09085e50446f342a9855236c432186f927eb0e5c18946f987c208341cf83a10df136c6651803f07c208341cf83a118fa081c3be874d0276066c37ccd0105e614bc29386f89a03004400f80b699474fec1f042a987420aa41ac82f9047632bc17c803f040e1df43ea83cf080e3802154c33d007e4f5c16b83e1073e0e84680851d0c42189c31182f318e6041417a8db1287208ec1038d6f19461dd43be804d0f021d3410f821d027204ec0a683210552058c0cf93f4a86309041034d0187420d6419e803f27ae08ec10394370ef6216c704888d05ea36c2676c03f27ae340467e943119d60be4684849b0c4e0bd467686ad287208ec103877b10b62234682543987420d62a18d43127ae0bf41f0823f19fa00fc684849b0c4e081c3ba877b0f161e0442d865319ce0f8411f83e10526339468282a30b7609fc1a18d9b800a08626ccd423007e330c9eb83e101be366411f8d9b19fa32c4a1c8d090936189c103877b0ef2339c42d879d0caa50ec1498ce51a0a0a8ca1ec5d105a950ee19e8312a8730bf4a18cced074a339aa13cce5284b4fcc67a842f1a09366e1f08d99047e037ca11803f0832081c3be877b0e9a1ce442d9425284e0f8401f80df047e081c3be8739284a366a63ec10518f950be70084351c29366e19e83e1041a0e846538caf0d4e366aa13d3d70942328c0868627284d505e0f180fe9b33508c6618419285e037c01f93d707c250c46cc94170942081c3ba877b0f02216ca1b8ca3009a50b417a8e091b622234217851d1bce08749f982a31aad50de1038775100e0434a1a86270a26120aa0bc2f91c2a10bc6f982f52821366601f83e1041a36846368d9f19221274a1a804d282e36941fe85571b321a9c2ba86f8a86b02241035431a86233aaa19c6ad06b150c69eb8cfd05f23424313849b007e3414103877b10b6223417a8ceca85f0f8411e8ce707c208f4a178d7905f23582a17c3e1047a00fc9eb91ab285b35bc6348088a847330c662942319dd50ae11e8d648113189c24f810d077e0f840fb87750efa1dec403874d10b6120c24291a50272194c32a866f029e1ad40bd81e70e2e1a6c8ce886d009a1efc0ec8723011213c2a14c77d0ef61d3442d942782720d2c3295425809a059403b542380764f5c6e283e11aca08f4103877b10b6508c6a882931b4e37348d48dd105f20e946ca51a9893e189c8d4542387c2359411e803b27ae3714103877b10b61df43a68775100e1e2c08681f70e26078c13b82a310e236f4a11849f0c4e21cc8d286530caa120c242817b0cde053c27486b509e2209440c91ed099e0f7422e54239ba2506617e82969987484429a82fb19863314a02829699870bdc1f0803f1986217c3bf820727f708f411f8d6099870bec908862105fe4f5c9fd8cd319ba330c24d888d19b1501e1a1834b153150161cf83a328154fee08b80412831366e13588768df309ac2d74419a7ae0f8412193fb007e106417f9211022e188417b82090efa1dec3ea885b1b36010437c9407079d366e6698cdd1b36330237cc4050b0a1c4435783e1041a09b437c4d9b89361a4432946f9874221dc6cd4419a7f600fc1f08243083208243bb87270df20f842b3859519f218246734869807e)))) (q (q (ReplayFast.packedGroup 6 0x33041818cdd0c521b7412193bb040e1dd43be877b0f421d3442d813b0caa079c3de405387c207dc1cf83a107460c5c11f8bcb1722081c1b082a3055609e41cb83990efa1cb45898be100a607ac1c5d2ff05bb1cbc3e042ad8216155401f849d0942334c66e8635055a0c0c66042ad87c20c5c11f82070eea1e043d087d905be0b7428f851d0436087c13c804900aa332426883f10922110c27484f3083a3332047c3e1041a1c4c1d18293055a023c6748d4d093a12846c58d91060635ec9ee8d8f1abe08fc6c6861910d1023e156838b0c5a1704250849d02160e2c2aa803f07720f840fb871303c62d7410387750f421bc47068caf009a1c8c0478df309e634d48f685350922134422e46f1893a0f8410683a107461bc41818bf505461be46d0826d062e2cfa37cc4a1093a042c1f0855727ba1be46cf8669062e188416f4bf59ae24f746b74b5d87c208f411f8d79060635822e0c3e116ba34242e0823d19cd170624d8cfd0aaa00fc1f082070b821dd428d855f0ade1f6467984d107de0fd42218019092613a42798cf5011e10725aec555007e0f8418191ab19d634146738775062e08fc2dd82a30f161e046cd827e8c5b0f84121856716ba070c3168ceb0b820c0c68445c18aaa00fc1dc83e103ee18a424d820719fa1dd43b985b50b8234d467a462d87c2159c1218555007e0c5c10387750f021e8410f800705be18a43164b5d821612840e1862d87c2090c2aa803f040e1dd43d087810f161dfc1dc862c957f07ac990462d87c2159c2c2838103ee1c4c30c862d157e0c0c70a8d790b760a8c3b8827d05b6086a55fc7130b0a18641f0820d0746368c6b0886984da0a8c3018b488c5b0f8410683a1067a0c5c13682dd04362bc45aa8361054607ac390932087170a4c1f0820d0e260e84672849d0942355c6ae830327ba353c6ac8d5b1a9618641368317047e180c5aa42ad8526155401f83e1071633941568243040e1df43ea9420855b0a4c6a6810b0aaa00fc1c083e12356356c3ba877d0ef61e84403874d10b604ec21784351aa611ec1568d5c88f718a416f82e10caa194c18b831d25e61b6434d88670f6d0e2e2aa803f07c218b46468241040e1df423d83e10716210c646824119d236446358555007e0e8c1fe8d831abe0a8c5a2830f067a0d5ca1a84e709a2362a421c555007e0f8412182070efa1f541e784051b0d18b61c58555007e0ee41f081f70c5a042c42182430ace4eec10387750efa1dec3d0874d0faa216c09d83cf03ce101470086290caa194c3b982e10e2e16ec9574843871618b41c086dd02160e2c2aa803f07c20e8c8d5877d0ef21d343ea879d1c2a35e41cc8139079e08f41518bbd0ba20b540388cae8f7b0b7c170831706c206b498e92048dbb155401f83e103ee2184354c62902161dd43be877b0f421d3442d82df05c220b409c86550ca60c5c18e836103ce1c5c0d6869b10ce1d82316c555007e0ee41c083e103ee0e7c1d18c631a1218a48d58d0519ce1dec3bf85bb0546216c3b88b99072e19542b6856906c20d8c58386d910664612315c55510d10e2e1c5842f0c550e2e1c58def086a378a1c5c38b0c57363c1f083a1074635d41518b9106060c5c6d1438b871633a42e98775100e070c378850f09d213cc67e827b822209ea2e9c555007e46aa1c5c555007e46ac3ba8807086a0ab60e186f10a1e13a42798df5021a361c13dc62f0909043e0878da71b6e10d46d64185a7a220da087d403055206146628cbf196200fc2aa91ab0eea1df43bd87790e9a210c1848cd90f421e2c630810f085e32ea0d1ccbb033f10bc66c4185a8060aa40c28cef007635fc63783e106120c440d18dcd0a9e46ac3ba877d0ef61de43bb878b0f421d344218727021e3544a0285250a6a3594334823d0d161aa46e485671955043e3de833d02160f841ae85bb033e0b8416e827d05021b7436b862b06360a8c15682ab011620dc65181d903ce043a0d1ccef0da2199432f8dcd007631bc2a791ab0eea1dec3bc878b0f421ef4421819f1aa250142da852d1aca174c30185f90b5637220cfc10b07c20d742dd827d05020b841c582dd0ba60ab4155808b0c5618b439081a3063647ba0c2c309062206140cf8277052d067e6a693f31b0a10bc6c74185807e15548d587750f421e2c321819f157e509c1ae818504fa09ec28f800905c1061667083e0821f0d740f7871b076a1f243e081d91066043c04586b503092afe01f855523561ddc393877b0f7a1df43a687750f421e2c321833d07c20e7c085849d16ba0d7416e921305c20c6c18e851f0a3a188413e8281041e0a8c155808b17ea1aac63886690aae2afc36e8ca303de0ed43e287c90eaa219c0ec81710d2e31d4204859699470e2409a4abf871604c455f4c71867a1b441c584350262068c6388ca297eb34343558bf50cd134362928def1a6a38225fac33d0da20e2c09881a318ee328a5aec03f0aaa46ac3bc884317ea4fcca0285b50a5a149429a8b5d27e637bc2148dfc99db10146fe4b5d99da1b445ae4ced8ba610bc2fc8d6b0d56180c2d58dea97eb356c21a8d5496bb1aac334419f8aaa00fc67691ab02161dd43be874d0276067c1c187a1067a0f841cf83a107462f2c5cc82e1063a083c1c4862f0c5a2d745fd835717f21c7c34b886d0f7e13bc2818bf499db0f841cf83a3284a) (ReplayFast.packedGroup 6 0x189c12d82070eea201c3928439084e10942748443090a11fc00384c907ea2c4c7c841a189d211fa053c5250a82390c7168e451c32189c8d787750ef6201c42d8653111a1a4471a8e3305ea38c413d84e9084e10cc71d40518a8200ac008800f001a1be402886dd1c36395c21c8e5280a3189c08685270a82148c5e886f10d52189c08685250a82148c1df805108721d1c0fd81a10e9a20348d28cbf009e029c396474788723f5a2e7c5650806013c1f241a190ba189c329868b03421d1c4038cba8343217431386530d1a1a4434580510caa331421c810d077e469409c81a102be32ac4058fd70f4e07ec16f87171992159c2e7852099930c8c660c7ab0f820ec2028c627021a0efc6968fd919820b7c1708cc910ba195432987170d6e1a2c3468cbb101e1d3c8d28139034a06840ce815f0dce21ec43f87ad03b245dc028869106453326313810d0fc220342418485099213a41fa842720024014805856508063502660c6270f4e1e8440688591947194c3458cba8de315042918ca30de208ec131824f19823f8c6578fba9983093c131823b0a8233146698cc11991334e291823719933ec417a8fb2998b46a40d2885d0e9a4692660c3271fc132fe24184c907ea3ff2378c5230a82328c313810d197e216442e88070e9a120c8d2813909920694378816507ea100c7ee82f51fd132fe2a08ca30c4e194c34586911976203c3a791a5034a1bc42058feb05ea3f7a65dc627021a32ae6ef84829947189c08686a897a3189c0868bd119461aa612d86a9040d328e7788cab194608ec131824f1dca3b84657c327046d32ae313885f0ca646a43488ee705ea3b92651cef10c4e04343a78731234a04e40cd81651dca328c17982f51dce46a442c8807090a13a428786c30de5328e18a83271dc231c62b3935497a32f44130825b1dc52f46313810d17a204e43a387490e96201c39a877b0906082426483f51bc23baa5e8c16302ca057c313810d17a2100c2058c71090613241fa8f2e98e3203c3bf82091dd92f46313810d16ce0c3c188835706a20e042738c1317a21324347868d0762120c3e287c9101e1eb43b2874f0f520c848d2930105c11be608685410a4600ac00686f91de638ac12d8c711e1e18bc10387750eee201c393848309920fd42738f330d1632362b284030b2d31c60868ef304b634ec78d8bf585ea0a7a421c40b0c02165237cc10d0a82148c01583bf10864054765825b17ea42e480a81f51d961be41034bf584b60434015800d0c5e081c3ba877d0eee1c9440387390e4e120c26483f522824fa48ae484390862d7621c8ec0908710e42a0900d021a00ac1df81f504b6210c1034b13880620f2421c77d0e9a04e44218d4890d31c6c9ae83b09087018c034810314911f662e88c108df31df43a681391a9201a4378cb67053e18ae17a827480171704005841ba2c63d3421c915a801714942a085230056003c006841b20223b1c7a581f50df2189c086802b001e00342418485099213a41fa8427227a453c02780850015106e313810d0a4a150429186f11dde389c315800b0f7a1214274842708363ce23dec1f50df3203c3bf88608c5704340278f3107ea1324241880f0e9e1dfc09c8067040d002e0fa8627021a0efc391800b10b2203c31546f18dba10e480446dd8c4e04340fa88610d531dd43bd880710b618ae241865309921a2c27345c19f563b6c21c8fa48adb1c242b4c6650de512c6344936c8437005c21241a38512064c1bb410f82220b8420c91aa811308f410340538552014c044810e811f216c170882d070e1952044c0530552022425d830e8113500c047805309320aa40448cbf1962068c1c08555007e0f8410d8cd88113500c0478053055202220fbc71f076232d434b408985260cf42aa803f077212641f081f7060602246748c6319ca341468485bb0c5246ac31587750ef61dcc42d856d0ad2195432986d30db211ee41982ad90c61a6a044c303067a1264044942f05260e042aa803f07c20ab46ad91ab0efa1aa43ea8ced079d0ab61c08555007e0f8410dd1ab0c52042c1dc81f70eea1df43bd87a10e9a216c41686550b9e1dcc2b386a908f502262aa803f09320f840fb8c6b1b22210c4308089094e362a047c0530932500c15483e11afe33bc04783171b2a043c10d85c100760aa46bf810b198a0a4c6a891ab0efa1d3409d813903ce1dec42d87750f420e041f086290f7a195210dc5530b81043e25d8310811f0f84a15810b007618b46e8820302161dd43d082df0c5e12c46e24053a8060aa41f0810f00a635fc6628cef052600ec0858d51011e0ab4a07821a8c5b154c3148207083b0b7c20cc7a10ee90ab6a1583e084370ab43ba82070a32145c16f878304350ab63c087a10831023ea01808f198a0aa46bf83e1062e3654156841d0b830c0c6e8441d87c20a4c6a881f7093e37144308dcd1aca1dd42dd823d0f161e04438827f1b7a001469a84f3043a14d4248856f09a236e2156c3e1198a0a4ca0f408f998a0ab41548d7f07c2331404783171b2a0a4c6a8810b070207dc1cf83a317320c0c16d8dd1072e0e644308b07177a1dd40f587a10f790ab61498d51281e0f82047c2931aa20f841d083a3281e2e42029c10f28060aa404780531961068e1818cdc80a70aa465f81a3021631842aa803f07720e041f082ad00a6)) (q (ReplayFast.packedGroup 6 0x2f5c1a08ac8a4031c7c77850e3a1c6437430190daa3b3016c11b51d195260d045aa51b782920c3a723c25d048a391a778c1ef25a13ba67748ff9086e3bc28d7c05f0469092672382491ca9330638f81ef198142e672990b91fe546b675a8ec907f63aa28d0c05d09b20fd28c2c60322413eae8c286090c0a3eaa8c2cfa70c063e928bbc671029a47ba8a7ceed01d2394a878c7fd10d94046808860521e140468088609201544ee219844aa26b12e496f511180be0fca887c7ad271143c63019008a1730ff47fe4cc199824dca82ec70f0cc2169c357503f805e393a800c86310de1eac3e5832303920ec2671c3b119c61f127f4c3df099d3f8e3c588709fb3100c2049110907f20fc03c4fd784420ce27ddc6710d353ece0c5837a909f1c74427447b8ce211ea427c6710c161a6c433884e9f2f033c15e4f5d8d5a16c2774c43508723ba27a6c62902160b82799c10b1a913cc616685948f0b07f43c24d5d88e63572087c62f021d3c3e9d493389de748649cf4eef8e16186a775c2cd23b1366e6cf8d9a9627150c5894d1f8a8e347a773c1ed26c53b8639092b29db707c495f4ed78076081a6ecc5431bb13b5616993149d9b03249884ecb87264bda758c18325a938ee0f892fa9c6b119c9424dad82ae36b2638c24f18e1123e340848e9c670e1c9c64e31895a48ca715c1eb25fd22161dc888490e307e4438486183ea218225bc4b72761385606891d09c274174151903e9c1b077407f4e0991a2118446a4e058026005491e4ceb893e33aa12fcfe104a2097c72a4e01810637f62dd827e81570ef404280ab0e4537d62b885730e2937ce33883209bd70a0c6554de78e1e1c2c320923c9bc714c429485aa9b93372420583ff1d5d372689d84011d85371602e83f09b7300640aa93aa9b6f15e41f94db180b207926d6c2270671369e12e826326f536666d38d991b3e100c6cd4d999b4e366475083ff1d49369e6d68d9f1b4e366a6d6cd991d39369e6cf840b221536961a983570465368e80484011ffd366e6cd911e9b3f101c6cf421d8ace08726cfc40907fa44d26cdc40b0802443a6cccd991d7a0fec7564d99880a0fe47584d9187c2090c11f8da09b1f4e4c03b4d8d87c2090411e8c8a9b1703440f24d8783de05b26c2c4cd24ce4d0a6c1c8dd11be14fa6bdc1eb03e207bc4e74d5d8bb603043e487c70e861ff442892c101ed35662f6853e9aaf030423585db0899355631b86689a9f027c27d84269a9b07ac9804ceb807633aa6a4c62905bd35061c081c49a7700ec8d082069a5f20544314d2b83ea218490088709a470a0c91047e18fc21df264ec02f193934762ad83da9a37127c3294d11807a0f3c3e787a102160b7c9b990f09a1b4ed41034d09807e4f7a420c1f9054621c22cbc8410b2d3416026939499fb1d9c4234cf98c4e194a491c04d124520a601b882899eb159c026824f043933ce317831705bd33be1df849b110933b69a0844a87cb01542b783e499d7189c66e91a48e53202c3944ce98c521952395c72b0fa5339600884928737313c1658bbc818f0e6c37940c5818a031c3914ce390ce1a6a669c2d319a5338697386e299bb496432a4cd9a4da03ea669c7210bb607c42358cc5998a0ed2664d2830c15331694487c6997f4b9c3724cbb85460872047c62902160f3c3e787d70fa61e843a7808e996311c405481e90e320e2416992db264132be26784030d3532ae366819706f92f4602f929896bb0e449184b1384c24fba42ec0550439210e671880e8e8f15dc65746f98972170600283d288371a1429f43d18a5a08d20d0c5cb084d001602180450056003c00683c90ab60f442ac800b0342127c0028ecb16ba38aa002c00d001e00ac0d0849f0836043429285410a4600147a78ef304b6081c3ba877d0eee1c9440387390e4e170479983f509921be424384e9084e3cf42158f448df3127c2a0825b040e1ddc393851d10863d122e0d3e91e890016006800f0056068424f80050b824052378c2611fa5170621c900c800b0034007802b0342127c20d854104b61704103877d0e721cec8ae840b01d601fc03c8005026202ae03180aa8b830034007802b0342127c20d825b0a82081c3bc879d093e10e42e08525213e180c16a82a10dbb0a6414f838d0521170607480eb213d06862e081a11c86386421c8e3c8343149429181a10de21be429285410a461b7421c8f568dbb1d1c36e418d831a13fa3a3c427084a096c10387750e4a110c2e784391f2210e41fa845119f213ec26c81e48df33eb47ae8f9f0c4e096c3548427084a1dd43be84e908861c9440387390b9e3e5c1fa84c91f4e121c20580eb000e01e2378c4330de11aa612d93ea834314942a08523077e3b747668edf03ea096c31386a90eea1df43bb87250e721c9c0d08ed50aca4fa43b985b925f9068665883f307ea13643a38ed7084e029e27d805188a20792005c5250a4600ac007800d0016014405381a11dba3b3476f86270d521dd439288070df23b5c3a3c42b1db11be6213842509d2110c23f85cf09920fd476a46a984b608220d0c5250a82148c1df86a91f5a3d7431381f504b606847cb91b70aca1c943b985cf082a110c2128f9e8343096c31383f50992082437887751f3e201c0d084268de310b47d346a98a4a150429184391eae10e47d486a908661b7621c8f9a8d53) (q (ReplayFast.packedGroup 6 0x9d41a894a091a3053c0a68bd287530e6432d86f2855b040c2f485e523c202b405880b30e161754387861f098e1694a609469020202e40ee80cd055a09ac0fe94a1214636e419b83c709ce13fc28482e30752232c474834b0e3e23544be897912fe23444b443a9a9520ea41d588d90696267c4dc8903138a52ac28a814f2851236646f88e111ce235c46788d18cde514a156c1030c3e02cc2d294c128d2040406681dd0172131c2c280ad016217a419e826906a223642738509055a23744aa81ff1c120a5c0f7838111a2240246ec8cb11ba23a64cf8461131523760f789652086235623088f7132632bc4d048cb91a6118446b42ad89ce02cc2f485d5055a25540ff82970702232c0f788d1131226dc4ce92e312c1234638f83b10f8a219c7dd869b0cde2562465c8d51196234497188dc855b23a40f789ad12ca0ab4821c8f50712263a156c1ef12ca1c7c821838911f60ab447b504392ce268497189ba935b267c4dc898b25c6258a4b2c71f07621f144338fbb0d3619bc4ad49558bca179c29f949905da4b12474c8cd11be234c97188d691b30cf42f484df1b7207fc012829702920e04181839911b238240f788e912032624230899c91b323640f788e913122404a2f89ac91d31c7c1d887c510ce3eec34c89550c92259246cc1ff11b223a447288c70c92410a178c2010a7e0bc496254c18bd2179ca518100a97f005c14854bd83fe0a62a58c5f7295a52c2a5dc71f0e423092a5ccb23296f0b2c58154b598220b2c5d14ba598320b2c5d254b38ae252c62bd826ea95f2eac1658c24a95b1c4c3858df5289a14942fb54ab82f605e45fe54a9a1ba42fca53c42f21a95176298945ca9431c4c38594a0a94b170c212531583d64c526dcc70f1b71024e049809103c9528e02c83f2a94348dc11c549f85c62d74a4ec1db066d526e2e191e0a8a3007c0a44db989ba0f1c2f487130e1e48f48bf8db928a1526625d84a71bcd525e1a29488a92b51c45dd5493869632baa48c34b28e1523e8ba93a68e631cc442f548d903a1f22a45c4630826451aa44c71703ce04c4a43c64928dd4b1e0f392c69f670bac7d954858cb61902a41c46128bd52063878dad234e056c6db943909b951fe385870f05ce1904256830e9f6f398c1298fb6a8fb15c42d6547ba3223eeaa3cc1fd04d5122e2458640a8ef07ac1c49205196a512a977c46125dd51d63e581ef076151ce38f82ac995f053c33781ef0e3e0e249028ef10f8a20644338caea8a7145475886bb28a549660f3925907610b760a6817905b951c609881ef0712481492cc7c50f921d543b29258a8df05343388df8a8db0d44a1b532785d64c9aa35c337066a055c11a546983c2040207fc1e101fd519e16b9442a8cb1aa43f093c6a8c7008c91e5461847209aaa2fc13107963e22a2ec5370bed213e2e8846d109d516e9f68e34a8b3062c1c7945785c60deaa2ac1fd04020cd292cd25902d9031e38580c6a8a7208c41c5451a7220792a27ce33070e05e49a6544d8ae216aa252c643094935662f88d58a72707b49c9544b8e2e192434b54498e26511e08a8148a88b46646c353158e3a19242e883890dd64b9c1d842ad855a4c52a1dc35128751a76433869d0c864daaa1dc2212875510e385870f0912197432054418b124deaa1fc04102911e0e3c182e0a87b08841aa8272a8770b9c19a543984020f1c31f853ea86f0b9c19b469d8cf20544385870f10321eb434e54358b1644c27ffcfff07fa3fda156c66f102a0ab2a17c1ff03fa3e5a34ec4cd268611dc16b86408d331a7437b8698a26319bc34d425f84be09747f051099d5644c42049108a85b0e1435b942b8c921b92a14c41319d91fde75887f71d99509e27f81db09b950960a89424a5c7054497152ada55a06aa0c2c66f0309509623092e2a84711846185421841a09b2971c3df0cf24b8aa0fc3cb2215399612a823d1cc9506e86d90cb07f642faa08c10d1a753ee6130824704a63ee2a07c7170c921baa220c3cb088106be09881aea0bb0d5c82e540586a24fba9c9c071272537e66fc8696a7f70cf413a53ef85c6469a9f5c15b06753d6e1298f5aa08741841519042a7bf456c12a900ca7bb054426653cf82f207625a9c14d029e2d4a9ddc22104d94ed6179830e909f162442753b19c4a3d042048f24a7570b8c18852e3a5c611329cfc47909992f9e1a5834117cd4e4e0a79315236b46d40b8538d86a20c4a9bdc3431f754db6110835104d94c560a79314a6c73fdc1298ea4a6734ce413082551ca537ce0a68df2a67340241298ebca6434a046c3531587be19bc267488b8b12222a988c40908063fba980ce531fe6102480452ff8aca4c3241fc04f107e327a94cd2991d7d4bf633883450d354bee08f81e4a2e3034404980971b16468422c4f15a2e23c64788842f1e290fa62b783e8a5ef065c0c78496a37b00c43548403009e46f2979c17123321a5a96dc15b06714b5625483d491171c7444552d1807e081a960c6490d394afe75f9159080644da959cec7224e0ff489e52afa79e1de294cd12107fa44da42ec56f10b94a2685f8e8907fa432a942c1eb24cf0e2490241c790461f0a0d8c17b267e4d420d7c1af038e06c22b4c2d726850726385856882e71a74436875702df05cc0e4816ea4b3073c0d5523387e6035c15e5213a35e017c2fa8db6a423) (ReplayFast.packedGroup 6 0x5266063835118f207bc14c82ad13de09dca4c54e1a54a4bc2a6ec5d1274d536e3d587b326e60a8c978548fa91e4bc2a4cc2cb240a45b49b889eaa6d70ab44dc838129be07bc8b288d525bb19c41a28ce30b0a0d1496e49b9818e0a7a4a4c65b06212356a4c8948818f235406380af1371379e9c3936b08ee190c6f349ef870a0e244f751638c1218148b154b389ba139a96ed2dd198126e613a8351072e0a5c4c4818b04de52cc4dc54c185a65302a64c2c9178d53061648bb891ab0ab406388d4a95b298c1658a1c91ab34dc46a54a9871a0df2a4ed16d1481526616994eea92b53040145265a9e622ea4dcc7131372499411c547f85922c32a39c2c917910ea638583a9284e48f2a30c2cb13d54f26387945529314ed60918496a7273a441fe90c6a583448c89c83fd1d8146662308a5c9f67536c14b4e09871a4ed263cc70b0e1e0e34427c2e3293a0dea063c0c70e1e213c2d285e918f23824a2a8a330cba48f48c494f30592232449a893d06964e4a704c84f0bca16940638571055a382254cc585059207c453e8a99154e0e24338834319c531e642785e50b4a031c2b88585055a1c2c63c91991132225c7d9923d139e35ec1d489e707124b04519865ca5832374a6e89d4a333213c63c85e90b4a031c2b88585055a1c3c8cc94551466197491e834b28e5197632e84e6a3331794704c70b23323ecc7045199a2de09aa704cd3728c131e62f485e50b4a031c2b880a3055a1c2c38789e51176289452d88b903de48f47d9851501920ea44fe8a7b071228f463c8a4382960534a1b8a34947b05ec0bc8a42909f031c156916529be213ca67834b12c301c42378e88909f15c42d5896512c252b415694df22ca031c2c2884f0696509c2f6871f014607bca6b8e0929ce137c8d382e328160a5c1c0839728be1f143e488670eca4b044fa8d4d14793826337814f0d364664704484fa2ca537ca1393c909be0d2ca7185d5109e535aa13c3990391213e4278a6307961924863484f8596213c50a53c9a2ca537c1a5871f29c2539c436866f029e1d5c70450f1872e0c2a704c1ef19c6361c1c08e05824e0c4a1f4c05507d1197632e947e946715c42d285e50bd252024a4d4ed1465237646e834b279123764f283411469031e7048e05015e23742f485e50b4a0cf42b88585055a1c2c1cb83511f660a5c00e9189281603740c5837b05ae0be406393650a16052c16488c929ea2522704c8dd0bca17a470291e10b4a0cf42b88585055a1c2c1a88fb3078e0f0ca3988ad114a228c45d88a9284e1c7c23088b51f7643c47664e05867a161405182ad2992137c702838106a20e64a54949503e21c7c1648e08a92b5254a7254a987020cf41a8838d073253dc6bd94a8a9ef27944fe8a7b28e22992702d4c909be23742d282ad1c0a0a5aa7ac1ed00e205c43a887570f5621b46f9869912ce19244ab54f385922522a4ac2c92929381604a94f31c0a02daa79c5e528161c2c1d493270a1d532646e85a5055a139ca64829709ce0ab417a94d92932005401180b6a9930254a6485a529e551ce45988ad117622a4a398898a9e71794a0581ff247a0baca4c54f18592251a8c4c2c91261410e389870b0e1e0e6414b86f303fe196c6ac85c5231123761348571295a378c2d5852b20862372a77c2c9172553b61658a14a08702bc05a85ed072e0a5ca05818b135a00a4821850b09cd410e06c917f07da018246ec58511ba0ab419e835129be0b248214fb3872e3ecc14b54d7944e0b2c53c4fb383fe502c7d9853ea993005405b54a999c6517c33887c9145252a44f64a439486532453954cf85a6535a821c2ad22ca25541698ba917262c2c5e3871f00e20534a6748dd855a459419e835112aa410c1658a3313f629e446e94eca087288c4f58a15144e410ca76c67129d70e2467154e3a9c62932a74d4e929cf539c50f54e985920b4c5df54e7859629aaa72c2c91549538e1658a18a2cb538c8b282c91789538e8b28a76a9bf537c16982cb13a5538634d8fbb0cde28c2a6fc9e305922a8aa6ec67119c5536e04a80b6a9b3004c01080b6a3ef16ec8fb4d37801a34daa6bc2c9175153561c688d50532005c4c454d3816652c2a68c397027e071246fc8d71196234c46f927f11c150a628a9428a84f1c2c3879426a92b2c34a4a8bc8a99f0e2477854cd8b4a187aa65c343119953261c69326a98f0e6414f54c587020a7a4b1c34112c5068e1c682e30345530e32d82e706155306389811b82364beaa58c397053d4dc69b887c0a9571c841d8409d813a2622a54c7651a9917de29985390bed517e38f83b0a5c70f0c971431f829a0c7a58bc385162d5136880860321fd3e362188f8ca6974d2c30486031d7d4d2e75e86051d8d4b8e1e2945d2147034422c4ce38e3e338a821c2cb03de07ac53e4e0987621f14433937b0d322e443248b969b7303340304caf8e160a4c1bd8988962715945894bd3809e2e3e01891be95630d0c55849b980b652824dbcc2506962b224d6c70b052e4dd44c4499d9b5a4dda4c4c5c505212556385839912aa0a5c0e486f303fe513432d88d5003a35624b2c557289925862ac944c92b315e41f742ad855a1c4ca34932f0202362c06694ad11a925561cc94b10b8a0a5a481c71b269524061658b8e91bb07ac0f78a85059629f246ccf9b1f4e10bc7c448d584de))))) (q (q (q (ReplayFast.packedGroup 6 0x26b491b8db9258951be2fa85f125c651ba6dbc3c30af251cc6db801b284e226c82154738af20f0c2fa946fa84e410aa36cb5f07062beaa33d46705a20b1c4a25467923a0b2c4845463a8c639c484d84092105518ea318405081639b2a31ce75080e421aa21d469265e04046c594a2a86f2d0c1658b6c96cb2db42318b6483931c2c37981c90cb648f28ccc38323314f3e2f691cd21454f2685f8e890812436a9dad3b51d323a4c2028e96a76b4ed4205840921d14ed6876840721fd478e22791e2a6d70804a4a5349807a12848e75327809e013480d53238c7e4ed2956c03b1c6d32be2a782068f3715348fc43a98f3617ac2f2870b0732531c05682970de607fc14883a929e645bc05685eb04d60be49978caea52b0ff48464955a0d241ac1fe8e688f371c2c1cc86f30cbe255414b82bb0f3609ba847c42b086a4202521d2951486421c1fc908ea52b420c84683fb21352556385895524cb197c1cc86f2965f11b42308b2ea34730941a18bd6a33305e455f4fe3a83610141ff90ba9ed304c40f38f1b868a51ba10fc71f043e0ed2704c1210925379e3378ce2996b07bc0f58a7e8d3b2e7c34e4bb5979a0d0455d4bb38e161c3ca424ba18e420ed25cfc34b29952e6e085862c971b01b40b846118e42184254cd1a31ed1290e1ff840520fd28fe0f7816a947b045c0a44a3b83ce4c8a306c7210c1928d632f86ae94671bf41b4404785f6011a518c285015a0a62516c28303160e4c1be49fd8d6e05e44b149b985060e5414b4963a55a1b9a45fc1ef03d62a1a45cc2f3062122ae141838d052d226e1cc870b112f1bcca13865b24311e6e38589650de51a764b188e68cbb382418945e79d2203a478d409d8e261714148809d013207922d2c2d329910ab6a3089fa830b1c6c1c28eb1252a4e9a063d4ed018e531c0c2421f996a1a620c2c0c726d6087ca77818529ca0ab4387835128aa031c9b594cd05321974a318988855b2a6430f4185855a087c4e789e7071235ec4f2936b0b4a17a44ed85150e2e274c44b88990bce17942ea870f299a0d4463c853f286e52044eb814b13be05e435b81848b4b0ab49b585e913b614544f28717112e22642ea89d511ba19c4a2f87c110664ebc35a89d713c2179c2f2870b299a0e34993421f818e0a7c1c6936b299a52f42f385e505322624011853f0cba0d441c0821f0b4a51fc0f682c925ba2c022d2c21f055a031c9b594cd1136179c2f2889d0a7e27f40f7829f07020e3432e835125ba27b2152cf1701d23a2210fc0c726d6087c152869d0b491976063936b0bca0a64148801704d6528417391a70cb91a760f3834b059252441c492050f8a1f043cd94bd0d391e6e011829f05320e344c4469d8f661c5ca66829f071a53842f385e50a7e219c40c8b9909be2e6c6f3869d05ce2e322d2d4cd03ce17a42f385e50e1e0d2c164894b129a2ed429f851501825314a2f87c9053e0e345d0817903b2052c0a6946d29ed0b760ff8294854b0ab49b5821f299a0a941c4871703ce179c2f280c70e1e0d2ca4892050f8a1f0440c886705ba14544dc838d0b4a52f445c853f0f360d4417391a71bce4f2452f479b83ce0d2c90287c10f66524438b82ad0baa1e6c5188a288f37079c96e42dd83ce0d2c90287c10f661f1443388190e2e17a450d88ab115a0a7c1c68a3b29b638cc51682d706a2469c6f38a54854b4dac15282ad0bd2466452842a5843e4dac06382ad05ba5314152834b26d65334156936b0476031c0f3829f071a169428a87170bce17942fc85d50e1e48143e287c90f82206443387fd0f66112c45c94bd0a7e1e6c45f835105ce50dc8d38de702964f3c51f48bf8f66524438b81e70baa22fca6d8a31a75e38cc517866f05ae510c51848bfa5ba28a23cdc2d5142e1e6c7f192f09173079c45188a702f21adca6d94f91149169628a871703ce175406488a31142285c1a59491240a48f435b8a1d0f8220cc3d9866f1c66519c50f42a583ce17a43878a1b069648143e087b3053e0e3451d81790d6e536c9788a2d054a0d446ce933685bb079c2f4870f117e230c5138a5d0696032428a94c528be1f0414f838d148a05e4a66872f247a052c0a6946d146d087e156821f0b4a0b749b582ad0bd22ecca78851524ca031ca62829f071a533491e833d0bd24d240f3870f05920d045cf8b9502f21adc17393370eba1d649e48bba85bb1694156936b0bd2087c5d9846526d617a49a482ad1766145406394c5053e0e3445c871b05b922e61a880a91e2d0b7616481e7173e2e5416e83b08b4b0ab49b59265018e22e451a833d11ba0a7ca6a85a51466197491e4a35855a4dac2f48bb3144a032410f83890e3622e428a926503ce0ec43e494cd247a079c385870f147a07640a68a4306a228d25d9ca5b05922eca10fd47314f5015602a821ea9f30d4499b5327a64e14faa7bc2c9172d53d69f88298a9e70d4463c54ef871a0a7a9b5d36b29db031ca58549983de0e1496e536b818e531c15694df29324dac1569165018e0b4ca64835118f207b41a582c916162e741c492050f821ecca7054e98f721d94a73c179070e4e8aa4cc0c7298e0ab4a6f936b29ae0ab40f791650e3e0d4463c89ef293227ec5118a41069648149ae94e6a9330ab48b2834b2931539e0bc86b70baa1c3c71992f105ae0a948d3833729d2052c289866f23dd) (ReplayFast.packedGroup 6 0x20063a785591002335c2ac84391c2120063a785591a5238442928cdf1002066c2158ded1a6a06fc0e18e071a0636d436f8cea90031d3c02185591a52384466f85151ae6181440080b701be11d4402877f10c2340c26292de9003025c2158dec8e9f149466f85151ba648e46e784390856331c6df8d351b8e32e44078809100e1d3c3bf880110b234646328e1708e90a0628a8609105203b4140554f9b523d7c05b849f2a9d319606f85250a82025c69a8dc71b5202dc0158c65040e01bc64b554f808233c23f0c7e11a1555364038f5eaa9701046808148aa9312842539542a473337c6e99238aa8714446075239886a550a259c4b32471551e24d8f5eaa8b042c18b8d48aa871504696803f2a8648d624d9234aa8710dc2149542a46b0f3c91a8f5eaa871494a9accdb1be234d47054f5f8a22144c313847e814f029c8e64dd39ba6373c21c842b198e54d46df4da9837e070c6788f5f1b5154d62928d351b8e32e4407877f1a321504901d203192d3196015804119e2127c6324cb98c4e1444289848708fe04140868499197233c270bc6051acd374e20384351959337e66f95351ba5337e70b8439226a337aaa0c091012e116a685c5150a26342aa9fc2591dad54f691a953b8a22144c0868480aa730d2c6fc5537809e0f8aa9ac4351c2d0a0623a88030ef1022e3c5808b050205f439155338c5e0b7a044c555011146fe01880b701be46fa987c0c9261d54c61d0867f0e29068605081a0aa5f017ca96552b8b46167429f5311a2d208e27ffd52b26223ffaa96c58107e554ae72a8e4f07f63942a94c52d0a4a16ba99ec17925e24cf49d153b98aa64ee29a6c179269a4bc2a93c6810e2a18ec26e552581a60b028cad2290aea528c02f9194aa47015ca90c577046d18c631986310e29547e1e9855924c5547635a86e0a4e704fc0a192508ec303249394169829a06ac3b0875f0eaa1eb43e1816907620eb412386f7064519ee33e867b0a7d546e1da81d50f8a1d549a9551983e20d049968ee6aa2f1774911538f83e24e3a3a2c1f101821c842ed846b0e8954560f8806f059e4e3e9c780f6aa270b4c5d05511829e19bc38f83b50f8a1d5440c88671b0e4e1c24f8696a6a707b49a95281a5022e8203fc5a904e901f6381861280430084213400180fe000403e4cdd8aa220b43148cdcaa1f15648c1550daa0a2d241648a0ea95b5304a5654f9a9f22d9aa85c3ef12b254262be8714aa0f37d42d554e3a9fa16c2a67d4cf29c54e4e9c990d2aa0b0b4c1658a00aa072f4416185f512b1540650882d3170d50ee0f883b2a61f1784987943b056d467e9c780f4826b00ec103919f026953fe0f8821ea9fb09ac2bb85aaa9f714bca5152bb88d64aeaa7ccb790b122ddaa68c1dd01660714a688143272153de02283d4a9e71c2c30c54f1a0fa41e2a0ac0172829536e2d1859d23d150ee3fe8798827b155424e810d278904de09e8003026d506e2ba85ac9a87350c101537584d23d7242ac4130bb61c642e886b50c1621543df87fd09e2074422552e18ae2504a579c38515e54b6e5ad838315e94b2e05093f126ea00a259ec385167946a625085d29fc7506c7f190c307f2433a675c55319d53d7e2a591a885130a247af5043837e410a909c683287537ce1a28df2a3bb178496551af8d124b6a247c581235d05560aa848e81571264970402d805a02aa676c51519d9329e0fd8ca69b6f1c2c2b886f30cca36da79dc57b24253bee839906908763bea791d1dd1e7610d421c842b1e453c6678c94db086a10e478854db9e2e10ec85f4f19a1ba431421b8f18a17b17d41e294db29491e1e21590bc84cf099c3c387c4a9db26d44df8479135544662e184209e773cec216843722313cee79584291e75536e0109218a86f12742e9500f9f96174c8414ff5a86e0b441638ba8965f2cbca6d4f6f97320e0c5834f5f832652a27accf59201e3d7a7acc49b09423d6254ccff515323dbaa72c2c705a22ee25d8c2c71761538625e94489b9337248a9913308063aea5f5cbeb08c62fbaa6dcb1d08c62c8aa6ac57b046536e614194a88c1b18345d04249849236e2a65cb6f06962a32a64ca9305962a22308c611174153161719244a9430f2c2c48413222d52560989258a90b4df4941ce7704b63f428ebd04123ae3afa306d2830c1952063089290a5b301d40b84fb988120ff489f4f7b8b1e16346264611a50618421d4c3a9020539960ff829684933ee473282489ef32d141658b768ba7174c2aa803f25b13dce7b98f7b09363de2a3fc2571cb551ce1898a3d061551be189832706214b8e24d91cea52b154c8544eb9a3aa10a421a8eb8a42f15242a78555224d40ee214903aa367402c2179002a1c342a42508f6c9d8b090c9864ea3a366154c2aa908a9c8b3914250849d21c13916863849f218138fe7518e371c7e126c7224ea39d46128424e8ec49d473aa424f8ea2a01f127480750438082407e25988449b73407c73a8db91c91407e80f92171f5d407e12d8241203d3fee73a82591c913fd67b7849f094242126dcc25b0486396a32ac6270ca917de7fa8f55093e3fea1d4c3a90bee15c43858399284e1bcc6dbc65f0b5d26b66db9083135a39b26dbcdb7135a0fe47374db7a52a39c24d6c401080e41fa2fbc61f23ce36dca3785f725c602b4a13839928d24cbc389870b2086)) (q (ReplayFast.packedGroup 6 0x1d3c2368c0501a21f862388a4a8e9f14542888c3d183e03442378a708967115c22c870f03c2137223ac19725910a0697e91911be500ae01585150a2611d425984e50fc220041408c2b181a11b42da874f188d200628185150a26307461d846d08de315c3a78a6e850311d401585150a260a045628ad108da11bc571874f13bd0a0601584750fc2141414085150a262c7c595846d08de2cdc3a789f685030a0425984e507a600ac66f838902621c040e981cd0df6258c400842b1b7d1f8623a802b0fc11f766f684291b9512ce23a802b0502145428987e10a0614041e987dd185616d4259920a8fbb27d466f86490fb927d628a85131872306c259846f241629b23eeccdf0a2a144c60e8c3b08de12cc90587dc8fc314442898c170a26144428a8c3508da11bc629874f14d111d623a84df05020f4c0158cdf0fc2200624d8437085220023f0c02b1b7e10ac6e7447589c6137c23a89f50fc11b1636286c90a7d27d627184df005611d43828515039a22bc2818505185a27d45678c3318622ca24fac5150056137c2718475115e30b414083d30a0a140c38281cd08de12cc90589dd14ce27d4618c34b29d512ce23a82810e161c4c2f4950709663842616cc3108da11bc626874f14c91f8660987050a2a073437d8c0115860d2c34d87e110de1f2c1da80ef14c34aac52448af89be144420d8c4b15b6303c1a587e100e24aac53048599bba0fe46e540a780ea029a401c0d108b913ee0229182814f0d343f0402b805614542888513014e13ec61a8c1708da11bc6298e1514d113ee053802b05021454289850107a613ec6158c03079636ec2008c9689f700ac05384f30a020a041e984fb19be13e428185050a26200c2f4845310b230342368c4690b3216421a84391b8e331c24f8cf10082538242ccdcf0936382a401c51308ba078c06887150d4216d43ee846f183a192460d47dd94de192453645b5981a11bc52f44fb88ea337c2898e071bba372c24d83f91819029e05384fb09f213cc01584750502337c28083d30b6a114422787dd2342079463788af0066317a3eec5750afa31d438a45b587de542c2ba8c74814f00ac28a85110a2630d460b844f08da186c629402b850216d401580a7239a109c00791810fb9029e01585b5014e027e04f84268fc31c140e681d70df6466a39bc70f089e1372053c02b0b6a108405384d10e6e078c389845c8e6f029c26a85b503ca026ca0440a7805616d466f8511014e12f48e6842118f6126c21b8c0f18c20fe466584db89b20142053ccdf005616d4053441b8a2a144426f8c2c814f4734213809b18f610dc2a88cb318c200f40f2923509b20fe4665402b8b6a11d466f84f309f213ec39b855110b2107c26f84e30a0a136c63a8e07014e11d47038c75078a0a043f0802b22fe0794228845309ba549c20d402b99be154423a802b246a15ce2038ca889b70f141408cdf09b61f842b98803005622bca8385e90e2922be2a88c7318be101c91a48038fc215cc8bf814909ba045c2ba880289b7337c2a883c9078a0a0421b8cb7194a128401e83cf08de014ca8385e90e2a136c2b98d8b115d32de3e78807196e551c67f4cb78fae1dfc3e7880709423d7c4308d24994b10d468340a79a0600f491a843707f2335c6ee84d9014d31ee21b8cd490b316d439b91e1086a20c621b8cda9007190429f47e1802600940a447df801e51423eeccc70872373a2b9c5730d0214fa39bc4f90b6a11d414084df09c60f4c6e58c6f2a0e373c21c8cc70df3465c8f045b588ea0a0429685c30b6a13cc37c843509be138c1e987371b951be61408cdf1c1635146e785510df248d40198cac8df3101c65645b58b8616d414084751c2214b437c45b58a5a0a042da84df07a617e423a828109c616ac25945b58b6a170c29682810df3138c39b45b58b86171c23a828119be144463a84df0c2e1c5462484d31c0e0f4c24d8dca896710d46e5447599be12cc21a84750df210ac21c8dbf198e025c32285b51b8d191626884a709e6502429a84908b6b10d42da81bf1b5233c442c849f2a9916d62a285b5101e1dfc9018d188b6b189c28885131ebe121c24c849f020a50fc678447588ea0ffc2058c9a88eb12cc21a828108ea36ec25c84390fc111d625986010856337c21a8545050214541dd85651a161f7c3ee87250fb6216c4058803107611d42c8843901be16d432284b90fc119166e38dbf198e025caa745b58a8a129c3f08dbf198e13cc69a93232a8616d46c0864503f620c23f0c3db18f6332c65b87e10d5112ce25986f985023512259cdcf086e1be46e78cdf0a8a1614259849b246a00f46838d770c3e182425e8c10896712cc2148df089671044705953509e614d425995491a0d20062508ccf1bd2410c67b474f8bd2482a37cc281080a102c6e7918107a61be465242818e9e156414088011c2232e62058cac900332e42ac852719d620047034ceb89520f540088ca9245e10042688ddc9973102c1ff8523226a200465c84a908723352652c4a9194932e61ea800d193634cc6524801800a4f92140c74f100215641408ceb0c3e180465c4ceb850215646bb861f0c1232e62898c1909be4b7a632c01902910a061408d2d087232da140c527050212e41ea8011000a31ec66a922f0d521dd43928d0b09a2332a140c281087235da402c4512945) (q (ReplayFast.packedGroup 6 0xac61f8ad3180a26544cb86430e0a07340eb86fb06964bcc038840b14ae338c1c094d1243d06562ba83ee814f008401585150a26140469880a709c61a9c1a68c02814f00ac2808515004214142818d3103a62c745948a81166211bc1e580a7032a27cc6378af70cd218c48f380c71acd074e280850309ce00ac28a8705004234c40ca8d5503a62b3c56c8ad728ee116c19e91a71555074e01585030a021bec0eb81cd03a6145438087050c860084251841f1802508c1c4834b07d5128e619837318890656292802114e2478425188311b9d06460ca8190894710e421a8cc688a74cfc37243eb8dca4b9ca2f4279a5ce0eca099c0a9157d008601584bb0266008428982792556297a13cc513004204cc06f85b4826709e423784e3005612ec13c80210a22303c2818d3108e230442f4813284f300ac25d802104f214442718c4b181e2b6c01586430e0a07340eb86fb07d622ba13cc02104f22982053c58f014d0fae1a5840b25e509e60158d310a06138c010846d04f20fac099c4530cd204cc31843eb805634c453180d107d6482a13cc02b1a6209e45374213a85a0d0c43d88672895008624c82130d160084273445b868651da22ac1970d9a0dea109c0210426141422a80210056126469884e70d4e0d3222ac02b0c861c040e981cd0df6144c58f8ac5083e140c60e441f871217b2109c0210a22144c62a8c170a220084289802b0d4e47042368c528043144401080d10426107c27188011841114e2ab8616883f12640158d31083e0084345821301a2078c0f0802b0c861c1437d84530b0a1a4c436881308aa116c25183f91935128e2ab8643094611dc26e8709232e541a22dc407080236ea22ac02b0c861c1428881cd03ae1bec5638a4b06964bcc07794fe88a7008410991c10e9d107e010868b042603440f184990056144422a84d70c621c5437686690aae185c3f0434d883e15cc6e542138042078c24c802b08a618c428284e30a0619a42a085570c2e29c424c802b1a620354068845109e6084c22d8a73069a309222dc6371b9e02dc418445389c61c3c01081e108aa1374015863508a612642818a710cd1107e202840b192d03f6295853d0cd100860108499005614142718d3101fa116c53783eb083e0f1424c802b1a6217a4227827912ca1ca433485410a560d3427987370c6e45fa1a6c02b0c861c140e681d70df610d45398dbb1b9634645918ac91a1604c46fc87e3069a4f0a394c44f0bd20f1401586430e0a07340eb86fb0a7a18d4258873722fe18dc5398b2315922f5c09883451bf118de7058dcf093a10dc683804119b517b699d875888b7140c0104373826254e207ec0210a06008428280fd0056126469884e306e6116c22e85e904f225945928c25159629cc09884711a0e293ca2480b123f5116e26b844f238d0dce010850501fa00ac24c8d3109c60dcc1f5c45d09ae04cc27c871486e700ac24c8d310e02074c0e686fb04f22c945658c2917e204c41c385e912ca30945398962826731bc21a8c7681fb00ac24c8d3114dd00861b9849900561444099802108b611642f685e90786138c1f580fd13f230821f5c55b2306004c29f40fd89c6144407e8a7108da26f429f40fd8a22307c563834b07d500860158499026634c432187050a2207340eb86fb09c600846108ac701fa113c1a58df907d604c460f8b210c2e143426dc5570cd10fae2888c21093200ac32187050e0207340eb86fb1bf21a5c09888651642212428686691846155c53986e081fb144422e85ed0bd2473407e87e086e717c41f5845c8043138c13c845d07d6008213cc02b0bd2113c4b2821390b210141ff8dba8043008422e84d707421c542e3809f09b50086271802108ba135c2028c6f0e2a171c2c284d9026600ac28884db0dda185c6e786cf0c024d941b98ae518b22ce45f18c5b13ea5222010c45d09ae04cc015821318de372c01087148427117426b813309c600ac20382130e2a32a4010c5c7078a155c010421398ea155c8cb85aa826700ac3ee86590df6075c0e685110e021c140158a6d0c6a18dc31085130eae27044e18ae7155e18c41d183a1073e0f849f98c7318d6319c3d48bc317ca2ff41098111090e04cc13c8728955f14442f489f988da31623abc6fb03ae073428887010e0a00ac53686370c861d5c3d486310bd227d46fc846d15c927d61a589f88f5318d431b86210a22144c1f08c7318d6318c0888487060a203c63687a919e51d5e37d81d7039a14443808705005629b429385350eae47348fd89f493f30cf48d38343155d1d5e093849902620d2c01586430e0a14440e681d70df61a5c436875702e24d4c2038ad113f247348fd4ad187a647348b98d9706060712536c6370a6a190c2718ac718422b446fc8697024e04c44328b211092196c61191cd22e6350437247dd805618d431b85270932190c38287010a221bec22d85e925c21f745368c1f09c618045638c2115a21a5c432884917661b846114ad1867a0d148d38bd494db12645688a6d15c7149c1e94ad1893200ac29392e119721f7629383d30fb929ce21a86011b9529c6015855b14df29b46f884291b9d29b621584351b7d1f663ec8c14832306440144a69a5d20ec24fbd31d07610086010853e93eb11bc4f0480188de29ca3f0c8010fc2307a400c46f08da29c23a7c5150a22) (ReplayFast.packedGroup 6 0x229425888b298cf174484e4c6391e612c447d4c6185c60c2a62fc2830529316e2fa83c3078a036c22f4c5998b20b3c16388a298b3227c164890898af0f0c1e285e908bd31562f4845698a702cc4584c4b81b6459a622c2e30c6d30fe4ab84b1134530f69ae91c88057148c297859d005530ee33f833524ae51aa61cc66f06964e1c6978696986b45e49a241d783ae0b02619d2f126ba4a120ddc011001e06ec0cc4c3186060a7a616c387291d30ae1a9863696870b245a14c2385c60cea610cfa9093a455a60dc385274d305e21d84311bdd0bc619a833905e203fa59cc2d11671303e5b08385171530361678a7894c30a0c5304bb397662a4a59ec6610ab92c6e59e8b1b07122ffa59ec3831679300e6018ff908524012601c43508563fc25f1d345294a2f8a5fec9fb05922c2a5f8c39706212f9633c814f236a4b0a5f1d18b057d2f568af843522a52ece16789e2967327441698a92966f4fc41c692ca966318d424b4b2d965a18248c24b2da23e18148934b2baa020b441678a769653298c1678b7696434d148c54b1fa0fa51323eec7dd1e961f7458f8f40963b10d458e4b1f8fba10d47944b1d8856445a576c2c7059e287255fc535157d2ba616882c7059e288a573c0d101961092170c62905c12b9677284371fbd2b8e05787de95b717ac0634ad9853e025414b4ad78aaa3422569c0cf058517062e083d490ab118c42a4ad18cde053c23585db0182112c9f684cc959f11c49a74ac78d124faa562c4f326452afe1438fb488fb013c1df87250e4611f49e343d1884e2acc1e84abd8b8e13e42134ab3834249d42114aab8a5e149c2d540058876001421c90aa801708dc91280570581001600284390f463dc2002c4b9000a00441ea400595c600140938439086610ec0518ab3155e2aac1e98d3107aa002c85a4ab395c600142198aab08720f4c2ad90b7093e42d2555d22f09a22aac53990b3155f15646a24aaba45e13245398fd528ca42ba543d3f90ef92a0639285ce800b10cc0024a7389e6125a002c3d307aa149473d800f000a502473f4a71a51e03ca537c383252529b60bc83870359297e1a0931694af096c8de48e785a20b4c50948e5a74207120d8c3d90c2d06168dc8ae914be29bc8dc8ae90362239c47280cf14da06141688a950cca3bca0c2c185019e0b0413b81b10de61ac436186c1157a2b9c0c1829f014602cc543923f14ae3532537c185074606c435e86310de629b61cc81b094af4d6c3ae49bd8a5e149c2d741b183622bb452b81850c3522fe31c82f2836322fc4f28aed0e3607c44de8a6d150e0e2492081b126fe37ac5734a6d93ca0b4c57482cf152a061447388e514de2af41c28a6c94df28b414186cb0d8e0afc1128a6e94db06144f282d315d20b3c54a81f10e36239c4728abd14e20ec419e8a6d050e0a5a538c7c310924e9a536c3a314da29bc112859f04d929be97c853e94db18c431c830a937b0e5c4f281f115da1c6c5439241071a4dfa45fcaed030a033c160827723722ba495b8abd070a487c5768a87112f4bc48ba88ae830b06141c085eb15d217d456b85d50e42225c4f282d308d607c406089bd287629bc3e487fd2275225e44b83a915d9225e0c283810bd62ba42fa8ad70baa17442318897152a0b44a408397117d225e5368a87117e225a536c3970309225e0c285eb15d217d456b84630ba2225c1c68abc912f17d456b85eb15d21c840c283810a2a17549d3887510fa22043d993af10a21f2c719860b29560c642c2833d27762aca0c2c5eb15d217d456b8721112e2bb40c28a87117e0e2453692b115ce37ac55e937f274e028c43a87b326320a52537c2d308d65202536c5eb15d2225c2e88aec830b17d456b85eb15d2225c576870b145a2af42e88505030a2b9a44bc70b11ce239444b4a61871a0a5252fc2d313c9295e2e88ae89497189c08693ca86db0db417945f1812e482c38985f122e127e61c68dea81f32f9c57440f381e6072c07c407d8e3a1f143e3886710a201f434d49f5829a1da24e1c3e11902091c687437b83b60dea4e0c71b02f62afa4dec0c1257526560f882d3018249ec6ab43678dfa0d9a4b1c24b049e1a6a457c71929b921b611f82411cd12166a3f901689eb13d424848319c8a3dca40bc20f26dd05be0b7881383de4cb2400c3c11e451f8e08895328833044420c95328fc310ec8ae47dd8fba10dc21d91588fbb449c21c911e8f5307bca884573858e15ca3abc5a10b4e14fa3a7c5330a5616aa25bd323096e0c2a39bc4370876402a394c34715d11c1629685250b551c061d185eb0e291bee1d0815325f618de33f83368c3b1c7c0a794452261185e6b283e1192a091c31b861d00a60a5c1808dcd1a2e153c30e82970c6e014c1548d7f1aa216ec6b2861707c2365418b82050eea0c1c3c587a11ba209fc0048d488c6f49bc30ecdcd07460e7c9f88dbd0856370230bc3e1054635422dac6a7251515ce19f820f202d15060fc80830e4513be23889228947066c24c813a883f154c68686548837043424f862709090dce02180b6869b152412d86a9261632320ebc48f01b654ba0e9c0bf01c9073637b86f508f2133427780a79046205a015d23d0c39008628986fb03ae073428885150e0a00ac3218021014e30d420d84e315a630fc0e983731659074e2898511004214540538c3509c6)))) (q (q (ReplayFast.packedGroup 6 0x14a446784470cd2141447d851310a620cc2ea83c107860f1422b88f70ece489a47ec8eb015603fc2828c628dc30f1447e9297104221d48a484350dc123f621788f188524572475c3c7031a02ac324853b0a52233c22386690782143c40081c3037e0e147c148538e2e21d4a164825938a33c449a40a7987e029c443418d888e0f0c1e3818d096226ec05588cf1362214c4e3888708f2209440c938711d5214e22380ff0a0a24120c6c44701fe241428289c70156233c4d8818d12ce214c4d0841307820f14977898e90a7144469683c3078a0f1c62d8c55129a272c429871d106e207461f84b31375214e2f085dd134231544e5418d878a0f1c35886bb031a271a07fc4470336233c28780ff0d6e0e0c4678447136202ac34e88ea81ff02ac46783c3078a0f1c07f87090e1e13fc0ee88530706117c47e8e0c81ff0f141e388f109fe1c2c42983831a1202ac46780ff11fb028c30d88fd0e2e35343b2887f0dca22bc32489aa91fb111c0558d2d1342272c28a871d0bb620e43af8d4c81ff233c1e183c701fe52ca478c3c3078e076c26e88cf09cd23865218910888f140c2234853804600540cd89748f770d2c0f795128ecf0f2c47a469d8e3e0d2ca4a444791fa214c28688e10d76144405588cf07860f141e3876718b61c7c3dd88ff13361a742098eb1136a53b43df866f225e450c22388368f7746e43b3c8530a1a23841e083c50f7625144788c55126a3ac4415876718e91eee429850d11c202ac3dd88ff18c6315447b85e10e3e514a3ddc8fd10a6238405581eb0706345c62a869d0f76264c3fb846112f91eee38f81830d761444337888710561efc3e587bb106e0ecc15383688d3b0e0c0f580ab0e3e060c1e183c709621a741d887c90eca1efc0d58eb10262235a68bc3830e3e060c1e183c51a2e428c4cd87f708c2261a68bc8b722d604ca47ec85311c21aec28880ab119e26ac4e68c5513223ac43df91b91272178438f883690a7143447080ab119e0f0c1e2871d11fa273442985d50bb6115c4c849cd8156233c1e183c71399214e35d851100460f0400a83c3078a20dc41994530f7e212c4c892a718b6428c49c88b1016e214c56748fd81561c7428688e10d7614441e183c5078e23f46318d17106e514c3df88f7110e12cc47d4d1787860f142ea85db08ae23da63bcf251aca3cfa47ec50d00460f0400a83c518ee0f0c1e290a3070607ac47080ab1002028c6a6875d0ebe20843e18eb1110e517c1a18d3291c302ac1e083c50a1a23f479180a3070607ac6a6875f0f862384a2f4c3f88f24f724e6c66f0ce230fa4e4c5db0bba22b462d88a2938b176c2f08944935f0f0c1e3866f0ce2345a4cfcfa909363e224c5c3c107863e6424d8f848157233c4d7898b015523a62508f37037e3e72055c0ab18aa267c46789af0a76009c29483c1002a0f0c1e283c71392271428185050cd2489c474911d093e05247c449c9815631544cf83c1078a104c47491148157008c1e08015078a02ac4e6850d139231da6b2c49b1e89272605589cd0a0627144e488cf135e0f041e183c52146267c2318413222a262e1e5898a8157272446789af0a7614a41e083c3078a0f1c36885d10cd202ac851899f08c6457489088bb89364552055c53b0a52233c3688669135e27242e888010046005445d80b708e206fc0554d5787522b4a6aac807277935464a88071114934261e183c51a11233e28488ce907b15149ff883c9a5b0f0c1e3866f1a5935261c682e3061131ee0598800919f233c63d83c10786378c2858d9911e9351639e80f09367144c28889b29a1b235c0a7899299bf0f041e183c5221131ee62a83c3078a142c47b88f50a02137c23088fd24fe23ea637c4131d55233e1e083c3119e23ac4e681e718f60d2c38f8c6f1396137c4c78de3137616246cd919c98df31548dc89a10a0225344c780c9138e17842308d0c92eb02dc400c3c51001237e1a59284919f0e240f583c1078a137c6a288cf1e46028c0d6817b11be140463689b329262712467c3890e360f141e3875f0eca1f0c43f92850d3a233c9a888df0696337a46fc3c5078e31ba467c33d07860f141e385d112ea0d2c47188cf18aa11d446f497592ea272463c861a9a8b0e2438d86b71a8a1d743af87650f661f0c43f8e33250a1b9416b833d0c8612f41874d4587820f1463acc751a9935061c392489a670f0c1e389530962264a635c3c3078e31aa63dc3c3078e053c0a68c7a9a5b19c463d48e186962382694c6b50ba21b82692c3c3078e24a4258893c9a330f0c1e389170962242a631c3c3078e19bc3388c629a2f26cc258895c9a1b05eca144d0981a2117a683c71b271d340e11e8e6099ff1c84165861299ef264428588f699e74c749424cf18bba266a675c4132389337e4ba84751389336e4b784751365335e0f5817b0355335635a871b0dc9333e9ae8e3291070cf419a8882999715549684cc7a5a2126c9db43358cfe0cd2662c18b06ed32e62898511090d32de0fa8037010a4c12659c1f50a9e16e49c191aa994b0ea49464c9b922e0f7c489437b85c60cd4199870906f5325e39088ad1132176c0f78cc480ab15bc02a4c958e121bca640c22104d531ee4b384b1137531de05b8f2298ab0f0c1e28c5498eb028c7914c7387524ada637c8e108ea233a636c3c5078e25a423a897e98d7) (ReplayFast.packedGroup 6 0x14c48dc89110b5a21521c5c0ab07860f1c2588347078a11d419e881108860e2c17183350442246448b84e51222245464d807108f23aba1c5c811078e0f1423a83c3096226cc055867f05660d1c0f7834106b60cf462282e3031a527c0a58335041a1334692844713760b24467838b0f3223ec0ec838f09ca268c4be84a508d213b498748cf85921d82266c0ab078e0f1423a83c309ca13344a0893908f224c403883df1d5d1336055867f09ca0b8c19a820d188a052ca4f83c7078a11d416487610f2a1e4c40c87c1099a50ec1c0830b0d4e09d2266c6f70e3613344e38479136120461598347067a1e5c05583c3078a31140f0882701560b8c19a820d188a076c0a5867f293e0f1c1e28475078612c44d981ef126a265c4d082c9071623dc1c7837704ee0ac43ca8d490eaa049c0b5807112f10e2e0bd838a894b02ac1718335041a31140ed837704ee0ac43ca8d490616204409384a48f2f02ac62d88ce85670d1c0f78341067a02ac1598c5b0f2e03044a988cf9226088417183348f2f1e5c1a081ef068e0acc452927912be316c4a983c7078a11d44ae80ab12a2119c271895b07be02ac271895b07860f1c89988c389ca11e44ab4797868207bc1a382b318b60cf405582e3066a088491591b907860f1c25880ab05c60cd411083c508ea246433f949f124a316c3cb891110ab326c2098cde8f2f24742c2885485670cf405588830cfe1e5ca4f82b28f2f02e41e183c5017e030441389348567220c19e88c3056602ac46787971211233e05c8c5701560324489879798f218f2159c88301720cf41e183c50f2e228c45b89c90566209e63c845e8f2f02ac44183c7078a11d41e18853104a0acc49a89411a4a251427289311272119c1ef847922650ace38d80ab03a20f1c1e284750192265c699899b188a0b8c27282cb03b60cd44c8820d08f2486c413882b0f2e1f2c15983b304ee0e041bb48c3929a230c06489a118f23422441c3c3078a24a405f80c9114a428c4a947f18cfe0ce2259c72f0eba069a224c20d06f5111e1e283c719b50636927890d05c6220a07fc4cd039e486a055c0ff078a0f1c259844918aa02ac274847512d6118463640ab831a12cc224853b0a52233c223866918aa02ac1e283c70a1e23ac478843711d245343f88f3c91d30f141e3849b11d123c61e083c5223619244d08461131d23ae22388cf031a12cc224853b0a5219a462a80ab078210a421588eb0c9244aa3f8c49d037e3e82224c4b308921fc40c688cf0a7614a41e083c5078e19a447891150936450a478c3c522911fc60c680ff0156233c29d852907820f141e388f109d211d4281866912ee19243f8912291e312cc62a818d0156233c29d85290782111c33488eb0c924574217912291d7271c20989a0888f143422384b28fe30f2c63644eb8ce20d0c34b44b38fe20f1c1e280ff09d625cc23a818d0156233c29d8529078212cca76850d0cd2272c324916122ae10d489244b389d623ac259899a91d713ac1e383c501fe25cc23a89bf031a104c1e083c525de261a3f8c18d09d6233c3f8899b11fe009c1e080150292238ca4189868fe313ac1e383c501fe25cc23a88cf0fe2214e1e283c321451fc647f8023078200541e283c7016e22dc05484b329da3c9c79b84291e7d12ce1e183c5078e12ca275c4eb0ecf0f041e287672102425421a91de8ecf0f043b39089085242723b3c3c1078a423c21790828dc31b0c1c886f289d7063407f80ab119e14ec29483c3078a0f1c275866910020b4c16586e108ea25dc49686490ba2316c8a0915122ba11144b546e18a7614a44678669031a02ac1e083c50dc219242e8915111e244aa370c8c30a9b02cc28744eb81fe140c2758971031a03fc05583c1078a0b2c4968c5b1bc625a4a50896a89d7143436183950596140c07f8023078200541e283c70de63c8c05b92ab18e6250449a841308c6522c80190f9222a450c2a6803f074a043c86a82f92161063607f80ab119e27344b6818d13621b844d5871d072a13ac16982cb116231cc49c44eb8ece0f1c1e28475134a13ac2ea85dd260624e23b3c46d12f513ae28883c1078a0f1c8499099210613ac21785b28dc3233c0c689b108931434223c023078200541e28f23016e084e1d4861a831b02ac1e288cf078e03fc4b68475134a273438b853b0a521b44334818d0426111c62a8991078e0f1423a89a50d6a14448dc89390bc220dc3fe8ecd08c225ea223c8f90d6a144440089ab0146314c23881f105a63bac2d989390bb6316c67b4213919e03fc4b686d1078e0f1423a8212831b1b441e383c508ea0634109c19b0a1d06361e383c508ea26942e889ab18aa264420983c11e4623e41c980b3116211948a486df21f103fe46783c1078a03fc0c6821311f214144d284470ba226ac62a8f231322028c0598eb1082622c4413846501821d043f887fb089210fc0f880f107fa25ea223c18d0426233c07f80ab0e2e23e4223839707820e14877444791f20e5c47c8505134a1adc22392a7104221d460d444788520e1488042138156111c07f818d0ece084c282853b0a52233c33488530c921c5c35b83c107860f141e3866f0ce226bc4ad81830dc2489c2598d3290a71c5ca16887b10ce2e7ca2542138e2e318c10988f28ecf23f447583c3078e12c40c680ab0c921c5c35b80ff0a76)) (q (ReplayFast.packedGroup 6 0xf321c5c02307860b3c4598899115a0e2c454444780460f041e189551cd222a4488806f11a511161af80ab28d21fc48dc924e888742ec864842f21a10e2e03a838a8863189c971440f80460f0c1e28e851d0e111474443cd80e23a121afc35f081e0f0c1e384b1136a008c0558027078200542728853130e26ac4cd817f07be53b474290bb0a0a101c24e83cc881f0d7c45b835f11c60f0c1e384b1004602ac01383c1002a13944c389ab02fe01c4a768e831d0a141424e83f9079b05247bb438b87be3a121afc0ab0b52187a166ce8507f63a32159c02307860ff420490ce831b0fe4744417f80460f041e183c7219a43041fe8e8a82fb19e461f407f8c4e00fc22140238046133403f416b87820f0c6cc40f78b0a290a011c0f702fa008c16788c481ef03dc0b5417d81ee02ac01182cd11320b4c471416b8046226207bc02301ee05ac46282c7119105ae07b80232372231416888e281ef02ac03f80230a7614a429b83c10a620f0c07b8c5b11ae05ac471846709c613946c188db07be507a0b5c0ab0b52498a07bc07f00460cf4055853b0a5214dc1e0853107860f1c46482cb11c638542d488d704da45bc258867f1b060e2c1ef866311b6232ca0f407f91a6008e011807f068e244203fc0230a520f0429883c300fe16b46cc407f804602ac07b833d2372493c159816a804703dc19e802300fe02ac4c38853133613944d580270782005408180b311fe0524a41407f80fe02aa011c0f7015607bc1a0885309c6063419e802312d225444be89790996053c2ed8c8112620b2c06493d10f320adc036c20d04d5008e07b80ab09ca063419e853b004e008c0678c8105e610c2011c5f901ee02ac1a0885309c6517401186fd0d6254c44ad89531106053ca2d8fe8804703dc42983c10786008c49a82cb1359008e07b88530bf22094011818d0a6e0a44055872103de0d04272833d076e145423382750b0a1a9c1af8d25125a224449c814f07be040425280b91c6a1fe43ff87f50ff61f9c3b4884b0e0e103c206817d02fe182c339867500da01a41e691f686bf0cf4135820d01ee214c2fc88250046063429b8291015607bc11d84e305960d7c0b0863c886302ac013801504ea487c35391b686bf0b2c1e0846701921d843cc87930ffa4f443e0884b089a38d49488cff08060fec4b7835f1ccd0e2e2d486ae856751a43f8416b86820d1c485416790da216207bc0f702ce0d1c44f80711221059e0b380f70a520f0429883c302d616b4a33834711c105ae07b8167249e0cf405583c3078e0d041a38c591216244473784b10fe2326c0f08c5682cf03dc1e18c5b06820d1c9158d19113e244423483df00e23ab207bc18d067a059c1a080f71902354207bc0ab01ee31ac2718c5b0156256c4c9867f25ca26d416987450b0a50f207bc0f718b602ac0b588a7129e25ac33f92e508d20f7c4ca897282d703dc0f78c5b07820f0c1e28c8112a62294060846907be0acc74e8eab086203c207bc1ef18b602ac1e183c712d225444548979096219fc9728515018225f42658987029e1cbc169846b01ed059e0c683c3078e0e2c2588167088e25a4454893112fa132c0f680bf0a26053c39787690ea220ac0b580ab09ca25ec09888f50a0a221c4bf444782ce153419e80ab0d4e08ec223863d81561a2c1e083c71ce639b473c8e491d46189c663454d867a0f041e18447148513b63e692d72445111e05582750b5245aa0b3c167114601c4498416782ce111c8b584cd87820f0c4d6444781560b362d493fa82cf111c106816102ce0f0c1e3838b096206344b488a912fa02fc28982cd130e132c0ec8799231202ac15b85d50c790b3605f82cd0bba0adc3cc81d90997060c0bc897f0a0a23d2252c3c107860f1c82c90550936416a223c33d04d5110e24d93b881ef1cf407b438b831a02ac1e083c30682253c6a888a512a224a444182b30f9a11cc6cc85a912bd0ace0f780ab0e7a138c4ad8513029e1cbc0c1817912ba1414479418d8682063405584e312b60acc6a888a5078e0f1423a895d071624a416484e512ae11e4739438b81560f0c1e28c5b12a6138c6a8895b12a20f7c63742b3878e0f1423a8341031a25742888347056607bc1cf833d0156009c00e885312a60e2c067927912be138c0ae895b12a207940a78e3502ea4d021c5c90b0156007429882390716257c2d4826c8717214c4a980ab09c6256c4a8814f07be38d43fc88191186132a0c6c38b05660d1c1a0818d088602ac19e84e5094a214c2238990894b02ac62281e107860f1441388ac888f02ac27283c7078a11d442989971a6625e423c83c7078a11d419e80ab0cfe527c1718335044224d41e0850f07960e3c25290ea888702ac19e838b0cfe527c1e383c508ea139422184cd1169110e1c5833d015619fca4f8c45068e0acc0c684e507860f1c2588443088e0d0426680ab067a0b8c19a822107860f1c63588a31152227423c83df071e43d4252c3a5094913361e383c508ea15344004447916231ec47c444382960f1c1e28475136607bc221817b0eb6206422389bb1362263c23c83df0995111e0f7814b02f61dac4118cea8887009c00a819b02920f1c1e2847506b602ac1e083c3088e2694636813107be3e147c9898b1f221a9c2028f94831b0cf41e183c709620f1423a835b031a24643cb8c5b0a52) (q (ReplayFast.packedGroup 6 0x7bc53440fd873a252c07e8389070a23bc1f3892a81fb250c1ce894b0c861c840ff83c711de0f9c1cb892b0ba21adc37188810f9603f490281f1114202cc14a40fd840207f419e8309028a231c07e8341081f0cd449343c792860e744a586430e4207ac207893f02f61ad41e3440f83d6250c1ce894b0c861c8407b892b02f21adc1e3c3c708a50f9e10081ff072633121cec39907390f1e05194bc873b0e74477820103fe4914495817912860f9c39082950146231c0f583c7034e1d7c3e183b10696197c4a3439d873a39921f3c643040207fc1c0924512560e0c477865f128e231c1a583e711420b4ca7f8589125d0f9e05982dc878f04c41e343cd9be64e1471943c78cce24da1b3c367064103de0cb80f6878b08040ff839124890f0e37586f50dd10f061ef87f5102a11343818fe8876f2c847cb438b8ce205343aa87ad10ce05b46f98697024e4e021bfc5f529490d7e2688bd0869b44c46979398856f1a7c38a4271837e063604b92bc82ff19f42c1416b8e3632fc1d740f7840207fc366837e81572ba4a86406796520b4c1688a0a804f2ce45d9402388e2118c4ed401d803a3a4c20190ec803b0ff41fd8e98802b0f0c29883c10a6e14a429d80ab00460074033876705a20054272885311a6235c46288db06ae0f2c271818d1b05005607b8027002a141403380ab10a6138c00e876705a2008c1e083c702d6264c489899707960d5c23c90c082d703dc013801500ce02ac271801d0ece17e4233817f02d60d5c8f3946682ff00743b382cb00ce0f7c951893c82d7008c1e190ca804f019c42980ab09ca138c00e876705a2008c1e189a3132224541ef846706ae432a00ac0270156139400a814900ce214c27180f7003a1d9c168802307820f0c1e3816b11f623dc47683df06ae3dd4866849d217505ae07b802328e204c4055802307820f1c0bf865f02d620c20bfc06710a602ac271801d0ece0b4401183c3134226ec49283df06ae3dd207bc01d0ece0b4401180ab004e0f0400a83c7122213941ab897b01ee052447a883128e2197c4c740f780ce00743b382cb254624c2033c01d0bf2008c05583c300ce0b4c8b582d11152316c44f84e3115a0d5c459827507be1a9c0bf8e8480cf00743908023015609c462d80f7115225e423580c119a6234c9c795150b0a0e2c1ab806681ef09c462d801d00460f041e182b7115a119c07b8c96856f02ac271801d0e42008c0f895130f8a35743aa8d0d26a6235a159c071271d09c600e802301560f041e384e309ca0d7c1c5835704e21a9c0bf88d312fa25ec45481ef029e3914990951282ff008c055868b07820f0c0bf93930c4e0acc85d8fdd00660adc9dc42b380460f041fe8401217d09c61c5802301561a2c1e083c304e208341db82b31ffe430c1a690ba876f007401188d3126222a40f785dd244647aca89435f81560f0429883c3076e1ab41ab83531b4a290c72d891112a2083c49842cd83de4a046c3418d87be42ea035c551079d007600e835f01560d5c035818d130e09b4931916e831b01ac055801d06ae008c1e183c11fc501ae055801d0d4e0d5c0118027078200541e3806b031a12649f18830856f008c1e083c32726126c0bf418d815600742d4818c80d702ac00e85a900d6063627289aa80d702ac00e85a90932138c1e383c506be009c29d82f308ea0b5c4af8023136a53b433c81511b09019e01180ab0d160f041e1907120d241ac68f8fc2803b0d7c033806b059a0adc0c6801d0a6208dc29485ad049106361e6818d11510f3600e8531046e4934163818d12610ade1e682cd00d6019c00e835f0a6208dc0c6802301560f0c4a888a91c2a49344bc89310192178410782b70f2a1eb49c484e312f90f3629485310b5a261c1e083c314850b36035806706be02ac1e083c3059a254416783b70d5a290a1dbc0231cd10b36035806706be008c16682cf1cd202ac3558015004602ac01383c1078e07c427184e511a625f44bd88d102e219e471f8751029220542828c3f12fd0b3603580ab07820f0c16686ad059e290a166c06700460f041e28e831d0e10bc747418d804602ac1e083c31b321ab4741818d1d0901ae033835f123a242c035889f1222008c05588c503da138c62a891719362f92035c3c31c2a244c05583c112223664356840e80cf0d7c01183c107860f141c58067059a01ac221801d0a6208dc92683b7079a0f0c70a80ab09c6326a1dbc02307820f0c81383fd204901ae00e8531046e493448889510ae624c2033c38b003a0d7c298823701560f0c35586ad088a261c48888d312a2493403580671262083c1db903704c2406a1dbc987249a24c41e18e1512f20d7c4a8820f112a0f041db8415206215141f3441586be254410780ab0d160f1c2a883e7086241121f3c20f004602ac34585650b22098441d87610e4a1e5488783e6876f02ac34583b707820f141e3903d208e412481a8415082e15942a38591107611f43b94445815605ae356816a879b01d4464820f11990d7e055835306bd0e2e1c588c5088e234a1c5c38b115201bc488438b80ea01c444f435f86be0e2c166c91d11c6008c29483c10a620f0c4c385ad00ea0b34741438b86be02ac1e183c7096211141e687f1249e316c1c5444780e622621e6c1e118ae0f0c1e384b10717008c1e184470716231444f89111936) (ReplayFast.packedGroup 6 0x14fa245c6c5091525767c68f9e92b72b741a08bdc92af214c1f9495392a63e2c72083fd1f29254e4a9840907f638e24a9ce3708063e122e3c5c70e292546454830e929f007c0ae494d822a0c3a4a5c6a50e29251e5eb8c2506362b224a2ce650e8a24ba4a1ce1f1e220ff4789494183c6040206ec10103c6510a04cc09901b924fe5ca8341154924f638986189277185c64984091b65249e9598fd91d4e0fec759401d803a249c8724939a0a2413c2149052926f462c7914935925e24ce3848a34838b39940ee8811038924c618a8f32925f197c379492d8e121aba495d3011256393c2058ff6925710142038e54837306e40f2483f880620fa494c6310c720c42493d0f708123a52492c25504a63a6248ecfed0812393248cc3511a79245e02685671b55245608b802892270e7c1748093005124465158343149d2436387861a81f32f9c55880f89217154c76b490985922d1a483ca19058e281a482c267076923fe2f4947c91fb187c263810291f74c9447cd08f212a10a4844415382a6049247bc355266923d66559322851b15d48d04193851a064c97a48e391c6094c12a8ec891e7128401d8553040e04f420f87750e2e201c1a688a491e3102412d8ad6914b189c45248ef809e098c2018165005e01ea476c4a115ad23ae2a89268905b1284416920f00d523a603587d10e4e487428e91ce83af3cec0eb848e91c73f4c853825b1cf11f9e1a887e691c30aec4c448db8a9e081246bc33d1b4e097c7fd48d38e2e50aa468c1eb070627dc925419d91320fca084c109033a04ea467c52f0a4e16b2466c7770e4e327a465c0312619232601882411a09231e2a88dd480c3018429f48c589721702461c031009a090403d474784d21d1a45bc03104ae107a1fbc57507ed22d62bb85ac8fdf16242c68afc8f072c5c593467980763b12278c39f0d86214a225c3d507a600348d8443f82f6104c21f87ef0fea208422586ff09e116660f68598899f19e49a188ad099e18bc3c1885c916707bc96e48b1a99a1d9c30d46779b2219da456c67927b922a633086590a7d229e0b28a4a914b043424e8482914712a492e48a18c860c3a44fc3f51b31227638c85d1159d226e2e88610913301746d848958152474a449c1970d9a0e34a2b456d83aa05c21c8c391051615b429f4891a5ee48c2441c03f04ae4f646654485821a1212030c5330aee15d4030802891031b04379486d8e3e0bc41a186712001216630c88558e1e1aba2cdc1f51a851666060814f00e20f046a245178b36145c2cc48538af25422425c4791871005600a8b36805700540154831802a4d1a415c0151135209e00a8abe8eaf00543ab46c5802a1b120c8c0150321209600a94d090470054a6d467b802a19ea408c01524e5200600a92cc8ff70054a9547f9802a4daa0e4c01503911f9e00a899c8f9b00546ac4799802a3c3a3cbc01527211e5600a8ef28f2300549bb478f802a48623c2c01525891d9e00a923c8ec300547da475b802a1e123acc01523fd061e00a81868e8b00548f4472f802a45f2014c015005114fe00a853e8e5b16249ce460b8b1211b430587030d250d9e3e287c10f5a1ecc1b34707a3162acc88c95248deb0aec14c441d821618a420e46eb9b463952374c20103fa0d4c19a467d821618a4653467787c2349c1268d128ceb077c38a452b8a5614cc2d742db83e20b6a07bc71b01ed19ce38d8c1a8cc70e244e0463d847a21b2044c03f011116462ab92e08b070b44a82457386a6311227ac63b09e90db66c689c2823f047c1b6454d8a9254fa29dc4bf1a6114e60f895128a6f0e44a624531804233ea294c0211ad913360108dc28997008465044a5804237ea23ec0211b1111d60108d9c88a70084690444d80423342223c0211bfd11160108de4888700846fb44318042380a20bc0211bad105600a82a100364942207c38713f90f9e1e48eb8878f4f3c401439d83ce1d621b1c71f28810d7638d942c863b0d2c900431b86823302178c71f26f50b760b38faf1f86092c7244005a15a001478542db85920ed216cc35706150a560108dae842f41941ae904c83e70d8c18d831d23dd03f656384e681ef0e14a1d40a78cf2029a00dc01b01074ea4a17853d0a5642f407e852b03fe004c285918328023c8a00dce65070206b41cc894b071a24ac00a86b70e36020c07b88ef03d6006c295853903fa14cca5e91970c36028c499870f0baa353428a875d0ebe1ecc41987c31c660ec419e831905e2249a0d6c0f701fb5364a5e40f7872e3992041c08301ee143447740f781060f1449580fd12861c8410081eb02f20e0c1cc83110616049c19e83b10f921d940d6408392960a54477838903d603f4100839d24ce1f243b280830622049c0f9892b01ee335c49f41f3871207ac0bc81ad834e028c16e408392960a54477839d01fa250c1c6892b078e231c0f592670f8a219c390820103fa020c4938ac706a60d4449d8947286a241a041c1eb24ce1f043d992f11c661adc0bc87c310921f243b287c50f5a0e24390889303e60b6416d814d07ce04bc0d686e722f6020c70087910f1e19dc396821706450f9e0f592670f921d9492543c783d6499c3e4876504020c3c093924a873b08040fe833d118e0d2c1a0840f128d0a5607e8201052a0cf4878429592960f9c49586b7070a250c39085d1118e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15f66fa853e867346bc1f78dc50afa0ce2663c9d106962842005c5770015066600b819922d13306a359224858b07741624657822a50fa328c6570a3219421e6c3cd24a913f60f78ba0828f051c27e4cbfa1b63a2412d8fde996f45a494f4cb38f9a115a655c43721dd2fee5b8838516b52c6658c838907062fea653c38d275517de7ac85f694a7118c2388a5287cb1c941f247379dd21cda650c6011ed9326ea6482d1058e2a8a64bc11b005131ee38886ae926f24dc14c495d92ba10cc21d8f8698f3502429a8a7298eb171c21347379fe61cdc77645c78b86171a417d4a5105d124e279849292cf420c7e5909f23523d9a22cd53112cd027622c845726be078404e4c73a68a1b7208fc7f1023d31be6398c7518de3c1a63ac43908563c02639cf03212610cc84e4c6f885a4252636c2990b963c8a635c46d08c22dca5cfc6b7173d318e37f92ec956b318c14c433f868e0cfc55a4c63a6be24da59fcb3f23a120be4178714986b30d49af4c5b957a1c5262cd3e105e508b6143822c96030e6449a44ff8cfe13fa394c72916022a4a394c3490e5116b629685250b59315e180829e98ab53947bc4b3f85962cfc1a08a8896a32a3c1a08b50966b0b2c5a64b1996320e1459a47ef8fde2cec2c78afa96231f3422e4b0186962e1a4fbc9f729952bb63b687989407079c098840e845b08b429f4939806250c2465c25b1195229e24f88a690971c7c425459988d2166233cc7170cf120b601e882c821300d408444eb8e3e13aa396c71d0e5920c69d488309057020c41548278a4a209a30ec34b0c391e562508cdc8ec3020c3ca423f81061d820c9c23f1621034e0698192920f00fc9bc48fd89e612bc2928427003e149c24b48b1841a280a0b4c34702d117b60f385ec8f230ef465b4679868a521a045c1f9011513b616484ec8b3b0e1c9a6452b870e4cf227fd4550f21072673281c8879b461c247433b8ace19e204fc09f086a529a04fd0d70852437200ac5cb013e0052176caed14160b245a24213859e241a08fc30f023e0c4a107c2130c3e083c35692ab0d4e168c2ce84e50c363bbc2f28103265e02cc8f0850f09fe50e4821830e841f46e430d85e5020223f45738c55041e186c08191b90202033405880b328d215c48cb8b69121a49ac2da852b06761e14580830f02822114a59420f8202033408182010f0a083c17688b0841f186c08180b30202179457380cd04021e140919469232e2da448684dd017202c447e85710b0a46e493582e5160221dc59c82d704021754489809d15e6083c49c8b3f169a2a245a583cd1681315606388fa924b249472682611fd91cbe19b94550e5d314e14c836b052130fe61f8f07250e3c0a61fcc3f2106311621d909c987f10e421b908898733a241298fde98371084211852d002e08d21b5c29906d60a7a5f3d18b05312b965728fda87d71c5c1f54801a8aa20025b1cc2906962b3259bc019245124e649c88fb054640a48158435204908fe1f0823f048a343a588cb3707c12c2657a838916e12c16741843b1d1d2bce5b18af292d325a454b4b01820602b458088fd0c3e1ab4955861b294a2b6c47d4b01a866187a107c20f135a2c0457b8af1284a2be2580c2c7160a2c04a128b08841f2bd45928b03041e2c425b1c38907062d8a579caf315fd2f660c7878497670ba41bb4b9f83d629a638d8a6897031c6c670920496d70e0c5f94825872e20925b4d2b924512d6617383348d0b1a1438a4b47841a0f8499791689673059c7e18e4b048e3ec231ec5eb29a9059e0b3863d04a6094472e4b379ac208f46894153894e12f40a94b298dbe3b0258bc42b1d3d2afe0f583b49047208c35386f2956304fc0a1802887ff0ffc75a4aa9a2023c7c21d90e8875f1c7c1d74a4b886a10e478e467588023fba0ddc1bb0ce921b695791aa841f083c4364a29841a08cc501c3e1246d12c6563848f096125e6429897893fb0ef465940a796b62d3c5b58b69014e2d9a4fbc34706922b2a127c545049d06462018e52813f064404f49cd8f5a4c1a46bc8d71fc1272e5c58a9716f62e043d4c34b0f51272627f84a7245d0c760a7831c938f223c73649c58062363a4e1d3c91386102c20390c293873a0c2028e8c922f10ac79c424f849e245a4e0c40b1ca126fe1ff84011ca926ee95f89bb227a102c75949bb87fe100476348a7805e229a4dad041207640ca4d9d02f085e40e24d8c4251e4526be75f8257201500ae015939b0c321abc2f288a89297156c8c0437186e2252a1bac3a102b61a240f283750e2926ae2048e76934b3f1483d825b1cd5268e0ad86891845268672484071f8d26765ec8acb06862aa22a3c5470a8642224cdc03d1ea5265e2a79294932b293c18d8a2a9327448c94d8f88932338fc2038e3f0802444c7c2849f2219263e4f4807115e9262e508807116dd261e4bf826a8f3715442aa879b202925fe2bb9310827b059409e497d857609aa092c2f5060204924bdc6890fcd1b1e36386cb0ead13f60a0802886df431474783fd21a106ee1b784fd0375253e00b894e80a34cac028497991320fd222dc67108b525de25c850e8ddf1bbc38a49758a9204d24b9c35311521aba4b8c057046d25be271889907e125b633f8353146925ae4e88341140525a61a08b5892cf48dc11b495f93ae0d045144685a6261a1429f46c58d96) (ReplayFast.packedGroup 6 0x502c22a8b5d0a1d0f161808125928e1ab41e28125053d0f164a38125052e02c41078705062251a408091e7019a0f14a054125873204923a7d155085e450a092c39725a6251ca34932f041e0d5c3a781010f2e049425384e7091a143a6c8d1e71b21251e4a391e705ea0d4414b9469020609bc9698d91168e0f14296940a8af315e48f143ff9c06102c1ff4e03a27e10047644e019d82456c20191389bff2c8c60f8663184d37ee2018f2e95cf2f7462688b315b9251e18891e7128d259e7e58e712136295c846494784de246410681fd28d20e6499792d307020d5c1a88d910202148c296879715ce04946fd8d99128e259c47c90111f562cb48d4916292cf366410780df1bda259c2e88d849bf712bc8c140d381a600a24a3c20f128d37e630182d4849f00bc1274d91a65e36426fbc70b0de52c865908fb6963f2c7ca784d65a3663fca592cd831ac91fbe3f78af5164a162c5914c13a9f23dec6094987930e09d23cdc79b23f137c60fe805f005137b689b8ebf2016295c8ac4b5996b213726f5c3fd1f2115fe01991f2866f0ccc19b857f24d51cae2a8872a924f1b7c4934de98aa62e3a03ec58900f937965b685d116e1378e3c280fa9bbb422456b8fd09baf0a2c14b4cab8dfa0faa525ca4b19552c5e21a8e28938f2c5c753488f938e223c727823d1cbd32ae6558f209b07360c9b14d5584424d125cdd08b1ec6418c5cd8fc6987352b42d2864922c92ce62648d5485bb0b7459c8c389bab3b047a280e9213d03c60f680f099bb03a476c4cbf84aa09847164b1195c633c204cc2b90131096665f8b111d7a09647294b1184c6095c804409b81362c424d3c739000e01ea2cbc5490b2d176637485d88b33166485c44ff86a613fa49cc553127126663658cdc930702cc9b348278106209a48ac201122925ce0d6820f1331246e0d6820f1305244e0d6820f134d1c760d6820f1235133e0a884ce87170d141c5460b8e3a182a0b4c1eb02d1176633f8972878b08044894391878a0e42028c71100a1175e2eb85d90ee5374e2568d449ba3389412d8f409b9f3f5c0f093609b9b0e849504dcb82462a626e3c221235d3716297868328d5370e3c782c09b83126c32a495992b2437a3b6c76d04561c3c4004217842e41e26dfca8906962d2a4ffc5891d7927be4f78a45070627fa6dec47108ca310a45cc011008a22e2625c2d328d9117e8bc8c4b08bd30364738c0d171136ee111879894b311b4230846f14b136d631384869b630e24a5b8b429b5f19c40a692f29b570a1420a4c139822162c6094077806201da6d4c23f1a79369e48c826e8b4b1694a6b423fa4ea08fa6d1d50301ae036c1f8423f847e54bc29192329b3b3f4c81182411cf1366e5298a6308ca30ba6cbc0ef01da388a6cac38317ed2c86123823d1ca502769f8809c91c72c849f846f191c6404c3788e589b234c441374d8f9c5e03b470c4415882a0af26c6cfaf0ba640626c4cafd015228426c2cc2705962eb26c1c26104aa393a4cac99513b136066bd945e9aff2b7416989dc9aef31741698a7a9ae70bdc22a4d599ab20b3c1688a4c9adb30441698a489acf00cc01e8e2c9acb3f1c843825b1cd906de0db8c64992f08341f081ff0572088c1428c969abb02bc05a80288eb708341f0875a923324642474d59940e0b4c5b64d518e4223426a2c4d1092908fe93a952f047e53ec15e4d43841a0f82699d3391f96426c12d8e7096d7105416047838f060e245b54b43984e0e24591445f891e08c4a6a805708bd25e627a8b4312f213dc70441b7836e0792697c46d08de283a696cff3205e09047504d278aa64f9c8d5416b870a05aa07ec0fd06b1349603e84fc9a432944613846b181534665288471184d345ea46939896cf2b0c5b3806f149131960068c6499bf02a4079403980723bb25acc7090e1e1c4434248f591ea4f525a8d1ad1f72444c2019128969f10d421590e6968707740f1897892b342fc24d90d88e8b2b6495e4675a7aa1b3499145e5a032015483f419d8e8a1bca06ac89903ca067406a80288393072430d445b96de2d3c5b88af508b62d9a2ccc5990cea393a2ccc3f9080e394210dc3ef07e214b410d42458c3e179466f85a909c6168c10781ad2372186c8cb876712b224dc0518b59245a26b41228b4312d62d442cc89088bcb179478c4cdf9a2e34841358d18998f337c6634d219e32345c1358d190bcb186c2f2919723c2027a68cc877235e139a5efc34117bd345e1358d17232e24da68bc16709be54a4107861b232e46e44ac91e1013e27dc663846f135a47540388b429a1b0fe471c4d09959a0d045ed425d94260e14502424b871a53d2122c9ad049609741228e6307f23982682d0e921f210bc8804cff87f23ad267dce711f96426c478908299ef3b3c0758f6699e306fc95e4b0593d20e245094639960a387a186c6390c620c32670c4bd09760c4a669c0b5015e20025a1ccd313a1084e1098b4299bf0d1c1a489e499bb0a2ca544cdb86164414189424b8496091412e8e5e849739b4125901896872d0c5034cd385922a223adc13f0eb533461648b4a9673094412e8e5292d300341fa4787a55e081a04fc09f218a1e1c85f41998032066219fc33f12d10ce6a97833888bb54840b340d988ba036494f42dd9f9639c412b906c82cf0b7459c81671c8d0a9690a82a520d9)) (q (ReplayFast.packedGroup 6 0x344497e80c50ac217ec2db82af0bc52e960d28f0293eb27d443792fc963b0b3c6254adb83d631f2395c72b00d52a2e54584071bd52a2e6868e3c946b143459747118e223d5c0178e52934f0d4c3f8494190b6223248bc8fd095e460c007801118f1210e2a788428f7b1a0425c85c107a623f47a346818d021ef421791350856447a480c03b12164f144d3877c905f095c9e24007a78a001c4e247bda28a2c7434092df09722c72375c7bd08351a063408439122d1a063408f408dd3479c935453d8cbe20ba1dfc6e915b50a8e1df82a283ff07fc72f448b8a7a122a04cc18f1765015e02b8098899f0f2447d4231846e14bc0fe85231b8608c21b0c4cf271107ce1b081f2802b07fc00a448b8a5e122a116c1ff0459065e0cb86cd2951084e2388465180d032e10994d30426083c7fa89411b0a28d406594af069652ec0f786eb2972481445994910f8a52d4433890106a209d42c284df22622e92480c90117ad2506a638213041e02c41cc8ff51516143406580c7192a31641cf81251281316614b820f18b2502c3828e4e9517199c109820f1fea032c545830519231994107893a9517084c1078a350a1a52e4a5a81310426083c7fa850d2972032c69886ed041e52d432180c7146a531c33280a300a61c54a8384e71f561a246128bd70e3e3da2417c357073238e2375c213041e36c46c240cb9516084c10786eb1fea169c2d0826b019602c4056932f105d2b6e33f87e6905f08341f0931122d213fa065c20d07c24aac07d8e0d01964c4433f882f09ca49747914a8b8d5a1bae109820f1fea0d5c3754a3595360b2c56446eb8426083c13a8ff48427533c10986eb13832b6c30d49bf86a23522375c213299e06b4210c5a906ae00aa04dc427013610821ffc3ff1c0106463758191137e27020c8c1911ff928a6a3d8df292d7135c6d1494199c251ca49dd4fd04e91c46018803b1c7911ae7d48fad0e2210d47c743e58062081c491877508d60f92389c4e50b611c4638891351dbd1c467d684391f511c367128dfb1e811a0621991448cef08341f08d3700ae016c0dc4597897a2c42245c68109150aa6439911c854707ec92d415782ae0cca0dec4bd0fbd063625e954a811306fc04484e5054502261cf83a3031a02241d0835907c208341378705281606f414b4089837a028c3d182a901120c2a0dec4bd037a0a8e3ef8941257906363898619031a0f8410683a11a7e50cc122418d8476083c26386172806332c3ba878b031a083c1f082a3085e35d467880951082356a151c3e11bde35ac6788081012a354c1518dfc831b06349f981bd052d06c60de818c81130224183859681130c143868da11a260f846488d61011206c22cbc2ff1d6a1c3449d83050b2e19dc1cf8711199a28d40df8af28b2f19dc1f083a11a2a36cc6c98d7d0ace48ec4b583170b2e2a2c0388c9292773ad45148ccd060a1c343888a35060e19dc06f83e1073e02cc57983d91a2a24ec7518c9294531c3418280df1b420f6430b8ead08123242386ceb50e1a0e8c69f86a7145216c275ac30500da0f82758d3fd052125964b285570c6a1d9a757cda326bd3ab61f08d1319223a8e9fb89229d3f049413a4aa985ce3712525ca4b15511a9635284e690f34c6c43c4d1b8c4e346a62cce6506263a7c185829f022e0a5c56c8c590f0a088c5694e9f9cca0c4c6d6830b053e045c3c24e958e420d0c33893ad0a71208e73288229c73067449a426780ea07bc390858d04ce38e24a4c9491d1f0c4433287609d1b329c1ac4e8b800e018c09a4e8791ae15dc0b34e85841e3d72475c4a111d504f612b813c9cff037c3c28049171d000612d854d02ca000273dc557282539ce0218c849cdf0c543458358869b189c086874b10b6195409c86530e2e05941a64e6b8aa600c412b8206800346ec0004ad1991a327c2e793c715a234e2733c0ef1ccd08f61c688e28113159c04487770e4e1dd43c08555047a102467a8f31124539a615082d4919b152412d86a908062332705c54904b6100c0278e0a9ccf10045c74e6389e606823a2c3010e8939862ab86a7097615f426d4a7185a629c429c4e5f8f1e26226fbcdf70c31067673285a10b4e06722bec6ed0c6215f2514c3a1060a28a4122429ba39a0a6a72ed24304891e1e2a787869cb71564921496987a60f5429189689cb3199c32f84e69ca300dc0188e1c9c9f04946a1cd4304dd340e4478b21080e0fe42cc8d0313592c8659091e49c9b0b4c2398e2c9c9705ec93e4e47837e195a363c323041a4d1203ec2d300fa14e22ecc6c70bb139161a88fd69c730b441a383b49c6f053c9a94e3583de19bc1a58cc29c5f053c96c489b8bb6118c44d4d2586963492716c1ed00e21c7c1a5951b271d1ff630887c90e861ff489d80f4999b0e8443b4c17999e38aa0cfcc17033e3332714c5530aaa431a70fc3170c59386614c8e1781423c8a70ac0a10db9384621a842f2259382e01893949ae70c046b94e0789ca0d621b8c35906e20bca701ca3714f60c6c4f34ddd9dc6387412d8f049b2318a46934cf39bba2d1e870908893570a649f88f22928f33cc536412586ae04921e2c9ab211104960928c57168e04941e282f7052e02b4732820f020203340a3870523ce02cc9978946968f04941e28297265e09bc05980ad05ee0d447328d9123ce2d1c2968147128f) (q (ReplayFast.packedGroup 6 0x140c1cd43399776083c5dc8ba30b122a740c78d25018e018496988032416139c1ea87dd09ae02b4518418f9746083c2368bb880c316141078bb90e422a740f7801b06720cf41ab8351024a2eec5c886430aae0be4181869510de1f2c27e83b129a60a7c5838f6f015a02c41c4839b0cb62d746eb81db03ba063c0304339867214341cc853d053e02c4648947286734aac54e8bbd15be0d045c88339153a2ef456f834b17762e8c9558baf06822e442718bb707be083c5dc872103de534c1d18b071732174420781651d652b7e1078bb925562ebc2ed85850e42534c58384630ba233249424a87841e04942d842bd819e08841a88ad312fa0af248cc6a900622a1a259c26f123209d20b0c16102ca12ca453ce71213e3d9c7e590990aa6229a55fcabf086e10ec8204abf9dee10d477a405380a6511a556c0531d3d297e0298e468afb014c2be496f80a625ba519c0531cc10496029812486e3014c1b8465780a6195a4c3c053130d25e60298978836f014c0db4a3180a6316a0dcc0530371035602980d4861b014c1864a2980a632da0ccc053033127f60298c748237014c08d45c780a6171a22cc05308b11a1602986849253014c49446ef80a61bba4bfc05312fd255e02989569133014c44c485380a6214a15bc053056d22fe02988be93eb014c704409380a6024a318c0530c6125de0298d8a92a3014c6fa412180a60482351c0530d451d660298758830f014c0c3411580a6045238ac0530e29079602981e4929b014c3608df4927b26f426d492783de297a3fec1f105a6176c06087fd0a7100765a88927003924863619264918f0b4459a487980a6463a42fc00f003e1b123c8c00f0f21213e16b8df287270e4c41cc283052d20c61a5945e8ff30e3404143238f8a1f043d687b314660c8a1bec65b0cca14fa041c0cf01060df22f9d20712fa02c436245ef80a6033c15e8223251a17bc2f9808311520a6451880b10f0a1fe44a6482d844a2542400c221266a0a1440048138eb652c23c8c01f1b550c660f586b7289e2344925831919f91b166dd88308c9b02b43f342ef80220bbc39743a386ae0e341d146179eb639022f4c4a714e503662f4935f01b115067c08f7f0a8210e476845418a8244d47be459389c6368a2b2c245015515067c084351efd13ee1fe8bd289071564936829e883f0dfc946441581522bd21f0c19d12d90e8e732867f06f6318442782290cc21964362437d85060b0415e82230e16317c5ec837c87430cf4534439f85a638aa1b6c627093e328a1a6c1ed25024d4a151ca670ba2298a139c28306ee077443c426d84461052126cc6b16c9090e84d85652119078e0f1834b06862ab20f1cbdf15bd077e2a785492149067e0388a0a83271dec42d8d1a830313ec2938e308187204c6c340a5814a1c8a044c5531201014e04484b900a5022604480530746060406180ab25be505a061c0c31a85060649e80c3a4ba014a044c36d0302030c34580891ac20f8410683a104de0d62061c0891ac2030c6bc819300a506060448d61018635e4029818103270c0c739829e83030f846b885671a1e15240c98ce7011235840618d7905f2357c01d82090eee1c9c2c987750f02042c029855b041a078c9d086ab191609bc66c8cbd009a33d44908a110a823b52061cd0f0326339c01d805307c2030c6b88567030235bc9eb8d5f0c5235d44fe89171ad506061f08d0f018635c4121819319ce00ec104877d0e9a1dd440380530c4e127c20f8485234a1b44274819b12ed030e687819319ce154c01d808907c216141b6890b19161dd43bd8781100e216c0618d5f27ae35bc313810d093e107c68d8483278a1c5c1a68a2900a9030e687819319ce0db4485877b10b61df43a68775100e1e843c083e1191601342c28553007631a408586291e66067c6b7849f083e0a8c24293bd234a346c9e2871703020d340f389f5018621720cfc3e119160134687819319ce0db4485877500a615642a9803b073e0e8c25493d3230632f40068791278235ac6b493f1077615046a541938f46014a044c33d033e02246b881df1af2014c19e8d3f19ce1a2c1f08d0f0326154c48587750ef61e8442d8d1b1ade4f5caa28d5e83bf02246b886a7067a067e1f0820d04d63332044c33d00a60f84106839f03be1614126819f1abe022413982fd04da358c4728af30cbe3332139c585033e357c0448ce727ae35bc6bc85450d22346c42f877f0a9a343a044c33d07c2083417f826d0111067e029819f07b20f8418b824d0b0a0cf410683a11af231ec348826d16ad067e1f0831719ce0f841268585067a08341d082730c9a322a029c19f0146014a0cfc617073e0e8ca7a819e811331ec66640538112014a3e8c6351c61001e0b280068f6f15dc66047b583fa1d9c2f58dc50c791cae2688c988c8b1c8455f42638d22098c64645fba01a4574760915b2272180c46640eb9e0e03ac84e45e381d20ab22dbc0e901de3d0a047c4a10aa2023a2b7c20f1525031626880c48927187c507404b8a9618a4017872b11d64d2436c86d30f9e012c3e842af809e15bc1238cba818b129c249801f0c89012e41688c703ce1e847a681791e6618a408581fb094200f41dc80c506d216ec3b9804b13ea15848bb404b8096021c39140c58ce2053408581fb007a0ee43db87b90f6a1eb443381d91072) (ReplayFast.packedGroup 6 0xb9c3da430d9dde54c2005c5a30e560cf42988aaf048a15dc10781ad046618f40058287072e0c3429f472b867a2abc40982448e0f053c9cf42278dda1c520abc22702ad1c16a03893e88a74ca422946958a62187a339d2ab165d18c62a2825b120118be4fd8a79149a278ca498a6a846308c412445a18b421d5a09ed06d1ce23d9c841813d2131031e37a80c68b3f049413542eb871a0bac1884159845613fa010c3f32946056401040d58b3e083c06a9197245117ce2178fc88bd300c495645b389924efa2d4d1232226100475445318b52270455791970a6230fa075c5b701d5164667b80ef19b914c64e0861b293623ea294c8432779106620c88da8a3326847e545159fa210d47e345138d4e16443828aab14651446169946089a70b3c668432f84a6091c7a8432986520cbc13544cd916208d2265d155201643747d39121027a3afa0b0c20f035a1d9a00dc2a100361e3a000c00102c10c66000831888f7000423d404b8002012a262c0011d29074e00081d283e700040f944b5800216ca252c0010fd9120600093ae81cb000407240e38002038a23ec001266d11d6000883488a700043b541d980020762226c0010ed1111e00088468887000441b4431800220ca20bc65b0bd10fee1fd899b1f8d0fee01f803b1ec50fa693a870687c70d5c49a42958bd63714a6a824483733d043018f42836712ac64c4021837234da001c5570c6214fa000c00107f60a542ab85750d4e16ac2da89c10a5100060018417094a132c26284cd0812114c2a4843108ea008412c844d052a06cc22187d1088a14c40828165000204d406f83e8836706cc29883e31996351c269444589561caa218c5150996129421885310366110c0628445085e111a218c30505290fee001841683671274a9e888481ab005c0d692bd00ba006402081b301a90fa60cd8d008007000c22184c5099a111c14a84ab0c6a11342178445012e13cc25a8dda80071454001849d07f60fa426943e387c60a521fdc2950a620f8e17f847c8007000c3e787d70e4a1dfc1f14003852a144428983e92a76134c240847f000614641e783fd18fe0bfc64743e9901e20243bf87db07c70fa41f18c870be632a41fd84308be70a542ab86a7248632b4641823b007e32ba159c341056517a633287cc889b19cc2264515852a14ec26644319a1610c465444d38c5e044465c44c58a760a5225ac4d313f910c628a85132a6d0a563398431089a0a542628443096a133425090430a61131624d913509990a56339844d08620a5426685e908863d7c407877f25be1314298886108a517a6339844d052a133402192d4852b10c42238673089a114c2f984430d2a0a5421784451a6a14d468085e88d2b10bc222860f89e647b406283c68be700fc3074295833606fc0e18531052a1b7c3ca847d094e2b142178444896b10c4339844d008612d429883d50a22114c37585f2896b13042e084b5088519ce223867308761332339c6730886245c21984448ce710ec46284cc896b12d4a7b46139cc60a62307c8431ebd0fa628a851307d117ce25484428bdf128447843e38a2a144c02783fd07c515f6129820689b754a44de8e6509b6155c6db857c8b43172443c458b868e2b322b6c04f1ccd13f63409158884310e42158f3687e336641cd8ce507a90e6e6cc85c11b910bb60f8919e857b1a8ca944267872e06220ccc89907e1019e62a91e700cd04560cc82ed022a0d5c08a801b03320184a56802b0332018408a82ed0b5252b20ccc061143a2a7408a801b04ce0cf415e8341068e2e445a2867f07362ee439084210b0a16842d384fd177a527c3ac85d50c26215c0cc87cb287513f6210858507362ee40308a1d153a099c1a38b45022a0d045c882bd07462e6407b87c710a217443074421822a2a741338341172225b45de839b17721c841a38b4500c228741d18b99070a03dc35b87c31092108432185d10dc5108608a8267153a0d045c8867f067a1aba1cdc11504ce2a741a38b450036108215ec061143a11bc5d1426780c2287454e81ed022a099c1d687c50eaa0af2133c2670f8a1d540308a1d153a045415ecba31c6e138c5db42678702018450e8a9d03da04541da871b177a0664361892e83c715b49c741159776018450e8ba3153a04547268bb8822b2eec5d18061143a04545d78469153a38b44e082ec83930e640e4419997323dbc1c2850d1779045608a9197177104560308a1d17462eec7268a9c80c3479c5d191e700c2083c62a8115153a2ee40cc8bbb0b1611b46924199a3ce01841078c55022a2a741a38bb909fa1f143aa81ef174601d41338171124e08340a589a71721046e6528d57075226e41cc80cf243e481c2818657125206643c2811b06120c44332865f045a0d6208ac06123ce2d12030c061022a0e0404180cf29a62c6414f8d570162063ca3982691559063e332865b0ec1045603080cf29a604546528d5707320ea414f80b10cae325c4948e8e822b018400d94d30ff20af4107811515ce078c0c78ae115062ae42e88b9e831f07bca5587c50f86219c424818f07360d8c5e588af17c10e6e3ec8bed0ce630520c7cbf9115e314208ac0cf06ae17bc14385f312fa046c08a882d15a501860c7806106730d5c13a418f86722eec1078bb91746162454e818f1a4a018496983d522b21f742e8868123da)))) (q (q (ReplayFast.packedGroup 6 0x4264738877d0faa1e8c6779082804339c47e58031005a427c84c8d3f2106126c06a90650222008480e8b21127218b43ba8317100e41b49de86ad1bbd008684c802d213e34fc06a9065021e04f48c686ad0aee4dd454384e7121a465c01084dc821f420c24d8fcb1ce241b416e8ad71cd626b43ba8b3917a1035684c802d213e34fc841849b021e035409ecd3f187d035608b8d3f21063f2c02082f705ba2b5c4d685e300be54bc6f880d5253e17d4aa0410fa13e34fc841849b1f9639c459082f720da091413588b718ce2dda016c02d20da42647e582dd021e3d9c09e8d3f21060bfc8328ccb0eea1e843f183170b56407209ec1bd07b2420a087ce711f9600c401682dd20da049c0b2813d24ba426c2a6877d0e723784210908c805b0cb484c8e71060a3d9c017849d021a420c2ad925d06060f6c17c909b1e0606948328fcb1a661aa40fd89750a921dd43be810f0e760d6c10b802d2126462c9f8842126bd0cb619684cf964216ac699432d865a3d9c1ec84cf21050cb684c810d1ce200bc32b906d02ca04e43a4874b0e6a1dec196909b0d523f2a196d25d0eb20cb47384657a132133c841865724ba426a32bc4cf21063f2c2a4941127420692267cfcb082b0f2456b8cfb05b31d644d641bd879206f461f4259882a2e3a0dec4cf04b20f2416c94631ce23f2c2aa8041037e06f48df44cf9ce20134027901d211a09d424783c905b20f242678c3f23ce09c216cc25905b23d9a31cd0830bcf031426745e3a10608047e5937500be0d7c09e8117099e30fc3c28270879b1b7c84e41a59e060694181907886df26b419886a70aae420c1b790988663420c84c849d066242741e68529935a403a1e6c33d210616141ee852904760f32294d09f1f96189c841849d007a23cc9dc43cd9f96127401e8b2123e22f4483284c90a510dbe7e5849d15ae08ec9218b208663049c09e8fca85b33f2c8418ccb0efa426c83687391f96049c7388275027a518c0b288ef1186423480e84d1018a0f32036c06d203a419419e810b047639c40b282751f9614c42bb82d9210615549e284a11cf6427a196c9ad1a72423216cc06d203a0cf413a85770a623f2c73881270ab2538c31e868b213e229c263855306be3c0c01a908c80db0cf403642379b960c42102c3411455044e52782d31849016e02d82cb15b9016e0308d7e805305740148041001e463402d8d3f0aee08dc198929f0dea28c478a402980b6044c0ae929f03fa00a414287af053105768c68d3f02ba1ed431c415d83fa07848c6805b1a7e057457284bd0cad05760fe81e1231a016c08986f71bc608ec2bb863d234234fc2f387950f6a05746f4804f1e2642ec21b90ca82bb1e5437b823b03fa07848c6805b022614c42bb863d234234fc2f38553040a1de43ce87b512861f341b784e302ba0cb411094df05b20e641cb85a528e2178a1b7c499234208ec0ed84e706de056c4c382a12512181416a47cd8dee016c0898531041a12f44ee8a63295a08840ae8a2f09c6222c53247b58226016c0fe804100521ebe25e8ae28f2b07f40f0918d00b608ec37b8577234234fc077928901de42fc56b84990cae0a922f3cfe51d22431c9c990d31c522b5c27d84990bce195e32b80af15611bde11d918d0aee3f0c31e91a11a7e41d4834895515ae126c83790431df516ae2bb863c836b06d40f245a986962b722d3c03f1acd14b601e803b207d129606084f687ff14b429285aa864b16a4960412d90f2041e4a885aa81cf1c7c38d8c5c814b1774252403582ca07d402783bb07ba08ec76b8c89138a1dd43be83fd0e9a039c0838499006a04d4085925d20c500d601a812d0149041e0b280a9026d039e0b2868b04763b5c3bd87b1069e1df43a689c501c2039c644826b041a0b5c1ff882f021204dc08381d9034a1ebc3e483250dee0eca1ffc5a709320f4c4d643d588721ef2151c4b924ba108429d83d507360f4c1ff80110a4e26ec91784970c3e138c281875b05461924237846d14ed0a8e23782a28eb711bc2368a788b8311bc2308a5b14aa276c52e949313e516be597846d08c230dc6208ad52926310a291c75b10220b0a225c019245d108689a879508424f9425c800d001e0f4c2e0844b0a460fd426b8f4922aa10b42d7914a8f2b134425489688843108425c92df0b82112c1e9852307aa00341fa84d109ae003c79f84330b5e450a221c81d0885108625c92df07a60f542e0844b0a46003400783f509ae134421085af889e28c22d5c5af0a6216aa021c0431f65008e0118ad508ca278a04ed35f01391e3e5e8826a8bf745747a2803722b64f7c10486030ef21e746ea81030bf637e424982a10965011e149804689ef05e40ec87b906d10fc61f88d9907364f941e988fd09ee004429389c88ed72a5c2e88a928ed33b647c4843b1f4d1d9e16a82a101951d662ba863c8e571e445f1463d9cf614c42da45698ad20c4230bccbf0c2d16a62d4840719fd08ae1cb94b115b202d43f3400b84560cf40058274861b1284843422b867a002c10781ad005621dc19e822b00164e6c66994b0845721dc00594f328b208ac1cb8ad9052e262430c422b867a21dc115820f035a0e5c14b828515620c241728d5d2961002e298833d00160e5c43b872b155e0914a3785571cb9002e005830d0016168c19e8531155e091410781ad0ece) (ReplayFast.packedGroup 6 0x4ae6bd834113da531c51b80f9a54a1672063cbb505a6257a04ec02b013a03e416988dc813b01040918045005604ac13a826b0052003c095827507fe1b74135829905720a7c0638137013a26c209bc96b03760792095c5b11ab221dc4e1402b82460034009800f1562051c0228041048a04ac14f94c705f60c1c09c80f52a4245e40158136827309148d384e70cfe21648dc87b6826f21dc7f1845a825714c413a41238082315a087c32b0572079207ac45d04bd0356055827504d615dc11c403985160de201bc039007e00dc792403980723fca04ed35f05321b74145809c810b142408d4083819e0e04041878306ae063c5438aac80db36e414182c480d7197c0ce83e280bf1c6c13c8cd480b32a248ee8a8e806b0aac0ec402da26a0a7a012c1931215008602f8746802300d40088d3f0042410c61f4011805a00d40088275060a0bdc012402d804200d401684a71c6214bc8d093c100b206da01ace710042129c7b3801100d641b4036849509a2423402781651f9600d484189ad110500d6008806b04ea09ac2bb85311f9600842538f6720da01b424a84d1211a39c49e985590c7a3c0ca718997006901ae7b38021010a245c035909f274231ba035cfcb1ce200bc008823b004211dc2a9890b0eea1ddc392872701aa426c137835f211a01ac20180f5123102167b38fcb002208ec0109083010a332c3be87d5021e427c47585e71359043e00885310606399428940859ece048c84f8cfb021e0212091d083094233ea08ec2750a621a9c2ab94e281eb4bfc9e385cf193e1894311868f270e176c22140d591460082016c011004209d4137830505ee0d7c012d09f20ca18a40354011804203d44519083005a008424c80f50022009484f84a11ece03540208c451e05035601690830042126407a8011004a427c2508f67203e410c0e0829e804b1a9c31e80d512790046010811d09aa00b424c80f50212004408280250032046409181551ece04dc1ff950f2106128484f896514650476010802d0932125409581050032047408c84e7026f39c47b3802f20ca03d435386ad0c6e427c83695211f960b7470f901c825700b424c8021092a03d4917863b137a233c43c86ad11460a52084c57509a24f041f78019245e149c31d89bd11fe21e207ac02d01ea3d9c084810f213e12842109082821f00842228011129618e2084c0f5005a3d9c042d09b1f9615240fa8d331ce24234201804f077600bc01084770d52259c48c87750efa1ddc0f6812b02be1c9439c87270e462b4405d808d010a039207ad09b005a12640108e711f9634cc01880f520da06f4841804503024234201810f0d224bfa07ad09b1f9615246998e7101ea01040228f030206518c5468a0700c6050c12c40f5860a427c84d8fcb0a9234cc0108119005a1264738830105ee052483c90650a1a1aa4314877b10b601ac26880f50c9e1b7c36d86d502121084a3141098d521ddc39388cb0a2e15842b184b481eb12643458649139501ae738909b1f961aa43bb87270efa1ce43ba87250a9200c40fa8d33004211dc846824312ce0eec2018c8d0b9e327c3b98ad10d1a1a3c2ef85b90b7a12d2016c02d1ece01ac67d804521363f2c69980f520da0424087c94b213d04262a480211ce239ac348877b0eee216c39393b304c641946e9908c81eb00b47b3806b19f6011401084ad02320c14180909f029241e428683cd16f501ae0168f671a7e01ac01080f50c7226b207ad0831f960b7456b406b805a3d9c69f908300421ab47e5806b135a174a035c9bd1c6100b60108e7100d60594836802d0d5a03d42ba84d107de465c2d840f59ce201ac0b2906d005a1ab4010852909524f4c72d81031642067c5b3402d9ce201ac0b1815f004211dc84d8fcb005a043c3a5908d0486100c354896711961dd439293c70b9e4e1c060881b103e1d04226810901e9043e08790650042134484d8e7100d605948368fcb005a152442d8cfb0952139c34586ab2766427a087c02109a212542548cfa80d739c40178021005a1d2c7e5806b213e04e40859065026e426c67d810f095235148464137826e0084738802f005a1d2c09c810b20ca041409d8a910c7e080459082dd0aee0c9c17a853f05e6489414788f48277129c01041379ce200bc016874b00d604e40859065213e008409b84d1094e125209bcfcb1ce24234087909b0ab2420c4d691a8821f100c318406b9f9600b43a58e71005e04e409b810b20ca0be416e841505fa420c83c93a1174900b63e9877b004239c47e5802d213e12ac31a806b0ab61aa484d86a7190a19a4008863d01ab2534598406b9ce2420c442890705b2426a016cfcb0fa61dec738802f0042242c6998b2105ba1ab472d908300d60d7c4d64021804200b484f84bf093233ec010802d213e130c25f8f670eb20dba016c0211ce200b47e58e6b20da03542608f67121608ec699810d96421ab472d40d58c86008424c84bd1ece0cc467d402d8efa1f543218021005a035419884bd1ecd035625c8020805b008424c8e712136221425c908280434264738802d213e189c7e580310aa600847b3810d093e03543ba877d0ef6201c3a6885b090a04ec32a84e903361b4428740d580423d9c7e5802d213e39c4735890b20da08ec6998b210d5a396c19840219ce23f2c010909b0d52008484d802d213e)) (q (ReplayFast.packedGroup 6 0x2e0c4258b7d104a0dd213cc0cf006a06642868b890c9215bc39481ef04871adc1c283ea8403033c01a81990a1a2e24324856f0e3e1ca40f786711e3607dc093838513062d7a0ccc56f019e00d438f872915f6080409888d10d3a2d7c1c083a90d861c540c08b5504f23da207dc3852715033e15580fb09ca138c12191d116da04040ee81e1019e03440cc87f114523662197c1790255090e2b78b7d16ee2db438e824315f614145c183cb08f2209415589f5218103ee19e856f03de4aac2718b7d06622db42b7814f16e60934a698afb026205b43a8875307821d7c05c81d10352028c07d4243829e07bc098947102da2e243a88503102a20841218b82865b07bc68b8c7c84b30964715413381be02ac38d8132863f4aac69980110702113c228861f065a0cbc05580c724ea09dc149831f298e52c4473889713d10cc62728b76865f004430f80ab24ea004469984930c3e1144227832d16be09dc0d085050a062bec2958b88865b4ad4055431fa69603a40dc43198a4e14bc1cc8944861b0adc33442f18a222ff2177d16d173a0b24520415382a6139a16cc4d108964f02165c531091e03620fdc30103f60a7a015c02b07fd0b1680685fb00210ab61498312855744d408142a58696309214ac7bd1e950a3e7118b17239508a61c7837b28b208a436585d882d71adc0b5424f8696053417884eb124e4dcc1278d8685170d146d742798c861bca136c7df00260efa131d343115a04441b042619a0a2d3c87d842921dd09660e391c48487392c37e87068473429c1868f6a846308ec1184217a50a0e2498f4213a506098412a8e568403083c2b78afb29222e220fdc1bf0e8906f68dc929e82470e3409141bb801a1db20d2c4031625036629880d8833f118c3fe419d801a09b20c7c46f042500e6365803881cf1c84073415d806215f20aac03f0bd1007e00f82ee828f07bc41841438a4e122a08ac061022904ee1fd8b9a823710041f240f1a3ce0cda032c0651d1502f61978f60810b1d6c68c403581e22e1c01a82cb16962cac0aa813b123e021201ac0f1170e1c8405e850d15fa07ac01a83b30f921d942848b790a062e1466b8131152900d605e850d15fa050c284850316f22e140bd80351b122a540a39247147500d65bc80bd0a1a2bf41c18b6103d603c45c38721123e046c0c78a951696191409885dd0f8200d4061879303aa0ad205ecb6f01e22e1c5c5813b152a02f40ae41938ba205d66319480828f28444c58cde828703c45c38b6f08e6119c50892ab16e903c61078a11032603c41078a1109a60042078c0f115fa14345c58a95041e28440f88147001648143e2875516de262c71b8b7f09be2de4a8f83cb072e3a4a078c19b02ea2e2c0ce814301e22a520a1c20f0336362438d86632332050a0cec1751716083c0cd8d8907121c6c5088b4b1db6064e2378b6e82eb066c1078a111b1205d40c98b75018214242818b79170a10fc1e58b6e8327083c5088175033636248e091b9169638ec39f875f0a1235345b0839509b61b820bac20f142211948cb8b74806b0ea495b8b4b0f8a1eb43e4818f152a0e5413b9221248a14dc0ba82d716ae0c7c0a68034831f0cf407c8876830314dc343868307210576a698a1082ab2e1c59582cb25462d2a0a3c91f0702303c1398ecb05d2035c6ae81c481e304ec1078a1109a617ac5c58afd01e2161430c40f1841e262c5b785eb14220e2423780f116c20e341418273256a3a648c982e32a4503c605494e70d6e1d743b187b30e821854078413b82762bf20a1cb6113f22e1209dcb8b027628445c38b6f071211b42e88ee123ce2d2a09dccb1170d02f639080df165611cc038951916ae02f419e839702760dec091820d16961774276413b8a1a303c74b40bd88e601c468381d5069902ee3ba80bd01761c8a09cca93141e01c45b641378cb219843b0412b9c560e2498e839c8247062c171888881f30e64a61949f0a6e1a1c1c8407d88e601f207ac04f272d0356820905f1082451a04ec2a1253d01568178055221501160208045002630fa023cfc71c9210247e7402b8b8a172435140138082040c0918045008202740238012805335ec06a8c0c80270104006800f0026048c015809d29de00a45588045024e0a7c1cc8d7b01ea32042d2812b05920b4c58580f9173904ae15680f9293903d66bd8d59181a0a6413b80d504a2166206ac0c70b3a2bec16989e8818f28141698b5e8053010414f80c7013a00ac091804505f603546ac8fe30b6218dc014833481ab048c17d91a7001a003c009814704d609d40ae863709cd031e04e8123008a0104023c0c71b4608fc8d38047053d031e04e802b0246010414f82fb234e1e3c055409d80820034091802b01aa298406382a5001a048c015809d01aa010453080c70026003c5588045024e04e407a85931fc6144c9c940f5824e0034009800f156200ac04e80410246035453080c7027204ac02280f50b2604da09cca3913e23544526413792864d7c944918b085a101c1fc8eaa81eb190c006812301ea0104015809d01aa298406380451fb638a42c98e832176013c2b69289171d04ae020829881eb08ec07a40c7801a00ac009800f156235ec0208127018e04ac16994c7026e0d0458a80f917d104de54280f915d504ae1d58d7b025627544f189cf298e279c18c85fd081d) (q (ReplayFast.packedGroup 6 0xe6471c829f052e0ffc370940a8253072408f8269044226e40948aab0732336a094c53d023f07247ae88b50a1a509c1cc8ce106260c2c08b8c65253e01143cc40f3a3aa0f9c4e340e193220c944c980c989422a2a035ca4b239a0982034c0e1034d014603080cf00a203cc56e406180d209e419e806116660144531891315ba256c198867f04b20e8ca608bf7070605e413980c9189d01a60348c4d06ae01a4626891300d603261cc865f02c21bca035c06115ba047c6238b3300a2298c62792850f8a1d5471b8c1080d32b7408f8c4700c22ccc028871f00d21f143e487ad10ce0324898806b0b0a0c64627411f80a2298c0308b3303d22b742718c4d00d21f143d6811f05b603e208fc4e3189a01a43e287ad0f922b74627806b019301445318061166607a416d8351019101ae56e805114c6018459981e905b60e6403580c997ba05340e581d880d31c7c0288a6300c22ccc0f48adb250a0ec4a568323189d018656e805101e6033c6088a6300e21434627871b122601841ab80c9188e053c034822917ee0e141008ef080d3053c608805114c601c42868c4f0e3607c45ee895b17ca546477883df295a0e140348c2e8193138c030c051182201845318c4d1c5a52b4028850d189e1c6c53181ed072e0804455829717ee09dc1c283b10f821ecc9548505189101a69998bf680c3014410b8a6280a3047c030823b00a2313c38d8add03de032460889a929a60d5c5998389250a1f143e487550eca05dc0e78c47029e4a7492c8b8d00d204a42cd826b04ea4aac92a8aaf0b31073e271811f89ce047c03080c900a2313c1a894d3234e4fbc59982d717ee333c942411f80c2014462794d316660e2457340fb86a246ba030c051189e1c6c56e81ef019230440308067019e0ed403a87c50f821d5443387b31c5e311c08f8c4d1826205c0b889050d362f740a581cf041a19ac6118ac717ee0b5c07d411f9822014462780c900ce033c56e81ef0e360ed43e287551c5e0aaa064c33d00a22b741a3834b12b6033c62680c904022cca064cc4f15ba07bc1c480c907462fda064cc4f0d6e2b742718c47029e19fc6d680611226047c05c80c90df630bc3c291fa823f05e427b927108a503460c0871480a303441d4850d16662b740f780610a0631240bd8051185e178406484130fee33b45fb814d029e1b0c5ee8dcd188d014628183a900a103461d48c1108c2140c61780519006482c06891fb0be247344fe853509ae0144995833509ce39645e8811e81a3034452f91fa866b135c352432393723652079c32301e62ccc531806f068e0b3c0f8850d259e313a191c0f31666298c0378347059e07542868c4f042e341a079ca6301520d1c53182cf03e203cc3a087c71c560eb456d8c4f070631344908bf681e7298c03782cf01e6085e2378c1081f302a410b406b80d603e45fb406b8a1a2ccc1c1806b0f821ecc14b82772552140c624406b95ba051c626832300d6019a191cadd028e31340f783ad068e01ac06741cb8396074453180bf022a0304617933317ee4d14106927504ee0cd459983150706256c191920528be313c29e8c4c866b08042868c4f0e360e1419183b086331f143d687c90712298c0f882db06322f7419881d9029e311c6e393ef0d1252b41398bf6866302fc06081151aaa30ba18cc7c50f5a50849b942db82f205ec5fb8c49071a224c22a884f17b90aae2718c4684f316a4626427383e21adc07b847d0f81098e82e801a84b3244c19e83470696033c626936d266a484c14387568403244c4ad8add068e0d2c0678c4d0cfe08aa0b7cc17156d058635f86bd0eae24b209cc13900ea01cc4ee4139941601c45484133a486489455481612a6104ae8b981e4824702d405784fe819f048c10080cf141e2db409c846f1d2d048e0958afb040205bc549813316ee033c507871b070a2d7c12c812311260b8c5a480ab1706331405f827704c60b6c3e287c110321e4c15a82b10e06083438389a316f9098ea2c87091126068c4fe82e30246062c19e87290e5e30ec02288e511f509665498b55029a47440b7838516be1c6c0958afb040204cc0678a0f16da4d4ca8c875101560b243d5881504e63b2c1418a2d04c619d40f0823f0e1213745be412b82de0e241008a9302662ddc0988541033605bc067825916be09e4095817b1706224c6b991d120cd09e60558013147a09ca12cc16f152604cc5bb9491006a1c6c0cd87df18ca04c40bc88d10256474400984fe840305bc0678a0f152607b40998b7707020e5c1c68afb16be1c6c098949102f21adc2ce8d4111a200d409582770eba0cf48e880ab24ea19fc5b980c108f905be5c48399171205bc32f813316ee033c50788811706138c5be847906322db409c849108de3aea0b7c16f1526033c0998b771712143457d80350156080434e416f9526033c0998b771712143457d8729006a1c7c098813902dd071e0e380f68267142c284813315f508060cd80cf141e26e458e4133826614045c14133819e283c5c48389033605ec09993a30eba1ecc4108ceb16e6036c2fa9275256a09dc9b4419987120964331843325d5033e1008afb03322ddc06792ab0a1214043948b7317122e0c94281c719d508060cc850b16ed06661008b55019e00d40cc850d171219242b7871d04f22d7ca2c838f03160b8c38586cd06ee) (ReplayFast.packedGroup 6 0xcc1e7424b82520492123c6ad19c108661a08b968393084c9be41b78b12163401a41b189ca019a0d2d1351485065626493c682c31e8c000411184ea00d2086c61f04de4d2c06740f182ba0042066c3050589021e129801080bb3afc5948e9680af08ec00080571a6501660088253047634cc16e8b211c7a04a49128ec1062a0c9c430841d1cf9015e08682dc80434834186400b935e4372004c1bf008212f4a3940018016000411f82851b46015c004875909a2447402c8c35268a0fb418a8ff3224600440008ea1001200c41298553040e1dd43d0805d004242fc03b8f8902c221ca03bc0451229017689186272156044416f40598002002c6d184d1223a08fc14182850022015c75080090aea54bc8ca83f3205e233c7ae80190376091c89082f3217e3fcc85583170831015e00582a1000200242ba8011047614c47508057217e04a41348ff3224647d4817934502ba01343ba8781100e086418a805909920fcc11f94a30032017414186ad09a22aac88e82f321564ef424c849f036e3e2202cc00b0012015c85f826900024d140ca405780020cf43c7800b00ae49d41428287230e17d400080091d42004419e826b1fe60cdc0ae8775100e15d403b81ad0992000c89180871be2041402c8117023242ac88e8629090e13a45594059867a09ac005805724ea00040048ff30aea01dc0d685f5050e000c02c9122810f0004004857500ee06b400580570bea49d4143800322460cf41358ff30022004c02ccf8902c221cc1af911c80af0004004800b067a0cc4135400b802201dc004800100160cf402b853129be0004005833d002201dc02b826b1a7a06b40b080450f1e469c4bd82fb15b1015e247856480173fcc004858500020f7403b8011217e04a48fa800b047614c41348ea1205e05743ba87810d5a032ca6f9165081a1c7c3f4886b25fa1a6c3369354801742fc0058011001204a40008ea1091e34b4891912107ba01dc7ae80cb0b0a01c420681c914261fac36f871b28e9002e7f98009025247d40008ea1091e40bc696858507ba23242068f5d0fca1fd48cb80588013187c0088b2d00ae002488f8011001608ec79282a11fe620a43bc879d05aa03a47504057810e0a4c8748ff300120a0c88f8011165a002c11d80572242150c1508ea104de4db4018815d041a1de43bb83a70f3a1c9c6fc80cd0b2a01c455d8383070a2a142868aea819b08ec19e851b0ac615843c386d7070a11d455d89cd1799021e000823f0011002e005801080af004485f800100120e948748293047d002600484b3000101561258f2280130004008848f04922cb4067400180220024000911f0c3e2cb4005c0cf04aa3fca000c01100ee000400480ab00163a84356812923ea448c004800100220d647f9831504a605743ba87810f42015494f80f1064e3e24855881318ca12b4066400b848a0024000929f002e003448687b7217e01dc02b85250016314a02bc2450012000494f8017001a24343db92250aee42fc03b81ad05ce14fc636800b801602da004c0010012028c791829918da3852004c23b22423fcc2a780111d4200c4103877b10b61dd43c0878b0efe07d402b85312216000403b8f25010e0e0414990570b760abc8178269217e04a489181a50da21b4c36c8009054e070c0d8829105e20aa432394ac85531a2c1dd86530ee215ac218875d035e537a148c6d1187106c625e84a71f12058415441a5802214c403b811f0b49021e890801100ae14c4000807721d20a5c56c8087217e04a489186df00560a4437085a4810f0e9400840578022447c750910b165a23347f9400180022ad47f982a100ae448485f8ff304ea04a489180111d420d143ba878b04d60cdc11d82a1023e0dbc004c29320ae16ec438827f222a00240438f8902c221cc9e28135223a12640cd93cc810f01dc0d840578476442c00891210a9e3a840ae87750eee1e04393885d034a40bc134911e80033fcc750801106c242fc1288ab526be0a8488580772242153c0ae87750eee1e04393885d034a40bc88f81291156000414982bb00ae0c2c1898375022e01144678aed05e5000603b8ea106c242fc7f98ab500220944890910b0a9e057401882a10eea1e2c02780a307760a5c82b8381072e16ec0458d7b04fe021c00091b9004d0006000898e86eb004493b829306df0e948744361a21600447f98ea12242153c0ae87770e4e069488f91b90d5a16c488f40f1862a0c9c79990aa819b1f8c88e407781e24b4c0819469265e04048f380ad12ee033485f898704ea51e403b40cda8d24cbc4bb8ea101e23fcc06f81250252447c1378a572a5e442a03bc797062a041400880f11d423fcc1a2877d0e720404066803125a608ec06f8b692216013c094807722460584316891521550d3699791e7130d03c67f9820f0022040c7509469015a02c4129834d217e479c64d810102c2033448a80f1167d0b969168e7f05ca30aa1a6c20f00223fcc7508253019e3a14596434582ba0cde2a791208663088c91443238252167a18cc17901f10b6e77e8f290c063caa155cb2305a627c213ccc9f107e20ec2328a8084e7173424a830a84b305548d5421780860a7a0b7c16f159908061bf8578839f153c43641cb8a5a3d520bbc3c723d9058675081651f1104a6353863d07fe14bc29985711465047e094811f04d2))))) (q (q (q (ReplayFast.packedGroup 6 0x216c1b68f3f03ea245c79a8f43077a16e4386835f09a23bd424a856726123c32089c4b91e49043629d8f2481c71adc46940cb819626da06fc9f701bb0cf4640899c81a70e3c1bd40cb93ee14c49fd40c18106004205dca370682279a059cd99010502c65e882490d5a059a012c553004902668f3810325564cbc0418003041e11b423089730166026406780b1015a086c123952f1b3204a44bf811f077e25ec2d74099841e020c001846108da4aac5d84083821a032c8dc81ad0196356404c81f105a6037c06e80d30282309c07180bb0f661f04902812d050e067404140bb81c602641698d590196030405d897d025902ee0d680cb1ab2026416980bb01c6030406f80dd01a605046138113025b4cd490841138d6e09dc14992f106ca2c8c16b85230611030604c80df01ba0b4c0a08c270d6e034c065811306d209dc93a8c070182032c6ac80e30132037c06e82d301a6050461386b7022607c438d83b10f92020c0ec8369029a09dc99a8bd68227026416980df01ba05e40c18b230a0a307a071c09901be037416980d31ab20d441ab808317ae22cc08940bb81320b4c0a08c270e36037c06e80d303e252c415580bb067a0a640bb83b08177026416980cb1ab207c406f80dd01a6050461386b729620aac09681a717ae05140bc871b130a260411d8083242205341d88f091dca038c3e4810b274a04bc05d81d8834f08846aa93350666301c13b814b0949067690882a526da484c3ab4145815202620a0c399053e143404c82d301be03740698d590a7a044c041819d06a222cc5eb40d3870a0e0c613850d164502660658099115628e204cc0990556050452681450146034c4818a5081a7051404c82ab02f20e0c0418141149a35640658399033a0cf41a88357295628ac06987c9029a0d9c0ec82d7017225220cec19d0cca197c49d419d87320c4c0098fb2828b0514a638a5082ef09dc9b8414581320aac0bc838301060a6413b92f10f721ecc3b287c1073a237c6b684e5022502666ac80cb035a02640a28a388133298405a8098828b29342868a510ba2050435b83850742143452883850d6e29342e88083028235640658145002604fc362870f1002081453441458a1a29441c286b7072e020c52687210282356406593f50612190c16b86e3170221d41a583410f66044c515836504ee23da0a0c1ef0105034e0898013024e356406581ad0132034c06e81f105a62f5c8d1814105560e0c0bc945f0f921d9405481a68283049c2868145184e020c33c8d6c81a706b40658d59002602640898a2b122228e406989f10a1a2944a4c808281a706b40658d590026026451c81130ce252ec0f5838328be1f143e0875501a61b140a080831ada053496340d38baa12044158a5081330a0c1c68099033a034a096c2d7070605e4a74938a81bf0e3441c80ca81bb0b4c5f740c982f20762043c5eb0a621862041cac905a62762035c6df039d01760648324807f0b2c49b40038206004400180ad041e00fc149805d1a66404406782471256359420f80ca80bb000c01f8293002202b42638d65083e0174065403f807e04a4008806b0196131c0018feb01660a5c6b28283076e047c3c1406b807e131c001805d8b3215d406e403f80063fac00880b31a6600fc89a892a807f4cbc0658177010609d2001c03f010e02b4058803f01be000c149806b048e00042aa84fb036204b410d81fd00ba34f210dc32304dd04b601f8003052601ac123800101be155427d81b1002202b489b8e11157a086c40184250a4a032c0968d9884374aaca4d41b1847e4a3493a913729363842035c011041e01ac26385b10002086c1e581b084370044086d1e7019501ae10780cf007e000ca348011016644d4000921719961df43ea806b151a243c57a829102623eac18090e305ca27da035c001041e033c0088293007e02b42048d9909fa456411f831f294a1744247821b1c26135c3778b4c800702b401f820f01be043400180cf163e131c2d885ad000201ac130855509f613e4879820110f1000e0868e65015a02c401f820f01be091c00880010aaa332c27d87750ef243cc403879d04f6092c19185750f1e0a5c1308df10992172c2138201020a000c274848d220636d487e427ba76a2c7c3b3410d8022043405980b104f60a9c125812928e50a9e01f8247000209bc95591e72a5e367c065427b821a09ec25d8aac84f704341258ce0848f4e842638aac821b004401f932f016605dc0869135052e02cc9978177041e033c00083cb00ce09ec5798283118e1744123915884f7083c059932f02ee00041e58067052e141c0d084fd048f091c2d8417781964b6c6918b08821b1024153403f820600fc153405d92f62f4201fc03f099e00fc107801100ba3a5c18182af023a033a02ec01107ce00fc1078381052e398c75d83a51d1204a4182934b1c7a127425d8050807f040c76080b101660aec0568e53007e3afc02e801107ce0aa475d82c51c7a0bec73e884300fe09ec9de868b09d213240bb842717a20ffc124810c858b1bac27492ab08450aee24d84a11d76407c71e405d9d7e3b042aa803f1d2e0174105877b10b6370475d82bb093212844228e3c8577155401f820b0ef6216c6e08ebb085e3adc2e9888d0ca2147c3459409039e0ffc4ff42af82524d2a154c60f07cd0a9e89a80008523) (ReplayFast.packedGroup 6 0x20c1d781ef19861f0c37e884911a50276564809d01830e5c591805b00a2020c1cc838d184e0cbc5f7409d80b62b240608c25013a309c2868b230a06307c0bd80510262079c19e8083297631f446880c30f922fbc0a687650dc21b0c5eb81a9060a34c4144818113fa2572060c09d184e14345918503183e05ec02d8051159204c432f835706a61bcc0678bd70d8605a41c18bee813b016c0288ac9067a020c0f7871b076a1f143e087c30f26212402c809d184a1ea41c5835d18322f5c5f782e302b6062c4d18cc526ca083413b810f01720ac45d4409d95920cf40f780830e360ed43e287ad0eaa2b241a98bd7029a0cf435584e31b0e3064093856880bf020c282850d183e017c613405b80b61424613405b8a16016a03fc1eb033101660f7871b01061b445a183b30f921d945918059035e014402dc08300b21b442808dfe80b3028c59180a90206293202bc16f14fd0156883805721fe015415190ff086a43b202bc09920f50156041907a8057308424d84a11f45002e30f812900aa187c241890d1dde015430f800b00b20a5c02b87010056502a02bc695041e187c02a805700b206b46eb8ca705d61fec1ac405980aa0c4c02bc05500ae0a7a005c00100161cda02bc20f0b2d015630f805900aa131c000405580b200440e1805500ae187c10783c90aaa016c129815d0eea201c03f8fa7085e04a47cd846b019a34dc27484f31f46267c3138ad708fe16cc545407f841e063202dc3c900b2015c1078e3d04e203ca02cc05500b2187a02ac0571eae05841e4805b2372015202dc0571eae058410782712365015e30f805700b6402c02cc00b00b1016e02b8ebf024e187c10781c32016004469b825300b64374094913522ba000426580c1278244da02dc0570022402c10781c31a6e0a4c82f861f0d2a04a48ae88610eea03ac3c584111a56027406a40578702016c14981c3041e34dc4868eef0c3e1a5489a8057048a1c0494f4057a26a0004217861f025201fc2a78011024e1c4434a80570bf20cf435680eb20c23b048a485bb04a605740668787006a1dd427484f30e2e1a64403915710ca127424288490d661b92075c61f0d5a0cf489a8001041e34dc008869500ae46a41ff86f901e6094c1fe8035225a23cc9e0914280ff083c69b81270e22187c7df81f90b7604a489a900d0002359406684f300fe401a066d19723d901fe31384a1077204a43cd84e90836202c3e98521079e157c2cc919707e501ae25793d280b7187c01b843b00b32abc000403f8942012a005c61f007e00dc035800b00b210ec4768fa680b300fc8dc8058801714c41e491b9006e002c21d9299091e475a005c53100d60f2402d800b067a161401f8037006a10ec7d38ebf25320ff48ed88f3018a4552035c1290fc200da01fc6950c3e0f24107803f23960f2c25e8138807f15541e48037239610ec01f8abf01d6248a01fd1b9007d002e1e491b9006e0914165806b0876476c60d800b09e622ec56b406ba3720f24122848f006e10ec94c405ba3721ab429882450b463bbc09940578b0a187a01bc0371e8a016c094861e806f389432180571dda155401b806b11e23d0403f877d0ef61f5442d829107fa476c79780c5051a15d406688050d160ffc6a781e480ff015c776855501e101ae712864300b63bb403f80570792128463b8ed906023c5c12280f506be3cba01bc64300b63d0c2fc8057079200dc7768f1f00d604342dc85bb18ee3cd47318ef8821b082c035877b0a3e250202dc07f00b6004400194de81eb0ff407a405b80b60444008405b821a015c1e4807f0022020c6d184e109a2016c63b812927610436008810d0223020c797805707fa3892086c10d00ae0f2404185b12761043602b8eed0aaa0f2401b823b040e1dd440380831b46132426893b11e7e015c1e481291e8a31dc14f88a5277a3b6417d8f0c818312842a883fd0afe327203fc07f01820d2c78b40c1853e030411d8c3100fe38947a2833d00ae3bb41e48f2306023b6408683fd08123cbc47980c51e7d030677680c102523744008861f0372033a060ce2500fe1a2c02b83c901820ff49d88f2f07fe15d41468f231a9e20140f2410d9e8a3bb402b91a91db1030677680570792174c791861318ed01fe02b83c91c4a00cc77680c11e2e059412b8ed900fe3d049d8810d060e07047a288e918ee011480f410d9e82015c1e493b11c4a3bb478b82570066347c797930d0abe23c4732810d18ee3c8c088869f0b8e22a2086c7d11ba60c2a066cf4500ae0f2479f8c7719f101fe78b8eed02523d14735877b10b6015c2aa83c900fe3c3418593b3093231dc08c81c10292004c008407f82523d1478b8eed1cd61dec42d82fb1e3e3bb402b8f430dbe01fc328842f1e7e126479a84f3096d030602b8e25006603040948f45019a3d0c776830105ee3c7c78686df1b21033606081291e8a1ab47768e2500ae3b640668075235103361e48035024a09a42988f23002238645f1916481833bb402b8e2500660f247a093b11ba2030476c8c310bde3d12060cf41019a3d0c77683011e3e1b7c986851d1a4d015e0868eed1e8a015c792855301823cfc0968d3f1db2242c08987750ef6201c42d836c81833d1409780c0825b3d14060cf41025a0302097c8a31e4904b62c2805702c23b644858775100e3c9408985530ef6)) (q (ReplayFast.packedGroup 6 0x406419d8e6f18e1020656b8b47153210bc0628f652352425a03dd135021226b4084806b008e04a44cb830107f6081c3be87390eea1e84102808103f22d1c35682cb013a01ec73691a91cf101ee993807a813b12641ac82f507322b1c04e41f98252265c1fd82070efa1f543ba8781120e1ab41ac831502761d1c2f241098526081435693c106b208fc9df82f5096102060948f6d1ec610bc56b8f651532025c0fc404ba10a2a649ed404786023d4c02384c71f8e392428c81291fa612847e883810095011e1808f53226a39247e380470212128404041099f8e3f441c0830300963f4a035c10900d602061818fd280d70c040848f531c923f441498205070201ac04083311f8e011c05ec4a10097012c132408184920244118832b012501ae0848fd106023d4c1498fbd040a020410880971f9201ac26380bc80d701ac2178fc68423042410282931f7a0c047a980811fa20cc47e380bd0be607e669a8abd0b860af205ecfc70772190c72480bd1f5e3f442a585bb03f23d4c7e6862704721e9c3b782111e66099617a8fc084733f1c72487d50a320a42040c5851fa216ec19e820d253e1d1ca90826505423f0418a87891e661efc3d387a5101a1e34438827f04fa3f249ac808107a2106c2798fcc821344d4102830106060a4c1549261168e2a6424c899704b608e408482590eea1e8405e89ad059502f605e888f09423672165c2f52a420c5400884351ec6422c8d48f3320c50aa610289970552090412c87750f420b2c6c685d3164a3d8c84587472a4224c483142cb840a0aa40089463135a101c7ae9229047e0b2c44742a99cee05ee7368435002102ee154846108de465c0bd4003800602ea19bc0031621085e00182168667000c7d942ef80060bba198c00306e50cbe0018a588273000c09c41fb800607ea065c0cb06f9031e00180c68653000c4c74029800600a2021c00300850c8e00185c08547000c151431f800618ba115c0cb04550c5e06585a0861b032c20b40238006008a184c0031af50c1e0658ab0860b000c249409b8196026a178c0030ced0bae00182f085cb000c60642df8006165a16ec0cb16b10b560018994859b000c70142c58006294a15dc0031b350ac600185a4855f000c69042ab80063602042c00301090aa60018d2e854f000c6bb42a580062c1212ec00304b90a360658cb28513000c663427b800627ba138c0cb0d09098606588a8849b000c138424b80064af2123c003165508be0018ae8804f000c01342298196204210dc0030b0502ae00180aa841f000c46a420b800652b2102c0031a6d07f600194de83eb000c8b241e7800634020f2c0031811061e0658186816f000c05b41d9800627720e7c00313c507360018a168387000c46041b9800622f20d8c003141906be0018a00835b000c4f441a9800629020d3c003148906760018a048333000c4eb418d800628820c1c00313d506060018a1482fb000c513417b800628220bbc00314b905be0018a1a82d7000c4ed41698006279a0b0c003149105760018a5082b7000c5034153800627620a2c003148d05060018a18825f000c505412d8006299a092c00313a1048e0018a1e8233000c4e9411380062892088c00313bd043e00189d4821b000c4f241038006284a080c003146d03d60018a7a81e3000c4fd40eb8006273a06ac00314f1034e0018a2281a3000c53a40cd80062782065c003035902b61f884f50735027601a89cb0c9211ac09887a915f1026630083d48007040c04e800301960264066409d81960264056820f013a040c066d13528c5032e056820f04963d72001c0030ba20342001c0cb00064aac06640d181a2000c23180d309ca141495580ad067a000c1078ac1180251c459740d38206034428080d10a0a028c001820f196a034c56180ad067a29fc98a8aca81a7034c1c4867281a70264056833d17421f0c42487c90eca083c97683c30dfe190c30681250fde06bc60940d18006032c95580cd0132083c2318c0500fe534c59740cd88c6302a065d2ab0006118c1078003146a142404c80ad067a300456081310e420b34468814d17d60ea45e786c301a103068348fc704ae39b2056c10301824b4c056834d077e03041a680cb25a604040fe8797265e0334194868902a50336060834d0206032c0fe92d30c99030606586e91d0e0302065c16704d60306955820f049a000a02fc1290621016e34a801e80b301647498e97086a3a6a02cce9b1d2e44d421c8e20803f2b2406080cd184e027456480cb1236020c02c80d50c861964330805f02d62fbc0c589990a7e19ec02d8bd701a6007c0d1822f1aba2ac492f405b959207bc0668c270e36020c1da87c51032032c02d805109c63064282817d183d017e06a8643159202740668c2700b207bc065891b24220d1c067822917de0e1402f40d5959202740668c2700b21c6c065805b1236020c2718c19029e035490883470cfe033c357938d1b5a49740918ab11c2e0a7206ace050185033656480cb00b60144041850d164604c432f84e31832053c1cc8881183e05ec0e680c324220d1c1f080ce8197309438f80cd1646027402d805101062b2406581310f52030c60c814d17ae4fbc4688bee819b032c612805b00a20274564850d184e192404184e703de330c0668671070a2f5c9f78bee819b016c02886491592) (q (ReplayFast.packedGroup 6 0x7400d80ab0252120c1ff8245244a4a7c630941480531b7c02c401d8c3e02aa00dc00b018e00740568179003606bc0f48399005236fc07c40ad818e0e5c056401d818e0e3400e401b8592031c10d83050b0a0e5c05683990052002c01a871f0702049414482ab29221f1409788672262006a063c2cf058e0e641c68397045e0e04005818302fa07340898349250a1f0c42480e3022a137c94287c103d6002c089871f024619bc24085d50c32161467140bd89be048a056caef059206b200dc4df003500a65a682c9020500765a082c90339006e48481b08017002c05580ad00360e5c005850d05ca1aac35680290106164c00e40ad801602b406780d9004e031c005801b0d5a00a42c984e500ce04c405e40c78036004c1808333053d02b600d81fb00361ab40148353015a360c00586170942381c03340ad8d5a1aac37840298052002c7ae801a80db0b4c0d840298842138c27280ad0105008689a94b08037008403686590cc2006c15b402180da00a43858021104e031c0bf8260818f00849a2870b058607744b7402189ca008203bc0d9019d008645580d700da00a403b80c70cc218cc38580212222032a06bc02900da1b241308581019714ec05940c7a4ea0a1c141806d0c6601dc3678661045a13e422f4077805224ca036c02910aa01b418583130026045c5768b6b050622fa036c00b0052235c067806d004e2c041728855125a0e041c68397018e03640bc8077058209dc07a92f080ef035c22c406d8016009c0148b0105ca2154496879104920afc161806d019e09dc05c81e101ae031c3f886b700ee0e041cb80d9061213dc2718b5280ef0c2c03b8312805300a406582fb052e00a406582fb05fe002c142828300ee06ec4678cda8197032c070829302520c4a070c029283200a406584c7010608fc271800b09ca019c24a80e081fb00ac00040cb801604a4189839905ca0e049fa8a6100520b5c1848027053209dc06582d1059e06a435b8365068e21a207ac7b909ca1d941ce80668197002c06780d90016031c0bc86b7004e0b5c1b287b90eca0e743898066805300a4094830e805304a4065802906160e5c0f3801309ca0522065c65f07320c2a014c29904ee52c453081270016032c0b3802881970a6414294b10026056406540d985a606b2065d52100161c4c63240bd92a6020a005c00b2372465c04180bd058e0b3c230816e817b002c05d808280f301e414784391d4d02564da8435085640b2043c08718ae021c3568531037e010425e8a3d012a03f204ecacd16e201bc0ae40958a6231940de40879a7e021c2d18531048a186c38585eb0265021e25e85311a7e091409484e7010e025402081bf28e502562bb83ff0a62021c8dc829d046608d49f794be810f15dc17d91a72a4247644b881b518c901e614784372395013604e886f0ffe040404a81c301ea06e41c082cd02d2051c3e280870f5a37cc3aa814d03de1c7c437867102da05c47dd8697049e042c0268963005e159c2a2862900f21ccc3d085d70ee60b8435c8446810f051c3e28755029a07bc38f836325fa03540b885850b1e100c20581032382021c0bb91dd02f9027607a83810f96051c0b44095868603d2049cc031ac90246650801081170ae43b040398cce197c273850d007101862d381550395011e0c78463028900e600782970072081432f865b0cca04a4007809503fe1bb411382710d120a1c02383588073199c17c865b0cca003c5ae88910072076c16e84f10195012e030846d08e20582023cad9052e3ac4137400f872e44d418180470096016c007823b06020e04679808b07320d5c2e88c2917b622cc566408b86a2011a025c00f0096011c1378293034a0d446d4404b8602003c02382050252012c4d693bf0a624f0426f8a9900c211b4008404b801e011c29881290f3609a418083fb04760a4c0f382050702028c02d804b1fa23d4c7e38fd3017a3922025c129040e1dd43568807155602447b1908b01164efc9e084c90095024656b8499153229cc47d408b840e1df439c87750f021c94844904b1ec641fc80c8e6d0bca16ec1dd804f1a72470c42e892302360544045816303a5003e1cc800e81030cbc000400f812202040079135008e0a4c102838106a2024c09d826e81270d5c1a889c1012649d413483f717c603cc041832301b1024689a804705260814051838d06ae0d44048826f013a042209dc0831b523662084d52d0165027693a84b3016502464e08309067a09a404892750139024608481fd05d60ac40fa820f292e0242084c72b2452020c079832f01b34a6400083fd1c2102061c680808123137c1054081816e011c04083510121024e0fe820f116607d2048c94f0125020605b8303226a011c1ab809101460cf417a83091382020404ec2eb0562251c177408190be0204387870b0c82050c244850e81031e443b082690ab901ae58a8a8506362cea023d13500d63d740358081008e1ab4005808307fe166405d82531a0603cc06c91e081030424035c06b0526027411f8047010202ec00580aa813b44d46cc806a8103011c0e4913500f72c9421a933880d7020c023c06b00f6011c0d2833d02b62bd40f4838d07322d6c18c8b70808f01ac023807b060244d4a31809d23e245e418a8303010204ea04ec1df07f6081c3ba8781060602047368f63210e) (ReplayFast.packedGroup 6 0x7c03785dd02ba14e43e08793244608343e288670f5a3b5439080bf013a07b44c687a9183a03ec5ed84eb029a37cc10a84c50c96030c0f985bf0cf902360ae801f0a721f143aa81ed09c6139460e8c15016e47f2037c085003e1c845d6809d010601bc614808d0186139460a80b7826202da037c01f0106349403780b780062c9a037c01f0b0e057429c87c510ce1eb43aa8bad00c60274037808d258e031c5ed867109d60c849b98ce90e620872046c14b029a053c5ed8c1d0d123912034c15d003e020c1aa91af1b8e0834a8b8bac80a71d940bc8069019101160f783b50f8a1d540f14003800614340428010805f0034001c50b0a1a04ec0a3802f00a6020c02280030cfe08aa001c0b70682000c1698098808b0d5c1cb84e31b4614340688045027e08a413986c5026e17d482e808d07ae2562068c397053e0c4c89a81291fc502de05082d302d1014e02981bf2961014e0298397016d014e5f8850526461434017813b02ee014c06a850d0a0a05bc8c3814280a7039c09a813b028e0b4c0b4834b0bfe182408086b1145a014c28286bb01a1040623d81011aaa02320bbc02b00420002017c02f00a102de286814702760a7c14b8189025202dc286826f028d02de05a82230572061c273409b8c9251c40c24017809e00940068011003e180421a9086801b004404d81770252004400986ad028a2abc4d6800d05b22a642368050801b137c9df800d002e142c05b8c3e82ef2abc4d68167004a04a43cd80130a3200440bd840701823d8c845890b0eea1dec403885b02ed059e26f878f02cd05de1b6908509a225e20b6c5d10049041e25d816d020e05da04ac9b5012a26ca0bbcd31010623ea083cd3102da3c8c698865f0dda041c6cc88530a1a08141fa830d02ed05fe0db80ce82ef05b422b84d7044d041e2ab810682e3135c44f416f83420fa20b6c503010f0684a06406b810e01aa040c0870101059e0438712803f021c00f4165810e08020b0c08705dd057e043832e80a3021c02840cf810e033a0acc0871bc9039e04380e682ab021c3b54151810e0c7a011c0870045052604382ea828f021c1724145810e2aaa0a1c0871b7904f604382ba8277021c1584085810e021209ac087054d019e04380668197021c0654027810e009a099c087041d04be043820a825b021c0fe4125810e2c6a090c08703e9046e04381e4822f021c2d84109810e073a081c087035103e60438aa281e3021c5df40e5810e03c206fc0871789035604380d481a7021c06940b9810e2e72057c087161502b60438b928143021c5754099810e2fa2048c087178d013e012804f155e44d4048854308423b8c6ee80111dfe38747288099054609e2048caaf07aa0042046c087055e021c04840898c02009203bc0871eb9014e04381a705a62ffa025c04b010e0b4416780f08097021c03b402f85a604b200ac0870095004e00a80131a7e00ba00ac13d002734fc009806505be3c8c14f8299060209ac05081c1097a2af40298c6505720052032c0870159011e043804680671e8c019404f88720042019cc3f005f093447d4025804a1e8c61f82df004b39dc0249089011200948528fd1009204a4854908923523db2012c04921120ee40128f6d1cee00bc1e2854701be00cc7e88213187e46a456b804f01ca028c8548499093a066c28680af020a1aac3cf90a10242502405c8065026a166c84a88f902be058c04640df9eda01248448fd11cee23c452b849d2122179c85040499fa22abc0e481df214a3db473b802f04121dd43be877700221c9439c872727d210848484025809239dc01290a508160042012c0871cee41cc7e8825701be3db409485592152538c34580251146428206fc0491cee4224044c407002101267b68e7720e605947e8825701f2012485282750a9a382c3bd90910f62123c8bc8315069e1a2c06f404f9cee422461f81e701c9012673b82571eda059409490a9272e022424f8049009e42849e0909081f33f4473b90211192077c094899681cb1df43ea87750e4a3db444290e1093a428422281b3032a4242019cf6d21123f442aa8033040e46a4a4281292151038e54c8e3f04a617da043c0e5010e1a544868eef01c631ba072d197010e2f9a070c0f3012a090460140878c3e038435683ff1dde03944868701052e502c0438129194e1a541ac40f59fa23f1436f8fd281cb003c070402d805a016412d805481c71c0400d40e1a26a091434a8eef121a1c0417884cc808306fc02083010665014e0e08052811b023407240d9854237e2058cb7119622bd2053c27b08de1e0a04dc2a328c500fe1cc8009807e0d5c004403f8012197c71c400989ca026c1e980090cbe138c440896d1bee002c37989210d7a1afc01f94630162029a04dc0090a4e25b432f8921167a22e49f240098016197c356809b0ab20c4c0048c3e8137002c4118db70d421c5436085ad119e506c01fc01101360a34023403d807a00fa016c91d0059035e2a88dc0811f0d2c196403d807a023a065c00b048d031e1a88c80815724944d2409188da03542348c42808f0cbc023801e80bb0174000402d805a3f9a00ecfab01223daa00dc01d0196006c56c829f0496035c05581290016006c14b80c7053d035e00583fe819702ac00d800b052e52c40df812907fe031e746940a815b002c2d840ab8016)))) (q (q (ReplayFast.packedGroup 6 0x1640118a9b0b12015c53e85051542024454f866f011a1cb202bc721073e0e2432487c50f86219c42486930dfa234a019c087154e00be043803300b205f4004802e8067016402d8cb10066016402d800900ae39342858b0c80af00cc2858b028067016402d8cb1022a016402d803300ae39345d385051605015e0048b0d0a0a2f0a019c05900b60b4c004872100ea2c340198b952a322eaa019c00900b20b4c019805706a202445e0809f014202d204fc1c7110d0246019805706a201641699405234e02d416b8385187a03da03ac05900b61c843dd86490f862124694405b83de002402c87210066015c089834b00b60454a48864903060e5c282818d0d6a212c1f58123070a0734a0281810ba20e2c43d951c80b70024089850b030602f4a498140805f2f247268bac8013016c017800900ea060c02c85d100460164390803300ae280ca3881cd06820e8c0c0407580b2050423685d100ea0e5c88040758066015c1c281cd06ae062c1d1898680b7139408a402f80b211c41698010801300fc02c800902fa04ec02281f1252211cc3e48aa70e8601c466f802f161d00261c08009008a2a9c0178381001201140be807100b211cc0198057161e02a41c18a71016a0e8c10c405980b2021c048405980ea02bc1cb8075015e142c03a80af01f21c6c06981f1022a016406f834b0c92016c04f82430169027e08a80df0066015c324809f024e19e470780ad280a03c204fc18b2662099c9fa850511ca109c04f405b8066015c07c8059022a037c324871b01a607c41a880ad051601c402d40598066015c1ab80f901a600cc02b80b7015a0e8c05a8385003e01c402c40b781f2034c1a08961003d01d607c8075015a0d0494287c50eaa034c77380b680eb02dc06080b90712066c07c871b01a607c4019805700ea0454a48813101be0e8c13680b50d6e05e4a2785ed05ae228203ac0f901a601c427280df063a01d2060c03306a2015a05cce2b0f920e24069801f08de225205bc03300b6015a05ac161039a02e4238801081430b8c0d189bf02ae0c1a019c23b006501d626f80f080e7004c18940338066015c03a80a100e6006c0278e6d0796142c08a4033810e01d402b801b016a00cc04840b580ae028403a847300e6021c00d80250ba22c3c0548a71068e2a9a050c08700ea007c0508bad19622c0a053caa7196229f2050c01f003605b40014033804a013c0578e2b071202a43e491d3086a014c83b800f006501d600d80d3010e05b40be4057810e2d34067801b02d900ce0128435018100b6072810318660352014c30f05ae0c4c04193f5071a015a009c1fb0052004c13a402980660284065871f0016049c0438147010601940448027051200b412f807506023b1c0148172805b00cc065801b0106022409380270c3a019404380a1001606c426f804b04523b2c1cb825d0059028616782d3019d02660128087003e1744022409380e601d4011402d80aa00b40bf406780ce138c049406780ce003402d806f013202849a2820d26be3abc93a828709b24ccc6aa918701b6021c09580a708e20b52050c087008a016c08d82c50c920374a7f821f03de008a04cc4df01273abc02340678106057c9af92750bea461c4b582851461012e0258066811b0234431404b8096032c0a39491004d0226345808880ff00dc880800f21b9008e04381690212174401180cd012603ac1c4807f256204b404c816a8047021c0b4809301d6008c0968e2b0f8621243e087930f921d943e287ad07120c240848719023217740508199032e0e34449845504ee043c16b82b503a207542e883c303561b9c32181270dfa0c4c19e83208143021c0b4809301d6008c0968e2b0f8621241c488af0211008e011808702d1008e01189f90331008e0118501012603ac1c38109115e21fc3f987190ba230b413b815303b249bc22040238212008c2e880998bea036c0848719012603ac93a92b504ee30b40cc4093810e05a404984e503b2138c04c4093821a024c28581d8812704242e880930c92503c43d887d10ce214430581528133044404c819901260424457887f0f7e221c28280cc81330e4c0498109023204b42ee8505019a2134236815281270e140cc8109012605b204ac18b26ae1c2c44482e905063b2c5b580b50389024e455812c811f32ac0fb408d88f2205441080fe8113163c0bf408787321434043808d042e0222046c3990de61afc28181a1053502261cc80870de61af428485030a1a3c8c0f3849701260cdc18883130112494c1a88001011a03cc01581388113024c3cd83110626494c1938351012a038407980cf017613ba043c5090a06143432d808701123c8c0f38497011d0236000808d11b1023e79180930a1a081437682df0252041c0238957000223646cc808da86e1d3a044c3990a1a085a042c001165a421c037c609011101a62e98681093a03145ea4063827604d40508099115604944594053809e30fa022cacd00a601145b1858b1a120e8c5b84053808a05740f6801f01062fcc0018b2716c6162c684878314de2dc43e287c90f8213943aa8793182a01a40988c1d029e014c51f404580c6057400f80830e420214022406382ba018c00f80830e4214e43e2881910ce0234614806f016e307471a808f270e44c4313819f107902de03784df182901be0468c290106) (q (ReplayFast.packedGroup 6 0x36640b284bb066a28c2011c4351c79000600e823b0032018465787770e4e000401181291d4a376474e80670965008e0168004803b00740028019004600b4094826f086a1a040088fa5012e02cc17880690b0205940b88a30805b001c0164023804600760028007003a04a4016c00f0621007611d801900c232bc3bc879d003a421c013c019047602cc0008085096603bc734401d847600640308caf0ef21e7400c823b002e02cc00084b301de0362002c29f000a10ec21a8036800b0c0c11d801900c232bc003801d000a009c3ba87a100323cb477e8f4d05320d6c13b80011b2e1814019401d803a00647c58ed304d210cc14c823d1f0d007600c8057003a008e2048058803b1614137820d047600640308caf0eea1e84003801d000a008c013c4390001008e181838106a20d5c16d8f2d1dfa3d34a5894c705320e34031806b04ee14ac019401d9ec63b4c30180e905320e3413b80328033004c89a8aaf00320074721804904de08341a88357067a0a7c1c094b1298e12e49a5806b0046018a00ec019003a44d45578e271cea0cf414f94b1298e0a641c6827726963af4076802c803b44d414f8019155e09bc106835106ae0cf41c0804f0c0652c4a638299071a01ac0318277005a007425c80238612014402a8131030a026c047401d805e38f200cd13506a20d5c0138049053e007425c80192962531c0338054803b009c024801d004601340748aaf04de0d441ab833d097252c4a638299071a015413b802d044a088c8c3860907e637b2026c33d0b6e00dca5894c705320e34037804784ee00b2011c3030702008c48b835106ae0cf47a78f490972108424f807f2962531c02a935f0279008e074802302c610441c083c9067a52c4a638299071a09dc01686070c120ec43e487f3087900760138049155e0cf476e80e92962531c14c838d04ee00740164027853e009c0278aaf06a20d5c19e829501d252c4a638299071a013413b85d10059009e19e804f0c0652c4a638299071a09dc01680e901de00da00ccaaf22b1001e00391350032001c5578bf50037235c0014019800e44d414f8007155e18aa003c0070032011c11d8077000e006c00c80470476009c02d88ab27a9016e00c8b25000e02ac02381c905f21bc436f82f70f3609643bd885b01ae08ec071807304a60954761404780ca235a00cc00300b60d4400d88ab27aa001c14f807104d24d1417c879b06ae0bdc0a282f3020a006491481e70336011c00880fd0002020c69d8a8a80b7016c038c071000501ce039807480e3006c455801b04ea0be42ae826f05ee001c56c829711c224a4045405d84c619fc18b8dce803701c402e807700ba01c400d807305ee0be4003807509322a6411b802711ea18fc013800306b20dc4124857b1b49009e193802680eb174c592800280e701dc52191f1004d01c602c805d06ae0d4416b807109663662038c585001a01b6096812102661c7c1404065825201ca02ec01300ba001c015831280bb09d402dc12900e6001e00980068057000c46b8e870b69001e17e8007001e00ac02cc083013100ae015823b11ae0194006402b80b2016c006806500b2001c02d811f052601c43cd82d7071a0e5c036807500560d7c02e4075801a0184103877b10b6028c0f38075044208fc32e83250c4250740a2406d800e0a4c1e5806c80e3000c1cc8397071a001c156805901460b5c000800d00da01c499a8075827605240b08e330f721d940a4830914d901c69ea8da9132101b60068399072e11b4237815f002a49d426f84e502a2048202dc55d04ea3664247917903ae0b9c116405984d6000a003c2f5000d014e04480ca800f001c11d88d700ca30fa003c05900a6015c78c879b0796003420380370ed203a4003405980b2014e041805280b3000405d806706d626aa02bc079239500a61cc802880ab04b40998121029204eca4b812e806b094416782d129620a7c1c694c7005900ce19e94c7296200b2013c249000700d4005800302da033a001c00300aa00d4005802703de021c067803325221f2402c802703de00d4005803300aa033c2388192806700cc02a80350016009c0f78087019e0e04579828300ae016c1c48af108e217441a0814d0c222e8444d87030f8a2bdc3d686c680b70e0401a808715e600cc141805700aa009c0678aff067e02a42388a7100e20272019c055006a002c0678721010e009c00480bf00b62bcc0368aff015211c41768e3b067e1cf43c9803280db002c1c48af3070202fc06785dd0e422c241948473056613b46838af1067a112202dc055001200d4005802703de021c06792910f921f1c42880cf113a016657f80cf08e2225202ac03502b6012e005800c806b021c01a805900b6045c0ad808900aa012c0064055872e025412e8054809700d40438059004e056c044834b03de033c152804b1bce137c036405b80b2006c006815a80b3016401a80cf004e39340438b710f761f1c42882d303de1c840ac8acf08e200240ba8381012a2fea02cc0cf004e00d47268087016100ce1c6803300af0b8c2b981db06ed00ce13b828324120022013c087004e0554012402f8b22363a004c02f001200cc02b850b14f9015e017802300b2021c0cd80a6801300bc0048aa4806700bc02c803300ae01f40114057805e2a6a019c0090e0a04540198649005e) (ReplayFast.packedGroup 4 0x600080f480ab000428a405180020642026c001229d012611f8008808700042fb404180021cda01dd345001100e64558008806f0a840974035800224aa019c001202100c60008598805f00047e3402d80023d4a015c0011f81009e0008e48804700047e1401d80023f4a00bc0011ca9001e0008e1a800b3f34000c017000200ac00b80070009005e00381fb003a008c02f801703f6001c12982550392185c740854f0076042c8d5877d0e9a008c14f831100f6010c2518d1c8047005c007829904ee00d200bc0070026008c1888129002d008e00e80250002003c02780771bba10ec592401d8002000a00cc09300050016009830e8003004c0008007023a0c3a000c01300320004094801d1d8e001475f840500b1006600e8019005a015a00ec013003a04a40118058803b00640038311001e00741348299071a238c791401d803a0162011c005000210242039158803b001c188800f000a006420487dc800b000401280191d4e00c411d82030ef21e7400380050082003c1888129004d001600c80011d4e00941ab8f2b01d2001409482690f3640cc491808107fe386463940058002009400c8ea7006208ec10187790f3a009a000c01300020074002802d00460f9c21a8097007200641ab823b005e2b5c24c849d0f3e34d475d402f8252))) (q (ReplayFast.packedGroup 3 0xc41af80490086059c01b4009955e0042003c005155e0102002c27506a20cf41378003010600d40288033226a008402b8da9298e001c01c80468007003402c4001800204a400280010d56006a000c013007e00140058009008a000c00082f5009e0092001c009000a002c001802306260d1c0144009809600160098027010600b400f803f008a1c6419c8aaf005e0d5c2c2868b0252019400e830f071a4d2425086210d66189c311800527aa002405284a70029009e1ab8275155e138c3c78030804b0094017801d005a00ac01e8026802301540084007809a03bc076800680130174004405b854201b202bc2a11b4d) (q (ReplayFast.packedGroup 1 0x160098005025200040028145155e1614003800904d20d4400880830062003c18882d700b600e401d8b3705e500260038005155e0ab4004808304d6) (ReplayFast.packedGroup 0 0x480050006020c0008117000d0026002800300a6020a003c019002d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34857 : (runProg 6 (evenMask 217) (s34857,get4 s34857 0) p34857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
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
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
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
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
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
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h46 h68 h76 h82 h86 h88 h90 h100 h102 h108 h110 h112 h118
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u104 := (R u112 (R u110 (R u108 Z2491 108) 110) 112)
  have u128 := (R u112 (R u110 (R u108 Z2492 108) 110) 112)
  have u80 := (R u112 (R u110 (R u108 Z2493 108) 110) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s34857 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3690,(R (R Z7263 u82 82) u118 118),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4769,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1825,(R Z5761 u100 100),Z1825,Z1825⟩,⟨Z2871,(R Z6650 u104 104),Z2871,Z2871⟩⟩,⟨⟨Z194,Z3879,(R Z7523 u88 88),Z194⟩,⟨(R Z1048 u22 22),(R Z4913 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2105,(R (R Z5962 u68 68) u82 82),Z2105,Z2105⟩,⟨(R u127 Z3056 127),(R Z6815 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),Z4182,(R (R Z7716 u104 104) u118 118),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨(R u90 Z1326 90),Z5089,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u112 (R u110 Z2375 110) 112),Z6158,(R u112 (R u110 Z2375 110) 112),(R u112 (R u110 Z2375 110) 112)⟩,⟨(R u63 Z3239 63),(R Z6951 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4577 u100 100),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1500,Z5302,Z1500,Z1500⟩,⟨(R u113 Z2636 113),Z6411,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3498,(R Z7126 u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,(R (R Z7318 u88 88) u118 118),(R u65 Z29 65)⟩,⟨Z948,Z4808,Z948,Z948⟩,⟨(R Z1918 u102 102),(R Z5781 u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2912,(R Z6720 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z239 65),Z3990,(R (R Z7555 u88 88) u118 118),(R u65 Z239 65)⟩,⟨Z1129,(R Z4961 u76 76),Z1129,Z1129⟩,⟨Z2156,(R (R Z6003 u68 68) u104 104),Z2156,Z2156⟩,⟨(R u108 Z3105 108),(R (R Z6841 u68 68) u104 104),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z450 65),Z4247,(R (R Z7752 u104 104) u118 118),(R u65 Z450 65)⟩,⟨(R Z1364 u31 31),(R Z5152 u100 100),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u49 Z2524 49),(R (R Z6207 u82 82) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z6990 u118 118),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z682,Z4648,Z682,Z682⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5453,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2682,Z6482,Z2682,Z2682⟩,⟨Z3553,Z7151,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3800,(R (R Z7381 u104 104) u118 118),(R u65 Z66 65)⟩,⟨Z973,Z4846,Z973,Z973⟩,⟨(R (R u38 Z1950 38) u46 46),Z5835,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨Z2961,(R Z6745 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z309 15),Z4047,Z7646,(R u15 Z309 15)⟩,⟨(R Z1179 u88 88),(R (R Z5013 u76 76) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2177 108),Z6054,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3153 127),(R (R Z6868 u68 68) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u90 Z495 90),Z4352,(R Z7796 u118 118),(R u90 Z495 90)⟩,⟨(R u32 Z1400 32),Z5210,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2541,(R Z6266 u104 104),Z2541,Z2541⟩,⟨Z3395,(R Z7019 u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u110 Z716 110),Z4701,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5497,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2719 49),(R Z6542 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3614,(R (R Z7202 u82 82) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3854,(R Z7473 u104 104),(R Z139 u68 68)⟩,⟨Z989,Z4884,Z989,Z989⟩,⟨(R u38 Z2031 38),Z5879,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u90 Z3006 90),(R Z6770 u68 68),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z354,(R Z4104 u76 76),Z7677,Z354⟩,⟨(R Z1260 u26 26),(R Z5041 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2271 108),(R Z6102 u82 82),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3198 u46 46),(R Z6901 u82 82),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z573,Z4462,(R Z7842 u118 118),Z573⟩,⟨Z1464,Z5256,Z1464,Z1464⟩,⟨(R u49 Z2595 49),(R Z6354 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3454,(R Z7054 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z751 79),(R Z4746 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1786,Z5637,Z1786,Z1786⟩,⟨(R u63 Z2826 63),Z6598,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3649,(R Z7235 u82 82),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3699,(R (R Z7275 u82 82) u104 104),(R u1 Z12 1)⟩,⟨(R Z888 u26 26),Z4776,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1834,(R Z5766 u100 100),Z1834,Z1834⟩,⟨Z2878,(R Z6666 u118 118),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z207 1),Z3883,(R (R Z7529 u88 88) u118 118),(R u1 Z207 1)⟩,⟨(R u86 Z1057 86),(R Z4922 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2112,(R Z5970 u68 68),Z2112,Z2112⟩,⟨(R u127 Z3063 127),(R (R Z6822 u68 68) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4196,Z7733,(R u1 Z411 1)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5096,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u112 (R u110 Z2386 110) 112),Z6166,(R u112 (R u110 Z2386 110) 112),(R u112 (R u110 Z2386 110) 112)⟩,⟨(R u127 Z3253 127),Z6959,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4582 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 Z1516 32),Z5311,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2664,(R Z6423 u104 104),Z2664,Z2664⟩,⟨Z3514,(R Z7130 u104 104),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R Z7336 u104 104),(R u65 Z34 65)⟩,⟨Z952,Z4826,Z952,Z952⟩,⟨(R u38 Z1925 38),(R Z5788 u100 100),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2921 49),(R (R Z6729 u68 68) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4012 u100 100),(R (R Z7566 u88 88) u118 118),(R u38 Z262 38)⟩,⟨Z1135,(R (R Z4981 u76 76) u100 100),Z1135,Z1135⟩,⟨(R u108 Z2164 108),(R Z6019 u68 68),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3112,(R Z6847 u68 68),Z3112,Z3112⟩⟩,⟨⟨Z460,Z4320,Z7767,Z460⟩,⟨Z1371,Z5165,Z1371,Z1371⟩,⟨(R u113 Z2528 113),(R Z6223 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3323,Z6998,Z3323,Z3323⟩⟩,⟨⟨(R Z693 u46 46),Z4663,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u32 Z1623 32),(R Z5470 u100 100),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2691,Z6495,Z2691,Z2691⟩,⟨Z3561,(R Z7157 u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z88,Z3823,Z7396,Z88⟩,⟨Z977,(R Z4861 u100 100),Z977,Z977⟩,⟨Z1999,Z5844,Z1999,Z1999⟩,⟨Z2977,(R (R (R Z6750 u68 68) u82 82) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z320 15),(R Z4064 u76 76),Z7652,(R u15 Z320 15)⟩,⟨(R u32 Z1190 32),(R (R Z5018 u76 76) u100 100),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2189,Z6066,Z2189,Z2189⟩,⟨(R u127 Z3164 127),(R Z6882 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4364,(R Z7802 u104 104),(R Z507 u76 76)⟩,⟨(R u32 Z1412 32),Z5219,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u49 Z2545 49),Z6290,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3413,(R Z7025 u118 118),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z727 15),Z4724,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1712,Z5508,Z1712,Z1712⟩,⟨(R u113 Z2744 113),Z6558,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3618,(R (R Z7207 u82 82) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z150,Z3861,(R Z7502 u88 88),Z150⟩,⟨Z1005,Z4889,Z1005,Z1005⟩,⟨Z2037,(R Z5899 u88 88),Z2037,Z2037⟩,⟨Z3012,(R (R Z6794 u68 68) u88 88),Z3012,Z3012⟩⟩,⟨⟨Z365,(R Z4118 u76 76),(R Z7690 u104 104),Z365⟩,⟨(R u90 Z1267 90),(R Z5054 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2295,Z6118,Z2295,Z2295⟩,⟨(R Z3202 u46 46),(R Z6907 u82 82),(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨Z586,(R Z4476 u100 100),Z586,Z586⟩,⟨(R Z1471 u31 31),(R Z5271 u100 100),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2607 49),(R Z6366 u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3460,(R Z7089 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z760 15),Z4751,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1791,Z5651,Z1791,Z1791⟩,⟨(R u127 Z2840 127),Z6607,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3656,(R Z7239 u82 82),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R (R Z7290 u82 82) u118 118),(R u65 Z21 65)⟩,⟨Z926,Z4782,Z926,Z926⟩,⟨Z1871,(R Z5771 u100 100),Z1871,Z1871⟩,⟨Z2883,(R Z6703 u118 118),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z221 65),Z3914,(R (R Z7537 u88 88) u118 118),(R u65 Z221 65)⟩,⟨Z1075,(R Z4930 u76 76),Z1075,Z1075⟩,⟨Z2130,(R Z5982 u68 68),Z2130,Z2130⟩,⟨Z3086,(R Z6828 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z426 1),(R Z4216 u100 100),(R Z7739 u118 118),(R u1 Z426 1)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5117 u100 100),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6182 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),Z6972,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4624,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1533 90),Z5436,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2668,Z6446,Z2668,Z2668⟩,⟨Z3525,(R Z7138 u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3765,Z7359,(R u1 Z38 1)⟩,⟨Z964,Z4832,Z964,Z964⟩,⟨(R u38 Z1931 38),Z5821,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2940 113),(R Z6735 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u86 Z285 86),Z4024,(R Z7605 u104 104),(R u86 Z285 86)⟩,⟨(R Z1150 u31 31),(R Z4988 u76 76),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u110 Z2168 110),Z6030,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨Z3124,(R Z6853 u68 68),Z3124,Z3124⟩⟩,⟨⟨Z472,(R Z4332 u100 100),Z7773,Z472⟩,⟨Z1387,Z5170,Z1387,Z1387⟩,⟨(R u113 Z2532 113),Z6234,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3328,Z7006,Z3328,Z3328⟩⟩,⟨⟨(R Z697 u46 46),Z4672,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5485,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R Z2698 u100 100),Z6510,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3585,(R Z7176 u82 82),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3829,Z7426,(R u1 Z100 1)⟩,⟨Z981,(R Z4867 u100 100),Z981,Z981⟩,⟨Z2016,Z5852,Z2016,Z2016⟩,⟨(R Z2988 u26 26),(R (R Z6755 u68 68) u82 82),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4082 u76 76) u100 100),(R Z7658 u118 118),(R u79 Z335 79)⟩,⟨(R u32 Z1200 32),(R Z5030 u76 76),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u108 Z2217 108),(R Z6075 u104 104),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3177,Z6890,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z531 15),(R Z4432 u100 100),(R Z7817 u118 118),(R u15 Z531 15)⟩,⟨(R u90 Z1422 90),Z5239,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2549 49),Z6310,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3432,(R Z7037 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z732 15),(R Z4734 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1758,(R Z5610 u100 100),Z1758,Z1758⟩,⟨(R u38 Z2767 38),Z6566,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3633,(R (R (R Z7213 u82 82) u88 88) u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z159,Z3866,(R Z7509 u88 88),Z159⟩,⟨(R (R Z1020 u68 68) u82 82),Z4895,(R (R Z1020 u68 68) u82 82),(R (R Z1020 u68 68) u82 82)⟩,⟨(R u38 Z2046 38),(R Z5927 u104 104),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u63 Z3025 63),(R (R (R Z6799 u68 68) u88 88) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z375,Z4132,Z7696,Z375⟩,⟨Z1277,Z5060,Z1277,Z1277⟩,⟨(R Z2319 u46 46),Z6131,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u110 Z3222 110),(R (R Z6915 u82 82) u118 118),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R Z590 u44 44),Z4496,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1491,(R Z5276 u100 100),Z1491,Z1491⟩,⟨(R u113 Z2621 113),(R Z6390 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3465,(R Z7100 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4758 u100 100),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1813 u100 100),(R Z5670 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2849 127),(R Z6623 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3675,(R Z7249 u82 82),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R Z7310 u88 88),(R u65 Z25 65)⟩,⟨Z938,(R Z4803 u100 100),Z938,Z938⟩,⟨(R u38 Z1879 38),(R Z5776 u100 100),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R (R Z2907 u88 88) u118 118) u128 128),(R Z6713 u68 68),(R (R (R Z2907 u88 88) u118 118) u128 128),(R (R (R Z2907 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3976 u76 76),(R (R Z7546 u88 88) u104 104),(R u65 Z232 65)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z4953 u76 76),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2136,(R Z5994 u68 68),Z2136,Z2136⟩,⟨(R Z3095 u44 44),(R Z6836 u68 68),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z441 65),Z4236,(R Z7746 u118 118),(R u65 Z441 65)⟩,⟨Z1345,Z5131,Z1345,Z1345⟩,⟨(R u49 Z2511 49),(R Z6195 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3266 63),(R Z6980 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z669,Z4638,Z669,Z669⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5447,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2672,Z6458,Z2672,Z2672⟩,⟨Z3542,Z7144,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3774,(R Z7370 u104 104),(R u1 Z42 1)⟩,⟨Z969,(R Z4839 u100 100),Z969,Z969⟩,⟨(R u38 Z1940 38),Z5826,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2953 113),(R Z6739 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z300,Z4042,(R Z7632 u118 118),Z300⟩,⟨Z1167,(R Z4995 u76 76),Z1167,Z1167⟩,⟨(R u110 (R u108 Z2173 108) 110),Z6038,(R u110 (R u108 Z2173 108) 110),(R u110 (R u108 Z2173 108) 110)⟩,⟨(R u63 Z3139 63),(R (R Z6861 u68 68) u118 118),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z483 u26 26),Z4344,(R Z7781 u104 104),(R Z483 u26 26)⟩,⟨Z1392,Z5184,Z1392,Z1392⟩,⟨(R u113 Z2536 113),Z6250,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3357,Z7013,Z3357,Z3357⟩⟩,⟨⟨(R u110 Z706 110),Z4688,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5491,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2706 49),Z6534,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3595,(R Z7185 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3842,Z7455,(R u65 Z127 65)⟩,⟨Z985,Z4880,Z985,Z985⟩,⟨(R (R Z2025 u104 104) u111 111),Z5866,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u90 Z2995 90),(R (R Z6763 u68 68) u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4094 u76 76),(R Z7667 u104 104),(R u79 Z344 79)⟩,⟨Z1247,(R Z5035 u76 76),Z1247,Z1247⟩,⟨(R u108 Z2224 108),(R Z6094 u118 118),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3188,(R Z6894 u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z556 79),Z4446,(R (R Z7830 u104 104) u118 118),(R u79 Z556 79)⟩,⟨(R (R Z1445 u76 76) u96 96),Z5246,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u113 Z2570 113),Z6338,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3439,(R Z7047 u82 82),Z3439,Z3439⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z4741 u76 76) u100 100),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R Z1762 u100 100),(R Z5615 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u63 Z2811 63),Z6578,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3642,(R (R Z7225 u82 82) u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z164,Z3875,(R (R Z7515 u88 88) u104 104),Z164⟩,⟨Z1037,Z4902,Z1037,Z1037⟩,⟨Z2084,(R Z5954 u68 68),Z2084,Z2084⟩,⟨(R u63 Z3037 63),(R (R Z6805 u68 68) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z379,Z4164,(R Z7705 u104 104),Z379⟩,⟨(R u90 Z1318 90),Z5067,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u110 Z2329 110),(R Z6142 u104 104),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3234 63),(R Z6939 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4560 u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1495,Z5296,Z1495,Z1495⟩,⟨(R u113 Z2632 113),(R Z6398 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3491,Z7112,Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4763,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1819,Z5691,Z1819,Z1819⟩,⟨Z2859,(R Z6642 u104 104),Z2859,Z2859⟩,⟨Z3683,(R (R Z7255 u82 82) u118 118),Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R (R Z7265 u82 82) u104 104),(R u1 Z5 1)⟩,⟨(R (R Z885 u22 22) u26 26),Z4771,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1828,(R Z5762 u100 100),Z1828,Z1828⟩,⟨Z2872,(R Z6651 u104 104),Z2872,Z2872⟩⟩,⟨⟨(R u1 Z200 1),Z3880,(R (R Z7524 u88 88) u104 104),(R u1 Z200 1)⟩,⟨(R u86 Z1051 86),(R Z4914 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2107,(R (R Z5963 u68 68) u82 82),Z2107,Z2107⟩,⟨(R u127 Z3057 127),(R Z6819 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),Z4184,(R Z7717 u104 104),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨(R u90 Z1327 90),(R Z5092 u100 100),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u112 (R u110 Z2377 110) 112),Z6159,(R u112 (R u110 Z2377 110) 112),(R u112 (R u110 Z2377 110) 112)⟩,⟨(R u63 Z3241 63),(R (R Z6952 u88 88) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4578 u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u32 Z1503 32),Z5304,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2645,Z6414,Z2645,Z2645⟩,⟨Z3500,Z7127,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R Z7319 u88 88),(R u65 Z30 65)⟩,⟨Z949,Z4810,Z949,Z949⟩,⟨(R Z1919 u102 102),(R Z5782 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2914 49),(R Z6721 u68 68),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z247,Z3992,(R Z7556 u88 88),Z247⟩,⟨Z1130,(R Z4963 u76 76),Z1130,Z1130⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6006 u68 68),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3106,(R Z6842 u68 68),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z452 65),Z4248,(R Z7753 u104 104),(R u65 Z452 65)⟩,⟨(R Z1366 u31 31),(R Z5154 u100 100),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u113 Z2525 113),(R Z6210 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3317,Z6993,Z3317,Z3317⟩⟩,⟨⟨Z683,Z4652,Z683,Z683⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5466 u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2684,(R Z6486 u118 118),Z2684,Z2684⟩,⟨Z3555,(R Z7152 u104 104),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3813,(R Z7382 u104 104),(R u65 Z68 65)⟩,⟨Z974,Z4847,Z974,Z974⟩,⟨Z1977,Z5836,Z1977,Z1977⟩,⟨Z2965,(R (R Z6746 u68 68) u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z314 15),Z4048,Z7649,(R u15 Z314 15)⟩,⟨(R Z1180 u88 88),(R (R Z5014 u76 76) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2178 108),Z6058,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3154 127),(R Z6871 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4358,(R Z7797 u104 104),(R u90 Z502 90)⟩,⟨(R u32 Z1401 32),(R Z5212 u100 100),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u49 Z2542 49),Z6270,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3397,(R (R Z7020 u104 104) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u110 Z717 110),Z4703,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5501,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2738 113),(R Z6543 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3615,(R (R Z7203 u82 82) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z146,Z3858,(R Z7491 u88 88),Z146⟩,⟨Z990,Z4886,Z990,Z990⟩,⟨(R u38 Z2033 38),Z5883,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u90 Z3007 90),(R (R Z6772 u68 68) u104 104),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z356,(R Z4112 u76 76),(R Z7685 u118 118),Z356⟩,⟨(R u90 Z1262 90),(R Z5044 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u112 (R u108 Z2274 108) 112),Z6106,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3199,(R (R Z6903 u82 82) u88 88),Z3199,Z3199⟩⟩,⟨⟨Z576,Z4464,(R Z7852 u118 118),Z576⟩,⟨Z1465,Z5257,Z1465,Z1465⟩,⟨(R u49 Z2596 49),(R Z6358 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3455,(R Z7085 u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z754 79),(R Z4748 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1787,Z5644,Z1787,Z1787⟩,⟨Z2829,(R Z6602 u104 104),Z2829,Z2829⟩,⟨Z3651,(R (R Z7236 u82 82) u118 118),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3703,(R (R (R Z7276 u82 82) u104 104) u118 118),(R u1 Z18 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4777,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1837,(R Z5767 u100 100),Z1837,Z1837⟩,⟨Z2880,(R Z6667 u118 118),Z2880,Z2880⟩⟩,⟨⟨(R u1 Z211 1),Z3884,(R Z7530 u88 88),(R u1 Z211 1)⟩,⟨(R u86 Z1058 86),(R Z4924 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2121,(R (R Z5974 u68 68) u88 88),Z2121,Z2121⟩,⟨Z3071,(R Z6823 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z414 1),Z4204,(R Z7734 u104 104),(R u1 Z414 1)⟩,⟨(R u90 (R Z1336 u82 82) 90),Z5099,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R u112 (R u110 Z2387 110) 112),(R Z6170 u82 82),(R u112 (R u110 Z2387 110) 112),(R u112 (R u110 Z2387 110) 112)⟩,⟨(R u127 Z3254 127),Z6961,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4584 u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5312,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2665,Z6426,Z2665,Z2665⟩,⟨Z3517,Z7134,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z35,Z3741,(R Z7341 u118 118),Z35⟩,⟨Z960,(R Z4828 u100 100),Z960,Z960⟩,⟨(R u38 Z1927 38),Z5817,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2927 49),(R Z6730 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z268 u22 22),Z4018,(R Z7590 u104 104),(R Z268 u22 22)⟩,⟨Z1141,(R Z4983 u76 76),Z1141,Z1141⟩,⟨(R u108 Z2165 108),(R (R Z6022 u68 68) u118 118),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u108 Z3113 108),(R Z6848 u68 68),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z463,Z4322,(R Z7768 u118 118),Z463⟩,⟨Z1375,Z5166,Z1375,Z1375⟩,⟨(R u113 Z2529 113),(R (R Z6226 u82 82) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3324,(R Z6999 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R Z694 u46 46),Z4664,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u32 Z1624 32),(R Z5471 u100 100),(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R Z2694 u100 100),Z6498,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3572,(R Z7170 u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3826,(R Z7401 u88 88),(R u1 Z89 1)⟩,⟨Z978,(R Z4863 u100 100),Z978,Z978⟩,⟨Z2001,Z5845,Z2001,Z2001⟩,⟨Z2979,(R (R Z6752 u68 68) u82 82),Z2979,Z2979⟩⟩,⟨⟨(R u79 Z328 79),(R Z4070 u76 76),(R Z7653 u104 104),(R u79 Z328 79)⟩,⟨(R u32 Z1191 32),(R (R Z5019 u76 76) u100 100),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2211 u44 44),Z6067,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3165 127),(R (R Z6883 u68 68) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z512,Z4366,(R Z7806 u118 118),Z512⟩,⟨(R u32 Z1413 32),Z5220,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u49 Z2546 49),(R Z6294 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3417,(R Z7034 u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z728 15),Z4728,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1723 38),Z5591,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2745 113),Z6559,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3619,(R (R (R Z7208 u82 82) u88 88) u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z155,Z3862,(R Z7503 u88 88),Z155⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z4891,(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2040,Z5903,Z2040,Z2040⟩,⟨Z3018,(R (R Z6795 u68 68) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z366,(R Z4120 u76 76),Z7691,Z366⟩,⟨(R u90 Z1268 90),(R Z5055 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2312,Z6122,Z2312,Z2312⟩,⟨(R Z3203 u46 46),(R Z6908 u82 82),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R Z587 u44 44),Z4484,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1478,(R Z5272 u100 100),Z1478,Z1478⟩,⟨(R u49 Z2608 49),(R Z6370 u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3462,(R Z7092 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4753,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1808,(R Z5664 u100 100),Z1808,Z1808⟩,⟨(R u127 Z2841 127),Z6618,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3660,(R (R Z7241 u82 82) u104 104),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R Z7291 u82 82),(R u65 Z22 65)⟩,⟨Z934,Z4783,Z934,Z934⟩,⟨(R u38 Z1873 38),(R Z5772 u100 100),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2884,Z6706,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z225 65),Z3915,(R (R Z7539 u88 88) u104 104),(R u65 Z225 65)⟩,⟨(R u86 Z1110 86),(R Z4934 u76 76),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2131,(R Z5986 u68 68),Z2131,Z2131⟩,⟨(R Z3092 u44 44),(R Z6829 u68 68),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z434 65),Z4224,Z7740,(R u65 Z434 65)⟩,⟨(R u90 (R Z1340 u82 82) 90),Z5120,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6186 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3261 127),Z6973,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4628,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u86 Z1534 86),Z5440,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2669,Z6450,Z2669,Z2669⟩,⟨Z3536,Z7139,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3767,(R Z7360 u118 118),(R u1 Z39 1)⟩,⟨Z965,Z4835,Z965,Z965⟩,⟨(R u38 Z1934 38),Z5822,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2943 113),(R Z6736 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u86 Z287 86),Z4028,Z7609,(R u86 Z287 86)⟩,⟨(R Z1151 u31 31),(R Z4989 u76 76),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u110 Z2169 110),Z6031,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u63 Z3125 63),(R (R Z6854 u68 68) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z474,Z4338,(R Z7776 u104 104),Z474⟩,⟨Z1388,Z5175,Z1388,Z1388⟩,⟨(R u113 Z2533 113),(R Z6238 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3351,Z7008,Z3351,Z3351⟩⟩,⟨⟨Z702,Z4676,Z702,Z702⟩,⟨(R u32 (R Z1630 u31 31) 32),Z5486,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R Z2699 u100 100),Z6522,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3589,(R Z7177 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3830,(R Z7427 u104 104),(R u1 Z102 1)⟩,⟨Z982,Z4876,Z982,Z982⟩,⟨Z2019,Z5854,Z2019,Z2019⟩,⟨(R Z2989 u26 26),(R (R (R Z6757 u68 68) u82 82) u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4084 u76 76) u100 100),Z7659,(R u79 Z340 79)⟩,⟨(R u32 Z1202 32),(R Z5031 u76 76),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u108 Z2218 108),Z6078,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3182,Z6891,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z550 79),Z4440,(R Z7820 u104 104),(R u79 Z550 79)⟩,⟨(R u90 Z1424 90),Z5241,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2550 49),Z6318,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3433,(R (R Z7039 u82 82) u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z734 15),(R Z4736 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5611 u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2775 u22 22),Z6567,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3637,(R (R Z7214 u82 82) u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z160,Z3868,(R (R Z7510 u88 88) u118 118),Z160⟩,⟨(R (R Z1021 u68 68) u88 88),Z4896,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2049,Z5931,Z2049,Z2049⟩,⟨(R u63 Z3030 63),(R (R Z6800 u68 68) u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z376,Z4140,(R Z7698 u104 104),Z376⟩,⟨Z1287,Z5061,Z1287,Z1287⟩,⟨(R u110 Z2326 110),Z6134,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R (R Z3225 u118 118) u128 128),(R Z6916 u82 82),(R (R Z3225 u118 118) u128 128),(R (R Z3225 u118 118) u128 128)⟩⟩,⟨⟨(R Z591 u44 44),Z4504,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1492,Z5289,Z1492,Z1492⟩,⟨(R u113 Z2622 113),(R Z6391 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3467,Z7108,Z3467,Z3467⟩⟩,⟨⟨Z811,Z4760,Z811,Z811⟩,⟨(R Z1814 u100 100),(R Z5671 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2850 127),Z6626,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3677,(R (R Z7250 u82 82) u104 104),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3721,(R Z7311 u88 88),(R u65 Z26 65)⟩,⟨Z939,Z4805,Z939,Z939⟩,⟨(R u38 Z1880 38),(R Z5777 u100 100),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R (R (R (R Z2909 u88 88) u104 104) u118 118) u128 128),(R (R Z6714 u68 68) u82 82),(R (R (R (R Z2909 u88 88) u104 104) u118 118) u128 128),(R (R (R (R Z2909 u88 88) u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z233 65),Z3978,(R (R Z7549 u88 88) u104 104),(R u65 Z233 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R Z4956 u76 76) u100 100),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2144,(R Z5995 u68 68),Z2144,Z2144⟩,⟨(R Z3096 u44 44),(R (R Z6837 u68 68) u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z446 65),Z4242,Z7747,(R u65 Z446 65)⟩,⟨Z1355,Z5135,Z1355,Z1355⟩,⟨(R u49 Z2514 49),(R Z6198 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z6981,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z671,Z4640,Z671,Z671⟩,⟨(R u90 Z1545 90),Z5448,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2673,(R Z6466 u104 104),Z2673,Z2673⟩,⟨Z3545,(R Z7145 u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3793,(R Z7375 u118 118),(R u1 Z43 1)⟩,⟨Z970,Z4841,Z970,Z970⟩,⟨(R u38 Z1943 38),Z5827,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2955 113),(R Z6740 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z302 15),Z4044,Z7643,(R u15 Z302 15)⟩,⟨Z1168,(R Z4999 u76 76),Z1168,Z1168⟩,⟨(R u110 (R u108 Z2174 108) 110),Z6042,(R u110 (R u108 Z2174 108) 110),(R u110 (R u108 Z2174 108) 110)⟩,⟨(R u63 Z3140 63),(R (R Z6863 u68 68) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4346,Z7784,(R Z484 u26 26)⟩,⟨Z1393,Z5190,Z1393,Z1393⟩,⟨(R u113 Z2537 113),Z6254,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3378,(R Z7014 u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u110 Z707 110),Z4692,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5492,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2707 49),Z6535,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3596,(R (R Z7186 u82 82) u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3847,Z7460,(R u65 Z128 65)⟩,⟨Z986,Z4881,Z986,Z986⟩,⟨(R (R Z2027 u104 104) u111 111),Z5867,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u90 Z2998 90),(R (R Z6765 u68 68) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4096 u76 76),(R Z7670 u104 104),(R u79 Z346 79)⟩,⟨Z1248,(R Z5037 u76 76),Z1248,Z1248⟩,⟨(R u108 Z2225 108),(R Z6095 u118 118),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3190,Z6898,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z557 79),Z4448,(R Z7831 u104 104),(R u79 Z557 79)⟩,⟨Z1447,(R Z5248 u100 100),Z1447,Z1447⟩,⟨(R u113 Z2575 113),(R Z6342 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3446,(R Z7050 u82 82),Z3446,Z3446⟩⟩,⟨⟨(R u79 Z747 79),(R Z4743 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1763 u102 102),(R Z5616 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u63 Z2814 63),Z6590,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3644,(R Z7228 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z165,Z3876,(R Z7519 u88 88),Z165⟩,⟨(R Z1044 u22 22),Z4903,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2086,(R Z5955 u68 68),Z2086,Z2086⟩,⟨(R u127 Z3045 127),(R Z6810 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z4168,(R Z7710 u118 118),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨(R u90 Z1320 90),Z5070,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u110 Z2330 110),(R Z6143 u104 104),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u63 Z3235 63),(R Z6947 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4564 u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1496,Z5297,Z1496,Z1496⟩,⟨(R u113 Z2633 113),Z6402,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3493,Z7117,Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4765,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1821,Z5692,Z1821,Z1821⟩,⟨Z2860,(R Z6643 u104 104),Z2860,Z2860⟩,⟨Z3684,(R Z7256 u82 82),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3696,(R (R Z7270 u82 82) u118 118),(R u1 Z8 1)⟩,⟨(R (R Z886 u22 22) u26 26),Z4772,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1830,(R Z5763 u100 100),Z1830,Z1830⟩,⟨Z2875,Z6662,Z2875,Z2875⟩⟩,⟨⟨(R u1 Z201 1),Z3881,(R Z7525 u88 88),(R u1 Z201 1)⟩,⟨(R u86 Z1052 86),(R Z4918 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2108,(R Z5966 u68 68),Z2108,Z2108⟩,⟨(R u127 Z3061 127),(R Z6820 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z406,Z4188,Z7722,Z406⟩,⟨(R u90 Z1330 90),Z5094,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u112 (R u110 Z2378 110) 112),(R Z6162 u118 118),(R u112 (R u110 Z2378 110) 112),(R u112 (R u110 Z2378 110) 112)⟩,⟨(R u63 Z3242 63),(R Z6956 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z643,(R Z4579 u100 100),Z643,Z643⟩,⟨(R u32 Z1504 32),Z5305,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2647,Z6418,Z2647,Z2647⟩,⟨Z3506,Z7128,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,Z7333,(R u65 Z31 65)⟩,⟨Z950,Z4811,Z950,Z950⟩,⟨(R Z1920 u102 102),(R Z5786 u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2917 49),(R (R Z6724 u68 68) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z249,Z4000,(R (R Z7564 u88 88) u118 118),Z249⟩,⟨Z1132,(R Z4964 u76 76),Z1132,Z1132⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6007 u68 68),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u108 Z3107 108),(R Z6845 u68 68),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z455,Z4252,Z7758,Z455⟩,⟨(R Z1367 u31 31),(R Z5155 u100 100),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u113 Z2526 113),(R Z6211 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3318,(R Z6994 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z688,Z4656,Z688,Z688⟩,⟨(R u32 Z1617 32),(R Z5467 u100 100),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2686,Z6490,Z2686,Z2686⟩,⟨Z3557,(R Z7155 u104 104),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3816,Z7385,(R u65 Z70 65)⟩,⟨Z975,Z4848,Z975,Z975⟩,⟨Z1978,Z5837,Z1978,Z1978⟩,⟨Z2968,(R Z6747 u68 68),Z2968,Z2968⟩⟩,⟨⟨(R u15 Z315 15),(R Z4056 u76 76),(R Z7650 u118 118),(R u15 Z315 15)⟩,⟨Z1181,(R (R Z5015 u76 76) u100 100),Z1181,Z1181⟩,⟨(R u110 Z2180 110),Z6062,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u127 Z3162 127),(R Z6873 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u90 Z504 90),Z4360,(R Z7800 u104 104),(R u90 Z504 90)⟩,⟨Z1404,Z5215,Z1404,Z1404⟩,⟨(R u49 Z2543 49),Z6282,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3399,(R Z7021 u104 104),Z3399,Z3399⟩⟩,⟨⟨(R Z718 u80 80),Z4704,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5506,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2739 113),Z6546,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3616,(R (R Z7204 u82 82) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z147,Z3859,(R (R Z7494 u88 88) u104 104),Z147⟩,⟨Z992,Z4887,Z992,Z992⟩,⟨(R u38 Z2034 38),Z5891,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u90 Z3009 90),(R Z6776 u68 68),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z359,(R Z4114 u76 76),Z7688,Z359⟩,⟨(R u90 Z1264 90),(R Z5048 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u112 (R u108 Z2280 108) 112),Z6110,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨(R Z3200 u46 46),(R Z6905 u82 82),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z579,Z4466,Z579,Z579⟩,⟨(R Z1469 u31 31),(R Z5269 u100 100),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u49 Z2597 49),(R Z6362 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3456,(R Z7087 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R Z4749 u76 76),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨Z1788,Z5645,Z1788,Z1788⟩,⟨(R u127 Z2834 127),(R Z6603 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3652,(R Z7237 u82 82),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3704,(R (R Z7277 u82 82) u104 104),(R u65 Z19 65)⟩,⟨Z917,Z4778,Z917,Z917⟩,⟨(R Z1839 u44 44),(R Z5768 u100 100),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2881,Z6670,Z2881,Z2881⟩⟩,⟨⟨(R u1 Z212 1),Z3885,(R (R Z7532 u88 88) u104 104),(R u1 Z212 1)⟩,⟨Z1063,(R (R Z4927 u76 76) u100 100),Z1063,Z1063⟩,⟨Z2122,(R Z5978 u68 68),Z2122,Z2122⟩,⟨Z3073,(R Z6826 u68 68),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z415 1),Z4208,Z7735,(R u1 Z415 1)⟩,⟨(R u90 Z1337 90),Z5100,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u112 (R u110 Z2390 110) 112),(R Z6174 u82 82),(R u112 (R u110 Z2390 110) 112),(R u112 (R u110 Z2390 110) 112)⟩,⟨(R u127 Z3256 127),(R Z6964 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4587 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5431,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2666,Z6438,Z2666,Z2666⟩,⟨Z3521,(R Z7135 u118 118),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,Z7354,(R u1 Z36 1)⟩,⟨Z961,Z4830,Z961,Z961⟩,⟨(R u38 Z1928 38),Z5818,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2930 49),(R (R Z6731 u68 68) u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u86 Z276 86),Z4020,(R Z7595 u118 118),(R u86 Z276 86)⟩,⟨Z1142,(R Z4984 u76 76),Z1142,Z1142⟩,⟨(R u108 Z2166 108),(R (R Z6023 u68 68) u118 118),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3117 108),(R (R Z6849 u68 68) u104 104),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z466,Z4324,(R Z7769 u104 104),Z466⟩,⟨Z1381,Z5167,Z1381,Z1381⟩,⟨(R u113 Z2530 113),(R (R Z6227 u82 82) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3325,Z7000,Z3325,Z3325⟩⟩,⟨⟨(R Z695 u46 46),Z4666,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u32 (R Z1627 u31 31) 32),(R Z5472 u100 100),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R Z2696 u100 100),(R Z6506 u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3575,(R Z7172 u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3827,(R (R Z7404 u88 88) u104 104),(R u1 Z91 1)⟩,⟨Z979,(R Z4865 u100 100),Z979,Z979⟩,⟨Z2002,Z5850,Z2002,Z2002⟩,⟨Z2986,(R (R Z6753 u68 68) u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z331 79),(R Z4072 u76 76),Z7654,(R u79 Z331 79)⟩,⟨Z1192,(R (R Z5020 u76 76) u100 100),Z1192,Z1192⟩,⟨(R Z2212 u44 44),Z6070,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3166 127),(R Z6884 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4368,Z7807,(R u15 Z518 15)⟩,⟨Z1414,Z5221,Z1414,Z1414⟩,⟨(R u49 Z2547 49),Z6298,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3418,Z7035,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z730 15),Z4732,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1726,Z5595,Z1726,Z1726⟩,⟨(R u38 Z2756 38),(R Z6562 u118 118),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3620,(R (R Z7209 u82 82) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z156,Z3863,(R (R Z7505 u88 88) u104 104),Z156⟩,⟨(R (R Z1018 u82 82) u88 88),Z4892,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u38 Z2042 38),Z5907,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u63 Z3023 63),(R (R Z6796 u68 68) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z369,Z4124,Z7694,Z369⟩,⟨(R u90 Z1271 90),(R Z5056 u76 76),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2313,Z6126,Z2313,Z2313⟩,⟨(R u110 Z3209 110),(R (R Z6910 u82 82) u104 104),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R Z588 u44 44),Z4488,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1479,(R Z5274 u100 100),Z1479,Z1479⟩,⟨(R u49 Z2609 49),(R (R Z6375 u88 88) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3463,(R (R Z7093 u88 88) u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z763 15),Z4755,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1809,(R Z5665 u100 100),Z1809,Z1809⟩,⟨(R u127 Z2846 127),Z6619,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3661,(R Z7245 u82 82),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R (R Z7292 u82 82) u118 118),(R u65 Z23 65)⟩,⟨Z935,Z4800,Z935,Z935⟩,⟨(R u38 Z1874 38),(R Z5773 u100 100),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2885,(R Z6710 u118 118),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z226 65),(R Z3934 u100 100),(R (R Z7544 u88 88) u118 118),(R u65 Z226 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z4935 u76 76),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2133,(R Z5990 u68 68),Z2133,Z2133⟩,⟨Z3093,(R Z6830 u68 68),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z437 65),Z4228,(R Z7741 u104 104),(R u65 Z437 65)⟩,⟨Z1341,Z5124,Z1341,Z1341⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6190 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R (R u127 (R Z3263 u111 111) 127) u128 128),Z6974,(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩⟩,⟨⟨(R u79 Z659 79),Z4630,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u86 Z1535 86),Z5441,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2670,Z6454,Z2670,Z2670⟩,⟨Z3539,Z7142,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3771,Z7361,(R u1 Z40 1)⟩,⟨Z966,Z4836,Z966,Z966⟩,⟨(R u38 Z1936 38),Z5823,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2946 113),(R Z6737 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u86 Z290 86),Z4032,(R Z7612 u104 104),(R u86 Z290 86)⟩,⟨(R Z1153 u31 31),(R Z4990 u76 76),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2171,(R Z6034 u82 82),Z2171,Z2171⟩,⟨(R u63 Z3127 63),(R Z6855 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4340,(R Z7779 u104 104),(R Z480 u26 26)⟩,⟨Z1389,Z5177,Z1389,Z1389⟩,⟨(R u113 Z2534 113),Z6242,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3352,(R Z7009 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z703,Z4684,Z703,Z703⟩,⟨(R u32 (R Z1631 u31 31) 32),Z5487,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨Z2700,Z6523,Z2700,Z2700⟩,⟨Z3591,(R Z7178 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3831,Z7444,(R u1 Z104 1)⟩,⟨Z983,Z4877,Z983,Z983⟩,⟨Z2022,Z5855,Z2022,Z2022⟩,⟨(R Z2990 u26 26),(R (R Z6761 u68 68) u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4090 u76 76),(R Z7660 u104 104),(R u79 Z341 79)⟩,⟨(R Z1205 u22 22),(R Z5033 u76 76),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u108 Z2219 108),Z6079,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3184,Z6892,Z3184,Z3184⟩⟩,⟨⟨(R u79 Z551 79),Z4442,(R (R Z7821 u104 104) u118 118),(R u79 Z551 79)⟩,⟨Z1429,Z5244,Z1429,Z1429⟩,⟨(R u49 Z2551 49),(R Z6322 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3434,(R Z7043 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z735 15),(R Z4738 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5612 u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2806,(R Z6574 u104 104),Z2806,Z2806⟩,⟨Z3639,(R Z7219 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z161,Z3873,(R Z7511 u88 88),Z161⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),Z4897,(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨(R Z2055 u48 48),Z5943,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u63 Z3035 63),(R (R Z6803 u68 68) u88 88),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z377,(R Z4152 u100 100),Z7699,Z377⟩,⟨(R u90 Z1315 90),(R Z5063 u100 100),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u110 Z2327 110),Z6138,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3232 63),(R Z6925 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z618,Z4508,Z618,Z618⟩,⟨Z1493,Z5290,Z1493,Z1493⟩,⟨(R u113 Z2623 113),(R (R Z6394 u88 88) u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3488,Z7109,Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4761,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1815 u100 100),Z5688,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2852 127),(R Z6630 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3680,(R Z7251 u82 82),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3722,(R (R Z7313 u88 88) u104 104),(R u65 Z27 65)⟩,⟨Z940,Z4806,Z940,Z940⟩,⟨Z1897,(R Z5778 u100 100),Z1897,Z1897⟩,⟨(R (R (R Z2910 u88 88) u104 104) u128 128),(R (R Z6717 u68 68) u88 88),(R (R (R Z2910 u88 88) u104 104) u128 128),(R (R (R Z2910 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z237 65),Z3980,(R (R (R Z7550 u88 88) u104 104) u118 118),(R u65 Z237 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R Z4959 u76 76),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2145,(R Z5998 u68 68),Z2145,Z2145⟩,⟨(R Z3097 u44 44),(R Z6839 u68 68),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z447 65),Z4244,(R Z7748 u104 104),(R u65 Z447 65)⟩,⟨Z1356,(R Z5149 u100 100),Z1356,Z1356⟩,⟨(R u49 Z2515 49),(R Z6202 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3269 63),Z6982,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z676,Z4642,Z676,Z676⟩,⟨(R u86 Z1546 86),Z5451,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2678,(R Z6467 u104 104),Z2678,Z2678⟩,⟨Z3547,Z7146,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3794,Z7376,(R u1 Z44 1)⟩,⟨Z971,Z4842,Z971,Z971⟩,⟨(R (R u38 Z1945 38) u46 46),Z5829,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u113 Z2956 113),(R (R Z6741 u68 68) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z305 15),Z4045,Z7644,(R u15 Z305 15)⟩,⟨(R Z1176 u88 88),(R Z5000 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u110 (R u108 Z2175 108) 110),(R Z6046 u88 88),(R u110 (R u108 Z2175 108) 110),(R u110 (R u108 Z2175 108) 110)⟩,⟨(R u127 Z3151 127),(R (R Z6866 u68 68) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4348,(R Z7794 u118 118),(R Z485 u26 26)⟩,⟨Z1394,Z5191,Z1394,Z1394⟩,⟨(R u113 Z2538 113),Z6258,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3392,Z7015,Z3392,Z3392⟩⟩,⟨⟨Z714,Z4698,Z714,Z714⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5493,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2717 49),Z6538,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3602,(R (R Z7188 u82 82) u88 88),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3848,(R Z7471 u104 104),(R u65 Z129 65)⟩,⟨Z987,Z4882,Z987,Z987⟩,⟨(R (R Z2028 u104 104) u111 111),Z5872,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u90 Z3001 90),(R Z6767 u68 68),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z349,(R Z4098 u76 76),(R (R Z7671 u104 104) u118 118),Z349⟩,⟨(R Z1256 u26 26),(R Z5039 u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2241 u111 111),Z6098,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3192,(R Z6899 u118 118),Z3192,Z3192⟩⟩,⟨⟨(R Z562 u76 76),Z4452,(R (R Z7832 u104 104) u118 118),(R Z562 u76 76)⟩,⟨Z1452,Z5251,Z1452,Z1452⟩,⟨(R (R Z2593 u82 82) u118 118),Z6346,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3451,(R (R Z7051 u82 82) u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z748 79),(R Z4744 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1765,Z5635,Z1765,Z1765⟩,⟨(R u63 Z2815 63),Z6591,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3645,(R Z7229 u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z166,Z3877,(R (R Z7520 u88 88) u118 118),Z166⟩,⟨(R Z1045 u22 22),(R Z4906 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2099,(R Z5958 u68 68),Z2099,Z2099⟩,⟨(R u127 Z3049 127),(R (R Z6811 u68 68) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),Z4172,(R Z7712 u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨(R u90 Z1321 90),Z5071,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u110 Z2331 110),Z6146,(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u63 Z3237 63),(R Z6949 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4568 u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1497,Z5300,Z1497,Z1497⟩,⟨(R u113 Z2634 113),Z6406,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3495,Z7118,Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4766,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1822,Z5700,Z1822,Z1822⟩,⟨Z2863,(R (R Z6646 u104 104) u118 118),Z2863,Z2863⟩,⟨Z3686,(R (R Z7258 u82 82) u104 104),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3697,(R (R Z7272 u82 82) u104 104),(R u1 Z9 1)⟩,⟨(R Z887 u22 22),(R Z4774 u100 100),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1831,(R Z5765 u100 100),Z1831,Z1831⟩,⟨Z2877,Z6663,Z2877,Z2877⟩⟩,⟨⟨(R u1 Z206 1),Z3882,(R Z7528 u88 88),(R u1 Z206 1)⟩,⟨(R u86 Z1053 86),(R Z4919 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2109,(R Z5967 u68 68),Z2109,Z2109⟩,⟨(R u127 Z3062 127),(R Z6821 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4194,(R Z7730 u118 118),(R u1 Z408 1)⟩,⟨(R u90 Z1333 90),Z5095,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u110 Z2380 110),(R Z6163 u118 118),(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R Z6957 u88 88) u118 118),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4580 u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1510,Z5310,Z1510,Z1510⟩,⟨Z2658,(R Z6422 u104 104),Z2658,Z2658⟩,⟨Z3510,Z7129,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3738,Z7334,(R u65 Z32 65)⟩,⟨Z951,Z4812,Z951,Z951⟩,⟨(R Z1922 u102 102),(R Z5787 u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2920 49),(R Z6728 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u38 Z256 38),Z4004,(R Z7565 u88 88),(R u38 Z256 38)⟩,⟨Z1133,(R Z4965 u76 76),Z1133,Z1133⟩,⟨(R u110 (R u108 Z2163 108) 110),(R Z6018 u68 68),(R u110 (R u108 Z2163 108) 110),(R u110 (R u108 Z2163 108) 110)⟩,⟨(R u108 Z3111 108),(R (R Z6846 u68 68) u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z459,Z4318,(R Z7766 u118 118),Z459⟩,⟨Z1369,(R Z5156 u100 100),Z1369,Z1369⟩,⟨(R u113 Z2527 113),(R Z6222 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3320,Z6995,Z3320,Z3320⟩⟩,⟨⟨Z692,Z4662,Z692,Z692⟩,⟨(R u32 Z1621 32),(R Z5468 u100 100),(R u32 Z1621 32),(R u32 Z1621 32)⟩,⟨Z2688,Z6494,Z2688,Z2688⟩,⟨Z3560,(R (R Z7156 u104 104) u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3820,Z7387,(R (R Z87 u68 68) u82 82)⟩,⟨Z976,(R Z4860 u100 100),Z976,Z976⟩,⟨Z1983,Z5840,Z1983,Z1983⟩,⟨Z2971,(R (R Z6748 u68 68) u82 82),Z2971,Z2971⟩⟩,⟨⟨(R u15 Z318 15),(R Z4062 u76 76),Z7651,(R u15 Z318 15)⟩,⟨(R u32 Z1187 32),(R (R Z5016 u76 76) u100 100),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2182,Z6063,Z2182,Z2182⟩,⟨(R u127 Z3163 127),(R (R Z6881 u68 68) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u90 Z505 90),Z4362,(R (R Z7801 u104 104) u118 118),(R u90 Z505 90)⟩,⟨(R u32 Z1411 32),Z5216,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u49 Z2544 49),(R Z6286 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3412,Z7024,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z726 15),Z4708,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5507,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2743 113),Z6547,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3617,(R (R Z7205 u82 82) u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z149,Z3860,(R Z7501 u88 88),Z149⟩,⟨Z995,Z4888,Z995,Z995⟩,⟨Z2036,Z5895,Z2036,Z2036⟩,⟨(R u90 Z3010 90),(R Z6783 u68 68),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z364,(R Z4116 u76 76),Z7689,Z364⟩,⟨(R u90 Z1265 90),(R Z5049 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6114 u88 88),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R Z3201 u46 46),(R Z6906 u82 82),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z582,Z4468,Z582,Z582⟩,⟨(R Z1470 u31 31),(R Z5270 u100 100),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2598 49),(R Z6363 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3458,(R (R Z7088 u88 88) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z759 15),(R Z4750 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1789,Z5650,Z1789,Z1789⟩,⟨(R u127 Z2837 127),Z6606,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3654,(R Z7238 u82 82),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3706,(R Z7282 u82 82),(R u65 Z20 65)⟩,⟨Z922,Z4781,Z922,Z922⟩,⟨(R Z1843 u44 44),(R Z5769 u100 100),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2882,(R Z6702 u118 118),Z2882,Z2882⟩⟩,⟨⟨(R u1 Z213 1),Z3886,(R Z7536 u88 88),(R u1 Z213 1)⟩,⟨Z1064,(R Z4929 u76 76),Z1064,Z1064⟩,⟨Z2125,(R Z5979 u68 68),Z2125,Z2125⟩,⟨Z3082,(R (R Z6827 u68 68) u118 118),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z423 1),(R Z4214 u100 100),Z7738,(R u1 Z423 1)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5101,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u110 (R Z2399 u102 102) 110),(R (R Z6178 u82 82) u88 88),(R u110 (R Z2399 u102 102) 110),(R u110 (R Z2399 u102 102) 110)⟩,⟨(R u127 Z3257 127),Z6970,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4588 u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1532 90),(R Z5433 u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2667,(R Z6442 u118 118),Z2667,Z2667⟩,⟨Z3524,Z7136,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R Z7355 u104 104),(R u1 Z37 1)⟩,⟨Z963,Z4831,Z963,Z963⟩,⟨(R u38 Z1930 38),Z5820,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2932 49),(R (R Z6734 u68 68) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u86 Z281 86),Z4022,Z7597,(R u86 Z281 86)⟩,⟨Z1148,(R Z4986 u76 76),Z1148,Z1148⟩,⟨(R u110 Z2167 110),(R Z6026 u68 68),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R Z3119 u128 128),(R Z6850 u68 68),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z470,(R Z4330 u100 100),Z7770,Z470⟩,⟨Z1382,Z5169,Z1382,Z1382⟩,⟨(R u113 Z2531 113),(R Z6230 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3327,(R Z7002 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R Z696 u46 46),Z4668,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u32 (R Z1628 u31 31) 32),Z5481,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R Z2697 u100 100),(R Z6507 u104 104),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3578,(R (R Z7174 u82 82) u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3828,Z7424,(R u1 Z92 1)⟩,⟨Z980,(R Z4866 u100 100),Z980,Z980⟩,⟨Z2015,Z5851,Z2015,Z2015⟩,⟨(R Z2987 u26 26),(R (R Z6754 u68 68) u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4076 u76 76),Z7657,(R u79 Z334 79)⟩,⟨(R u32 Z1199 32),(R Z5029 u76 76),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R Z2214 u44 44),Z6071,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3175,(R Z6887 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z519 15),Z4424,(R Z7815 u118 118),(R u15 Z519 15)⟩,⟨(R Z1418 u26 26),(R Z5237 u100 100),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u49 Z2548 49),Z6302,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3420,(R Z7036 u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z731 15),(R Z4733 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1736,(R Z5609 u100 100),Z1736,Z1736⟩,⟨(R u38 Z2761 38),(R Z6563 u118 118),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3632,(R (R Z7212 u82 82) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z158,Z3864,(R Z7506 u88 88),Z158⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),Z4893,(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨(R u38 Z2043 38),Z5915,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u63 Z3024 63),(R (R Z6797 u68 68) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z372,Z4130,(R Z7695 u118 118),Z372⟩,⟨Z1273,Z5058,Z1273,Z1273⟩,⟨(R Z2318 u46 46),Z6130,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u110 Z3213 110),(R Z6914 u82 82),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R Z589 u44 44),Z4492,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1483,(R Z5275 u100 100),Z1483,Z1483⟩,⟨(R u49 Z2610 49),(R Z6378 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3464,(R Z7094 u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4756,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R Z1812 u100 100),(R Z5669 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2847 127),(R Z6622 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3671,(R Z7248 u82 82),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3718,(R Z7308 u88 88),(R u65 Z24 65)⟩,⟨Z937,Z4801,Z937,Z937⟩,⟨(R u38 Z1875 38),(R Z5774 u100 100),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R (R (R Z2906 u104 104) u118 118) u128 128),(R Z6711 u118 118),(R (R (R Z2906 u104 104) u118 118) u128 128),(R (R (R Z2906 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3974 u76 76),(R Z7545 u88 88),(R u65 Z227 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z4936 u76 76),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2134,(R Z5991 u68 68),Z2134,Z2134⟩,⟨(R Z3094 u44 44),(R (R Z6832 u68 68) u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z440 65),Z4232,Z7745,(R u65 Z440 65)⟩,⟨Z1343,(R Z5128 u100 100),Z1343,Z1343⟩,⟨(R u49 Z2509 49),(R Z6194 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3265 63),(R Z6975 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4632,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5442,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2671,Z6455,Z2671,Z2671⟩,⟨Z3540,(R Z7143 u118 118),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3773,Z7367,(R u1 Z41 1)⟩,⟨Z967,Z4837,Z967,Z967⟩,⟨(R u38 Z1937 38),Z5825,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2947 113),(R Z6738 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4040,(R Z7617 u104 104),(R Z295 u102 102)⟩,⟨(R Z1154 u31 31),(R (R Z4992 u76 76) u100 100),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2172,(R Z6035 u82 82),Z2172,Z2172⟩,⟨(R u63 Z3128 63),(R (R Z6856 u68 68) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z482 u26 26),Z4342,(R (R Z7780 u104 104) u118 118),(R Z482 u26 26)⟩,⟨Z1390,Z5180,Z1390,Z1390⟩,⟨(R u113 Z2535 113),Z6246,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3355,Z7010,Z3355,Z3355⟩⟩,⟨⟨(R u110 Z704 110),Z4686,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1659,Z5488,Z1659,Z1659⟩,⟨(R u49 Z2701 49),(R Z6526 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3593,(R (R Z7181 u82 82) u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3832,(R Z7446 u104 104),(R u65 Z126 65)⟩,⟨Z984,Z4878,Z984,Z984⟩,⟨(R (R Z2024 u104 104) u111 111),Z5861,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R Z2991 u26 26),(R (R (R Z6762 u68 68) u82 82) u118 118),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4092 u76 76),(R Z7665 u118 118),(R u79 Z343 79)⟩,⟨Z1235,(R Z5034 u76 76),Z1235,Z1235⟩,⟨(R u108 Z2223 108),Z6091,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3186,Z6893,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z555 79),Z4444,(R Z7822 u104 104),(R u79 Z555 79)⟩,⟨(R u90 Z1435 90),Z5245,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2569 113),Z6326,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3437,(R (R Z7046 u82 82) u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z737 15),(R Z4739 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5614 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u63 Z2808 63),(R Z6575 u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3641,(R (R Z7220 u82 82) u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z162,Z3874,(R Z7512 u88 88),Z162⟩,⟨Z1023,Z4901,Z1023,Z1023⟩,⟨Z2083,(R Z5947 u118 118),Z2083,Z2083⟩,⟨(R u63 Z3036 63),(R (R (R Z6804 u68 68) u88 88) u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z378,Z4160,Z7702,Z378⟩,⟨(R u90 Z1317 90),Z5065,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u110 Z2328 110),Z6139,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u63 Z3233 63),(R Z6930 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4512,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1494,Z5295,Z1494,Z1494⟩,⟨(R u113 Z2624 113),(R (R Z6395 u88 88) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3489,(R Z7111 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4762,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1817,Z5690,Z1817,Z1817⟩,⟨Z2855,(R Z6631 u104 104),Z2855,Z2855⟩,⟨Z3682,(R Z7254 u82 82),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3724,(R Z7317 u88 88),(R u65 Z28 65)⟩,⟨Z941,Z4807,Z941,Z941⟩,⟨Z1912,(R Z5780 u100 100),Z1912,Z1912⟩,⟨(R (R (R (R Z2911 u88 88) u104 104) u118 118) u128 128),(R Z6719 u68 68),(R (R (R (R Z2911 u88 88) u104 104) u118 118) u128 128),(R (R (R (R Z2911 u88 88) u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z238 65),Z3984,(R (R Z7551 u88 88) u104 104),(R u65 Z238 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z4960 u76 76),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2146,(R (R Z6002 u68 68) u104 104),Z2146,Z2146⟩,⟨(R u108 Z3100 108),(R Z6840 u68 68),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z449 65),Z4246,(R Z7751 u104 104),(R u65 Z449 65)⟩,⟨(R Z1362 u31 31),(R Z5151 u100 100),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u49 Z2518 49),(R (R Z6206 u82 82) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z6985 u104 104),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z677,Z4644,Z677,Z677⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5452,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2680,Z6470,Z2680,Z2680⟩,⟨Z3548,(R Z7150 u118 118),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,(R Z7380 u104 104),(R u1 Z45 1)⟩,⟨Z972,Z4843,Z972,Z972⟩,⟨(R (R u38 Z1946 38) u46 46),Z5830,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u113 Z2958 113),(R Z6742 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4046,(R Z7645 u104 104),(R u15 Z308 15)⟩,⟨(R Z1177 u88 88),(R Z5001 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2176 108),Z6050,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3152 127),(R (R (R Z6867 u68 68) u104 104) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4350,Z7795,(R u90 Z491 90)⟩,⟨(R u32 Z1399 32),Z5209,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u113 Z2540 113),Z6262,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3393,(R Z7016 u104 104),Z3393,Z3393⟩⟩,⟨⟨(R u110 Z715 110),Z4700,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5496,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2718 49),Z6539,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3613,(R (R Z7195 u82 82) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3849,(R (R Z7472 u104 104) u118 118),(R u65 Z130 65)⟩,⟨Z988,Z4883,Z988,Z988⟩,⟨(R Z2029 u111 111),(R Z5875 u68 68),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u90 Z3004 90),(R Z6769 u68 68),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z353,(R Z4100 u76 76),(R Z7672 u104 104),Z353⟩,⟨(R Z1259 u26 26),(R Z5040 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u112 (R u108 Z2269 108) 112),Z6099,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3195,Z6900,Z3195,Z3195⟩⟩,⟨⟨Z567,Z4460,(R Z7840 u118 118),Z567⟩,⟨Z1455,Z5255,Z1455,Z1455⟩,⟨Z2594,(R Z6350 u88 88),Z2594,Z2594⟩,⟨Z3452,(R Z7052 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z749 79),(R Z4745 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1770,Z5636,Z1770,Z1770⟩,⟨(R u63 Z2820 63),(R Z6594 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3647,(R (R Z7231 u82 82) u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z167,Z3878,(R Z7522 u88 88),Z167⟩,⟨(R Z1046 u22 22),(R (R Z4911 u76 76) u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2104,(R Z5959 u68 68),Z2104,Z2104⟩,⟨(R u127 Z3051 127),(R Z6812 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4180,(R Z7715 u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u90 Z1324 90),Z5072,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2347 u111 111),Z6147,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3238 63),(R Z6950 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4572 u100 100),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1499,Z5301,Z1499,Z1499⟩,⟨(R u113 Z2635 113),Z6410,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3496,(R Z7121 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4767,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1824,Z5706,Z1824,Z1824⟩,⟨Z2869,(R (R Z6647 u104 104) u118 118),Z2869,Z2869⟩,⟨Z3688,(R Z7262 u82 82),Z3688,Z3688⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34857 ok34857)
