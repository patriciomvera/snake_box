import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s37574 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 828743702544842772) (lf 57349)) (node (lf 270351) (lf 927848737299611694) (lf 270351) (lf 270351)) (node (lf 1613893) (lf 918833286473154612) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 1098983324787834936) (lf 7986815079) (lf 7986815079))) (node (node (lf 9740205143287027277830) (lf 3522871) (lf 1098979471933243428) (lf 9740205143287027277830)) (node (lf 15637733513) (lf 1080981571400237142) (lf 15637733513) (lf 15637733513)) (node (lf 129207314784459) (lf 963882476886474828) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194347) (lf 891787497707765768) (lf 16175194347) (lf 16175194347))) (node (node (lf 10805715081) (lf 3440993) (lf 103365502402602) (lf 10805715081)) (node (lf 133602945179827) (lf 9150287705672744402968) (lf 133602945179827) (lf 133602945179827)) (node (lf 14698602707) (lf 105014500835340) (lf 14698602707) (lf 14698602707)) (node (lf 2023543) (lf 1044909887320719368) (lf 2023543) (lf 2023543))) (node (node (lf 7896026202252887867526) (lf 878300893047848976) (lf 909834889485434948) (lf 7896026202252887867526)) (node (lf 66524279136309) (lf 9297969746852769595420) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057741) (lf 122608700391460) (lf 68725987057741) (lf 68725987057741)) (node (lf 14020102025499227619436) (lf 1044936275599491084) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 1335435) (lf 3195157) (lf 945837292856688660) (lf 1335435)) (node (lf 1826971) (lf 98962489499700) (lf 1826971) (lf 1826971)) (node (lf 98531217821735768226848834) (lf 900819987475267638) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66528037642343) (lf 107764958199876) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5033287691) (lf 3195205) (lf 108857825738788) (lf 5033287691)) (node (lf 837765199679471754) (lf 1135043456478969976) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59928551710733) (lf 1117005965339394126) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657395039200723048) (lf 828737101985251336) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 12013723795) (lf 3178861) (lf 882808893003563058) (lf 12013723795)) (node (lf 64324987412501) (lf 9150395792063801491480) (lf 64324987412501) (lf 64324987412501)) (node (lf 1761367) (lf 111063492804620) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 81371108376588) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12416393367) (lf 1080971122617221136) (lf 134153036005468) (lf 12416393367)) (node (lf 1116994424628740248) (lf 7896134290838605381660) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 70925010313249) (lf 134153237332004) (lf 70925010313249) (lf 70925010313249)) (node (lf 1007727) (lf 1044943972181000204) (lf 1007727) (lf 1007727)))) (node (node (node (lf 10000343173) (lf 3490079) (lf 1044926379994693668) (lf 10000343173)) (node (lf 6509830161) (lf 102265520914490) (lf 6509830161) (lf 6509830161)) (node (lf 57729259970569) (lf 918836585008037946) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016073) (lf 122609103241290) (lf 16712016073) (lf 16712016073))) (node (node (lf 5167620109) (lf 3342667) (lf 127550597431332) (lf 5167620109)) (node (lf 61026049777679) (lf 7896017190651223769104) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920488879339945998) (lf 9298276037806919712880) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443662515) (lf 8560054936911655288840) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182836929063844724740) (lf 3252619) (lf 882808893406216248) (lf 10182836929063844724740)) (node (lf 134702859460757) (lf 900803494800850968) (lf 134702859460757) (lf 134702859460757)) (node (lf 2040023) (lf 105013292859412) (lf 2040023) (lf 2040023)) (node (lf 17249018101) (lf 801731996492808204) (lf 17249018101) (lf 17249018101))) (node (node (lf 85232590957988797898440714) (lf 83569326448664) (lf 8560199086184591867974) (lf 85232590957988797898440714)) (node (lf 138001260044443) (lf 8855247898978539700270) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892581) (lf 1099000915765919782) (lf 1892581) (lf 1892581)) (node (lf 2023647) (lf 134148204101644) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11208302727) (lf 3457325) (lf 882803388063301668) (lf 11208302727)) (node (lf 1368103) (lf 112161125564492) (lf 1368103) (lf 1368103)) (node (lf 1908937) (lf 963880277863219272) (lf 1908937) (lf 1908937)) (node (lf 8389501035) (lf 134155384815708) (lf 8389501035) (lf 8389501035))) (node (node (lf 13892706443) (lf 3424599) (lf 891803991859052582) (lf 13892706443)) (node (lf 1974417) (lf 927820694518611984) (lf 1974417) (lf 1974417)) (node (lf 16174915729) (lf 1004411577682149384) (lf 16174915729) (lf 16174915729)) (node (lf 139104933028083) (lf 103363220701192) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1677910035) (lf 3359103) (lf 891813887463702584) (lf 1677910035)) (node (lf 101717107957911) (lf 981868288093667352) (lf 101717107957911) (lf 101717107957911)) (node (lf 67626072694811) (lf 81371108990996) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980599027) (lf 93465736462348) (lf 16980599027) (lf 16980599027))) (node (node (lf 51129237020685) (lf 927848736091652124) (lf 1044950569519480914) (lf 51129237020685)) (node (lf 1564855) (lf 981880382721572910) (lf 1564855) (lf 1564855)) (node (lf 7315726437) (lf 105015306584114) (lf 7315726437) (lf 7315726437)) (node (lf 17249050873) (lf 7453232284685629177876) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 286739) (lf 3326217) (lf 103364025876500) (lf 286739)) (node (lf 188431) (lf 1080971124630487086) (lf 188431) (lf 188431)) (node (lf 11953940559313576148996) (lf 8855364995867386429492) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6912794663) (lf 115461540249682) (lf 6912794663) (lf 6912794663))) (node (node (lf 10268778629) (lf 3473723) (lf 115461338054692) (lf 10268778629)) (node (lf 15637880969) (lf 1080983770423492698) (lf 15637880969) (lf 15637880969)) (node (lf 120410416439435) (lf 9298140910026889052236) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943791) (lf 1044909887320064008) (lf 16040943791) (lf 16040943791))) (node (node (lf 1543675923) (lf 3539297) (lf 8560181056392919564330) (lf 1543675923)) (node (lf 133603213631667) (lf 7379481339386699038744) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929206034056095482002) (lf 122606955347980) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 1098953083654602760) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619751945) (lf 878304191582781456) (lf 107764756873284) (lf 18143619751945)) (node (lf 3825639449) (lf 8043681221830785957916) (lf 3825639449) (lf 3825639449)) (node (lf 12839492374438441861196) (lf 122609103093796) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 141304224719037) (lf 115461338054668) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 7158066364012550996100) (lf 3375385) (lf 1044916484659019796) (lf 7158066364012550996100)) (node (lf 1564815) (lf 1135006073083625524) (lf 1564815) (lf 1564815)) (node (lf 98531217821735768159698950) (lf 9150503894947532996662) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642313) (lf 1004413780866187334) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624270987) (lf 3342661) (lf 945866977925742628) (lf 13624270987)) (node (lf 8633913991695749628042) (lf 6715299469142098378768) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59929625468941) (lf 9298140915524447191126) (lf 59929625468941) (lf 59929625468941)) (node (lf 17248952553) (lf 909801896485879816) (lf 17248952553) (lf 17248952553))) (node (node (lf 14161436819) (lf 3375473) (lf 1098981675117740082) (lf 14161436819)) (node (lf 64324987297813) (lf 7527091320773662916632) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104422856248672278) (lf 122609640030220) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528306077753) (lf 97859890610188) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12416393365) (lf 702645107102547992) (lf 891820484533469252) (lf 12416393365)) (node (lf 1414197357163462698) (lf 981870487116922908) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1585337444088922144) (lf 1004396186532397094) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 909407) (lf 1044946171204288524) (lf 909407) (lf 909407)))) (node (node (node (lf 1105927) (lf 3227941) (lf 828755793682972708) (lf 1105927)) (node (lf 10805780625) (lf 927851487487967304) (lf 10805780625) (lf 10805780625)) (node (lf 13490512069) (lf 1116994970223116346) (lf 13490512069) (lf 13490512069)) (node (lf 7315742795) (lf 115455097012306) (lf 7315742795) (lf 7315742795))) (node (node (lf 1140973575) (lf 3408207) (lf 6789167522324991524902) (lf 1140973575)) (node (lf 11745452199) (lf 9150404794865009737744) (lf 11745452199) (lf 11745452199)) (node (lf 13893197967) (lf 105012487356424) (lf 13893197967) (lf 13893197967)) (node (lf 16846315699) (lf 9002812823478508863496) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268876947) (lf 3449251) (lf 1044938479991849016) (lf 10268876947)) (node (lf 1098981675319574676) (lf 918817893310365720) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2040009) (lf 1004400583371014164) (lf 2040009) (lf 2040009)) (node (lf 17249018089) (lf 909818389160312844) (lf 17249018089) (lf 17249018089))) (node (node (lf 14698127515) (lf 1080971123154092056) (lf 1044943972181180486) (lf 14698127515)) (node (lf 9224227824150619963546) (lf 7527172397661583638574) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876131) (lf 1004410480452206634) (lf 1876131) (lf 1876131)) (node (lf 9445859000902036996286) (lf 828743699055018004) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11208417415) (lf 3506479) (lf 97862709297188) (lf 11208417415)) (node (lf 10847144907794593103878) (lf 1135019267223158860) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 50033081294923) (lf 9150566955237920948296) (lf 50033081294923) (lf 50033081294923)) (node (lf 8389533805) (lf 1099005865245966440) (lf 8389533805) (lf 8389533805))) (node (node (lf 7600842263877932630150) (lf 3359067) (lf 91266713616422) (lf 7600842263877932630150)) (node (lf 63225610018867) (lf 1080943082923098128) (lf 63225610018867) (lf 63225610018867)) (node (lf 1080977173958426768) (lf 74773166784520) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 16443662517) (lf 882780299929878536) (lf 16443662517) (lf 16443662517))) (node (node (lf 3691175955) (lf 3473791) (lf 9002920936257845018680) (lf 3691175955)) (node (lf 100617327796375) (lf 1080947480969609240) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407790235) (lf 105014500835364) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315739) (lf 882803388063301644) (lf 16846315739) (lf 16846315739))) (node (node (lf 10478164982626875817996) (lf 85768349704220) (lf 1099005860212736104) (lf 10478164982626875817996)) (node (lf 175930450837536) (lf 7379517383576880857140) (lf 175930450837536) (lf 175930450837536)) (node (lf 7852630117) (lf 1099000916571226162) (lf 7852630117) (lf 7852630117)) (node (lf 3162371) (lf 7305676346494193844244) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 7453367392674450538516) (lf 1204357)) (node (lf 1319067) (lf 900827139937992756) (lf 1319067) (lf 1319067)) (node (lf 15369609413) (lf 9298140896832749518900) (lf 15369609413) (lf 15369609413)) (node (lf 15638257831) (lf 12819333228) (lf 15638257831) (lf 15638257831))) (node (node (lf 13490135177) (lf 3375425) (lf 134153036005412) (lf 13490135177)) (node (lf 3154468875) (lf 131952334995552) (lf 3154468875) (lf 3154468875)) (node (lf 8634058123378647646346) (lf 9150666036628746534988) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8855513644349823500462) (lf 6567707497755597504520) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3422740499) (lf 3260771) (lf 1044928579286925354) (lf 3422740499)) (node (lf 8929061900174174208146) (lf 9297942723055982067736) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16443400389) (lf 122607894986764) (lf 16443400389) (lf 16443400389)) (node (lf 16712130791) (lf 801722100888010764) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330320810210796666888) (lf 927848735286345744) (lf 108864268501062) (lf 10330320810210796666888)) (node (lf 12416639157) (lf 9298059818845317169180) (lf 12416639157) (lf 12416639157)) (node (lf 1826911) (lf 12818546724) (lf 1826911) (lf 1826911)) (node (lf 140754468946108) (lf 134153036005388) (lf 140754468946108) (lf 140754468946108)))) (node (node (node (lf 2483101701) (lf 3244315) (lf 801731996492808228) (lf 2483101701)) (node (lf 2214830105) (lf 927848737836482614) (lf 2214830105) (lf 2214830105)) (node (lf 7896134315035445444742) (lf 981884780768084022) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282196222757368004680) (lf 122608834805830) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 909820593553129611) (lf 3342663) (lf 1098989367538040868) (lf 909820593553129611)) (node (lf 7315169293) (lf 9150269686876188377104) (lf 7315169293) (lf 7315169293)) (node (lf 12249124504285601103884) (lf 1080983764853325914) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7852679251) (lf 74774038741000) (lf 7852679251) (lf 7852679251))) (node (node (lf 29138736029715) (lf 3482023) (lf 9002902918560800620594) (lf 29138736029715)) (node (lf 103916265447603) (lf 8855256894083166552088) (lf 103916265447603) (lf 103916265447603)) (node (lf 14430134423) (lf 127556167467020) (lf 14430134423) (lf 14430134423)) (node (lf 13872528070710259515448) (lf 108856349065228) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6789122479188201341064) (lf 900827138058944536) (lf 909834884116725828) (lf 6789122479188201341064)) (node (lf 103916399648923) (lf 1080949679992864796) (lf 103916399648923) (lf 103916399648923)) (node (lf 876647) (lf 1004411579695415334) (lf 876647) (lf 876647)) (node (lf 2105583) (lf 1044950569250865164) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4764803079) (lf 3162407) (lf 909820588183601188) (lf 4764803079)) (node (lf 319523) (lf 109964249792584) (lf 319523) (lf 319523)) (node (lf 15638012103) (lf 918844281589432392) (lf 15638012103) (lf 15638012103)) (node (lf 7181262891) (lf 122609640243282) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301723147) (lf 3539279) (lf 9002812839971183280166) (lf 5301723147)) (node (lf 16040452263) (lf 900799096754339856) (lf 16040452263) (lf 16040452263)) (node (lf 13893214409) (lf 122604673597448) (lf 13893214409) (lf 13893214409)) (node (lf 68727597867123) (lf 828737104401334280) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 99516071190661) (lf 3187075) (lf 7453367412465659838520) (lf 99516071190661)) (node (lf 31339772796951) (lf 8043708241229526974488) (lf 31339772796951) (lf 31339772796951)) (node (lf 136353804779672) (lf 1004410478975811604) (lf 136353804779672) (lf 136353804779672)) (node (lf 2056315) (lf 1098969576328445964) (lf 2056315) (lf 2056315))) (node (node (lf 14698111115) (lf 810737553593761820) (lf 945866978596896842) (lf 14698111115)) (node (lf 139100906021021) (lf 9150485876150976970798) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892515) (lf 122606955888682) (lf 1892515) (lf 1892515)) (node (lf 8658067553) (lf 909808493555646484) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1122313) (lf 3277107) (lf 103366441500708) (lf 1122313)) (node (lf 15503581351) (lf 113260637192270) (lf 15503581351) (lf 15503581351)) (node (lf 99740291233317385855918146) (lf 1135017065582428232) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1957999) (lf 666607512983797768) (lf 1957999) (lf 1957999))) (node (node (lf 10035172900632860393480) (lf 3539291) (lf 801734198334734378) (lf 10035172900632860393480)) (node (lf 63225878437907) (lf 9298275985030361579536) (lf 63225878437907) (lf 63225878437907)) (node (lf 1728595) (lf 122604674187272) (lf 1728595) (lf 1728595)) (node (lf 16712114405) (lf 7748524298456525225992) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893319) (lf 107212584542232) (lf 9002956965054864048184) (lf 10268893319)) (node (lf 7010591510958326464662) (lf 9298239960631389061144) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126021967331803290) (lf 105015306240036) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16846119099) (lf 97863783038988) (lf 16846119099) (lf 16846119099))) (node (node (lf 846764701413228692) (lf 1080971123422527516) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 565315) (lf 8855256909476329340980) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 1004410481391730744) (lf 7852564517) (lf 7852564517)) (node (lf 3227907) (lf 846774596413046804) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204359) (lf 3457297) (lf 891794097328144404) (lf 1204359)) (node (lf 1826977) (lf 963877534721294388) (lf 1826977) (lf 1826977)) (node (lf 47834058006599) (lf 9298239976024551850036) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781927) (lf 1004413780731969604) (lf 16577781927) (lf 16577781927))) (node (node (lf 1812045835) (lf 3506497) (lf 107758314094628) (lf 1812045835)) (node (lf 90068884532267569981440010) (lf 138549404860512) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928551710789) (lf 981897974907617358) (lf 59928551710789) (lf 59928551710789)) (node (lf 13577380161132323242088) (lf 9002677715489687502856) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5570453523) (lf 3211625) (lf 7748461271151486107698) (lf 5570453523)) (node (lf 31339638579221) (lf 7600869289869380583448) (lf 31339638579221) (lf 31339638579221)) (node (lf 1613973) (lf 107758515421196) (lf 1613973) (lf 1613973)) (node (lf 16577880247) (lf 909808493555515404) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330428900450345582600) (lf 981891930814890000) (lf 1044950574888190034) (lf 10330428900450345582600)) (node (lf 16711622839) (lf 918820092333621276) (lf 16711622839) (lf 16711622839)) (node (lf 778319) (lf 127558314950692) (lf 778319) (lf 778319)) (node (lf 1056887) (lf 1044942872669356044) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4630618117) (lf 3359007) (lf 891803990382395428) (lf 4630618117)) (node (lf 2214797329) (lf 1116999922186387510) (lf 2214797329) (lf 2214797329)) (node (lf 1646665) (lf 9150666024534118629430) (lf 1646665) (lf 1646665)) (node (lf 16712016103) (lf 1099000917913403462) (lf 16712016103) (lf 16712016103))) (node (node (lf 1946296333) (lf 3195211) (lf 1098993765584617508) (lf 1946296333)) (node (lf 164933992218636) (lf 7527055287578597376016) (lf 164933992218636) (lf 164933992218636)) (node (lf 61028197556295) (lf 9298276025712291807322) (lf 61028197556295) (lf 61028197556295)) (node (lf 7718199347) (lf 9002758780282980319240) (lf 7718199347) (lf 7718199347))) (node (node (lf 29138736029701) (lf 3195253) (lf 1098976173398655026) (lf 29138736029701)) (node (lf 134702859460787) (lf 9150422813661565763608) (lf 134702859460787) (lf 134702859460787)) (node (lf 135804116164807) (lf 14966161420) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130805) (lf 127550328438796) (lf 16712130805) (lf 16712130805))) (node (node (lf 6107144219) (lf 963853888912646168) (lf 1098986069003305028) (lf 6107144219)) (node (lf 138001394393243) (lf 9298239962830412316700) (lf 138001394393243) (lf 138001394393243)) (node (lf 942187) (lf 122606687322150) (lf 942187) (lf 942187)) (node (lf 2056431) (lf 7248510988) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4764917767) (lf 3326247) (lf 93465736462372) (lf 4764917767)) (node (lf 1400995) (lf 963882483530252364) (lf 1400995) (lf 1400995)) (node (lf 1646789) (lf 8043708267617806041160) (lf 1646789) (lf 1646789)) (node (lf 16846250155) (lf 12818677852) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956875) (lf 3277139) (lf 103365233836070) (lf 9731956875)) (node (lf 8781505959233624260750) (lf 918813495263854608) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13893181585) (lf 1004403881100640264) (lf 13893181585) (lf 13893181585)) (node (lf 13724936103172250681396) (lf 882808890184990728) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10537312389) (lf 3416479) (lf 882806689282687032) (lf 10537312389)) (node (lf 65424633159703) (lf 8043744270026546003992) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398278171) (lf 105013293318164) (lf 51133398278171) (lf 51133398278171)) (node (lf 8255332443) (lf 882798990016725004) (lf 8255332443) (lf 8255332443))) (node (node (lf 15944730714125) (lf 900805692213190684) (lf 1044946171472969802) (lf 15944730714125)) (node (lf 1135011022429913244) (lf 8855355985369596788782) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1990851) (lf 1004410480989077554) (lf 1990851) (lf 1990851)) (node (lf 1056889) (lf 81371108507668) (lf 1056889) (lf 1056889)))) (node (node (node (lf 40133852274697) (lf 3359031) (lf 945857082320945188) (lf 40133852274697)) (node (lf 1515687) (lf 1135020368882270286) (lf 1515687) (lf 1515687)) (node (lf 99740291233317385788735498) (lf 8043708269816829296716) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584210991) (lf 801715503818178568) (lf 7584210991) (lf 7584210991))) (node (node (lf 1224996691971784712) (lf 3293533) (lf 7231952432688632627242) (lf 1224996691971784712)) (node (lf 92487031319405306755432466) (lf 7526974227183351070744) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12470512453668972421186) (lf 122605478772748) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 139104664461493) (lf 909801898767892488) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14429642899) (lf 734172510832263184) (lf 1044936275868319800) (lf 14429642899)) (node (lf 9076653868811560468630) (lf 783712103512260636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555816989) (lf 12819333156) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732084829) (lf 891813885987192844) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 103364630364308) (lf 878300895061114926) (lf 103364630364308) (lf 103364630364308)) (node (lf 1614019) (lf 8043681235024925491252) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 101161445851192) (lf 16443547845) (lf 16443547845)) (node (lf 3318163) (lf 801722104780570644) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3227913) (lf 882808890990297108) (lf 155653)) (node (lf 778273) (lf 981891932828155950) (lf 778273) (lf 778273)) (node (lf 11953940561512800755778) (lf 8855355988668131672116) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7047274567) (lf 1099000916973879352) (lf 7047274567) (lf 7047274567))) (node (node (lf 9740205143287027277828) (lf 3359035) (lf 107764756545572) (lf 9740205143287027277828)) (node (lf 1515657) (lf 1135024766928781398) (lf 1515657) (lf 1515657)) (node (lf 120410282221707) (lf 981896875395989580) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194343) (lf 909801896485683208) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187977) (lf 3473761) (lf 7305793452179133595690) (lf 1187977)) (node (lf 102816485367955) (lf 9297861658262689251352) (lf 102816485367955) (lf 102816485367955)) (node (lf 14430134419) (lf 122606686879756) (lf 14430134419) (lf 14430134419)) (node (lf 8121147507) (lf 74774039199752) (lf 8121147507) (lf 8121147507))) (node (node (lf 1253401) (lf 819744752043212816) (lf 945863686504464452) (lf 1253401)) (node (lf 3825655833) (lf 7527091322972686172188) (lf 3825655833) (lf 3825655833)) (node (lf 53332555702301) (lf 108864469516324) (lf 53332555702301) (lf 53332555702301)) (node (lf 14020102025499227619420) (lf 101162317971468) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 1597579) (lf 3277077) (lf 1044916484390486036) (lf 1597579)) (node (lf 1237135) (lf 107214464090164) (lf 1237135) (lf 1237135)) (node (lf 98530627489893313900199942) (lf 9150485880549023481910) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755017) (lf 107759388057668) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5033385995) (lf 3227973) (lf 1044943972181000228) (lf 5033385995)) (node (lf 1053944579064422562) (lf 1135043458626453624) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 59929625468997) (lf 1135020364117311566) (lf 59929625468997) (lf 59929625468997)) (node (lf 1657395039200706664) (lf 103363220111368) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 14161207443) (lf 3244397) (lf 103366039142450) (lf 14161207443)) (node (lf 31339638464533) (lf 9297969744653746339864) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426781003847) (lf 122609103093772) (lf 65426781003847) (lf 65426781003847)) (node (lf 2039929) (lf 1098959680723648524) (lf 2039929) (lf 2039929))) (node (node (lf 88520954912905) (lf 1116982327450206224) (lf 127555966173288) (lf 88520954912905)) (node (lf 1531963) (lf 927827291588378652) (lf 1531963) (lf 1531963)) (node (lf 1585337444088922204) (lf 134148203995172) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1007711) (lf 108858899480588) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13221568645) (lf 3522847) (lf 91266713174052) (lf 13221568645)) (node (lf 794657) (lf 107214866743354) (lf 794657) (lf 794657)) (node (lf 1477220814650114056) (lf 927843784262795322) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 9150666052579048063176) (lf 111063493083210) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 81000833945388945089052676) (lf 3391821) (lf 1099005860212703268) (lf 81000833945388945089052676)) (node (lf 1360112928808026126) (lf 810727104206766096) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 12322920488879339913230) (lf 12818571276) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880275) (lf 765686710691774472) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182836931262867980292) (lf 3375481) (lf 891816092660973624) (lf 10182836931262867980292)) (node (lf 846777897163571348) (lf 9150485864056349065240) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1761433) (lf 122605478903828) (lf 1761433) (lf 1761433)) (node (lf 141303956283577) (lf 103365233393676) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10537361555) (lf 89620398997528) (lf 909835983628353606) (lf 10537361555)) (node (lf 7010609527555859234970) (lf 9297969756748374245422) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925349) (lf 801734198536060970) (lf 1925349) (lf 1925349)) (node (lf 2023615) (lf 747678904554389524) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13355786375) (lf 3359023) (lf 891810587452260388) (lf 13355786375)) (node (lf 56628540137479) (lf 112156629106755) (lf 56628540137479) (lf 56628540137479)) (node (lf 1646729) (lf 9298122893429356281928) (lf 1646729) (lf 1646729)) (node (lf 7315742797) (lf 127556167499880) (lf 7315742797) (lf 7315742797))) (node (node (lf 11745222791) (lf 3473751) (lf 891803992932794406) (lf 11745222791)) (node (lf 16107552912) (lf 963849491537641488) (lf 16107552912) (lf 16107552912)) (node (lf 16174882961) (lf 1004413776705437704) (lf 16174882961) (lf 16174882961)) (node (lf 16712114419) (lf 7305793433487435923464) (lf 16712114419) (lf 16712114419))) (node (node (lf 1677910023) (lf 3383707) (lf 8560181064089500958776) (lf 1677910023)) (node (lf 135802102669491) (lf 8855419023669752184856) (lf 135802102669491) (lf 135802102669491)) (node (lf 104575551798932480008470554) (lf 122605479493652) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599019) (lf 1098971775351734284) (lf 16980599019) (lf 16980599019))) (node (node (lf 10477894764999764770828) (lf 963877533110681628) (lf 1098993765584830546) (lf 10477894764999764770828)) (node (lf 1564847) (lf 1080959575597514798) (lf 1564847) (lf 1564847)) (node (lf 7852597349) (lf 105015306715186) (lf 7852597349) (lf 7852597349)) (node (lf 17249050865) (lf 747678909252026388) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178765) (lf 1044938477575929876) (lf 77978150488493595035746308)) (node (lf 778263) (lf 1135014320159031342) (lf 778263) (lf 778263)) (node (lf 11953940561512599404548) (lf 963869282746941492) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040927463) (lf 122609640898642) (lf 16040927463) (lf 16040927463))) (node (node (lf 13490004101) (lf 3506491) (lf 12617220132) (lf 13490004101)) (node (lf 127555698213000) (lf 1117012567442522202) (lf 127555698213000) (lf 127555698213000)) (node (lf 8634058124478226456770) (lf 1080976068271931468) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040911055) (lf 74774038544392) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812111379) (lf 3162467) (lf 891806191956049962) (lf 1812111379)) (node (lf 6863008549520194945170) (lf 7600842268271616311320) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728709) (lf 105015306240012) (lf 1728709) (lf 1728709)) (node (lf 7986896951) (lf 81366276538380) (lf 7986896951) (lf 7986896951))) (node (node (lf 31338296188949) (lf 900827137522073616) (lf 1098986073835339844) (lf 31338296188949)) (node (lf 8120639541) (lf 900805693824106524) (lf 8120639541) (lf 8120639541)) (node (lf 12839366271999406604316) (lf 115461539381284) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 140754468946164) (lf 12617220108) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 1089541) (lf 3424537) (lf 9003056024455457079316) (lf 1089541)) (node (lf 1826959) (lf 1135014320561684532) (lf 1826959) (lf 1826959)) (node (lf 118211393167559) (lf 927841585239539766) (lf 118211393167559) (lf 118211393167559)) (node (lf 108807751488355205487820872) (lf 945864779774967878) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 11476885643) (lf 3162439) (lf 111056849027108) (lf 11476885643)) (node (lf 2885984269) (lf 7379382255796850196496) (lf 2885984269) (lf 2885984269)) (node (lf 12249052438445024641036) (lf 1080981565830070358) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1974505) (lf 945830694041714696) (lf 1974505) (lf 1974505))) (node (node (lf 7748434236364146507923) (lf 3408241) (lf 882803389674061874) (lf 7748434236364146507923)) (node (lf 11363716797751741530148) (lf 7600878297068635340824) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12618104422856248573974) (lf 12818546700) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 70926621024313) (lf 101158828146700) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10805780617) (lf 878287699444989976) (lf 891820485607211076) (lf 10805780617)) (node (lf 1414197357163462682) (lf 8855419025868775440412) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 843877) (lf 1004400584578973734) (lf 843877) (lf 843877)) (node (lf 14093889000144529899614) (lf 111057922768908) (lf 14093889000144529899614) (lf 14093889000144529899614)))) (node (node (node (lf 1006706695) (lf 3260709) (lf 103365501861924) (lf 1006706695)) (node (lf 88521156264080) (lf 963880284506996808) (lf 88521156264080) (lf 88521156264080)) (node (lf 128106595147973) (lf 1135009369001033786) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742763) (lf 1044950569250971730) (lf 7315742763) (lf 7315742763))) (node (node (lf 3154255887) (lf 3440975) (lf 765703203366191142) (lf 3154255887)) (node (lf 11745452175) (lf 837748701971038224) (lf 11745452175) (lf 11745452175)) (node (lf 16040714439) (lf 122604673400840) (lf 16040714439) (lf 16040714439)) (node (lf 16309182643) (lf 846777894142672904) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537312403) (lf 3473785) (lf 103366441926712) (lf 10537312403)) (node (lf 1098981675520925844) (lf 8855355973274968883224) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1646745) (lf 1004403881905946644) (lf 1646745) (lf 1646745)) (node (lf 17249018041) (lf 945847186716147724) (lf 17249018041) (lf 17249018041))) (node (node (lf 12550627475) (lf 1116999920173121560) (lf 108858899660870) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 7600959373956556062766) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 1004411579963850794) (lf 1925351) (lf 1925351)) (node (lf 2105473) (lf 103364025417748) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355901063) (lf 3522863) (lf 1044932977064558628) (lf 13355901063)) (node (lf 10847144912192639614982) (lf 963883583041880142) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 58829174317131) (lf 9298140907827865796680) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584194637) (lf 134153237332076) (lf 7584194637) (lf 7584194637))) (node (node (lf 1187857) (lf 3391835) (lf 1044926380263669798) (lf 1187857)) (node (lf 32439150206995) (lf 1116971880478933008) (lf 32439150206995) (lf 32439150206995)) (node (lf 131955221430416) (lf 122604674056200) (lf 131955221430416) (lf 131955221430416)) (node (lf 139104933028069) (lf 882780301003620360) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5838659603) (lf 3506559) (lf 945857082992246840) (lf 5838659603)) (node (lf 135801968418983) (lf 1116976278525444120) (lf 135801968418983) (lf 135801968418983)) (node (lf 1126021967331868874) (lf 122606686879780) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16846315707) (lf 945853783786012684) (lf 16846315707) (lf 16846315707))) (node (node (lf 10478164982626875768844) (lf 89620667432988) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 21475885088) (lf 7527091336166825705524) (lf 21475885088) (lf 21475885088)) (node (lf 7315693637) (lf 105015978426424) (lf 7315693637) (lf 7315693637)) (node (lf 3187075) (lf 765693307761541140) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 3375377) (lf 882786898073387028) (lf 1335429)) (node (lf 1319063) (lf 918833290969448500) (lf 1319063) (lf 1319063)) (node (lf 13758931077) (lf 1080962874132398132) (lf 13758931077) (lf 13758931077)) (node (lf 16040911047) (lf 14966816876) (lf 16040911047) (lf 16040911047))) (node (node (lf 7379382255801213173892) (lf 3408193) (lf 891820483057057828) (lf 7379382255801213173892)) (node (lf 7181131819) (lf 131954482479200) (lf 7181131819) (lf 7181131819)) (node (lf 8634058124478159274122) (lf 9298239989218691383372) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 6789068426640514777096) (lf 1974385) (lf 1974385))) (node (node (lf 5570224147) (lf 3309923) (lf 1098971775352274986) (lf 5570224147)) (node (lf 8929061901273685835922) (lf 6715425574329711493144) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14161584277) (lf 12819333132) (lf 14161584277) (lf 14161584277)) (node (lf 16712130775) (lf 828743699054886924) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330428900450345598996) (lf 963859940119330832) (lf 111063291625546) (lf 10330428900450345598996)) (node (lf 101717107974297) (lf 7600977378459460927516) (lf 101717107974297) (lf 101717107974297)) (node (lf 794719) (lf 6376095780) (lf 794719) (lf 794719)) (node (lf 139105000128700) (lf 891820483057057804) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 4630585349) (lf 3391773) (lf 828753594659684388) (lf 4630585349)) (node (lf 2214830097) (lf 100066497658934) (lf 2214830097) (lf 2214830097)) (node (lf 8486430125394151096454) (lf 1080963973644025910) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196226605860044872) (lf 1044943972181205062) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1140957195) (lf 3424585) (lf 115454895603748) (lf 1140957195)) (node (lf 164929563033612) (lf 702640713149677584) (lf 164929563033612) (lf 164929563033612)) (node (lf 13758980293) (lf 1117012562409160794) (lf 13758980293) (lf 13758980293)) (node (lf 7852679219) (lf 1098953083654012936) (lf 7852679219) (lf 7852679219))) (node (node (lf 29139004465171) (lf 3506545) (lf 945853784457363506) (lf 29139004465171)) (node (lf 101716973740181) (lf 9150404799263056248856) (lf 101716973740181) (lf 101716973740181)) (node (lf 16577650887) (lf 127558314950668) (lf 16577650887) (lf 16577650887)) (node (lf 13872496543863466164280) (lf 111055640756236) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1269787) (lf 918823944382414872) (lf 9002920942854914785348) (lf 1269787)) (node (lf 138001394393267) (lf 1116978477548699676) (lf 138001394393267) (lf 138001394393267)) (node (lf 942183) (lf 1004413778718703654) (lf 942183) (lf 942183)) (node (lf 2105567) (lf 115455969345548) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2617368583) (lf 3211559) (lf 945849385739436068) (lf 2617368583)) (node (lf 352291) (lf 1080973872671359048) (lf 352291) (lf 352291)) (node (lf 13490512009) (lf 8855355999663247949896) (lf 13490512009) (lf 13490512009)) (node (lf 16040943819) (lf 1099000918718709842) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154239495) (lf 3162451) (lf 7231952430489609371686) (lf 3154239495)) (node (lf 16040452239) (lf 9150485859658302554128) (lf 16040452239) (lf 16040452239)) (node (lf 16174932173) (lf 1004393985495842824) (lf 16174932173) (lf 16174932173)) (node (lf 68727597867061) (lf 8560117987306438590472) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10268876933) (lf 3219847) (lf 7748515317645549535288) (lf 10268876933)) (node (lf 31339772698647) (lf 927825092565123096) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 1004411578487455764) (lf 1794139) (lf 1794139)) (node (lf 8389615723) (lf 801734195516096524) (lf 8389615723) (lf 8389615723))) (node (node (lf 14698373275) (lf 878300893853155356) (lf 945866979670638666) (lf 14698373275)) (node (lf 139100905971869) (lf 9298059828740921819182) (lf 139100905971869) (lf 139100905971869)) (node (lf 1990891) (lf 1099000916034355242) (lf 1990891) (lf 1990891)) (node (lf 1056893) (lf 945837291111481364) (lf 1056893) (lf 1056893)))) (node (node (node (lf 13745036271623) (lf 3309875) (lf 882806686598234148) (lf 13745036271623)) (node (lf 12282290311) (lf 113256140750915) (lf 12282290311) (lf 12282290311)) (node (lf 99739700883462732043010058) (lf 9150666034429723279432) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211051) (lf 74769206706184) (lf 7584211051) (lf 7584211051))) (node (node (lf 10035172900632860393480) (lf 3178845) (lf 801734199408476202) (lf 10035172900632860393480)) (node (lf 92484965266054652776169490) (lf 6420169582758764707864) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 50033618214931) (lf 1099000913752653832) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905641205941) (lf 891787499184635912) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12282175639) (lf 10939531331) (lf 1044936275599786040) (lf 12282175639)) (node (lf 9076653869361651925158) (lf 9298275989428408090648) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 122607492284452) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 1098976173398310924) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 87971467575444) (lf 1116999920441557020) (lf 87971467575444) (lf 87971467575444)) (node (lf 581699) (lf 9150404814656219037748) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 1004411580903374904) (lf 6778560549) (lf 6778560549)) (node (lf 3260675) (lf 7231925398996240449556) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1335431) (lf 3490065) (lf 9002902902068126203924) (lf 1335431)) (node (lf 1269911) (lf 981883685752750132) (lf 1269911) (lf 1269911)) (node (lf 56630687948871) (lf 9150422830154240180278) (lf 56630687948871) (lf 56630687948871)) (node (lf 15503777959) (lf 1004418178778546244) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885787659) (lf 3522881) (lf 1044942872669356068) (lf 2885787659)) (node (lf 102816082649227) (lf 138551552344160) (lf 102816082649227) (lf 102816082649227)) (node (lf 42336231399437) (lf 9150566958536455831630) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577380161132323242088) (lf 747672307484622856) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10134659219) (lf 3260777) (lf 828760194145517618) (lf 10134659219)) (node (lf 64325255864371) (lf 8043591147639215128600) (lf 64325255864371) (lf 64325255864371)) (node (lf 2007189) (lf 122608700391436) (lf 2007189) (lf 2007189)) (node (lf 16577781975) (lf 945837291111350284) (lf 16577781975) (lf 16577781975))) (node (node (lf 84122774184073) (lf 79171279937552) (lf 115461338267730) (lf 84122774184073)) (node (lf 12416622745) (lf 8855355975473992138780) (lf 12416622745) (lf 12416622745)) (node (lf 1827035) (lf 12818677796) (lf 1827035) (lf 1827035)) (node (lf 1056879) (lf 107759387836428) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2483200005) (lf 3408159) (lf 909818389160312868) (lf 2483200005)) (node (lf 270361) (lf 1135014320695902262) (lf 270361) (lf 270361)) (node (lf 57729259987013) (lf 9298276005921082507318) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712016101) (lf 945866978798223434) (lf 16712016101) (lf 16712016101))) (node (node (lf 42333143965709) (lf 3244363) (lf 127550328897572) (lf 42333143965709)) (node (lf 1433647) (lf 783705506442493968) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 1117024657037197408) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577896691) (lf 6789167505832317108232) (lf 16577896691) (lf 16577896691))) (node (node (lf 83417800140907063963435012) (lf 3277173) (lf 1044932977333436466) (lf 83417800140907063963435012)) (node (lf 134702322573461) (lf 7527172385566955733016) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116066455) (lf 134153237331980) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775554745) (lf 7248052236) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3959644179) (lf 963859940656201752) (lf 1044942872938086468) (lf 3959644179)) (node (lf 102816351084699) (lf 9298275991627431346204) (lf 102816351084699) (lf 102816351084699)) (node (lf 876579) (lf 1044957720237375526) (lf 876579) (lf 876579)) (node (lf 2056415) (lf 134148203970572) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4765048839) (lf 3162411) (lf 1098971775351734308) (lf 4765048839)) (node (lf 1466531) (lf 981896874993221667) (lf 1466531) (lf 1466531)) (node (lf 15638012101) (lf 927851480844189768) (lf 15638012101) (lf 15638012101)) (node (lf 15772246187) (lf 7248535644) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956871) (lf 3293523) (lf 103365233967142) (lf 9731956871)) (node (lf 1433745) (lf 8855355968876922372112) (lf 1433745) (lf 1433745)) (node (lf 16174932113) (lf 122608164077576) (lf 16174932113) (lf 16174932113)) (node (lf 13724918087124272316468) (lf 891816089439748104) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12147990677) (lf 3441021) (lf 9002893914660080746552) (lf 12147990677)) (node (lf 11437512781245968695318) (lf 963853889584152600) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 67626206978123) (lf 81370236551188) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255332411) (lf 891806189405683724) (lf 8255332411) (lf 8255332411))) (node (node (lf 51129237069845) (lf 900827138327379996) (lf 1098989367538319434) (lf 51129237069845)) (node (lf 138551150198940) (lf 9150503890549486485550) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990819) (lf 1004411580500721714) (lf 1990819) (lf 1990819)) (node (lf 8657969249) (lf 1098959680723779604) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 9739988966106397196292) (lf 3424567) (lf 101161244229668) (lf 9739988966106397196292)) (node (lf 1368201) (lf 981902379597906006) (lf 1368201) (lf 1368201)) (node (lf 120410416455883) (lf 927853679867445324) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449960527) (lf 828737101985054728) (lf 7449960527) (lf 7449960527))) (node (node (lf 1224996691971768328) (lf 3318163) (lf 828755797172748330) (lf 1224996691971768328)) (node (lf 92487031319406406267060242) (lf 7895909108658213191704) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 12470404365078690807826) (lf 12818087948) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16980549813) (lf 945830694713180168) (lf 16980549813) (lf 16980549813))) (node (node (lf 12282159239) (lf 878287698908119056) (lf 9003056044246666379320) (lf 12282159239)) (node (lf 1515577) (lf 7527082315773431414812) (lf 1515577) (lf 1515577)) (node (lf 68725718605901) (lf 14966816804) (lf 68725718605901) (lf 68725718605901)) (node (lf 70926889558125) (lf 909828284765110284) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 103364831715476) (lf 878301994572759086) (lf 103364831715476) (lf 103364831715476)) (node (lf 1630403) (lf 900818887963639860) (lf 1630403) (lf 1630403)) (node (lf 134155989721284) (lf 122607895281720) (lf 134155989721284) (lf 134155989721284)) (node (lf 3326211) (lf 846777894947979284) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 155655) (lf 3260681) (lf 909830488754569236) (lf 155655)) (node (lf 221207) (lf 95668451147822) (lf 221207) (lf 221207)) (node (lf 11953832472922519257092) (lf 9298077846437966217268) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7047274535) (lf 107764958855236) (lf 7047274535) (lf 7047274535))) (node (node (lf 10268778631) (lf 3391803) (lf 108864268189732) (lf 10268778631)) (node (lf 1908921) (lf 119857706958938) (lf 1908921) (lf 1908921)) (node (lf 129206375243915) (lf 8855419052257054507084) (lf 129206375243915) (lf 129206375243915)) (node (lf 16175194319) (lf 945830694041518088) (lf 16175194319) (lf 16175194319))) (node (node (lf 1319057) (lf 3490145) (lf 8560172049193664806954) (lf 1319057)) (node (lf 133603213615283) (lf 6641611576436974796824) (lf 133603213615283) (lf 133603213615283)) (node (lf 16309248211) (lf 105014769303564) (lf 16309248211) (lf 16309248211)) (node (lf 8121147495) (lf 1044909887589253128) (lf 8121147495) (lf 8121147495))) (node (node (lf 13745439023113) (lf 878301992559493136) (lf 107764756742212) (lf 13745439023113)) (node (lf 8120639543) (lf 9150404801462079504412) (lf 8120639543) (lf 8120639543)) (node (lf 68725987057693) (lf 122608834625572) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020102025499227553884) (lf 1098979471933243404) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 1335443) (lf 3293461) (lf 81371108966420) (lf 1335443)) (node (lf 1564823) (lf 1080962877555081268) (lf 1564823) (lf 1564823)) (node (lf 98531217785703672605851654) (lf 9298059833138968330294) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642341) (lf 122608700719172) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5033517067) (lf 3260741) (lf 108858899480612) (lf 5033517067)) (node (lf 1053937981793255562) (lf 5756068777307456864272) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132458639373) (lf 981902372954128470) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194345) (lf 882780298319003656) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013756563) (lf 3211631) (lf 1044938479589195826) (lf 12013756563)) (node (lf 64325255864357) (lf 6863008534118911098904) (lf 64325255864357) (lf 64325255864357)) (node (lf 47834326425623) (lf 115461539381260) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440393833) (lf 91262015537164) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10805780629) (lf 1134996725959720976) (lf 134153036005484) (lf 10805780629)) (node (lf 32439015923739) (lf 8043744272225569259548) (lf 32439015923739) (lf 32439015923739)) (node (lf 12987084341976450695200) (lf 134155384815652) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 974959) (lf 945866977925742604) (lf 974959) (lf 974959)))) (node (node (node (lf 13221666949) (lf 3178789) (lf 1098969576328445988) (lf 13221666949)) (node (lf 10805813401) (lf 1080971125435793466) (lf 10805813401) (lf 10805813401)) (node (lf 1477237857281671176) (lf 9150566947541339553850) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1925227) (lf 122609103372362) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 3490125) (lf 134148204101668) (lf 1171471)) (node (lf 1360147563759878158) (lf 819734303461523472) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 13893198023) (lf 108864469721158) (lf 13893198023) (lf 13893198023)) (node (lf 16577880243) (lf 6789203534629336137736) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182836931263069331460) (lf 3408249) (lf 945859288189517880) (lf 10182836931263069331460)) (node (lf 1098981675520925874) (lf 9298059816646293913624) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16711868617) (lf 1004393986301149204) (lf 16711868617) (lf 16711868617)) (node (lf 16712114409) (lf 882796790993436684) (lf 16712114409) (lf 16712114409))) (node (node (lf 10537361547) (lf 83569326710808) (lf 945864779573641286) (lf 10537361547)) (node (lf 9224227824150620029098) (lf 819750796135940142) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990885) (lf 828755796300333098) (lf 1990885) (lf 1990885)) (node (lf 1958111) (lf 765693303332306964) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11208351879) (lf 3408175) (lf 909824986230177828) (lf 11208351879)) (node (lf 10846928735012479320070) (lf 112163273048140) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15638012041) (lf 981894676372734024) (lf 15638012041) (lf 15638012041)) (node (lf 7584194661) (lf 127550597431391) (lf 7584194661) (lf 7584194661))) (node (node (lf 13892706439) (lf 3490135) (lf 909818391442309158) (lf 13892706439)) (node (lf 1466419) (lf 981863890047156240) (lf 1466419) (lf 1466419)) (node (lf 131955221430472) (lf 945830694914506760) (lf 131955221430472) (lf 131955221430472)) (node (lf 136905641320629) (lf 7453367386077380771848) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3691192343) (lf 3408255) (lf 9002902921859335503928) (lf 3691192343)) (node (lf 101717107859607) (lf 9150566928849641881624) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 1098983322371915796) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599003) (lf 828760191729549324) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127537679366701088780) (lf 981874339434151964) (lf 127550597431388) (lf 85837127537679366701088780)) (node (lf 21475295264) (lf 1116988373153349678) (lf 21475295264) (lf 21475295264)) (node (lf 7047258181) (lf 122607492759602) (lf 7047258181) (lf 7047258181)) (node (lf 17249018097) (lf 6567806583544469602324) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1106053) (lf 3244301) (lf 103364026007572) (lf 1106053)) (node (lf 778255) (lf 878301994975412276) (lf 778255) (lf 778255)) (node (lf 13758963909) (lf 8855401024664405458996) (lf 13758963909) (lf 13758963909)) (node (lf 16577798375) (lf 12819333212) (lf 16577798375) (lf 16577798375))) (node (node (lf 10268844169) (lf 3522875) (lf 127555966140452) (lf 10268844169)) (node (lf 1400875) (lf 1135026963804553306) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 1117004865827766348) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911023) (lf 1098953083653816328) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422724115) (lf 3195235) (lf 93465736871978) (lf 3422724115)) (node (lf 8929061901273753084066) (lf 783709904489005080) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 2007251) (lf 122607492284428) (lf 2007251) (lf 2007251)) (node (lf 7986667575) (lf 747678904554258444) (lf 7986667575) (lf 7986667575))) (node (node (lf 31337759285257) (lf 918823943845543952) (lf 108864268369990) (lf 31337759285257)) (node (lf 66524279119897) (lf 8855337961075482624028) (lf 66524279119897) (lf 66524279119897)) (node (lf 12839492372788972978204) (lf 115455096930340) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1153060609606975676) (lf 127555966140428) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 872488965) (lf 3490073) (lf 1098959680724369428) (lf 872488965)) (node (lf 8191210140627507527822) (lf 900827140072210486) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023109831) (lf 9150512902146787754038) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860044900) (lf 1004418178912763974) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13624369291) (lf 3260743) (lf 1044946171204288548) (lf 13624369291)) (node (lf 7315218469) (lf 8043465042451602014224) (lf 7315218469) (lf 7315218469)) (node (lf 12249124496039062568972) (lf 1117010363385905238) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2105585) (lf 74772964999176) (lf 2105585) (lf 2105585))) (node (node (lf 1220629) (lf 3441009) (lf 882803390747803698) (lf 1220629)) (node (lf 11363716797751741530132) (lf 8043600154838469885976) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 103367511432038389123694614) (lf 6376095756) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13872528070710259515496) (lf 12616761356) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12416458905) (lf 878300893584719896) (lf 9002902928456405270596) (lf 12416458905)) (node (lf 1414197357163397146) (lf 9150566931048665137180) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 942181) (lf 1004403883113906214) (lf 942181) (lf 942181)) (node (lf 2105595) (lf 1098989367538040844) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1543577607) (lf 3309861) (lf 882798990016725028) (lf 1543577607)) (node (lf 1335331) (lf 981894683016511560) (lf 1335331) (lf 1335331)) (node (lf 110514274869385) (lf 7896125307828606435400) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960523) (lf 115461539594322) (lf 7449960523) (lf 7449960523))) (node (node (lf 5301739535) (lf 3457359) (lf 6789203551122010554406) (lf 5301739535)) (node (lf 16040452267) (lf 7527172381168909221904) (lf 16040452267) (lf 16040452267)) (node (lf 13893165199) (lf 1004384089891045384) (lf 13893165199) (lf 13893165199)) (node (lf 9224480056519836713138) (lf 7231952413996934955016) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516339658901) (lf 3506553) (lf 1098981675520393272) (lf 99516339658901)) (node (lf 1499191) (lf 9150503878454858579992) (lf 1499191) (lf 1499191)) (node (lf 2039961) (lf 105015978131476) (lf 2039961) (lf 2039961)) (node (lf 16712016057) (lf 1044926379994693644) (lf 16712016057) (lf 16712016057))) (node (node (lf 14698111123) (lf 1135014318682636312) (lf 1044943972449714246) (lf 14698111123)) (node (lf 103916399665309) (lf 8043681231726390607918) (lf 103916399665309) (lf 103916399665309)) (node (lf 1990887) (lf 1004418177033715754) (lf 1990887) (lf 1990887)) (node (lf 8658067577) (lf 882786895388770324) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13356032135) (lf 3162419) (lf 97863783039012) (lf 13356032135)) (node (lf 12282355879) (lf 981897981551394894) (lf 12282355879) (lf 12282355879)) (node (lf 58829979623499) (lf 1080973869248675912) (lf 58829979623499) (lf 58829979623499)) (node (lf 8389501005) (lf 134148204101727) (lf 8389501005) (lf 8389501005))) (node (node (lf 9346855575561) (lf 3440987) (lf 1098969576329019430) (lf 9346855575561)) (node (lf 32439284424723) (lf 1134986279256850448) (lf 32439284424723) (lf 32439284424723)) (node (lf 131955221397648) (lf 1044909887320743944) (lf 131955221397648) (lf 131955221397648)) (node (lf 16980582645) (lf 9002893888271801679880) (lf 16980582645) (lf 16980582645))) (node (node (lf 5838921751) (lf 3539327) (lf 8560235107285029503032) (lf 5838921751)) (node (lf 135801968418967) (lf 1134990677303361560) (lf 135801968418967) (lf 135801968418967)) (node (lf 999919527894007962) (lf 105014769303588) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16846250203) (lf 97862709297164) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914386186389) (lf 85768349966364) (lf 103914386186389) (lf 103914386186389)) (node (lf 175930450837536) (lf 7896026217641687826484) (lf 175930450837536) (lf 175930450837536)) (node (lf 7315693605) (lf 122608164470840) (lf 7315693605) (lf 7315693605)) (node (lf 3195139) (lf 9002776801278559600660) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597573) (lf 3408145) (lf 9002893894868871446548) (lf 1597573)) (node (lf 1319055) (lf 918841538447507508) (lf 1319055) (lf 1319055)) (node (lf 8412634141899923931268) (lf 1116991671688233012) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 134153237921908) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 3440961) (lf 909834881834975268) (lf 1138699)) (node (lf 32438747488267) (lf 136350381572192) (lf 32438747488267) (lf 32438747488267)) (node (lf 1679437) (lf 9298276018015710412876) (lf 1679437) (lf 1679437)) (node (lf 62129856946281) (lf 846758102933078024) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3422773267) (lf 3342691) (lf 846777896961245234) (lf 3422773267)) (node (lf 1482805) (lf 7379508360984463310872) (lf 1482805) (lf 1482805)) (node (lf 16443400341) (lf 14966816780) (lf 16443400341) (lf 16443400341)) (node (lf 16712130743) (lf 103364025286668) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330428896601853558792) (lf 963877532305375248) (lf 1044946176841678922) (lf 10330428896601853558792)) (node (lf 136901614297269) (lf 7896125283639350624284) (lf 136901614297269) (lf 136901614297269)) (node (lf 778331) (lf 14966030372) (lf 778331) (lf 778331)) (node (lf 140754468896956) (lf 909834881834975244) (lf 140754468896956) (lf 140754468896956)))) (node (node (node (lf 1409392645) (lf 3490077) (lf 103365233393700) (lf 1409392645)) (node (lf 270365) (lf 107214598307894) (lf 270365) (lf 270365)) (node (lf 8486466154191170060422) (lf 1116992771199860790) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196226605860028488) (lf 108864469827654) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 42333143932939) (lf 3539273) (lf 1044950569250865188) (lf 42333143932939)) (node (lf 1351139264657915916) (lf 9150287701274697891856) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 13758972100) (lf 1135026961187078234) (lf 13758972100) (lf 13758972100)) (node (lf 8255332435) (lf 7231871349203642138632) (lf 8255332435) (lf 8255332435))) (node (node (lf 15944596496389) (lf 3539313) (lf 945853785531105330) (lf 15944596496389)) (node (lf 134702591025331) (lf 9297978751853001097240) (lf 134702591025331) (lf 134702591025331)) (node (lf 14430036119) (lf 12818677772) (lf 14430036119) (lf 14430036119)) (node (lf 13872528070710259417144) (lf 115454224138252) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1946378251) (lf 918841536568459288) (lf 1044942872669552708) (lf 1946378251)) (node (lf 103916399583387) (lf 1134992876326617116) (lf 103916399583387) (lf 103916399583387)) (node (lf 843843) (lf 945847187588923430) (lf 843843) (lf 843843)) (node (lf 2105535) (lf 1098993765584617484) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4764852231) (lf 3260711) (lf 93464662720548) (lf 4764852231)) (node (lf 417827) (lf 1080973874818842696) (lf 417827) (lf 417827)) (node (lf 15638012103) (lf 9150503904843137646664) (lf 15638012103) (lf 15638012103)) (node (lf 16040943787) (lf 127556167467100) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301723143) (lf 3195219) (lf 828753598149492774) (lf 5301723143)) (node (lf 96218744414351) (lf 9298059812248247402512) (lf 96218744414351) (lf 96218744414351)) (node (lf 13893214353) (lf 1004396184519131144) (lf 13893214353) (lf 13893214353)) (node (lf 13724936103172250681444) (lf 828737105475076104) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12147957909) (lf 3375485) (lf 882806688208945208) (lf 12147957909)) (node (lf 30239992635415) (lf 9150512885654113337368) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398278219) (lf 1004413777510744084) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615707) (lf 828755793682972684) (lf 8389615707) (lf 8389615707))) (node (node (lf 8043618171440365453450) (lf 878301993364799516) (lf 1044946171204436042) (lf 8043618171440365453450)) (node (lf 103916332548252) (lf 7600977388355065577518) (lf 103916332548252) (lf 103916332548252)) (node (lf 1925315) (lf 1004403883919212594) (lf 1925315) (lf 1925315)) (node (lf 8658034801) (lf 81370034765844) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 40133315338247) (lf 3326259) (lf 891813885987192868) (lf 40133315338247)) (node (lf 15503646887) (lf 113262784675918) (lf 15503646887) (lf 15503646887)) (node (lf 99740291179273090748661770) (lf 9298239987019668127816) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211047) (lf 747672307484426248) (lf 7584211047) (lf 7584211047))) (node (node (lf 1224988445433233416) (lf 3244381) (lf 9002812842170206535722) (lf 1224988445433233416)) (node (lf 92487031319406406334308386) (lf 6641530511643681980440) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 63227757748243) (lf 105013292728332) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712114357) (lf 891787500258377736) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429659287) (lf 734170311808974864) (lf 101162318266424) (lf 14429659287)) (node (lf 9076653869361651925142) (lf 7379481341585722294300) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555817037) (lf 105015708942372) (lf 53332555817037) (lf 53332555817037)) (node (lf 2072701) (lf 103366441500684) (lf 2072701) (lf 2072701))) (node (node (lf 846764701413228692) (lf 1134996726765027356) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 614467) (lf 837768493180338228) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 1004413779926663224) (lf 16443580645) (lf 16443580645)) (node (lf 3285391) (lf 7305712375291212873748) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597575) (lf 3522833) (lf 909808495837659156) (lf 1597575)) (node (lf 1269903) (lf 981891933230809140) (lf 1269903) (lf 1269903)) (node (lf 47834057990151) (lf 7527172402059630149686) (lf 47834057990151) (lf 47834057990151)) (node (lf 9076870068535266164902) (lf 122608700588100) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033271307) (lf 3547567) (lf 107759387836452) (lf 5033271307)) (node (lf 129205167055019) (lf 1117024662070427760) (lf 129205167055019) (lf 129205167055019)) (node (lf 59929625469003) (lf 9298140911126400680014) (lf 59929625469003) (lf 59929625469003)) (node (lf 1657386792662171752) (lf 765686706262540296) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10403094675) (lf 3309929) (lf 828760195219259442) (lf 10403094675)) (node (lf 29140480991253) (lf 810731502253277208) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443285653) (lf 108864469516300) (lf 16443285653) (lf 16443285653)) (node (lf 16577781943) (lf 81370034634764) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893333) (lf 89619862126608) (lf 127555966140508) (lf 10268893333)) (node (lf 16711622837) (lf 9150503880653881835548) (lf 16711622837) (lf 16711622837)) (node (lf 1827031) (lf 7248535588) (lf 1827031) (lf 1827031)) (node (lf 1056863) (lf 1098986069003108364) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4630683653) (lf 3440927) (lf 945847186716147748) (lf 4630683653)) (node (lf 6509830169) (lf 900827140340645946) (lf 6509830169) (lf 6509830169)) (node (lf 40136939708425) (lf 7527172404258653405242) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712081641) (lf 1004418179181199434) (lf 16712081641) (lf 16712081641))) (node (node (lf 5167521805) (lf 3260747) (lf 7248511012) (lf 5167521805)) (node (lf 25841409253391) (lf 6715425569931664982032) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322920488879339946054) (lf 1135039055815114848) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16846332147) (lf 7231889363602151653384) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182728842672787832836) (lf 3309941) (lf 9003056040948131495986) (lf 10182728842672787832836)) (node (lf 103916265447573) (lf 7600959361861928157208) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798001593970114710) (lf 134148203995148) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130793) (lf 134148203511820) (lf 16712130793) (lf 16712130793))) (node (node (lf 6107127827) (lf 963877532842246168) (lf 9003056050843736145988) (lf 6107127827)) (node (lf 138001260109995) (lf 7379508373079091216430) (lf 138001260109995) (lf 138001260109995)) (node (lf 942115) (lf 105014501408806) (lf 942115) (lf 942115)) (node (lf 2056383) (lf 127550597431308) (lf 2056383) (lf 2056383)))) (node (node (node (lf 9597689991) (lf 3375405) (lf 828760191729549348) (lf 9597689991)) (node (lf 6778429477) (lf 981896882039767116) (lf 6778429477) (lf 6778429477)) (node (lf 13490495625) (lf 9150512912042392404040) (lf 13490495625) (lf 13490495625)) (node (lf 1126030764498567338) (lf 14966161500) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 13892722831) (lf 3342675) (lf 7453367402570055188518) (lf 13892722831)) (node (lf 1974447) (lf 9150503874056812068880) (lf 1974447) (lf 1974447)) (node (lf 16174915785) (lf 882810539452432392) (lf 16174915785) (lf 16174915785)) (node (lf 13724936101522781798452) (lf 103363220570120) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 6641530511650192507012) (lf 3473789) (lf 7453376419664914595896) (lf 6641530511650192507012)) (node (lf 11437512781245968597014) (lf 9150548914451132366872) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 51133398212635) (lf 122605479362580) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255266907) (lf 93464662720524) (lf 8255266907) (lf 8255266907))) (node (node (lf 51129505521685) (lf 918823944650850332) (lf 1044950569250947154) (lf 51129505521685)) (node (lf 138551150149788) (lf 927837187193028654) (lf 138551150149788) (lf 138551150149788)) (node (lf 8929278100447367282850) (lf 1004413779524010034) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056881) (lf 6789149498030877360148) (lf 1056881) (lf 1056881)))) (node (node (node (lf 9740205138888510980100) (lf 3473719) (lf 1044936275599491108) (lf 9740205138888510980100)) (node (lf 1908903) (lf 117658683703382) (lf 1908903) (lf 1908903)) (node (lf 129206509478091) (lf 8855365009061525962828) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449731119) (lf 103363219914760) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956873) (lf 3375457) (lf 882808892466692138) (lf 9731956873)) (node (lf 102816619602099) (lf 8043483061248158040088) (lf 102816619602099) (lf 102816619602099)) (node (lf 12470512451469747699730) (lf 6375637004) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16443547829) (lf 945830695786921992) (lf 16443547829) (lf 16443547829))) (node (node (lf 14429642887) (lf 878297594512916496) (lf 1098979471933669432) (lf 14429642887)) (node (lf 3825655861) (lf 8043591149838238384156) (lf 3825655861) (lf 3825655861)) (node (lf 51133398229021) (lf 107764957872164) (lf 51133398229021) (lf 51133398229021)) (node (lf 70926889558109) (lf 945857082320945164) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 270363) (lf 900827139535339566) (lf 270363) (lf 270363)) (node (lf 1663171) (lf 9298059832039456702516) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 105015709368376) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 7231952420594004721684) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155659) (lf 3293449) (lf 945859285773598740) (lf 155659)) (node (lf 221199) (lf 107214061436974) (lf 221199) (lf 221199)) (node (lf 97926681079912863791333380) (lf 927840485727911988) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 122608701374532) (lf 7449927719) (lf 7449927719))) (node (node (lf 13490004103) (lf 3440955) (lf 111063291478052) (lf 13490004103)) (node (lf 1908873) (lf 119859854442586) (lf 1908873) (lf 1908873)) (node (lf 129207314800843) (lf 9150566957436944203852) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 74772964802568) (lf 16040943823) (lf 16040943823))) (node (node (lf 1204243) (lf 3514795) (lf 882798992701292586) (lf 1204243)) (node (lf 102816619585683) (lf 6715398552731947221016) (lf 102816619585683) (lf 102816619585683)) (node (lf 14698569875) (lf 93464864047116) (lf 14698569875) (lf 14698569875)) (node (lf 8121147479) (lf 9003056017858387312648) (lf 8121147479) (lf 8121147479))) (node (node (lf 31337759301641) (lf 837759150552727568) (lf 1044942878306795588) (lf 31337759301641)) (node (lf 66524279136281) (lf 7527172387765978988572) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718491165) (lf 111063492804644) (lf 68725718491165) (lf 68725718491165)) (node (lf 139105067245757) (lf 107764756545548) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1597587) (lf 3326229) (lf 1098959680724238356) (lf 1597587)) (node (lf 1826967) (lf 1080971125033140276) (lf 1826967) (lf 1826967)) (node (lf 98531217821732469624815622) (lf 918834385984782390) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738633) (lf 1099000917779185732) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11476787339) (lf 3293509) (lf 1098987168514752548) (lf 11476787339)) (node (lf 1053944578863022218) (lf 6641512492847125954576) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928551661581) (lf 9150566962934502342742) (lf 59928551661581) (lf 59928551661581)) (node (lf 1974511) (lf 891787497707962376) (lf 1974511) (lf 1974511))) (node (node (lf 14161240211) (lf 3285391) (lf 103366039273522) (lf 14161240211)) (node (lf 64325255864341) (lf 7379517368183718068248) (lf 64325255864341) (lf 64325255864341)) (node (lf 12618104422856248672326) (lf 115455096930316) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 70926621122665) (lf 93461307228172) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10268876937) (lf 1135014318145765392) (lf 7453376426261984362564) (lf 10268876937)) (node (lf 67623924949035) (lf 963856088607408156) (lf 67623924949035) (lf 67623924949035)) (node (lf 12987084341976450695200) (lf 765703202493775910) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 974943) (lf 111056849027084) (lf 974943) (lf 974943)))) (node (node (node (lf 107762072748165) (lf 3195173) (lf 801734195516096548) (lf 107762072748165)) (node (lf 10805813393) (lf 1135009371618508858) (lf 10805813393) (lf 10805813393)) (node (lf 13490512069) (lf 1080966172667281466) (lf 13490512069) (lf 13490512069)) (node (lf 7449976939) (lf 1099000918181838922) (lf 7449976939) (lf 7449976939))) (node (node (lf 1140973579) (lf 3359055) (lf 6567806593440074252326) (lf 1140973579)) (node (lf 1360147563759845390) (lf 8855256889685120040976) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 16040714443) (lf 111063492976714) (lf 16040714443) (lf 16040714443)) (node (lf 16846315731) (lf 801715507710803976) (lf 16846315731) (lf 16846315731))) (node (node (lf 99516071190675) (lf 3424633) (lf 103366441795640) (lf 99516071190675)) (node (lf 1098979476296319124) (lf 8043699234030272217112) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16711868569) (lf 860285395295158292) (lf 16711868569) (lf 16711868569)) (node (lf 16712114361) (lf 891803990382395404) (lf 16712114361) (lf 16712114361))) (node (node (lf 12550643867) (lf 107212585041944) (lf 945864780647383110) (lf 12550643867)) (node (lf 9224227824150620029082) (lf 9150404811357684154414) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876163) (lf 1004403883382341674) (lf 1876163) (lf 1876163)) (node (lf 1958079) (lf 801722100888141844) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13355835527) (lf 3457327) (lf 945853783786012708) (lf 13355835527)) (node (lf 10847144912193109418018) (lf 1080976071694614604) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1663051) (lf 8855419050058031251528) (lf 1663051) (lf 1663051)) (node (lf 68727060930637) (lf 127558314983528) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892968591) (lf 3539287) (lf 945847188461338662) (lf 13892968591)) (node (lf 32439284441139) (lf 9298140877041540218896) (lf 32439284441139) (lf 32439284441139)) (node (lf 113263389507728) (lf 1004418174752014344) (lf 113263389507728) (lf 113263389507728)) (node (lf 16980549875) (lf 7748515291257270468616) (lf 16980549875) (lf 16980549875))) (node (node (lf 5838675991) (lf 3441023) (lf 909828287046959160) (lf 5838675991)) (node (lf 135802102669463) (lf 9298140881439586730008) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608357357895706) (lf 1099000914557960212) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980598971) (lf 103366038798348) (lf 16980598971) (lf 16980598971))) (node (node (lf 10478164982626875818004) (lf 981891931620196380) (lf 134148204101724) (lf 10478164982626875818004)) (node (lf 21475885112) (lf 1135002771931267118) (lf 21475885112) (lf 21475885112)) (node (lf 7047258149) (lf 1098983324385181746) (lf 7047258149) (lf 7047258149)) (node (lf 141304157634800) (lf 7231889370199221420052) (lf 141304157634800) (lf 141304157634800))))) (node (node (node (node (lf 1138821) (lf 3293453) (lf 1098981673104474132) (lf 1138821)) (node (lf 10551960966120767406094) (lf 837768497676632116) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 13490495621) (lf 981883681256456244) (lf 13490495621) (lf 13490495621)) (node (lf 15638257863) (lf 127556168155240) (lf 15638257863) (lf 15638257863))) (node (node (lf 13490069641) (lf 3350935) (lf 12617351204) (lf 13490069641)) (node (lf 3959808043) (lf 1135026965952036954) (lf 3959808043) (lf 3959808043)) (node (lf 8634004080183119200394) (lf 1135019264605683788) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040714415) (lf 666607514057605128) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570207763) (lf 3228003) (lf 1098971775352143914) (lf 5570207763)) (node (lf 8929043885775664726162) (lf 9150368770466037219352) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728661) (lf 105015708942348) (lf 1728661) (lf 1728661)) (node (lf 16712130803) (lf 765693303332175884) (lf 16712130803) (lf 16712130803))) (node (node (lf 31338296188937) (lf 927831143100301328) (lf 1044943977818423366) (lf 31338296188937)) (node (lf 8120639513) (lf 9150485866255372320796) (lf 8120639513) (lf 8120639513)) (node (lf 12839492374438441746460) (lf 122609640030244) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 1153060609606975676) (lf 12617351180) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1409359877) (lf 3522841) (lf 765703198936973348) (lf 1409359877)) (node (lf 1318945) (lf 918841538581725238) (lf 1318945) (lf 1318945)) (node (lf 8486466157489772093634) (lf 963870382258569270) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282160193960349040712) (lf 108858027245638) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13624500363) (lf 3293511) (lf 111057922768932) (lf 13624500363)) (node (lf 7315218445) (lf 684626314640162832) (lf 7315218445) (lf 7315218445)) (node (lf 12249124504285601153036) (lf 1135024762163822678) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1990771) (lf 1044909887320260616) (lf 1990771) (lf 1990771))) (node (node (lf 15944596496403) (lf 3457393) (lf 9002893911361545863218) (lf 15944596496403)) (node (lf 11363716797751741415444) (lf 819738701508034584) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14430134471) (lf 14966030348) (lf 14430134471) (lf 14430134471)) (node (lf 113643749955258445950943288) (lf 107756703219724) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12416393353) (lf 878301993096364056) (lf 909834883042984004) (lf 12416393353)) (node (lf 103916399648939) (lf 9298140883638609985564) (lf 103916399648939) (lf 103916399648939)) (node (lf 827427) (lf 1004410480183771174) (lf 827427) (lf 827427)) (node (lf 2105591) (lf 115454895603724) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2617319431) (lf 3326245) (lf 891806189405683748) (lf 2617319431)) (node (lf 303139) (lf 109962102308936) (lf 303139) (lf 303139)) (node (lf 1646791) (lf 8043699260418551283784) (lf 1646791) (lf 1646791)) (node (lf 8255266891) (lf 115455969452114) (lf 8255266891) (lf 8255266891))) (node (node (lf 3154239499) (lf 3490127) (lf 801732000385220646) (lf 3154239499)) (node (lf 11745419407) (lf 7600959357463881646096) (lf 11745419407) (lf 11745419407)) (node (lf 8781650092016033906830) (lf 105012487553032) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 7305739390291907379208) (lf 2007157) (lf 2007157))) (node (node (lf 10537345173) (lf 3539321) (lf 7305793459875714990136) (lf 10537345173)) (node (lf 31339772796967) (lf 9298077831044803428376) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711753881) (lf 122608164175892) (lf 16711753881) (lf 16711753881)) (node (lf 9445854497302812360888) (lf 91266713174028) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550627467) (lf 878297595318222876) (lf 9003056051943247773766) (lf 12550627467)) (node (lf 139100906021045) (lf 900815589428756526) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892547) (lf 105014769844266) (lf 1892547) (lf 1892547)) (node (lf 8658067569) (lf 891794094777729044) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 7305658333200028598407) (lf 3195187) (lf 1098976173398310948) (lf 7305658333200028598407)) (node (lf 11745419399) (lf 113256140750883) (lf 11745419399) (lf 11745419399)) (node (lf 58829979639883) (lf 1117002666804510792) (lf 58829979639883) (lf 58829979639883)) (node (lf 110016824881924623630630988) (lf 134155384815724) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 18143082815497) (lf 3490139) (lf 6789203553321033809962) (lf 18143082815497)) (node (lf 63225878470707) (lf 9150666003643397701648) (lf 63225878470707) (lf 63225878470707)) (node (lf 131955087179920) (lf 105012488142856) (lf 131955087179920) (lf 131955087179920)) (node (lf 139104933028021) (lf 7453376393276635529224) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10268893331) (lf 89619861889040) (lf 945857084065988664) (lf 10268893331)) (node (lf 135801968320663) (lf 9150666008041444212760) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126021967331868826) (lf 122606955348004) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16846250171) (lf 1044932977064558604) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914654638229) (lf 107212853477404) (lf 103914654638229) (lf 103914654638229)) (node (lf 1597507) (lf 819754094670823476) (lf 1597507) (lf 1597507)) (node (lf 7852564549) (lf 882806688410271800) (lf 7852564549) (lf 7852564549)) (node (lf 3219847) (lf 6789203541226405904404) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 3440913) (lf 8560181044298291658772) (lf 1138823)) (node (lf 1564833) (lf 927848737702264884) (lf 1564833) (lf 1564833)) (node (lf 1630279) (lf 1135006070466150452) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 1004411581708681284) (lf 16577781959) (lf 16577781959))) (node (node (lf 1006739467) (lf 3473729) (lf 945863679390810148) (lf 1006739467)) (node (lf 58827831894059) (lf 136352529055840) (lf 58827831894059) (lf 58827831894059)) (node (lf 51132458688581) (lf 963883576398102606) (lf 51132458688581) (lf 51132458688581)) (node (lf 70926084186217) (lf 666607518889443336) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5570256915) (lf 3178857) (lf 7231952437086679138354) (lf 5570256915)) (node (lf 31339638579237) (lf 7527082313574408159256) (lf 31339638579237) (lf 31339638579237)) (node (lf 2007237) (lf 107764957872140) (lf 2007237) (lf 2007237)) (node (lf 16577880279) (lf 882786895388639244) (lf 16577880279) (lf 16577880279))) (node (node (lf 10330428900450345598984) (lf 981874338628845584) (lf 111063291756618) (lf 10330428900450345598984)) (node (lf 12416639129) (lf 8043699236229295472668) (lf 12416639129) (lf 12416639129)) (node (lf 778327) (lf 127556167467044) (lf 778327) (lf 778327)) (node (lf 1056891) (lf 107758314094604) (lf 1056891) (lf 1056891)))) (node (node (node (lf 2483134469) (lf 3522845) (lf 882796790993436708) (lf 2483134469)) (node (lf 6509830173) (lf 1080971125167358006) (lf 6509830173) (lf 6509830173)) (node (lf 8486466157489704943750) (lf 1135007169977778230) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803303) (lf 108858899685446) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1140957189) (lf 3162443) (lf 115455969345572) (lf 1140957189)) (node (lf 164933992267788) (lf 7379481334988652527632) (lf 164933992267788) (lf 164933992267788)) (node (lf 1695823) (lf 9298239996915272777818) (lf 1695823) (lf 1695823)) (node (lf 8255332403) (lf 7748380183268449107976) (lf 8255332403) (lf 8255332403))) (node (node (lf 29139004497941) (lf 3178869) (lf 97863783383090) (lf 29139004497941)) (node (lf 103915996995733) (lf 837753100017549336) (lf 103915996995733) (lf 103915996995733)) (node (lf 16577650839) (lf 7248535564) (lf 16577650839) (lf 16577650839)) (node (lf 13872528070710125199416) (lf 6174310412) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 3959660571) (lf 927848735823216664) (lf 107759388033092) (lf 3959660571)) (node (lf 138001394393259) (lf 9150666010240467468316) (lf 138001394393259) (lf 138001394393259)) (node (lf 843811) (lf 1004418176765280294) (lf 843811) (lf 843811)) (node (lf 2056439) (lf 127550328897548) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2617434119) (lf 3309863) (lf 1044928579017981988) (lf 2617434119)) (node (lf 1368227) (lf 1135017070347386952) (lf 1368227) (lf 1368227)) (node (lf 13490512009) (lf 9298077857433082495048) (lf 13490512009) (lf 13490512009)) (node (lf 16846250187) (lf 127550328922204) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301985295) (lf 3227987) (lf 9002839861568947552294) (lf 5301985295)) (node (lf 131403384971431) (lf 8043699229632225706000) (lf 131403384971431) (lf 131403384971431)) (node (lf 16174932169) (lf 1004400582565707784) (lf 16174932169) (lf 16174932169)) (node (lf 112434676557187077582389300) (lf 9002839845076273135624) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 99516339626117) (lf 3391869) (lf 8560172056890246201400) (lf 99516339626117)) (node (lf 65424633258023) (lf 9298086838244058185752) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626206978131) (lf 1004418175557320724) (lf 67626206978131) (lf 67626206978131)) (node (lf 8389615675) (lf 103365501861900) (lf 8389615675) (lf 8389615675))) (node (node (lf 1286173) (lf 837759151358033948) (lf 111057922916426) (lf 1286173)) (node (lf 138551150198964) (lf 918829987938271278) (lf 138551150198964) (lf 138551150198964)) (node (lf 1925283) (lf 105015978377266) (lf 1925283) (lf 1925283)) (node (lf 8658034785) (lf 1044916484390027284) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13745036271621) (lf 3424565) (lf 909828284765110308) (lf 13745036271621)) (node (lf 8486322024707295297670) (lf 1080977173353726030) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233316286277107722) (lf 9298276015816687157320) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584211023) (lf 765686706262343688) (lf 7584211023) (lf 7584211023))) (node (node (lf 1224996691971784716) (lf 3277149) (lf 846777896424374314) (lf 1224996691971784716)) (node (lf 92487031301390908245950482) (lf 6715317487938654404632) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 63228026183699) (lf 81370235961356) (lf 63228026183699) (lf 63228026183699)) (node (lf 16980549861) (lf 9002902895471056437256) (lf 16980549861) (lf 16980549861))) (node (node (lf 12282159251) (lf 878285499884830736) (lf 1098979471933538360) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 7600842270470639566876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057755) (lf 122607894986788) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732084845) (lf 882806686598234124) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 103364831715482) (lf 1135014318951071772) (lf 103364831715482) (lf 103364831715482)) (node (lf 680003) (lf 7527172400960118521908) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 1004418177973239864) (lf 15638241477) (lf 15638241477)) (node (lf 3293443) (lf 8560090972305744085012) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204363) (lf 3178773) (lf 945837291782946836) (lf 1204363)) (node (lf 1564827) (lf 98966986031156) (lf 1564827) (lf 1564827)) (node (lf 56630687883271) (lf 7896107283534492270646) (lf 56630687883271) (lf 56630687883271)) (node (lf 1908841) (lf 1044942878508122180) (lf 1908841) (lf 1908841))) (node (node (lf 2885804043) (lf 3178821) (lf 1098986069003108388) (lf 2885804043)) (node (lf 129205167022219) (lf 1135039060579942512) (lf 129205167022219) (lf 129205167022219)) (node (lf 51132458688525) (lf 1080977167783559246) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657395039200723052) (lf 801715503818375176) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 12013707411) (lf 3342697) (lf 9002839868166017318962) (lf 12013707411)) (node (lf 64324987412517) (lf 8855247886883911794712) (lf 64324987412517) (lf 64324987412517)) (node (lf 134154513055892) (lf 122608834625548) (lf 134154513055892) (lf 134154513055892)) (node (lf 16577650871) (lf 1044916484389896204) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893321) (lf 107212048171024) (lf 12617351260) (lf 10268893321)) (node (lf 16711622809) (lf 9298077833243826683932) (lf 16711622809) (lf 16711622809)) (node (lf 1827023) (lf 14966161444) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 108857825738764) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4630814725) (lf 3473695) (lf 91265639432228) (lf 4630814725)) (node (lf 270353) (lf 927848738104918074) (lf 270353) (lf 270353)) (node (lf 57729259986953) (lf 900822186498523194) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175145161) (lf 111057050501194) (lf 16175145161) (lf 16175145161))) (node (node (lf 1946263557) (lf 3293515) (lf 134148203970596) (lf 1946263557)) (node (lf 61026049810471) (lf 7379508356586416799760) (lf 61026049810471) (lf 61026049810471)) (node (lf 12322848423038629232654) (lf 1135043453861691488) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16443662547) (lf 7305676339897124077576) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182836931263069331474) (lf 3342709) (lf 1098976173398786098) (lf 10182836931263069331474)) (node (lf 134702859493557) (lf 7896107267041817853976) (lf 134702859493557) (lf 134702859493557)) (node (lf 1761481) (lf 134155384815628) (lf 1761481) (lf 1761481)) (node (lf 16712130745) (lf 765703198936973324) (lf 16712130745) (lf 16712130745))) (node (node (lf 6107389979) (lf 981891931351760920) (lf 1098986069003436100) (lf 6107389979)) (node (lf 138001260109979) (lf 810743596881182766) (lf 138001260109979) (lf 138001260109979)) (node (lf 106994141370981130044981282) (lf 122606687453222) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023663) (lf 1099005860212703244) (lf 2023663) (lf 2023663)))) (node (node (node (lf 10134560903) (lf 3391789) (lf 103366038798372) (lf 10134560903)) (node (lf 10773348927598900822020) (lf 112156629106723) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13490495625) (lf 8043744296414825070664) (lf 13490495625) (lf 13490495625)) (node (lf 7584194667) (lf 134153237332060) (lf 7584194667) (lf 7584194667))) (node (node (lf 11745222795) (lf 3359063) (lf 882796793678037030) (lf 11745222795)) (node (lf 16174669969) (lf 9298077826646756917264) (lf 16174669969) (lf 16174669969)) (node (lf 13758963857) (lf 1004410478170505224) (lf 13758963857) (lf 13758963857)) (node (lf 13724936103172250566708) (lf 1044938476770623496) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1237015) (lf 3539325) (lf 7748524324844804292664) (lf 1237015)) (node (lf 101717107957927) (lf 9298122867041077215256) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033349713947) (lf 105013293449236) (lf 50033349713947) (lf 50033349713947)) (node (lf 8255135803) (lf 1044928579017981964) (lf 8255135803) (lf 8255135803))) (node (node (lf 51129505521677) (lf 927831143905607708) (lf 115455969427538) (lf 51129505521677)) (node (lf 1564859) (lf 963865984212058158) (lf 1564859) (lf 1564859)) (node (lf 1876069) (lf 1004418177570586674) (lf 1876069) (lf 1876069)) (node (lf 1056865) (lf 7305658332095684329492) (lf 1056865) (lf 1056865)))) (node (node (node (lf 9740205143286557491204) (lf 3506487) (lf 101162317971492) (lf 9740205143286557491204)) (node (lf 12416508041) (lf 117660831187030) (lf 12416508041) (lf 12416508041)) (node (lf 113813212455051) (lf 8043744298613848326220) (lf 113813212455051) (lf 113813212455051)) (node (lf 110620845065368920025317422) (lf 882780298318807048) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187983) (lf 3408225) (lf 891816091721449514) (lf 1187983)) (node (lf 100617462112403) (lf 702645111196188696) (lf 100617462112403) (lf 100617462112403)) (node (lf 12470512453668770955282) (lf 14965571596) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 9298276040563618513076) (lf 9002956938666584981512) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14429905047) (lf 810737552788455440) (lf 891820490975920196) (lf 14429905047)) (node (lf 31339772813337) (lf 810733701276532764) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718605853) (lf 107758515421220) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366109) (lf 101161244229644) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270359) (lf 918841538044854318) (lf 270359) (lf 270359)) (node (lf 1728707) (lf 8043699249423435006004) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 122607895412792) (lf 7449944167) (lf 7449944167)) (node (lf 3178761) (lf 8560117993903508357140) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p37574 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fc400547ed8fda002a3f4c7e9001515962ca85648a4f165c29345298b2e14a2296c5970a5914ae2cb852a897f166425f44bd8b3212f2261c599098511ce1fa847288ef0fd423b447187ea11c227fc3f709fd16962c985a48b47164c2d152db84b24b6a976c24325a94b361ef92cca46b166c91a52bf84b24afa95ac3df25694bae12085a6a3d71f7c8f5527d8d9649f2924c3f12491491e12d9246a4bb0fcc92e526387f2498a16cc3e305b1133e2cf84ce8543096415042a584b20a92151c259054510561fc84148ad7166c2b5449387fa124a246c3fd0919122e1fe848aa40f096c903437387c20dca1bbc3e106ed0de61f0837887970f7c1e543c587be0f121e1c3df078509de12b8276854f0964153430b84b60c2a187c25b061d14261ff8508886b0fec21a453d8b3a14f21b8c3e106e10dd61f083748627096c189430d84b60c32188c25b06210aa612c82a8886f0fec21b443387f610ca217c3fb085d10c61fd8430891f0ff4247449187fa12422b9c59b0ae515be2cd856e8adb166c2b645718b3615c2900c3fd2401038e1fd80e2a54f096495341fb84b607ea926c3e124994ba6480882b929220aa41dc83b041d4b9e01e8408a5cb4a6c20452e38b9a1bfa436c86d12a224dc36d48e5920e239243dc94910f54b8636d840925bf229c49e52dd821a4b0a96dc2cb014e0a9296cc82512794b5e30c86110e9d038e036861b086d037e07180df005110261f88408a5ab164c3ef85a4a5a708dc48481e7106f227441b52d184864b02967c24903614b363b383c48b53164c2d446818d061a042ee52cb87c205cc1b852c99202251e4a489469d2b3a5473e81e11db94b1e24c84a71f594b163d787b70f154b0e1f8803d02824a6c20452c18b261f7c2d2926d07d54afe1fe865b0bb90f1e1ef83c6a57b084410d81b0a577086411381b0a5734adc122821b03e9185630c86150f910bde12a82f6a56f09140d852b58ece0f1a933c7e324cd4ace30180510c624ac603f92af923a201e47d8806a55b032c16343c987be0f22955c3df0ece0f22954c1c703ed4a9e32d80af054d4a963e686d30f054a8e2f286308d1b1a3434485dc9f2b2bac05c8bb296432c847ca8f9709323ee27cacb211f2a125c7cd4fab888217942044f95893a2c825f9c4c709252c867d58fa709463e52589cb3316260e0c1c78bf296272ccc5908385162532166428c930aee322a950c49f093646da94fc039081717ac20548a791f6229a412c8fb10494a761f884a503c24924930929b9152209e4478826a533128c2528e8aa52f172c2e68772a52b1f3c3aa86670af61e1434f895712b224aa949c7d12523090c1f5528f8cf219a434f528d8fa60fa22d3c5930fb6169a945d283103d4a2693987e10f914a1e1fd859f0b3a10da942c6b3021a1b7491782f8a507254443652818cd219ac647527fa4fe17c42f691bea4ff42742f4909ea4fb04a4284527b9002228293cc033080d49de448886392c6218a93ac8ff1067256441948b99172231a939c7630ec21772938c6530d2149be0dc8566a4db2264482c907120949ae3af81bf075549a61ef876f24cf1a043e452658b360f7c3b887c8a4c7011420a41fb8d9604a418741f983f208440fd5261864204340a1525f8bce097a92ec60900b6109a92dc07d1233211c400c95310011fbe44f8408823b22843f78919023949663b387c8a4af1f8c3c552558fd6227a201c3f10805494e3bf86dca4a30fc420549239282248a927c24507a91fd63fa893b0db9493638f817f06e922de45b8951113d492e45b89511089068e0d1819b045949262f7803d0815491e3648771062149160878142a48708dc10785a51072258c47e524187ee1ac408784fea47f050c91ec84b1047249c411523b82ce1c1c0cb8735247320b4483894ca46f0594384835d0e6a21e44b18942a46b1d942b752338e7a1d243e4523187fa196c057848e8ff3178c40088070fde1fe449c891d0db604762d986308237047408d822ca45f21b44a88936a45318c4428d22910a11e562cf868f099d1e4e3c987ad0f29481612d833b240921660b9839303611ff63fe8858a45b215c457c8fb115d22e64b1892890a7214c4a988b89157254445b47eb8fd622aa915c8ab2453254448b50518c961924828485b92a2216a910c917126e488246cc7f511b1489e3018424a44b18c4911c7ef1231488631885b30da921c63fa8870a43300cc018802d005e486290fc8bb1282235a90ec85312a621ba90dc95310a522fe3fc88bea4333c2c90bc5191e5d48564a88850a4271814318521181f62066481817d926220620bcc17902fa00a2907c17b02ee00a2906c17102de00a2905c765039215ba904c0cb01f12556441896312a9481e199811f061d03c605c80f096670e2c1be83891665481608f86c1061d480e109821b03ed48060e281c9092147fe3d987b107f60ff426751fda3fa459c2539150a3fb128424d9158a3f7178c39486d4a3f3085410e81f69f173e2c7c784a5233d3e2e25384a31f1547de1af83a0a3e7095c2e6830904ed47c68f991f0a3eb3d9c796831f1f2147ce8f99091062e44a28f9c31b064a417a8f8d071222a0c7c8a651ef87120e2c4e551ed80ca01a4116440587e21012738d1ed1ce200b40188f0a9ce347b474780371ce147b60178035007639ca8f5c24307d1) (ReplayFast.packedGroup 6 0x4aae1e892aa90c3090c982485d851e0adc42e886110c6225c16294078f360faaa02c1c72569500e1be8ac8a803218c44883eca7ff206407b52538fb60904929487f82da1c34107887f06b54ff60a4815300514fee41e80f6a7f309049ae80f8a4df49bc2d453eda7da073418553f7809e09aa9fac079032d4fb60fd93ed06194fce32c82a6a70708dc9c153f18eaa1e129f7c197105a21fa9f6c6c90add4fae0208092a7d3233448153e78386052c0f953e5840e0eaa9f1c2e724d54f8608f830aa4f3169493c8782a7bf142428f53dd8472494a9edc3ff07fa15b29ecc70d06b54f5e0e88570a6df00640ae48cba6de232a468c83911a14f560e6822ca53f4a7c07c4c458eae1d5462253d3905620c29e8c04f0c0a49829e7c1bb07554f3640888a8a79722ec3f853c98c624f1e91188a0a78b01049338028a78720ac44a83eca783185c21a531d8eca4c7299cc2a50542196c99c53bf91c224029c3d38709814ef647588fea7770fac0f493b9906a22629dbd3610811494e33b80cd24a54ed646f88fd0b514ece49a889b26254ec60e181c500514ebe0b28196a75b4c143ed9308a75705f444b931286d30da418753a9845a0da416c483d82fa20f2464c8eb11914d969b280f8a557071c95553a78fbe4e9612085a8a6170904985539584824e529d1c8b708114e863d787b70f214e7e3e99374a73b231c26053958fbe4e5238bc7170f914e6e23493998cfa1302362c6c50f914e5e33e82c4a72b4c2494953938c624e469118846a71f1acc421538da402133a9c5c7670f214e26065867924a54e1e94f80f6a70b032c07b53838b0a1f442d25381836e1d5c1d6537f8fa64df61f5937b8f0a4de649d8892a6ef1d949935375847e02f499f4c15a61e30529b9c28f07594dc6488936f91c214aa9b6c07901f14dae3b281c926394bce979869ea5d316a49748196a6d305640f953678cf24cf63ee933ca6cb20ac40b5363840e4cfa996c59d26594d8642788a8a6bf01e407d935d903216a29adc86310254d6611181b0a6af1d7c2348566a6ab0fa49788196a6a7483c1bb535181ae130a9a7c66924a54b0611a858525814d363b88572a60708dc05c92eb2606240c103817d01ed4d2e20c93498e1a4d1e0b6852aa68b05cc1ba5343819a130c21f86a0a683032c99fc3eb262203da99ed31726774bdc34f533983a615c241bc83712bd4cde0df875f07594cd6373878aa6670c1c1b8533182e60dda997c2a507954cb638f87c8a6574c441f553298fa60faa993c1c90ae14c9633b84c0a647186c21a5321837215fc98fc7550acd4c7623d8570a60708dc98152ef848a053c0f949658eae259433c828f1252218c44192ef05894c6e43182c4a63311ec351c1d30ee215c234ec6a30f361a7298bc23526254c5611b858325814c4e3ee83eaa623206c44c530f84864c363ef930b87d64c2644c89050b514c1e1f582b910c2225a982c7df07d54c0e975927503d14c063ed867725e61a8297fc92f0d414bf60f492750b494bee33b841909854be63cb83eaa5ef226c49a52f5818219ac15c52f3a54216a2978c82d11314bbe10383aca5671694950c90512654a7e4638812a53b19f4163528f91b22292942c9270fe549e649d88fea4df1fec47e5211848202f490885a4a4cf017402f822ca4c31fdc41f525f841e244a929c0f70d3e207449a52438bde4b8291bc0cd01f1489e14683aca44304a436583109f571e0c2f487848fdf17bc3f74bf387fa2fca4b6c593248525ae21f92b292d3095494249678bc648824b2c7cf251d258e1c3923692c317a492940f1846603c24acc4a12541255e253929e92a700cc7d549518ec6499a205c3f1081525261f89278928300f494e49318b2a49ba483c3f3244d23ee127925e91df00f493042f384aa0bca14cc253053111e61fa8478913b08fc904442187e61082213c3f3084d09ae128826a84cf0944133426984a209a2132c25104c911d61fa847484bf093c12f42fb84aa0bea17cc25505f10bd612a82f4880f0fc420344fd87ee13f2211c3f3084510961f9842488530fcc21444f987ee13e227dc3f709f5158e2ca85628acf16542b344c18b32130241cc89d1071226e44e889a911b22744464881913a2202435c89d10d520be44e882e903b227440e420f920e083a41ac9071069231648388c4919f241c467488f920e23ba40dc907103520b6483882c8017223c005484f911e213a408c88f10212026447880890eb223c43a47f791f61fda47cc8fb11f1203e47d880e91b723ec46d492f926224ba466c9311199219e498886690c324c44304877929221da470c94911c122ce4a488b2927725644ab48eb92b223aa461c959118522164ac888490bf256442f490f92c6243a3fdc9630ff523a64b188e891bf258c46f48c792c6231a441c963110521e64b18878924f249c49d48f7924e23da0e0c941038123d64a088f49177250445d480d9282203233fc9530cfd210e4a888428fd325443f448d392a2234a3d5c9690f5524964b687aa922b25943d5491392d61eaa488c9670f55243e4b087aa8cff249433f45bf922216fa486c90f0b7d242e48685be9087242c2df4841922a16fa41fc9130b7d083e420820e907b20fc10748399086083a418c83d041d1fee41c820e838320c40e0400b8ff6002a3fbc7f700151fce3f9800a8fe3)) (q (ReplayFast.packedGroup 6 0xf6437683a0a9ff17c4359825f05ee4a0c422521da9fe211412f85ad0b560bdc90e8266a9ff485494194fea90700ec2f8948304bd547e24c8d34aa3b4ca4a8dc7fb1121546611a93baa9070f7c426884b104a249c0a194830db9359618f831d1ac9545e08c86b909fd545644d894eaa270be443a8840aa2308ec1f6550f8fb25436398894f2a17226c1f655098fb20fb2a83c4a3081554163de87b50f15014e128809f00a6002aa81c55509fd54063fe88a8a9ff099ca7dc5b305ed11b62368cfa9c0306347004e05a42a09a2700c441258511b623685f30bda3882236d48707be0f847028d17007e11b46928cf5021e53ec69d86c129ee0c4c6878e010022006412f884d104a229c0a084090306063421c8093199153ee70294fa9c030f7c1f0831506460c343608e00a9fb229c928523b8d820ce41864cc39abe128c6ac446d9c0a33d46618d1708da48eaa7dc6cf290e147a91dcd01007e03ac191825f109a201c72f8d31050e3322661cd17007e381423694871986349467a8d0f247653dc69d54f98c1e53d291dc329247553de1ef83e10d820cd4186523b84be1ac408783f71a020944422884d1096234c412892709fa13fc92281410db61b7438381670eaa15fc0dc82310f9a1cd491d894d009e223c10787e90142159a72fc04f031a01ea702c46d07be0f849f083371c0a0f841ef93e1062a00fc72f94c9a92224fa72fc3e107be4f8419b8e5f050e383a583c385071e2c1a72fc3e107be4f8418a94c90d5e4814a7b803f04be213445392510db639ac2518e5ea9ef0f841ef93e1062a00fc12f884d114e0ccca6485c50b9a102421c87231a02098414594f58d56190aa79c04f00fd11b61ef83e11a2e00fc236920529924f843578315066623ec42589271a76343ca77c7290db511b667a8d17007e0fc46808605290e53bc47d8845109a229ca79924912a6102421c843b11a634041288d251992347408786b100c6210c27e84ff0a4211b421884c51a4153ce01f88fb109a229c41283f1290e0f7c1f08d251a76043c3608953081205041898cc90872060ca78c01100325222a77d48707be0f8418a830d0d82147aa76c55508ed53ae21f94bea9c703aca4ac3e305c53406a718d01292a53ac15582b11b9d53ae680949529c634141568d34a9d301f4957862ea9cf027423a4cdd99ba00cc0168d1699bb337401c8cc8a95f3414a578d20a9cb180c31754e399f6366ca7182af1ad9538ea4a8d00a9c30184a6254df821e0502a6ec25f26c2101aa6dc5d3055153663a28642a9af04340878d71290e362aa6ac5510d621c8c36d54d3864a097aa68c033081249ec03e54cf913e1022a66c03311522284404922300fe0e1c951549587be0f841f18e1f8546525415048e391c6179c2f28d7c91c7387c2f98d96919b233447154cb82321fa2a64c3df07c2531e08f8312a98b01040d384630125530e0b394292472064aa60c10d028152fe028807ea97b1ca460a54bb80760634a2754b98ba61bfa9c8d3910c5952de9119470a96b00fc9dbd3b704bd52ce028818d00fd52c600c8276a70f00cc21f884d114e252425384990c0610fc0288845109a211c3f588072446241c03f807d0c5e08e40668695270d52be1ef83e3295b196c05782a8a957239448954a98c96210aa53cb4d070630a2a52c5cb091d4e4e2f3939311f5528e01888faa94317c418f825ea93f166406b820e95530e14554523d821a0c7491e4e698be239a2a4ec7bd043e526e285856ea933186c0368276a92f00ec191818d247952562e5801704ed524e3ba86dca923213c12f44218c061082a47c06308695236052865108ed520e0eb9482a917212c49386d6a913040c049548787be0f84094c1290d960c4aa42c0430829520e3ba83daa9030f8ca3fc6ab05c521ae43589249b7b050496c86da9ad31b041864d019ad236f41588d00a47b050491e88faa8fb10fc3018051084d51ee01d9479828251de91e825ea8eb1ed43e194738a2e1d3aa38c43b0c064a8aa37c52f08aa51b63078434a8d71ae408c84fc96372c6c2bb8b22a8d32fa41c18b14a8cf518c12f5465924e1b6aa31c6db124e212aa30c6b30db5517e3ab890ea8bb21e4448545b8fba4cfe11f933e8d8b1b2436254598eae1e12a2bc6e70dee1a32a2ac7070e594e6606b9398a8a7091c0fb5451806217c4192944f80fe513648c825ea897013c019807f24f61012a24c1670fae08f4a23c193105624042d4544583a61dc42b752798fa249e2a21c0d901b600a20dad31107d902d605a81b503d151060db8757075550fe38e8378a87b103428f543b851e4e02a1cc1670e0e14a2a1bc577190d50d633b869ea5fb08dc0dc857925f950ce1c3816528631c241ae542fa50232f43368c8aa85b1c1ca14894d120a23942d481ff0a5150ae0bf853c960715dc58154298e0e1cc28d7cb2112b246bc25391d68247049c091822ca84f16042c18575175d50963358b70a847508c2c0858515f1508e5a78583160550867c59184a5d308f4974541f838e0f340f8541d84761f4c1c483e8a8371f4c3aa857b26f950661ef81c70459505e0e383c8890307242408570a3e701e49d74369a3e60da2a0ac26d05b14f660b693d8a8270a3c99b54118c860a2aa07c1ef023550361d69409a8120faaa05c3ad2813221444953c9a792101a982d2770589) (q (ReplayFast.packedGroup 6 0x11043184e318b3e38c4349810309d938c6adb862c9bf756cc7208d331cc256e428c8e1d0936178c92888a124461674adf87291bf606a42a884630b3a56cc7208d331cc256e428c8e1d0936178c92888a1244656fc3948dfb03521544add844f1a6656cc73085e32b6e390470e849b24a222849118ceb1c62014425a859f29a218bc075869309d556fe6998e1d2b7656dc2f18630ab7b118c2a855bb8b3a10e42208551034e33aaadcc0390a323872adbc59d0b3e18143018db901c638c2adac7db25e556ce28d95adab5a358aad8c54909d9545e2aa9516ab5f488c31555ad8562350a19dc6c1023e0cec18855ab8e5a56a64a389109007200c03e55a780b6182421255a58d624b64922555391b21fca478c7f1117654a2476d2c90e69223602a87e880a71acc41385ef07e20c84477810d0dba1b6c11881b92aa60be417b857f0aca059447688f110f6223441c943300a64e02ad1c59d0b22166c2cf8ca5193205b4a1c958b2b432384418559f8e461542acec063250d11c6324849d0aaa11c23fac7f51149566e6008b7b0af22ffaaccc45d2909565e113859d0f82167c071842f06ee173418755958b3a166c2cf848d0916007c2e98508aa4f549c45455938b36167cac8c0af0cb6124aac7c6c1062156362928523097612e492f558b81a203543f45589875e0f5aa3bd4770275561e2ce859b2abd561628d9578ab070ebc1ea55818af22d1aabfc4a524a155f60a092d9a5b21b725b3c2750bb92c0e581957d16c216145b3557d8af215fc5b6557b811a139a9cbc0d7272d55e63dd87b30f1555de3dd87b32aeb1bec3c55573aabe147aab8c4572775399e11b8d99aaca1692699ce671b3234caab7c59d0b3615dc2c28ba4aadb4a6c09e530581ae19f4982556b821e1ac49304803901a200aab4c7dd0cee08fcab3d2ff07d9559695086a09b330ac46cc55638fba0f9a97fd2ff112d4f76454880927ba52fa686c31d1a1955862ce859b020e043c0868d291a1a1b2c284555f87fe49f2aaec32904bd556e1a683a0a7bb228491188a91012227c3f586032a66014431793dd00f9347e68f80e31a054eee0318430a6c7161c05d82330f9e4d8c9dd55598a5610fc39a55578ee2074c1e4537d8fa61d549be55538d6e1d5c17c532380da4c8aa48c3cf25692c0e57e8b0315fd49663f19258a5170e5c1bb441f821a1acc190814125160be21afd3c70c5d015e02180450056004400784f1081e104caab86b1083e52447478cd1199e043caa983151d220c9c7518ea11d5a0784aac830b06220d7c74d80571d52123c248855309fe2374413813d0306131426394830d8a1d2c2a8405784a2010c0228e8f1d5a078408786b100560fdc04e849f0aaa558446e88d7104e002c47a813d00ae16342c5877d25d1556675684f1075e511474e84911d52155432884ff243e53b2aa9c043008a3a3c08786b1082600ac00795591d5212442a984ff11ba209caa9555980860114747802b2ab5554e922953d83c23ab2a48c02b2aae54f42098043001e0ac4a48554780b609a2a9ec043008a556220fc043008a107c087953c883f010c022841f2a7b5564747441faaae551c021802b083e0c84a9e955b1d5154f6158802b2aae104c021800f292354f4781441fa922558c2f8832900865574aaf95470c8a1ac401583f711ba210427e9553083e097c42287e9013a3be2aa9c40f001a172c29084350652551c021802b1dde554c77954918056558c2f883292921558e02195470c8a1ac4754956111ae22ec75694ed813a127ca765561808613fc2aa8eacaabf093c758555d855e00acaa385d3008600441588ea91d3a3a7c75183af06220c54aadd5531d59551eaa380430cb60ac4761c2ab1d85551e021865b2a8d3a46748831f06423a3a748ce9106523a7aaa3d5471d6155661588e96aaaf010caaaceb305623c22aa9c09d021e078424f85550286207c45588d308ee55462dc84feaa9f0c44aa6c5d3054d552e1d792a6aa93234c40f5547855e3a72aa2c8db10e5550e27e8005084d55061d782a6aa7f1d942b5553d86521ac408781e1248a207c46984ff0aa615541558ef91d8654ee32d8490aa7306b40d0822caa6f18140278268aa6b0ebc1885529813a1924a9455338c0610fc0288424aa6318149fb552f8ffa2102a96c603087e18c2a95d21b0fd954a62508474aa4f209c0a05521894e101aa41c71f28554a3e2e185c1098a10cc706c017091d382601b80311cfd375e6858d2b1bae14546924dd78be600fc69a8dd70946545c6f3d28f24a1375e69a8555055a52ba6a3d21b108d330e67d846d1a2e330c6a38dd71bce0c746a64de79bae17cc01f8d4d04be0434422884d11a62094453814324a2143470495211c19351e1a48d471bae38546a686b30be600fc68083e1021a097c422884d10964a0c412892705ee050436d834f03061c8c1d08dea9987345c67d846d1bce520c6a383470be600fca92884d104a229c92887bd07be1ed4661878b07b2075c0a1810d1bc2128c6f154838be600fca4155258be6548e01f825eaa4315f4a8b54839a02342c67a8d0f021a0c741a7825f108a4a0c17b86b90a1a34926f3ccfb1a2e17cc01f846d1a1633d4086831d1bce34eca3b95209bcf1acc18e810d29053596a8a87309a8f35946a383291bcd548619f83df07c2050c0a081d70306) (ReplayFast.packedGroup 6 0x229447b859d0b22166c6ab83ff24fa352408a81df0e0e4a8a0efc52911ce238441c891103be16842c54059916e178c01c957f114a249c44f87eb07ea16742c8859b0aaa156c6ab83ff24fa352412a86b310061c9439388430c9a11bc48988e516a2149c294843b00b210925a8c59d0b3e325c2bc8ba0916f16742cf86050c0635140718d5290071acc36d831f1a8516e66b385b91a651eae5ce857919191df65c7857918dd16e62f1850b1aae1ac422c877d1aa6180c2dc477d8b3a167c21785fd0b7300243248d62822f146408b44b9881a319208bcceb2b6634cc28787ab07e2179401c84a5022e12e471e8e470d62494444f85251086093c6c445258b3a167c30286031b66038c71444b9894a00e469985e507e2143c2ce85910b3e02744018e530efa11044a98525113e22a445087eb242a22ac4048811244611dc23a8c590ab612e471680e31b6e1814027953104d2512c318862f0e1219e40b287271c3912e63018051097216e2401c4a5007253b445b92508efb34cc2f2850f0b3a339c0d38aad24a238b4450922308c615443919470822f143c08b8e3d0c9239422dcc4270c6201fc3928727295650e2292c4410bca012c64d41178b7233acad987ab094a00e469985e50b22494444f88a90fd6234c408877d1c8e14946718441100613fc00380050226045c5a8867b18b2234464dc0ed29a1234646884c098b3129401c81df01de030a5a8c59b0b3e54cc6e48c589007110425280390bca49444509223113e48543f585b10b3a16442cf875d0ab2200ca998e2901c636cc027953104d2512c31894d10c5e1c2433c81650e4e03b4077925e90071d7422084a500721794928889f11a61fac2dd83f10b22200c64d84f32b162d4264dc59d193631846e4c44f1c512d4633d8591096a31442a48c8d0e4a1c9c7308912900719ec3ae84a50072179492888a5124e16e42bb86d50e4a1c9c487891311fa398410085a88a4b56cc3be8e4719d61eac25280391a66179492888a5124e227c46987eb0b72167403881a710061d745568e2908762d4433d8c9b0a46149425a8dd30aee372436a4e61919e13026e9c59118a22d242a48c8d0e521c9c0ca8cdb905e249264dc5b90b62550a5a8caad1c52569c6d98463034e1ecc2ce87c10aa209fc3a74aad8b3a167cab84803834e01c425280390bca494445288f7124e22a4408889f11a6166c2cf84f909fe001c083816b240e32645a8823d0322118c414882b18b2237c480843b0b521e64295477d99d656cc3d584a5007234cc2f29251113e234c90a85b90b621ecc2ce821904421f0404e86510aaa545c27c84ff000a041c3be8dd31bd236944018cf30082069c23185510e9e0ccc13f815d1b8207dc13583af069a0c2a401c8a1244622a44278809094a00e42f2844124de23ec317880300fe1f541c694c28efb16e4ad98ceb0f56129401c8d330bca494444f88d30aaa13fc08b84f902d6041c00288ab013a11cca8b86511142488c45288f7124e22a440886450b62326c9128aad0db60c94730926f19ae336c66a877d075e003c153526f8bca56ea730cd330f661f042cd81a90a961d3c66c844118d12ab62f29251114a23dc454884f10121ca4556818303523364220807e955b1c9c39487230b3a154493784df155a162436988fa955b16442cd94491cc22ab2937c59b190651245a35225813a481e2ce80710082069c6e4877d8daa1b6c3be831502ba075c061858b1c8303349fc4c9b8b7256cc67587ab094a00e469985e524a2227c469855509fe045c27c816b020e22ac04e8473114a23dc49388a91022164464d8041034e390436a86db0efa0c540ae81d70186162c730c0cd048249ba720c1a70b3a372639195bc993756cc67587ab094a00e469985e524a22284911859d193633442208e410e461ca46e485509c8316c43184c9bab6633ac3d584a5007234cc2f29251113e234c45092230b6210e464d86309b9306a46bb4c9b9a661c9c39285b91b9233423d5c50f1a66167470c8e271c36178c3588c9b0e461ca46f881a90aa2118c71880090f563602004c55507ea53b445e88bf11b220fc00484fe9c6316742cf86050c06381e6d780e31c2d1eae2c8864d1a661c94393864f0f5624bc32485b1006e10e435885e319be372446a92230d3e18ba6e4c64d0b22193c48988e5120a10e42aa849f013a166c2cf84f909fe00140b581170a56200c2d4958d1931200e0ef80ef1006030a64dce270a1e386c3588d330bc6164464d8e311bb236041278e410b6219446e48e07244a24e2703c6d50db61dd418a95891c0d39062aa86b10bc60fd4a7688bd117e249c46c883f0daa13e427f85ff0c02180c3bc877d02d64dc2718c6b12a2e234c49b86db063e360264dce270a1e386c2aa8d33013a1ecc3e0843919361d3c7188e17087e337c13f8daf04a2016c7208dd9194e00dc6c04e41808206a410c8221023e0ccc0ae81f71c820e641854e41875e37241558d809c63143c70d809d0b3a167c071842f086236bc2e6804900c6094466f802d194e37641cc9206994f0fd4a8b81192aa5326e21c859d0b36167c64d8ca70aa210640aa81490352385c60a8df12b2e0c6c6ec4e1d8aba156c92f4dfb8b3a167c6e080e31c7133ae72095b31a663984adc85191c3a126c2f192511142488cadb8dfb0e4615247188ceb2b77)))) (q (q (ReplayFast.packedGroup 6 0x16442868db91b820c8435980529a3f12ec2858daf0bca22dc21d850b1b5e16742cd83ff24fa36ac62c850d1b820c8435992c325c2334e0c1959e98b316742cd810f021a36dcaaf8daa916f00fc6b547f9855635aa27bc02f296512ee27b84ba8b6b04b428f405391de4b8496186dd05ee076c0ee80530b0a568a25dc59d0b3e12ea2acc3d10f1d13de27b861f24dd14962ce859f1c0d13de2928559244a16d4a4b84f704f236b2292c10f021a149490386cb116d13de6d883fb0ab2489401885e704be211c911884b124e2134453859d292e51e46d681830ff210e42a887230e8e37ec27b86da8ff304c42ce84090c6236bc39184490aa116d61918dad04f236fc1588d1e8ab32ab495145258b3a166c083810f0a12481a27bc59d0b361ac4359920724fa22da13fc03b2ab904c630f85fd0c0a180c09892252b3a09fc6e584f71b5a4fe428d8dfa89ef5674936427f8c0a180c09892250ff236c427b832304fe36b2098c6030c0a187c93786030c0a14946fd93711c62110401987f90c0216ac2d985910642102444f88a911a6209c40488b72b0e481c098810f09fa04f427f81b928e104c630286030a4a37ec3fc8321116e561c90393711c62110401985ab0812227c46985b3026213fc0c486030c0a4dc471885251bf61fe409885b5030a164430085b3088200cc2d58409113e234c19088b72b0e481c27e852b11ce20e42ac95b6916f16742cf8cd28b6b110401985ab0812227c2da85b700961fa406394d08a4b180c30293711c62110401986010b5616cc2da85b70b3a16442cf851b116e143420495b7240e227c08788d309fa13fc2aa85590a4a564ca548189030a14ac473883900961fa404f8c58a9531814301850d240e56dc2d9851b116e043c9b88e31088200cc2d58409113e234c27f855909fa22a440488270c02164409e9471810601fc119804d0096568429553f98ff20c9427b53718c3e519c301860526e2145c6fd53718ff20ca427b47f98c0618142fe861f0ff24fe471894711b6209fc912937128cf14646e553718c061814a338dfb27f238c430085ff0b5616cc2c8802f09ee097c422884d1096234c412892726e2142c9035371821e13f40a084ff0db61b740b387270eaa4dc2a38c59d0b3e11242175467a7f2145c71853f9a7f200f42d587f90c061814a338dfb0e8e52a420488a9109e51c2a54c6030c0a1fe4220816b2449519e9fc803d276e13daa27c03d0812227c941810d05ee50cc96153b78b564eda9fcc6030c0a16ac30f8dcb09ee146c01f8dfb276f4edc2d585b30c46519a95dc6ed07b920864008820a50f00ec0a0526d84fe36c26edc9230cdd334e6ed80e31b551fe630286031b5a334cac39287244a1fe40179207021e49b2903c59d0b3e36dc0718e2c8ff31fe430f8e1c8ff318143018dad0f661f0430f8dfb0e9e1ca460a87f91b96055490347f98c0a180c6d68dfb0e521ecc3e0861f0e9e4a1c912859d025a00bc0c692bb0aa249b421c80050ff201fa943c6050c0636b42d585b30f6616743e0861f250e22dc9fc944f295237ec3a787290aa210e422f92e11c6152a666995870c062ab47169287116e4fe408785ab0b66145c71894a9108a21344698825114e13fc0a192510afa56daa54d3f90b5651c612f84f6a89f334cac38603155a38b494388b727f2043c3028dad0b56167c0c1814110462094452893d289e37ec28b8e310812494421c84952af5513e2d585b329dd4a1e0d3920699a74a1c45b8cd327f300ec27b4cd399a613da936c18d0c0618142d585b31c02050471888250a2e24f4a778dfa99a74a1c45b86050c0636b42d585fd0b3a167c12f884d100e4fe40718aad19a6063493653f98c0a180c6d69287116e376c08693f9292e48929fcc6050c064a8e13d8db0a50f1814301861f025a49be02c8d1ea4db16742cf842f250e10e4024807ea44b16742cf8ce101c6334a903c51b0c3e13dc30286031b5a16ac2d987b30b3a1f046fd874f0e52154428c84391c6200fc9704dad8b3a167c6f980e31b59347e2ce859f1a3d398690a87fe9c7b013c318885104d113de2ce859f09ed38a62ce859f2775387628d8dca9ba720244584dd1809e513a6e5c05919f1372668495931a45357612985e1295133ae18783ca99b70e2465bd3c303252e8672285551ca1193e3278bb8907b046435c951280b32e8441e80592b26326e1578d6e98bf4f1c9514c599b96038c6d446d58efe1b525d0c83d1b3d2d4635886da907b0164ac985ba9007007c0ae464f996e15e465e464d85c609e416c45bb85620aac6e845b9ab5e22822d0c4411291156e22094cc8a4f0cf41ee44f78c0a180c25dcd6b01c63612212c2430fbe0fb493692ec883b20f407c416b8b3a118c0b4c1af0aa1045e3f484f710850166699859d043208842c8859f2b66045c6ae8d5503e6359c1fa809d093e178c2dc8d51007255fc44f88a91142485445588091022488c45b805908ee16ec326864f02d6354c0718aad1a8a3334027844118b21fa4951807f04d605a439287290e4e336c0c9416b9ace35746a885e3007255fc44f88ab093e027410c822103e6016423b864f0c9a16ec23988b70fd60fd42ce859b087612ec0ef816b084e317c0288463199905ae21d85e3007255fc44f841d02d61fa20efc4f10a3d05ae0b588b70bc600e4abf88a12446) (q (ReplayFast.packedGroup 6 0x1064b31c7070a55251649d8944acc31f6c2d4565f82ca064a7facff71fad3f3e7fa8fceacbb0824261565b87a61e3ab2cc441087e424aa26d44d00f5595e3019392acab00fc928565380a2576ca725651868e0c0c1ed564f82360602b26cbcf0c522f92b25c709070e1cd2b24c6fd0bf54f4e9e98192a5d31f7c97456478dfa47f620885fa9ef747f47c18f7709323deab22c6090851590e08784fcac8314642859023021e477291cc19724721cc2b1fc917242a551ab1ec17f06ed58ee00c8092ac7300c401b8e8aac6f3ef4745843f1f4558d621e9108ac673c148dd843d2399551e3049546ac6347647de849b237558160929604ac5f08d494648eb91d6224aaffce97063a3b1a80cd019087e40a274cc74d2bfd3a467488e99063a3b22b16c3af068d06662809444832b06640ff8194a70708140f34f71863e3dc293ac87b2ab907ae2c2938324ea07aab15cb3b071e3152b14c74f0aa1589e1d783daac4b0d1c58956238fb2429aa9ac3392a6958868bc8ed508824562853c23b26a9418e1908fc49f9f429c7e7832120c5587e0218092ac3b427479d849b215d586e3eb88ecac3319a43358c56ac2f074c1e5527ba4f6020ab0ac04f2b99584e30295372c232144317560f9d223acaaf9c7d9047657cab06c23b2c170fa4a8a8734ac1357946094f07884a304a0e0cef71e0e10ec77641398da61f34066859904721cc44a68943105a233c107945f121e064c0cb84c10216028c3aa8137027201cc0e087f0ac0f01ac29a8434ac0b0ec418856038f9a1b4c39856018e12059492f55ff8e8e17eaafec7d72bf708f42d455f990ae22bc92e55f789421302ae0c00f2b8157d602894d0abe750cca2ed45d07d157c63d887bf0de618ec3a755ef876a0a9aaf6c23b2bb957ae12188ecabd3106429555e7832608140f155e584865772af1c11f061d578608d815cabbf10fc22091aaabbb1f7c984d30923d5576e957807cabb354dc7f155d782461422aeac155069523b647685a8aba709b41bb55d184da4a2aae7c7090e695736019807d2b9749ec4a452c9a59216a2ae4c94712591a664978698ab8f229c2d055c5ab8a42542508f2eab8b129c24c8f32ab87126c7c755c1802e024aadfd1bf23b6126c7e055bb80661104adcc04f2a6e398403e55b7848e07c2ad9c2bb2a6d56be0318432ab471acc08682f8ab430d7c203508588764212a80d501080d567e0868e308fdf0fc43f7483d87ee20f2653c255194d38062f28e0090ff165c43f535f84724d7a5f9c65317e553be2f194eea05708fc8154dd788da375a9dbc03f276d1b562f486d4a9ff0c7ca7f53878bd64e1a91ec03b247952ee19194ba86d301a41b451f3847247ca9a0c23f268125a61908968937b08dc4de523f8af248fa681c03b1a0549661ef9258aaff00e4abf539b81ae4e6a9abc1bf26ad567611f9384ab2f17ccacb513182f644c29dac71f27694a2e0b9928a9c1300fc704520b846a4ca24abc3f112ad254e1f889529b77166c905405380a636eaacbc03f080d56361eb83dd2af7071c1e545a18bca1682ab8c60b0c1a1f22aaec70906b555462809543839215baa81c323064e3acaa66c5cf0b8e190aa59c06b086152ae10d821303e552a63298492a8f3184c219513d80ce08b2898c27306ed40ae1f292772559406e30282689feb3fd418f831d20353fd67fa832922613fde815913d06523fda815c31f063a40aa6ebcdd71a2d51c63628310a857167c06e822ca7f308ec0c953d584ae0fec30d9272a76b1434a1549bd8af216924ddc9bb137a17728c9c235047e08ec5525181a302128c24c9192a303461424e9180a68719dc0668899112e206c467892f268603e29b8c6870bb94bf633487cf0d3d4b86066867709854a8e3d887b90f1549f62cd93d4a4df1d9c17e83cf078e086c1b8526d8aea4baa91fc1b9046e07a2912c38507062daa903c7d7285138c635982f69c0f166c6328b890b0a31aa6dfc7d7047a4ed4a1c4c7f86520c846b94ba58b3a166c2c1857918fd2e562ce859b172a2e942ba8ba69b7315dc5a74db7821e540a6d9c8d309f936c619a830e9b53043c0868dde8d7f16742cd86bf0a111fe6087947a82d7145c0b587f91c49342636086fe98b300ec91f825e8ff305ac28b8d810562346a35ad593055a34220b5c61f1c3a05ac62c84bb08761794098803d021e102445488a1104e213c9118d030c621ad43fc4d1f875e0cea3fcc13d071a050a35accff03c236520b5c16b0ff2148e68882b11bfd05ae67f8d77097610ec09885e50c3e016401a84091142488c318862f0faa1c8c4548809113e234c3f58c59021e1b3c2c8816b19a20144a9994bf084e534433b81850312148ca1480cd1286253c41c890f0ac21ad427f4c598a1a014c6948c590c3e016401a84bb0876179420488a9109e00d46c78d038646097a62cc2791bed22de3eb92fc8ff309e4029c61f00a6016468140539b72014c6db8d1f1b5e22dc25d843b0bca102444f88ab11a631646818dab1b66564c3fc8da89b571554aa894ec9a3f014c6db812d0262086411085171b8236e42f186b11a0607cc0f08d1f096636cc6df86490011347e6dc8dc10f761ecc6df878b09521dfc5cf405380a6142c6d740539a3e10e425d83f30bca22dc20488a5124e22a4413889f250616742cd83ff24fa36ac12a84f118b2) (ReplayFast.packedGroup 6 0x44067c08f7908763dda826d7332cc1319e2659478971b31b463385791719412615890488f571eac6434f579eae44027accf5905620abc8264f599eb20ab47975111a18244447de4f579d3a3cb41568f569d3b0ac474e576d81560eec09281d4aed7018ca3c57698c161a42bb3c1972ecb4bc41f2576391ea228aa6ec5f3007e5372bb0c1e10286001c061575faebe412ab72d6e52ead30be0b28167185d4ace3ed92b30d3d5d5ebab96e0aa171f7411d950b12695d7e82482af1e5543ee2f3843f00a2496a825d07f1f060aac87d4e9d855e412a73bce77055e0ac474e575d8c26132c348575baeae4c4abacce8108763a228e7c441087a473ababd2f72e29498602d9260aeab48349675039809e014481c57538bce47a2ba8c5eb0bca4302ba7c5e70bda17cc8dd574d8d661b72ba5c6b10db936663ed8d989cef39dc1568e72ae930e14595511185564442761ce8b1d863ac2ba3c04f24b55d16027974485af0b5cb5c57458bda496e018925b04bd49ee4a4803324f55d0e028804f1e8d5d06028804f21c55cfe01e9242ae7b1ac436b573b8bd64b0ab9cc5ed04bd5cde2f5927e9d773aec1568ea08df31be42fd5735871e2d22b99c7db2ac95cc63ee92ff262d5cbe230828aae1708d4b225683ad06154257bd179056241f2444caf72e15219e4448867272d5cb67c682b1211944067c791010556423a57bc38f15ed5cae1479396ae5359843149564ae4f18a435056e5848608ec5a05225848608ec4e14c1ba44a306c1c78b2e94735b9451c5725870a0e3c59456e5871e5b92b91d2a10d395c86619838316d15c7e21e8fa0ae3b056c1a5571b8f621efcb8cc6ef0e9d5c5e3029392aa1b1f749d9869a96cf1f643918709244a5432180c3912d3a05fcb1e830116cd5c563ee869eae2730fc6329413179d5c46620828f17ad5c3e121823b046a2bfab86c755037215fc2b2570b970a0e0c5804c1ba44a30d259ccb390706306a51cca39139530ee5b9838318755c263eb92c9a592481ab83c21b044602c490657058ca6131c24556cf8f8e1f1432a82a92d9e029c11651b1aaba46be10283aa964307249774959964246bc4ac84a9094a46c2b81d5152c0504e61c6870702ce04e2b80c05b04d55bfe0ad81f8adfb165c383925e92ab25549c056fb8c261a42b7cc0cd01962f7243ec86710f95bdeb3e93350d015bd636987cd047e0e2c94696f3aa2a50a2b78c38b2ab144567fd9115063a41c2b77c2430b5123b63eb870711d95bb6b76838907162ac2b76cc15071e2a9aa01d40307160e1455e5403a80630520a6c14d256d591638483852c152b2602d964495532b241c78aa895932ac41c18ac8abd71f64af555e7846204dcaf356eb846a582ab74c20527714cd63dc87b126695a3e3dc87bf2d1d5b9e21d94e495ef0e1457b4b25870a2c92b72c385135d28e61c18a38adc7527c44c56e18fba0fa2b67c0ab2d9d5b7e2e885d70d215b7624d9012adb7437c90a9530adb33f64190906cadaf1b0418756d5863e3fe2b05c7d92c155b4e06d806eada30e14598560d8fb258325fed5f318652fe65fe8bfb0aee2fe2b67c65505515b362fb969aad97184c21756c18b825b02b64c01b002e0034139920f00dd5b1e5a0838f18dd31761c78c5c983f059c0b28c1ea3df47bc60a838f135932de0b38cb6962b0e3c1c58b14ad8b0e2c61141eb846e07aab61c7c70f721f143d895712d365b062e18690ad7f161c2bf8c8297db1c1c5f656bd8bd657329dcc2352ab24ee40f151c9a39210f48da56bb824a0ec4185565d8e0e1064b2e852aad73195415256b7815608b2b2dc2fd2922086c1ba54598df6596a853c38f214d25564aa9458ad6b005c21941e78eaa15fc0dc81e6ad6716042bb8bfe92db15e40dc896cad63195415156af91ca2262b56c6690cd63012b55c8cf11315aa620c85a927d24d42aacc23507d14e0e1c58424a54b17342e98690906f04dc41b50a782ce1c1c11d87d9251a429c44a88e1128e556241bc23107d2225444c882b106a4e0a0f3c1e7106e4a92b53c389182949d620d9260906349d441856a3ad460de2b52c38f283a1b4c6b2483d84aa20f2b51c21b07955a862789438ad3f1bec951569d84ae096c1b9478f8f721ec43c75383a706064ab4dc60b0c854dc63459370ad2f05fcb4b9482ab87465cae19188a8af515c951569982da57a265bc23b196d5a5e3658378ad2b0df4af251c18c52470265bc137196d573e3d887bf073a1b943a7430186020dd28e0c3852b9d1cde851843d21351cce39b87990e65469e77791c10882469ab49c1c903e55a4636987d70b46240447f894712761cc43cf92a4a6af029c15248c9a6ae23249cd568f8ae6086c29e48cb81ae05b4465568d82ce429ab45c88510750ea63ab83a8ad130e3c9465687928e24ecb3955ed871e57b2b39c6d32ce5232e20c870d11955a06b408550ad0b043c62c56838a1614f2b40c501290559fe49d93f0acfb1bdc95155f1873a57c2b3bc3912ced59ee1d782a2acf31f5c2d4567785fa4932b3ac17f06f159c67fa8fcf087e3a42969c31f1e213fde96985a49feb3fdc7fa96712185583e028947d1ba7374c03e4e919d22583ab39c7810f3e1cc2b38c321065241aab37d5f92a8d232e46584c2acdb0e3c1c18c38acd7091ca1556698b0a1092b33c1652ab9200640087ecaccb))) (q (ReplayFast.packedGroup 6 0x5d3e0568492a51f12cc94754b9896e11d280ac6852ed53fce7f99014a96b1eb436652758de617ea598c5c329711d7646393508eb31d641c1875c92635d3cb4b909d0bc2426a3aec37d163d1d665f8838916610d7e201860506bd158eaa282f889e717bc2f2917a897b1acc17c44ab8bca1814ad041e59e7207847eb40d58be652d2068c469037224c406085630f421d643ae84ab03ca12bc27984c1097a17ac01e80d101aa49d29f4c0cd25f64fa4bda58298cd6160c9595679848259e2466c70702ce19dc06684c1119a14a26cac6b306363652972d2e5000559d638f967498bf110462f85a0a02b405484f5827802e003ca4452afa55e18c2c12c4e730470b842725821898a5f0ac0fc0af0cb60a92a52c5cd0b8a190a947d28f098a1054006800f294a10cac0ec8250005606e3f59532b0330c7c1948ff0a253403c18e9128af0308fc05c9780b02f4c4407a581587065d5ac09c383275d6046376878a84c74a0c12886b3021a210c3f482631c611c5e2ce8716b01f1b14189580da3e23052c05c0c12a3136f60bf871f04da0de2283c6b1021e36f20e6c1cd0a0e15b2c04c3b10625601e335971481f759b45b740f581ea080407d57ad8faa225444b8947125e5eb439a483982ca20e2c02c21b078d4ef63e981b90afe546294fc23f019a4a7c97045678b4a4ef42b3540ba62e06dca0558038f3e0eaac00c44f099d5ade9e389528573030433682b8a9a3179422094d0aacb0a8405396b6936b19e43ed95652f6926ce4da89b300515ffe13d9512affb5ff4b538b4caffb0e2c1c78b16832b06549e1c23b27854fde08c93f6aff718e431d85dc9baf375c67d564fac9e08b2bfcc7b70a794f369e680c2a25f17442e48642a02b3fcc897831d20295fde2f585e50bde47a2bfac66b0cda3302bf9c5cb0b86190abcec2592f3954ae38a8374a20f0bfc1b84f59a76207c2710cf59220e42741558f9a9afb54ac1344d179a2e35f41588e20afe3181431757efa42a0992bf6c3df07c20ccc18557eb847608fc55748cb8cfa232aba5c40325be53ba6cac605069e18c448b9215250609ac00282f68137094c04d87e89a5f34bc6ca526184a2498272ec6ab09d934be69782b11cb953262f894c92e955ee63e986692f720512b43c7d307164a3444a968711255fa635884fea3630e0417387090eae46c44a19602a36321e444191b08d371e043d0869aafcf1bc437185dc9cf339e4746831f1ce55f96307842eafbb0744bee495f92be1e02bf1c0b915c12cb61c7838516595f863c193792a115f7e0e98771078d257e4af889b07d55f760e68028a6f74dec1f4408381061772bedc21d0ae55f663b28572a69b074c9a647698ed21db42ee57d78a02320aabfc5ef2afd236e46d893cafab4ddc64157d3864e53ba6adc5191ab55f4622b97cf8082069c049524ba49611e23f7c4210fd61fbabe6c32929455526aa49244af1f1ac42ca859709f159862ca85930efe1622210c5990b2e108227dc5950b2e043c27d48f3915623ca9fbc6b905ed11de3248476a77f00b403e455b8c0a013c44f855b242a4fda418d661277e14aa375c0d72f1d04260858109021a20c2370c6e10dd64dc2be3c3e10e2a1f22a9dc0af2a755f0e03697c6ac6b0f4c3c947138e261d3a8f6d1ed04ed3fcebe18329063e3fca882c4412c69440e8819105087e3af2079c20901e55f2e797831f1ed15f1679b831f1ed959660f095a48e6f5f14b2c8736af9306bc0d49670af8f186c21957c59d5e3a9421d8ea6a7e70edc9f957c39f9a0c8483046c78d8a0c32361c6c70d861f2235ec32918b11aee35e86bb0f915bce11f87d92de60fb2be0c76707955efe0a5815901bd4a7606b929ca6131f7498457bd8e221c3c2ee57bb87da082444a882b27e95ee63d08780836b08fc0da57b78e0e1cd20dac1b501f1598e0b39662a7eb08e49fa52f1a5e25b82bdac7db27494b263eb838b25915ece24484ceaf631f843c557af8faa4e944808903128e24bc39697ad8f4a1a822b0c67d0b2a225444c889111c2527c48785610a515eae78583211e51418e8319046af53091c0f9408380421242040c08300020202bd3c42f2d965e9630b87c8af4755c432157a18d620022bcfc75f03f95e7612b82d8af374a9c16c577984f25de2bccc23f2eb55e5e0338430af2b08fc1f55793847e4d0e3ee934307d55c9e3ea9726af230a3cbba578f8cfa4e64bb982c690d7166433e886b058d5e1633b87d50c521a84496893311c25e12bc6c1b501ed572631495c8af1705cc0d85477807651dabc4c287050a06c2bc3c2570ba21724a085785919e5972bc1d51507cd5e0699580faaeff19dc0a2545b819a516aae4d5c90d4146be44a889110f6220c8d7835aaefb1bb43a7577b8dda1e4ab94c7d52e515de613d81b0aeef1bec3c9540d8fb24c26121930883fb0a3c3ee867903fa0b141008207281907f64328863110a22441d681fd26255dd69cb93992ee7233c4345771a60a218299dc16b1a6505163ee933b07cd04fe2f987f880070514001813e9ccf1f6c733576f8c165362ba8ccb1197a5cce2bf8bb0ab9357243964e5f805e397a1b4c12106d15a5e2f99750accf0e1cb33563d8e3e5a5a9a8c67d26a1544e38f963c89031db4240540587a250129eec43f27b9045e1fb811691a31664468547984aa544a9d4c3e32751) (q (ReplayFast.packedGroup 6 0x150c5418aa30e5a2a3c36797090b4609143968aa30fae05544a18385134e28ec9d28859120601c40be889d05ba282a547c5a302aa1e0a488c72d2bca1cb455187d70b46152c2a18a83073605541fc83ff1222250c4d393a51202251c6b2945492872a8c124808d10b20e1451d49118fae295c1c28a3b02e6250c488808d259d250e30f807108824af4c1e93db151d2446bc089a691db19f4b54481d84860ffc8b68fff021e000caf588ed103e1c0c6d9472d8b46152c528891113de2a6c54b87cd02aa207439682352c8a28d442c8071011a61b2396c54b14a220744f7821504921cb454998772e611cb64cf881d13de2a6c3e683fd07fe610453a872d14864d34c0c8a8703725462396c39b0a8629fc2cb92790f9a05541fc83ff0eae06dc4a1872d1acb1b3c28f481d93de2a6c3e686291526359453a881d13de0ff41ff934d30322a1c0dc951905c2267a40ec61f0a9629444f78a43036e2a6c3ab87cd02aa0fe41fd83ff0a3e150c3678a7f0b2e106440e821103564f6c8d39819150e481c22091a89acb611426d9873140e4d044cf491195362a5c3e685a302aa0fe41ff8245307e2a1c2ca87550a3e507c2a1854b0d9e290c53f8a51037e2444549881d14ea136c2699238903b2444549839b148649e44a18731070a28d442c8071011a267c16e8a070cfa227440e8924928749e44a6894311ca220c48796652d320eac33e815f146a0b94503826d06e1244693c98770c5256aa2d1c5a31aca27bc488983f150d24462d18a9b152e1f344e38553071e24445329867047657f61f488930cda59fa91cc99f13ce29949cf8a9a9223168c54b8d6513de2444549815b15361f341fc83ff0a3e1b3c54b9279138e61541fd83ff09c213744cf8a510aa208e403c948324720e1c51a49118d26244293cc3fb07fe1c1c38498529223168c6b289ef02b649e4549987715362a5c3e689c707f20ffcc1f851f0a7e2a1c3678a7f14f61d543838911128e0e3c3985279952661dc54d8a970f9a0fe41fd83ff14a218a4c1f851f0aa22a1c36794830b2a1d54ad58709146929ee2cb859514f5481e1fd83ff1de6155477851a787f20fec1fe91a69acb168c54d85a313c6271c54b8a6524f2267c9038a0709aa29d406b867d1ac9481e93c899f0f9a0fec1fe83ff308a29d490385991122224c49d82df152661dcafe8a87269a15ac52193db0f6e517c10d853d0e0e29faafec57f0cd24fc293cd85513ce3594c3b8a93071e588c03c84dd14a1481e1c7962e9acb1f34118985507f60ff41ff8d65150e4f6c2b581b304361edc3a8853d2dfa29fa6b2c7cd046261541fd83ff0b2a1d540dc820f2c02244c51a870730a1279e06680cb30e9278e1fc83fd12b11e0e1fc83ff0a3d168e3c192c10b4527561fd83ff1462520c535499587f60ffc4ca45a38b460fe41ff89d5309626aa4eac5a307f20ffc4ea984b13e527564ea882b120257f24eac5a307f20fec1ff89d529060e3cc25823d07f20ffc4f181670b6a064a4eaca39047a0fe41ff851f025a056c0c9816513a927363849667097a1cc23c1c9cd0f062a8c11e85a307f20ffc28f812d2bfa2404415838f03251e0e1fd83ff02ce0594c2f45a38d9e168c4e68aa32bfa24044a3838f0fae0fec1ff8731240e1c24c2f45a38b461b3c3c187d107f60ff41ff858513ce26ac4f993db0ad608f410d87b70a7a278c3839689071e35923c1c3fd07fe090c976927911fe24243a887551276226c2b59887137d168e367983f0b4615dc54595ed137d168e3e885a3307e1f4447f89091276226c3c1823d310f5a24c378a8a8f0760fc4df87550f0529762bb858114b9621631e828a9ccf187c73358838fbe1f4c54d588189ca13bcc3fc0dd099d61f63e981b4b0f710649a858798fba1a82c3bc6770cf261d653a9845140d0f0e15283c2b0e7136c269899f01762992c38c67914ed61be3aa87d30f05546605c9518b0db27bcbc0899e9bcf08843e44497807e17cc24b8de72a2d21b62f786b310da4fdac35c71506e5223690a9700814302844465869861e0d341355867953615ec5435865a48e15aac31c81b2b39601617e837306e21edcc02455b8ab616829e3d3c729c9572eae5807ea91b1554a4657018c125c02c30c7b70f19617e51d94831505617691b8a78b0b74b444bdc5850aee25eac2cc0230baa0a9495557d987fa0ffcbec53ff848203da2d2c24127fe1692c0cc9e7151e27da894d81922514ace12092b2b0af0ff41ff8a3d269a2932c2ac3fb07fe05940b39853946a6146a418a7e932b2614a418994a27342fc18e913892f725ecc1f8998953b614454b87db153961463ea87d715252a3e5478a9a95132a4c2bc8a88951f15e4547584fa17e41a418d907aaf8b5f147dd584d8cee56d24f3c9e70afe161454349e793de15dc4f3584b82b6147ac24c17d12065ed2c23c3fd07fe54fac22c68f07f60ff407384ceb087086c10981f4b0830fec1fe8685099d60fe0e493dab07b0fe41fd983ba36a3ba4c1cc43f23511e560738794b06f0bf4a95583585ba0a92c19d58f2442049491a5137a04a44dc19091e6b063199c9595693ac5a0d2ab0ec24528315716ae2961ca1af0914b4950cda01a423c19491a49fbb3f7486b841f219960be1c595e4b05b0ddcc15c6170e3e523a7fbc2370af23fdabbec4a70936390abb5c7e12ef9) (ReplayFast.packedGroup 6 0x289c50a89d314465dac2ba8e668b8f031406880230baa0fec1fe80cb019a27e4500983705fa2492234c8b7018a0dec2e3846930820b844be80d7132111a645b80c506f6034401185d507f60ff4234866712fa2604c1b82fd1212249610d84cf0f724cba333c667140e242606b8a748ccf0ffc1fe934d0b6a13543388a65150e4a5454945c781a2008c5058a2b134e035cc1b82fd14f2086c2e3986a88d322dc1bd80d10046616c2348a27141260dc17e80d7043661ac53b85c78b6a0b5e3dc82d7079511a610383ff07fa4d344848a030aee4bb447e88e9263e11a44ff84d50b8e4bb4481892f25f911a62bb92ed120624bc234866714025c5433885b49213035c1ff83fd269a242426a8a6d0aee4b42484c3ff07fa4d3452e92d0916f27ec50680cb01ae261451884db0b6a135451b86712d3e28bcc418a3525e6199c51d48818e2a0dda43cc0332b951cc638483850e6120a60dc857d30152006adf92c7236612847ce45c78b8e61c45004783944e19dc50b4735a302570a399c80100fd1c1611d96e08b8f19dc33e8a0889cf6114c2c44e1a45654b216fcee91de610ec78040d181a24c3c54b41ffadde242444d929081a307fc2a180d0840b28b403c898483ff07fcaf680d10a7e0814c2381ff07f60ffc068948305be0b8400e8015137e009c01184e709a626cc2ba84e089cf0fe41fe84b509cd0b7e16f83fb07fe0344a4181ff14720fec1ff94830fae0fe4b778901128e1c14367851f025a171c4d789c9238226c22e3c24307f60ffca4187d7288e057c0b2853d0b8e1c04af547058e621ccc38485c689c328e421242df8a7e034606882df13c6296216fc3f907fa12d20ffc0d1040a0fec1ff927914fe520c2a18a35138e0e1c0ff82df153a2a4cc3b870513de1e0c416894d0e6a18a427047838a86271c11883fb07fe520c51a8165040a0fe40c9812d026e288c37d851e8e0b28d4c238a870b2a49e42ec802713e6288c187940514861d7c17389251102599a16fc23b09b629d41c38165308e2a1c2ca870505be281c06b87fb037206fc4f7985914851c1644895088e070f4438241ff8a86271c1fd83ff290628d41c38165308e2a1c4cf823903fe20a48f984e18a7e29420ffc99f13ce165443c87fb13ee55740df82e5280a290a068c0d10a96081406884e114a207fc4cf89e7116e288c38383f907f61f6411f838b2de606d4b0586cf087e11044a2914e89c31f5c98581ff040a034445b982f130112fe21f852a83ff03442a584bf14a212fc102984701a207fc1fc83ff09c21c0c51144e187161c1c4f78a872dd6187c3148a9309b6023453a841909c2469c2348a6483ff12fc068854b040a27cc3c186cf1446294438387d907161cc44a6894f1296239444d892f03fe2a4cc3b972683ff1f6426d8a752cca07fc1f644bf81a208143eb88b712e25bbc4808947097e60bc4e989770f0627e436794550c520b7451344bf8fae5bbc484889b308e12fcb788a1c897f1f5cb7788fd118e24044708579270625dc4fc9845142e597425f867708d2289c2708a1492ef090c3eb832f11da285c26d9729144d25c645b854b308e284452689711376276a4b8c54b116e28441fc83ff029e147c3678243259112fe47e88c71202238425f48b787f20ffc381c6fb02aa147a25fd6650832082425f45b587f60ff4c3f40d18a420814c238027003a008c00a83fb07fa1c0c54585b5135a26fc4d58a8f118e23a44e38579046e26f447f8833118622dcb4f897713660344c3f89b681a325c41f780d092ef137c2a848b7935625dc05c9847137e22dc4d54a8f840a611c4df88fd138e26f63eb89bc93ef27bc4cf81b913ce1fea2dac5b5105622541c787d92a2116d610289f70df6059c1fc83ff071e16d49fc49cf819a032c4f09845139d27de3818a2323de27da545c703040a27cc4d691ef040a27cc51189f782ce0fe41ff87d7047a5c24a2386cf0b6927ce1fc83ff0df6612a381c31523de1c0c4e5d5e5138d26ee2bc93828e07059c38387028e5b28f403c89888e0b1f8c9c5470384761f641c683f907fe0fa466d8895025a251c6b287308dff282451b8a7711962952330cfc51fca0c7c7f645a3a1e20c7c8874205840a168c5518a2b0716579454d45c7945a18a451b432f8cf219f451384db142d08162d1872d23de081460a89ad04765a2444c890514464bb42bb9669143a60fc4e942058b461cb48f785c70bb21bfc10289cb283a2264482832f13e660fc54b8a8b0aee4bb2197c02707f200541ff81d713ed08163e98205065e5e0cb01432f8bb2171c2ea85cf07f60ffc38387091376520c4d742058da61f4c1f783f907fe507411d96a5112a2244b43879f0e061c14384882b10ee220c33097370a3e04b49fc832f065a08140b0824f055a16fc1d6887105f527de0ae851e928709dc1454783829e1e0a396c5a30bb2171c37f802707fa0ffc396934d307e0c441ec894323e225161fc83ff0352147a4a1ca232582274a396c5d90b8e168c37f83f907fe1cb4c0c814f0a3d1cb69688a9714462a1c93c838b0da661bc4a296028b471cb43e885a292234b442bb8585103b2934c1f89da8fa31f449498899120a5bba2d1c72d048624442d1854b14ae150c5418aa307361cb40aa8183062a27dc54f94cd0c5220744a189a7136a4fa453c9845141527de48889f70b46))))) (q (q (q (ReplayFast.packedGroup 6 0x2a4c4e4870d02da08f4484915d22ca457c9a386b10bde239c46f86db105e23f449b819325aa234c6db49098f32034431e8a370a822a040b6854d13922a4c26d8a5503e210f497448b783e24eba436c1f12bc91e6606883990f311fee0f883f907f63b34767843b0d563b4a3ccc1ff0b8e0b843cc80d10e2a0eac4cf81f101a210944bd86ed134d1e660f8823f2bba034438a863d0f3207c406889c713ce2944bb58079310606d23ccc1f107f20ff426e872d9ef629922e3c1ff139208ec0f895dd1525139e767843b1da511a60f883fb083b10f4220916287873aec76a432f896a13a20f8d30f03e207fc4e342d7936207fe2a680d083e307c411d8389261a288a0f8c1f107860b5a0f8c1f1065e0dec0ff823b261a1f745219877083a187c97f83ea883b034438a820505b62a6c4b28a06865f0dec068832f0e2a1bd41e183ab15250f0e11e930c87571f9431e874e865f07c41c183c285af0e0c51a41f189b607c2102c7e12e3107c60ff837b01a2008c2ea83fd07fe0cbc1c181f1030e081413682dd110261ac10d822305ca0a9c16c87b90ae61cb411d82d713421f744cc940924d50b5e11d984500f2292452a84e70b3203343ee820f121107c611d984507f60ffc20e81f1132a0eac4ea948305ad0eaec228a6b05ba4d0c54041f1883a61140f88989147e0b7420c929f148907c620e823b308a07c4518898505af033416b80f883e3611400e80150306024c06885d9004e09b416e888130d6086c10982e5062207c41fd83fd1322106477793db240e26620f8c1670476611423488df03e205f444b83eb26261e64af48a7683e311a4441823b308a03e40668a7703e206444158895262507c606682070476611409681f1139e51049358a79308e29b20f8c1f107a60eac3ab985c88d308ecc228813112203e4066931314ed107611d984507f60ffc51e8a2d13162924a418599019a292c273816708390cbe23483fb07fe0cbc1a6802303fe1754154801d002a060c049837b01a20fbc1fc83fd0b8e1d1413e986b0ff63ad47738ee31dca3af47528eed04a2016c304826b0d6219442f8952e8ff717640ff802706220c541fd87fb1dee3acc75c886d2e011fee2ec81ff004e0c4418a80d10e460fec1ff85ef0ff61b6c2d986b11d6e3bc4755805b04d621b66a395248ff724dc49f9215109e548c74d97011d4d1a8618d886c8b8f0344197871503fe0dec2ec80270b8e54ac18886f50d4203422e3c0d1065e1c541bd82230b8e1d3c3f287fa8b8f171c23480d1065e1bd445b48ed9cee3b0a45bc1ff06f603442ec8027062261ac130823b07122604065889d102605f44318897280e0b1a2e3c32f06f6171c1c489f88ff747fc27645c781a21c542e387fb0c7a0b8a3fdc0d10e9e1bd4068446988d225f403c89fc88d311a400e80150306024c3fd8079004607fc2ea82a913120a3c13e83f907f64414881481d888244223fdc46904c2061c0c783fb07fe0cbca4181ff147a262c52580cb0b2e139c10788690f070a3c16144e7837e06dc40e446981a2007400a818301260dec234807913fa139c14546a18e9e171e3f282e289cf187c31e8a55136a2942234c1ff01a20dec197986b031a008c2ea82a91312262c4be85d9004e0c441fd828f08d23fa419b90fe88d30fe421e8fe7066e43f2197c383040a26144fd889d05af05f448193a7146907fe1c1832f03fe0b5c4c2846913f628d43ef84db040a4e9440c889c89b71524068446988d20b7451b4469930a08ec06887dd146a4e94481817d01f2152410242d7870607fc16b83c385c228da16bc23b275a28d20ffc32f071208ec1ff83fd269a0feca4182d703fe260450e8a1902ce0f0c26d85b509aa24945138671142a288c2ba896d3062274c2738a2a8787260416d8a1707f60ffca418a1907fa4d3450e8981047627e451187df11da284426f85a9142a23f4463939a83ff0dec19780d105fa61ac136983704361c54b2d83ff07fa4d340ff8a870786606496841ff81a21c54b2d82fd30d609b4c1b821b02be0ffc1fe934d07f6520c53d823b03fe2a6c1e1866713dd0f0e01185d5078507fe06887152cb6620c0ff42d781a20cbc1c4823b06f60b5c23485c7096e0b7451387830fba1fec49986a10c3e22dc03880f902fa251245bc26d05151fee48297b5144511a616b832f07120dec23480d105fa61ac13087152cb6620c3fd93a511fa218c94e939514151fee06887152cb6620c17e986b04c2281c94e886311225e52234c9f9124a0ffc1fe934d07f6520c53d8a1902ce28743fd81b913a622dc9cb8869120a11a245bc28d255622da4a2c90308d122de515939514451fee11d87fb11fa11a69d28a2285af0cbc1c4837b08d20b5c4929795116e2262492c7df1445242644c9794916f2414b778a2285af034401183fb07fa60dc17e821b044661ac45b82d7099d22de06882fd306e086c0af87152cb60ffc1fe934d07f6520c53d823b004617545368a790cce27841e1c3cd0785199e0dc951c88d30344c228666865f0e2411d838306f60344197984508d2033451886678b8e285a234c38304760e24197846905b62612234c38304760e24197837b01a211a42e3c2fd04da61aa234c38304760e2419782db13010cbe1ff83fd269a0dec06888b70e2a171c234965b13f2260450e832f01ae285c26d84d509ce) (ReplayFast.packedGroup 6 0x48b4aa34a3784fa0b6251ac38b2e064a3200ac0152ff528c600a97e6810700540414769802a1da2517c0152fb928b600a8f5894570054bdf4a27802a4ec2511c0152f79287600a93528dc300543704a19802a5d5250bc0152e0d0c0600a8300942b0054b7b4a11802a5b22506c01526e1282e00a945694130054a214a07802a4ff2346c0150d19281600a93c48d0300543404a03802a4a22500c01524e527fe00a920e93fb00549064179802a05e2014c0150051177600a85dc8daf2254448887b11061b5a4fdd7ab1e7927e60b392e893ef19f481549f38942129c86e49f184b6095c1ca986a93df096c12b83932595279e15682b11e7d278679289e12085278e79289e1855e40ba4edc10d0d6651e24ead0cb05563d3a4e9c23b2ecd273e12c975e880b00e420249cb80723cda4e4c6f5068d271e10f8de6937f08fc1f649bd8cf261e24ddc7650f1526de2f394d2936b17d4bb749958fb226524d9c7df2ddd26c60929808935f179c68149ad84865faa4d5c177220d111e223928e934f047cbf640df802a0aec17580de93430e3c5fe499f806a5d824ccc7cd2ce526561c78cb693230e3cb06498b8fb2470241bc389106d262621f960e930b1f5ca164981870657ca4bec7df26810fee3ed83fa92f7218493b82c692ef0bac45bc2bb05c520be1708a6686b322444318899019608fc9568359041d106e12d8257073261aa175c82f05ba20bc16d930f15221f7441788b714e219dc4b9825b049a095c12c899d047e516cbad97932f2a02dc05c80b305620abc3348e9d113227ac81790471532206c467940507a648dc9708a41143e013cb37841b05d525c67ec831920d925b6334975a929b1becb1a43a788b212d21abc3a706aa0d5c92f494baf820f524a2c7d32f2924e633b97569223056c0f9490984b60964abd42eb85d635f2473c23f2dc1234612c8f56918f11644ac48b781ce1a3cbce482f940a20bc986486d89a60b8a417c24314091fee33b879984865d6a3a0d1a121160c7c891472d8afe61ba37fc7cf0cd21e0236bd80306b51a260aa834683e3074c0f8467b84b609641e792cc89871a2416c446b8fb206d217ac419118e237c26187a52bd106ee00a808d2ea9061e359843d0c1217bc01983f1009e094418d834f2e02215c42a921b115e201c45388711216569ca5f807d080e38c417a867b08d603340c78187037623422ecc52f2645175658f86691645171e39c87410f9116d66388b8b0afe3192279d32309b760ac998446987a207d21fec6050bce18c21e1c03d07850fe6388861c87df00f408783c3aada10220ffc60924c107c612d82590ee20f2a0dfd19307c903463ee9566804f009c76c843f230d009e21e843b1dbd008e11d92f127f1005600a84db10da0fbc0df4015804e034400a839d10da288a00ac0230c3e07fc00a81f110da271cc3b950b30f1008e01181f107f20ff426f84f28047040c01185d505b60a940f883f9078621b4710846914a1157e2f78408804f07fc01343ff87a24e2a013c027002a07c406883f907fe1f74af2823b30ee615466d975b025a19a454d86ed0a3d0fee120938887df615452881f1133e279c03c823926ca4fd216bc43f229d00560df801505ae01e40f895e5133e0b842e342d78f3207c416b95e514690b5e0df823b116e20ac44a81f107c906fe068854d004f07c44e5401589b60b5c26d8a5507f627f400a80c501ae6104524401589b629442c9801514221e645168165047a0fbc52b81bf004e276a0dfc1f1026e4f4c0d981b92fb22932013c4db002a28443cc8a2d0bb2009c18783ff280a36ec51e8a4d037e5a2c9f143ef89b60fba1fdc4db0dad005600a85c6803b3e0421d8f78802b005426d801d07df2444528401d81a21bd4068839d09b6007452a83ab258a295a00ec3fb105e03441ce8799003a282c54f8a3b0fca157c3898a7911962a0a00ec0d1073a20bc1fd84db0f321f84b8d8713002a2a0437f85b505c50056068839d105e0fbc23484db003a005447387fa8abf07c41fc83fd09a613ce436872c87f70fbc41780d1073a0c540f8872307fe0fec8b6855f09e645ec484973c8abf0344377855e921307c449f884f2a4641f21fdc3fb07de136c21d86d785ba29521fdc3ef105e03441ce831503e21c8c1fd83ff22c6457c2f2855f0dde459435886d71272488c31683fb03e24edc83a455f85ba2a7a1f7c3ef05ba171a1f7c0230baa0a94068839d03e20fe400e83fb229e20bc8ab84db002a43e448483ef025a157c21f8ecd0b9f069ca44455f83e20fe43cc801d0b9e09dc86983fb229e180c1ff915307fa45446f784db01a21c8c516863313fa245c15e87eb24ba0b840b6898b051e07fc11f98571362157c9e943ef81a20e740f883f921f224241fe9151014a0fec8a78799003a173c13b90d300b6094441791570c060ffc8a984db0e460fbc00a8ffd021e251431989170fd200bc1708ecd03fe024a4a2c3f901a20e740f883ff22a63ff4087801d07f6453c4179157062a136c00a843f1d9a52248398183124b24c4a3d490983e203441ce83f9003a0fec8a7882f22ae136c00a8a55087e3b34473c54d291120be06883f907fe1d1428f80d10c7a2a4c417839d03e20fe40ad915513e22a242c29847153d20be068863d0f3228dc3a2839d062a07c439183fb07fa0ffc2a0854d1502)) (q (ReplayFast.packedGroup 6 0x7ccabc897e930725dc110821903e613845cc81e10de6322c33b897f0f761ecc3c586fb0dda217464681370faa2d244c18d330c52152c62849838b3a13846408221043207cc4bf86ed191a1c1c367859b1906164430f850d2b56155c694497f89c2166c4bc8c8f190615fc5cc497992ea2e7c2bb8b9692ef372c2cf846109c925d62bc8585191125be270859b113b03c4602486187aa217418e8ddf075e0ab46e6485d89c2166cacd48339ca60ca46c748158fee359c6a1831f1a911fde63f8de9063a3692379c4e10b36167c63c8c7b0af22e4a33dc10d1bb113862cf859b09c2122c33d46e58bc6179c6d246d7ab0e3762270c4e10cf719ec69c849f1c8919ee254849d1a4513862e1859b0b3e1234270800f082a1164270c4e11c4a12a468d44e18946129469c440b974a2e521acc6ed25890d562c0842486a75b6419496d485ef3c841948f3a85df3f04155911285db1bcc37285dc849b103463841f189c251f20f4c327031a141a08cc5ef09461dfc3fa840a8223074c3b89557078e607c0fd934c81e35acc600857b181d033e5bf857f181d02fe44e88d105d6267407889a512fe19ec1e9898712f208d40db80bf1116226497c9372817f0bac08880cf01a603c444e897f11a226744d283d312f219ec4c381b7051e08d44b7825b049a095c12c883511ca07c40f480bf05da04644c1967513de27c44c989752872268a0f4c0f1133a269444e897f05d619ec4c3828f04b6096482382b121e502fe12680f1133a2694468889d12fe0f4c4bc825904b625bc11a82eb0cf6261c14781b70222034c06781e903e202fc3fb887310ae1fa4422825705de0d4c12f85ad05ee412c1a790ca86a72274078897f133a2694175867b130e0a3c12c905885df095c12c82b1205e273c1a794fb04d507c67938f5303c600ec08687e91ec22114b9c41e985d6044406780d304122274078897f11a226744d283d312f219ec4c381b7051e08d44b7824d04b20dec19f839107ca260c44986d710be0bb417781f11e4e07a40f18f63056e00ec942896083e303c444e897f133a269446883d312f20bac1ac82bb018221b44c64111913a03c44bf88d1133a26941e989790cf6261c0db82eb051e08d4536811106f60e6c1c883e512ea260c448816510c6083c3d482c4822303c444e897f11a226744d283d312f219ec4c381b714da0bac147823504b6095c12c8111130607c48638dc321de0d4c10741f184ae09640f8820f06aa0d4486441f184ae09646d3834f1b890446078889d12fe23444ce89a507a625e433d8987036e29b411a825b04ae59d41b8899302be165c10740f1933a22741ac80f1145204443ef8a1e82230bac06597951122220c0888a5713a1044617580cb11a20f44507941314364dac9ba8a1281e30bac065835911a207c433d83d301e2275c14781112f2a22444318883058a504c3d089e526e606cc98e937513b9044646883d30fbe27aa078c1f10cf603c440a8111113120564308a40822302e4c3182ea81e302e444e823f05d6032c12d8259051e06dc42e8f271ea6341c53685ed106a206c10781e301e204440c2947a83e308fc4ce82eb057623444bb8a4703e20f341718a8d13ea02e417580cb102a03c40388833113220d4534483384ae5e541f287d906f662145504815951a27d405c8815106629a691f8a9892ef267417580cb06b20a3c4bb8a69102605f44318897058a1e6cbca4a6985d6134c9c280bd14d129b6175828f10d2222c527c2c50f424dca4ceca6d133a293c9878a60949f0bac3e9934114e2293a4cec98d133a29c62c092d094db25dc2698358949f02f45304a338ece495a4efcf2b1f0a0c7c7b2498f86523fba4b9d047055e41b2484c2af2189227644e8909133a60bc4d1490986b225dc44e930f05d6032c2698a9514c222de3ec9374913b25dc1ac82eb0836134c44e930f1466298411f837d017a0f94988938486b30bac1ac8693116d0d664b9890906b24c3c4c7499782fa225c430498f85d6032c52089eb14ae1f2c3e987d915322a543b3981092e724241ac8979133a261c0f889970af24b42484c90912e5219e1478867287525ce1ac82eb12f2263c4ce8237036e0a3c9cb886910ca241444293730f2e16a2484c35905d6242453889eb051e08cc05c939726b64e12484c2eb01960d6448489df0fbe295a484c2eb051e5dc21acca6d06b22276987899c86b323441758359261e2a6453883d114820a3cbba939708ce21949bb888528262a121acc359261e0bac53887d326825e5444c88911036233c431889d26a24a74016825704b628ccb3a8a7d0832293c03882eb0cfa25cc1269701083618fc42b8a950516201c1c894bf0272287a1acc2eb261e29c43e985990cfa4d04bca88991122224c467886312764e649cb8a75148224240f88751150a0abc48793f10aba0d6253ac28f05d527261ce89c894db4c3c5484a6b843e085c0f94a6783925ea2532c06b227929763e786d307161e049bc956294b31bb43f089ba94af02e499f4a55944e07ca234c1c708d1294607b879b273a204a526d0910642417a08bc117299d292e0728028949308240cb4a458fa657f2521c1b9046e159a000c001000a050251fc10f09fd28f62e886110c1e01bc0144a3b846e60a23d8c7bf0f621d3a31ad5f92e0118ce31a85ab0c65184e30997a49473) (q (ReplayFast.packedGroup 6 0x37a2509d587081612542ce859b1426041c086850919ae37a4357843d031a17bc92492e5114a075c49394931605284e20584951426286c9418a0f19e639bc21e818d2e75286e2058495103e227c0a09249031a33ca509c40b092a335c6f4818d1339283e359959f0bde49244ce88a5070e51924fac05313ca147cac38df11aa2389c6ec8327021a1acc4fa8a0f19be06340a08825127a25847124a0f821a014c6f8832711f20a046d7860900b60d3c718886f243609aa4facd51007636024f7c9ef007a00cc66649ef9aa200bc66f49eba50e041c6d48339061d27963a28461044e167410c97890aa127766bd8d4f064637b24c3d287021e382a4bdcd8f29be350a47cc9d11b0a274470b80531be6102c24a85f3007e4944454884f1a0616446a983250a3638e2419c88d113d1df6a508d7687df17cc191859084cf17cc18b859082d701040ae416999e61dfc678405384f2014a084c40b092a100c45289271152209c19086b311de1b740eb87751065014e2ce810900a605ac3a3816882d705ac6688d6b00a6042420584950b3a145c3a385511b02060c13389871a65099e6c08d6b19a2102c24a82671b0a10f4a2542678b3a167cbf2416b82d60a14699416b8212145c3be82670bce04240b58053081612542ce850d0e8e15440c181af11f2512c67383ef03c2332a47cc0530b3a04243a38551035e060c286877d04ce00ec0b58e1b19be043c027807f100a208c09e87c583c2346a3bec2670212014c2ce87c10b3e1d1c2a88183035e48f43be89dd19be0cd4360843f1c2e10c400c928b061d1df62f3816b0262102c24a859d0b3e10ecb2a85910882227c18a8ce119ae485421886c100920064c3442678c3e3874084422b8efa31a2029c1090e8e014c6bd8e1305623452029c2850816103408482270f820cfc26f84dd0a960e841a6837900a60b8c3e2822b2b060b62029c59b0b3a557c699813100a6102c24a87c50456075c17182bb05b2099cac983af10ae0cec1eb88a711f2372c3ba89a512f616324eecd81247a3762419c59b0b6a381c2bc8577172120562cd859d102a557c4198d5693af11dc00397e893a316742cf84552fc921fe2f8831f2e99217635886b313a2363a35ac6490c963624ac98d6e82130a1408480528cf716742cd8de52abe39422c8d65526c25492084cd330dca0864110867b021233fc02c81e1025a07cc6d2840b0f761ecc2cd850b096621743c58d9f0efe2eba084c109021734fc1588e6e82130dec084946708161034194803b2ac2097ca3d884b0306249c285859d29aa34a2084cd330262102c24a859d043208842c8805903c200dc096832903e6316412f8005021a042c422884d10964854412880f124e406c1358003133e032c11c887f02122e9cab786de8cf734cc37289d70d6a389c68d805903c204b4194851f18b2561c33d46b593ae34cc372840b092a16742cd96551152213ca9286b51a7e016409695730fed1ad619480590d69275e6d28d8119fe016409689410a3e2746ac38d72939f007c28449a58bca00f492849a399ae16846ec499da49200f4a93498d88c215424c3c441289525fea9285f326c259524bdce1b0aaa38622adcd330ab64cea4bbd55f1bed25be0668677269d18f62cf86410c7a13b235ac40b096a1ad469c46f3819a251411f951a8b77090c3838a3489c3035c33e897a87d31c341be82e7235e0fa2205c6f3081613842dd9577180121861c18c268de7102c27085bb18020864110891112fd16ee2cd859d0b76557c4b745bb8b3613842058c830b762184aca86f290c30864110886112ee14540f949778b3625be270840b190616ee4b789772b2616ec64d8d9e92ef2e84158885c92df34e467f8d29055a15546e44861881613844bf86ed191a1eec3d98791062a08844b788612b260f2c1ea496f881613845cc851512ee25bc67f497783c256b24b7cd0d19f121862cd84e10816320c42e859b09c2102c6418ba105622e640dc87bb0f6625fc3c8831507161f649dc831d10c215546ee485d9b1215546c746f38b3613842058c830de62054287885d0aaa391c18f8ddc90bb394c18f8dde8de736242aa8d8f2b0e143c40a440b8b36138420586f312ee25bc4c6885c92df102c4b74977ab022be24b7d57712fd102e379840b09c21f042cd95e506f625dc4c1838912de0e3c4c386f5075525deaf286f309c225dcbfe87bb0f6660424c9cadf0aee2b5a4bbc7bb0f66516225dc04f09751bce4bb86f2930f50dc64a497784424bba379c6f309c21eec3d9897f0a9a2e74af2838b2aea2172379c4e10b3625d42bc86f30a9a321a379c59b0f761eccc17957517fd102e270840b12ee075c379930f025a322c33b859b190606e46459317046a226441a81e300b2187cb98498591364c5a4bbc40b09c2166c4bb8985190a053c4c38983131a056c4b7498d871257924c3c12d0b3e31eca178b490cee08eca86861f00b234e24c2d5850815260e6dc8b4692ef13842abd30f1731102e2708219044207cc4c1897717361eec4bf87b30de619dc3ed878b0b3613845cb840b12fe164436786fb0dda21745ce8707130e2be44c689852852155cad4498d844e08643e0837b07022e0cbbc8376930f08f41c6970892ef088410c81f31306166c270897f12ee167c2bc84e5130e1bec42e81370a962d1a4c3c2210432) (ReplayFast.packedGroup 6 0x2694454884f007a04640c182270216380cac3877d1ba9089e2058495019e372c6998053043237c42f282270f824cec13083771aee164418a89dd063a3754360830d075e37fc1568dc6843304640c180cf00a6102c3d9859d0f82103425d411988ca145c02985230232033c69984652676149491e8dd5025a179c2cd859d2abe37dc087947b13ba1f04113826106ee1b0418a830d075e371c1fb803b04323364127840b092a37c4b2a8aad113e22a46f9921500b6551c148800a8a4b148c02980cf00b23442291c0cf08ca387402987c1044e033c232933b04c20ddc69981190bce340c191947b109a041c41286bf1b52261c36089ea88cb033c69981190bce102c24a852308ca14940968323247a147c2c886d68a4b119408c80cf1b96016429283251a7d14960678d330232119429187c100a61ecc3a785e7081612542cd85911c4e1ca460a815502b62c045b2857916d511960298d11081612540678d330232179c02985231be25954454882708ca0162291c11900a6148c06785191b9634cc08c85e7064626bc91e947b109a212c0878825124e000c0f08d3f0e521b7c3bf867a8977145cb14446580a616742cd81e1006a04f4292810f12ee375208cc119019e34cc0298d771b02145c6d2885d19fe01640f097d3064e607449e41198432033c699840b092a1794232803d19a212ec08c8e291b0a10ec20192df0ab504660678d330bca102c24a8439023112ee0678e1c823304642014465819e34cc2f282190816125492888a5124e11946688e291b0a10ec2ad933b0a3612ea2adc0531aee033c69987b30f82166c3a78da50e5221746348c6f0aee47ea292c053021a050418c83211c0513de19092dc88cb10e40678d330bca102c24a9251023204b423284bb80a635dc10c8cd1019e34cc2f2840b092a494445092231152209c44f9215026218c43948aad1b4a36142869701070225ea08cc0531aee10e44509223019e34cc2f281311b9618c4394811888cb014c6bb88a5124e033c699933b1b4a1ca442e87f68433102c232840d0432360401984f68433033c25d840b08ca103421c82191b9600c427b8525009e514428d8e268a4b149499d805128a2389a27bc0cf1a6612ec23284390262102c24a855b12a6317ca2588a90e5213da25dc40b08ca103421c80cf1a66014c24a84bb1be1119606782191b9634cc029840b092a14642328df1088212ee4a98033289622a425d8dac88cb033c10c8dcb044216742a881550a32146c699813108161254232859f0e520c9462f8d808b3f033c10c8dcb0a32146c699840b092a389c22089530066512c45484f79bf612ee40494be88cb033c6998c150e52389c6d2841988820352110c0cf00a61ecc3e0851b0e9d086606780530f661f0409682210832119410c850d0e9d119609682210832561c0678d3300a6102c21c840d08ca37c46ea85e5021a4b0c18e8d7688cb102c2068439025a088420c9587005e01c40678d33092a11944028809104622a44d1810d06320502232c02f00fe13dc25d4219825a0864113807100a606c42ce855088330864113807100a606c4067840b092a042c6fb855b0a2e386a110c12d0432089c0388053036213c40858053019e4cec0b4c2610515042e067805308161ecc2ce87c10e9e50f42a840cf850e033c28c80530442042c2328cf0821710640678519044205a4205810b0c7a167c2598d548c7b0a1c671959319aa0abc665459f80a6102c0c684b31be905a61108287019e146428b805302d211943bf8e03031a359a232cd63031a37fa110c0cf0a2e1ecc3dd878b0432089c28c8053050e06c4110859b03e62c0a20cc219044e033c28c8053050e06c42858517081610344e887bb0f6616742cf8e2d1aae37dc673818d08ca1e2c5ab8b5f08322d12232c0cf0a16145c729877f1ca1042e06785170f661eec3c58519081610344e880530b3a166c2cf8555193a31ac65484191be638e46a983270d6236dc46d8960821322ac4698daa819f0a1c084851b0216389c0298df1019e0c946c040cf819e042c66f81090a36389c2878e1b0d6216746c080310be2097c42589270db61c8c4c640cf8216337c084851b1c4e143c70d80531be2166c0a781551b0200c419294c9019e16142bb8b7c821718f4140810b021218f408c885d034e167423285510e4623e46b586b50fef1b546cf46b58c12094442e85ef07e624dc42186b51b3d18f6085863d19a217bc47c840b092a167c028843d2b9a03ac2308e5c8c7b042c08481198a363692085c1190212146c20584950be61644192810a82330424287851b00a6102c24a859d1bee380c35885ef0232336423281a70aa235dc3919655114a249c36a8dfe8233102c24a88f9087a042428d80531c0617bc4a488a9101200cc47c805100fa0464075863c82331674a5f81831319042647c805313ca147cac389f5021227bc01e87f71066380c6ea86b3023237fa419c9ef007a561c140840b092a283c6f48dc1069e20cc92885f31b49283eac3840b092a17bc50785911ae5283e924889f2506043450749ef80a6561c140840b092a352c6b38d491a8a17bc1a788332caa350a084c9f5044e014c4f2851f2b0e23e410c81b113de04246a58d671a921acc18d81191ac50426ac38053142633647018dd5087a17bc23081089427561c50983270632)))) (q (q (ReplayFast.packedGroup 6 0xc3a6aac5490a960e826a9cdbf1585354638c84f686eb1edc1d983749a9f0f6cb4f83d49a97420482e83211f91351e6a3975908825c7a683d07f1a0e40021cac715072a08126a4c7e10d890e4e1c993449a8f3e4c7cc843f1cfd051e1cd81469a8b1dac2ee47178e2e1c6c2ee4b7b8b0a2dea6a1d5e515a134fe1c28ac49a7344b418e9012957b2a9c1c18abc89c71544271824a9a67398403f46c38d86147a0f8c5e30e5207c2697c09d279934a6b6e901c9a473c5c79084991e31346e33694248867184c21947198e3a1c642ee4d15854e34462e983129a1b195c27b4d07863a447267fc65b254e0bb4b164cf98e761d0c27b49a196d2268465d4cf39dd643ec8d54cf1a0e641f421d907499cf3fcc74884411fe9338e00f81808a6f14dc2a84ce1954e2b04a248ac2972f13dc1e5867b0e4118f631e81ef03da2e5a66fc3b507a933661da822c99af0f3c9534cd58f8a0e84668c73f0e9613da666c6c90ee52e0e7c68b831f0d332ebe18c88828f08541118147036132de7659141087a450a29dc06b0a7532a605380e8993b544c2a84bc7978e0e0c5874c9ba5b2050a644d6332bbe3bac21d8ef4990f00cc2f29652903b440c643881d1d7d321e21d843d1d813216511874e972b06740d2822c804f009c5ca917e98ff247c3174c798e52178c6ca4c758c3a280262fd3dd12a530b63948fba97ff1f843c64bfd8a824c8a5d7c21d042a07d25d2c7b70f5a1d3a5cfc033009e2e7a5d0c43f2ca52e7e03e95cd0b571ffc2d58e04973b0c8ca3d4b97830208b235ec10f0d792e568c784411db52e4e19480d4971345341948ffa9707110473e4b65ad6e53925abd21f2a2d2c2629a843096071794ad04af9a11a11047514adf86523e42556c32929912a8e027860529d12a860cf81ab04592a7e1939090953b2c241c78bd095373ce43948f3c9533289c1164a97952e3cec2f08f38952f179c2f68fbc952b091c549c1c703e52a3e10e822302552a363f08a8b94021e2a544c6772e612a1e37a92ba950b0e1460a4a8387ba2a06b13834694ff1da42b54a7d9b66207a07dd66d2da203ea53dc383185929e644083770c1a190a13fc5f104fd29de2f685f1205929d63bf94c894db0e146104a698d62518a17bc2f71f81299633d830e92230f5c48883da8ad315a45264a05940a29947d182ab2215299615682b11eb5293632b8492948f1da42b842a987820aa2520c10f03c200d4084881f0285275e2f4864907ea1554358890d0b7e22ec46c89d6941328240148509090728bc24180b0945303f41164a1b89ee1e2c1ef83d894273cac83d81e11f91283e241856c940b3cc485282af209d280e82a8f37055e42f24fac4b3142d27be2c28577171127ae0e781cb005116ce2d986d10c5914ee29d93c093cb02b424849dd842a4d624e8c3e102e608b20a8c2470c29051e0a3815101bd26968948a4d1f95268e0e992a6930f121c3b697db099d25ee1c9814c8bb311242ec4955875e488241dc4f700a6319a3c2c0df05b10be6164981e80d301a4032822c80ab17bc01c86b307e6043492481310642223444f88a50462490c0ec9283124e567c17c86dd02ca1d5c3e6878512aa24ec04d805510752546028843f12a125e601a81e1248925de2f1921292a30634017807e927b50fc0bb850891f317bc97348db8642567a446c8ef2536157a42ec0ab0459123eb0c8c530cda31d2246c48f091a195c2b7405380a62992309c0530c25171e02985c68d8f014c363483380a6578240ac0532c391fde029964e8f93014c91947c580a654e23e0c0532ac91eee029980e8f67014ca38477d80a65e8a361c0530d851aee02986ba8dcb014cbd346d780a647b2362c0532f8d068e02981a28d7f014cab846b580a6496233dc0530d8918f6029940e8c2b014ca0c412380a6048a2cfc0531409167602993a88b37014c933459180a625422adc0530c2914960298a028a47014c934411b80a6046a27bc0530f9108b6029822c89e3014c36195d68977014c532843288cb509c4bc440bb03e1a8a201c6c12a690dfe2a48c14852318244214227800a51da110c1b91fed08660188dd0826317bc27b41198d623572085c03129e5033e00f82a680b300349b740539a5e014c28d810a80a7042c11080cf0232060c699840b092a167437285190a1e154421c805900a604c46c08d8f1b4a1ac4ba5413180a6016408c8183021608842ce85510872143c28c80cf1a661b94098840b092a16447138e1b0e521ac410c405380b2042c28c80cf1a661b94029840b092a35dc2c88df080b3033c085812d00b2014c68881190306042c110859d0aa210e428c80cf1a661b94098840b092a0e34318891d114e100c6c083251c4d086631880cf1a661b942058495123a246c4538927080653bc713410b8232060c113810b2b0e13c406787c100a61ecc3a782191a66102c24a8815068e1b9460a87291b4a142c2c88e26844f04640678dcb0432063469985170a1a089c1bf838705222ab42328d811c36179c08787c518b111960678d33081612542f289a50b222284a5b8d848523033c699840b092a337c66885e50b21089e28b8219019e34cc99d81191b9606342058495044e269444f88a9242a213cb8089af1b0a2ab466842279b02337c2f38d03155a21144468e168433102c24a80cf1b9634cc02982191be2) (q (ReplayFast.packedGroup 6 0xac48dd504fa09e10d2877c31d219d43763ec9401272d434e9518c749ee33f047b88f3aa0c739748319098a1a322746ff50c98be247a2863c3b707ad418e8dc831f22552dde33c867716ed41761b083b1045941668f482b11f7d3d567aa908ca0ab1dfc85d504fa52e184a825c25b144d21d63df8874a09317049714e5986224a943d9412182423962341c6830c3940be3e187b50e9d406eae283231a454046831905aa0170c7419490d09a5328342674d239a4634a425084a720213ffe7e890b1064241927fed5e517f53fde35192209c5b5b5c3608125824a0484716830c9fdf194c24843d9aa860f62686c7e10e9d194e3298d0c9fdb526c2484fe9949a52a43624fe78ca6195c6684fe5871e5a9a7b0c03f1ec12e462c18b909f271e849bf4d5187c235427bcc3bb1ecb536c1894da5869636941a34e39807238e27b0c03700763c5a7afc3cd04953d6e27284cf14ff54ecbef94ac8a0b141453f4f599db632f2649d143229210ec8a04b9b9736322cb348c929c271f647094f55a24a0c7480545b98bca16e42044ec3821a35f26cac1a71b29321e21d8c868b67178c2d946f38b321bca521c5791485384e1c7968c948b15ec52240a187e60282333c2350ccd36e611d8db8945b23445164db1887e384a446c03d111925d62c189748e631f643984a378d1e28da180c71f0601283e3648ec2930f1a1c4c3497b8d8236c20e8c1d1141d023e0bb9332811705cc4bd40878116021c04780bf0051156e130855a9afb09446be46678b2a199a6dcc6793029336e11d8cda93630b8405f8db88347029c05581a28d530d1c4d8834a83cf08c40f346a58d4a1aa44e34c4b980e4d445df48378fb220da464ccb519462f9c4648c4a9ea71b4c793c7cd2fc13be66078c07177e23245fa4a1dad3a28725a1c38916853bde1be96c498533bcc6148a8517d530a61c5969518513bce646838b18013b3ebf28ece965b2cb465c4ef1871e0e1459a4eef9dde2c741be8b2e9ddf0e0c1c48bee9ddb51a41be8389164d3b9e5b68383186d21864308b48947b30841c18b408a071834307855102f214f42818a3c9cb304941164d2b9a56128c2528d349a5739642538d2a99d7007c0e78cea9dc71f943a74edf97de3054b858b7e9db71f4c9bd4e838dee1a026bdcd7b069136e63408db8945328a474184991d1528a6253849b1df11d7620b875c8203040451447178e2e13da76cc23b2d0d3b4e3f187909d9f5b4c5034ecb868e0f3c1894ec387660c32760c5510a1e520a75fc3b306621eca0a8c3dd02a20f5a75ec7df2bf53aee0b393549d731f641f3494b92960f7275bc5510e3e5a0a703ca271c0d156e680855a9d6b52ac0ac8e609d3b172c2e987210a4539ee3098d649cef172c21a4e6f952a0f5a635c3f9146127be3e9878126f250722dac5b513de2e442bc8c6a9ccf28bc2b64e61843602c44ff4e5d80724f342024e51815639421e2c3c9039629941e24dd79bae330a729c3e113fe00a4116812506f13946671822c93cb28bc4f2486b81ae21aa723d39111f5274e0b289d287270f741ed82fd072539162be857918a138e601e8f0a8e371c6c30e4e318162289c0e783da9c5b0f7c1164e298dda5ec2713c0312899389630296112a6138762f38aa29c3743dc83882ad229527564ea90429c3300fc2554e17855a0ac47af4e138bce00c4b294e0b86723422703c9eb07b507a601781e88be717ccb0a4ddd82f227fc6ee4e0587ba0f6c1988d7692831964151405592820152701c2af056235b26ffc425180107fe1f981fe9bf739ec75082b11da937de15891589beb35ac3624df39e720abc82b46e58542338c3e043c19baa0f7c58483c10dca171c66887129613014c584822c9be32e9438986e49bdf46247708441234520766a3881d055e32226f6d30f180137a68258de9055e41226f4cf2b055a3d526f3c5190695369e15182a10b86369a62bcc5118ae2e1c2c28de5a5a2314225dcd6b1baa0f7c3098dd5076a12ea6efc73719120ac46a34c5598aa1b4c62b4ddd8c1a1c826ecc06f144d375615182a10b965ad26e8d4e510a25c02611cc2316860e145934dcd8d920d1262eccb3194231244648be498470e0c1c78c22989b328c9cc8be6967b317459e45bb989a315c5fb8c550b7631426e5d5e518a13726b9294a69b8f08e45594dc58e324d126e1c39b068d370605595ee9b534af4bc58da89b7f150c39086c38d761b0a6ddc01f054136e632e85dc9b67085c11281b087970f741e583da981b02ac1534c09ac0a08b25e0cbc117e230244658c0c9b5f17bc2f99737218936b67e78ff31d2257d47e78ff3087a3a426d4c6110dad369e00784149b4b0bf41ed4bab8c9e16142bb8baa9b031dac3b780149a8b0f7c27b89618a4635122b1d02d23ce478c8ed8563227d21d63db8d80897b12f488f916922ee45c42b1c10d2a2e1ae42b144bd9b4a043c35884fd11ba234c43a8937097a44744b0911a9b4b45bc88c916b021a1acc4b0922f0979367e19e83a099b333643e04d9580b253126c7caa12b810f2e19883ca9b134b5c3a7871504ed361609185089ad719646b54d818cba1c626bdc1290a3d35de3b8961686eb0dd43624ce3802e338a6b9c5330aa135bebfb8ff283cf04dc0f34d6b876e0a8a6b3c1ad035207ca6b2c0530869358e2ad86d69abb12344ac4d57a962) (ReplayFast.packedGroup 6 0x403e80791469ecf4c2c91781e11ecd4c3698590089ecf0c747b3530ba1160c748914da9a8462bfa65ace6111010a061408da893af12744eb4a7b871e29ea4b7c7cf12dd25d64ba8cb49ef302ac7bc4ebf8392514a345c7ad1d7d10b6345842c946f039c51b4569815a15a2548c0bf05c22a42512c0bf05c22892417c82f017d294e05f82e114a53b3e76785509b7f1ebc6df45038ba2140a718c0171c6127361c389cc972f0f7c5cb4cff84b233fa131c32104c53ad61118eb49abb12546ae4df1a05e37c26d4cdb31b51276e19089da9d7f1ee475f49d38706274a97fc6730cea210a5d6c9270b5916162c28bb3177615dc5d652f9953e578c8f852f78cee2f72058c21b044602c2979d0fb1db94bb605c8b7ea5d3118cb9752e784f2444c1714803801e200a972c1c503ed45b688184f6997305640a580288b0b45b42c2857919714b8e1f0932c9ff73fec8a381e11ee946f608f95e3237a0c2a970c0c1017a2aca96ec0cf09ed4b662278794954b08f455252d784da0b8a96ac2d305c54b361cb978aa59309b4a8949778e5225da8d0d5e519752c165828c14a01f422c19291a09713606c44f4a9f9712403c54f8fcaa4671ebc91952c7976615f4659445188a2133a961c5830aea2eb2807c323064a403a95dca1100514ac613e9512960b0e3c58252ad871e2bd2955c121061532d6b5f8cb4a54309e41bc5139a012422c19491a096fb566c2ba858316f9409e89c9026a53f58140f9529983de07b42cd5293ad9e133a8c3c0112c75427e8c397f7213e178c84d508592fe42128c2d18512fe422a948c363076613da947c3df0615470622b855097db1c245f64cb5991e15f465a4ce199c23052033c0a700ce03a28d8d1c10051354e410807e95832bac8d88ac2954f2b046a98aa6a2db45b465f525d846e16a26bdcd7b0d4649728d8caed158a46c4565493d8b9a557c49e5289a5123ab2945c21d042214fc6c25289a142262485d4d6f9ade36b2943d80109d5466610d83b106f10efe1b08363077e271c116508da11a466291cd2390a3d2dde5bb95b4a24b44945f386791979292e0708a4aa36746cc0ac81f8a4d357946099269177d4976ab983488e371ebcc30442d885a1c6a8c5c679028902c60588178a243420c890831f231546f636494169b732fbc5df8b1d1b72304a1dfc22d077e43e28cad7ad0e09461ebfb85f10bce46f2892d5e524b942368ca9125230e125c84652859dba4614220919ca4f35abcb315273a48e550a1e4c3c92dc149a633c9756a4cf03c460b52619692597c613525f839215b292ed757197949663b386c6a47f02ec07a43c9a5ee1a721e2c3c5061a4a9436343c587920f1410e92a5229d48e60fd89a4a4671edc3df87c30e2d0496092830ea45f422c7e581e11e59473e0a792b693ef2f5c56c89f718f5260e4c192d0a35b4a6477584a91cfd07060e091cf235a10fc8de40cf8cb20ef406787ba94db29b4637521f9ad6487a916d81f13ba133a8b1d16317f548ae91886a2a43f607c2b85163871631ba884c04f0c0a458a827d04f002e006488444e789ce3222909d81f12b1483e56c80b91731483664482b10e6d481e8f68c15070a2fba8ffcac323f70e2c57551f981964e7a8f9c66d0db91e36500878ca3df014c11680a7005147b61be838b186947064fe806ea3730f6c19b8d769def27f495b4be99dee2fa242ec0a710b92fa660a838517d1376e6ed88489c1b047c3d941e98e52178c0f444e78952129cc1d441d885e10c42e58e0c85af0b5c20e84e6a367480c6ecc1f723f237628d5d30f1ddd0d661ac874ea3530b74c0f517fabca323a4afc7d312bd1dce1de8772a2931c448a44dcd9b9a4542774c5410d864f7a5a1c4a71dd12c5658a8b43182928e651c95a695572b4c1c78aaaa2af02e44444ecdb03e12d216bd15705ae3b324dfc9bf26225672730c2231cc128ae10a8a2b03e545ee8bf838922f545568aa91a9094a129c8ba51a99f06128c7bf51a7a70a2c328d1c0bd01824c3c5595193a61e5c428c7cf8b1f0e46242549184a3035cd46464d458c3a35128bfcc15071e2c728bdc38b16d545c61198aae954b090411b8aa4a2db15fc659516b8d560a2a5e8cad317a245a605e959c9d973b2c1a55165843a01ba8b1d2b10c5d457e37386f70bb94576b559350a2ab45648aa84a91eed3a4e76b83291d253b26830831b213d3a7e764832506363a7a764cec9062e3aca8a9d11720e60c7c8ad5151868a531c1a547738cb21dca57bcaf71f0144a6be19128a29f048418745a38556168a8a4c7b70e1e26c26b2c60f1ac9450e9878c6ea27b0cdcac15053a0a63cd415790b6a2571a3c3ca80e72f3544a6a89842f2966185c1bb511faa6e56ec42b80bd2b8d444e3479112a2330434179511381ce0b62887c4f70c261c8282dc71906e5242679e890920b52d2e5a58669169d442e3348b72a213075402946df8cd231c236cc2a71ead16b636f85ad0db120864108002917350d445c92e0a20f45f483f8329063e4004af1911ca20b08ec4f787a12ead440e16696b8a1fb4a8487e45a7ae46169a87fc897125e43f6334869c97132e2483850f982420c4287bcf7520e20ac48a550f5a88a07ecbef4d859b0a147a808d6e107da1f6465d45238a4628c2330c66120220c7419490f487b351141ec50f3ae5a468a878cf992136))) (q (ReplayFast.packedGroup 6 0x305463a86292c11289633085a323260bdc4fd849f1ffd0bde15582ad05ed00062b0814f0a2e0924206841309aa07e49778a9529564f9c2a1850b00020cc4825831104f2173421796d28003053c0fc92ef0a9a150c14281c5043e087412493e729562a5426a849503ae0dec124818301d600041cd82db02a23ff466c87751d22385c0404001830603ac13c8a8f005210c412c967100020e6c60a862914492a3e13c96d300920dec0c182e100da10bcb6585cb287e0a9c547839b02a21dd47288c15178218a463a4e519ce203ac748807b1c2f201447b95e50b1e168a6f9c5e1218217a486145e18bce178c2f090c49bc33b1c758831f1e112e065c08583182d2df6645977f18f515ee5be857b2b352e365c68fb68edb511495382a70eda15aa5c6d0bb056247924e7d30f139e2e322b0c1a90ac1168ebe285a31405356675c8c5d8c525eb22b0c2e10a960a1407f839b0a1606842a6854306f6145c1cb82db0ac23174247c7931ab2123c8668ffc9ab31e4caf2942f219a30d262ec5170a86152c2a6850b0ac2092426a879318ba3ff47ab89a522722f7ca4e85b498bb1e4c1708c5d219a5794465972d0cd218a465f4c5d85c2305487986291781158612482e107ba0f541ef8767288a08b466c96bb18ba13543c587cb1ab231d4af28c2118de3184636816d0ac13566af28c3507ce3fd444c88cf119628043148209195a4bec65048cb993e2f8c61988cb19553176b5d83d507ba1d9c3c587cb18ba372caf28d45971620a46324c5dabca30d47fa857d0c5232345d98829196515f62be8c8a986b305461a8c12907f08d406840019ce2317486090572146430c83590411d5e192c12983f30c1217a43598001107d317662e884d00023c14670c2b11d1127d620989f498eb444463a8df280032094403807b00a2000480b4c759c2e444251dc6791475317612f9739219130d63148ede981f0f741ea87672f612f7e11681211ef12d966c88de11ab248f472a4aa7af620f7252fd07b22ea0ac47bf4a35a116448c804923d2339280651a8cb317662f9465095630372280251ac7d90c5231945c58bcf18b606e4aac8a01846a5b8a4e7cb8b139e2f3a4fbcba717be273e33c9730934f32b461a8be5119632822b0c62918c231945c58bcf18b61c1c98b82350ac115f665d8cb117621f64414457b8af615f46074719a5861eaa361c2230256292a245c23122e10f2e3c983d50ece1e2a0efc3df03a647bc6bb413983be0f2c05f81390fc626ec3c9878b25464b143de87670ec6135c70684dd0916355416e82791ad60f5475a83788c7f0a8c7ab413983be04e44d3844f0c7e15242a583cb017e35548fb83630d5a1a9c70685fb1a8904e629f84d7089e137431f81df0a1e15242a5812d07960dec05f89cf1aaa0f5c1ee9445038e0b7435686a704f233842fd8d450f6e1c64ac6829f1aba45fc36189932bca298c5eb8a5f191a32045a4813918f5273e227846309ba135c31f81df0a1e15242a5853f025a0f2c349837b0872355413c82dd19c244843a080bf139e46cc901821106f21edc2b7899323ea3e2c05b8f5713ee607c255908c939f44848fa95e51f16483a49ec4a509463cea464d81f1ead20de1568f628d8737fc96886c325a22b620efc4dd09ae0f2c21c80bf0a7e152c2a4846308c2113c6aa86ad0d4e09e416e85fb03be26ec28f878b127a280230ed2c50d69077e2fd869303be18741f0837b07ae4a445b28c1521a203c48ad87d926ea5794b7c461d86f602fc41b861d038e35143db8363078d077e2fd83e10d260dec05f931106c62d9460a81df154d20de2329421106d18760fc846511924344968861d19062b646468c8f04721d547a948c9939e10944648c5d0da626b451a879f1e4d273eaf28ef8906f4b446008b99191a20dc5a446c3991a3204b7a8c8e827319f409c461d96922d3cb488b4c89c7109456c43cb873602fc230844f0bf61ab435383cb04f21e2c9628c7487971a9c35684dd08c6118472885fb067a0cc4227853f09ae10e405f839105ba09e41e583cd067a0c54349837b017e39c47f889f72326147c5358c110d860844271921f139e0a82271ce2101aa12ac82b43cb889e11842a4853f09ba135c1ed84e307be3a7428f86c30bba18743db83cb245635da1e5c53f09e24a2c9ab83ca9fe339c484f869312b248c45028e2108124f1c7f84e518a9214fc26e84d7062a0e44801850f02b61e4c27182dd0d5a3d5c9188959200a0f7c74e82a525b63942802c9410ad611948c25003872214fc26e84d71eae48c46bd4055a18a3cec852906d00aa3f624fbd5e513ed3fc606a90c1094642ea772ceeb1dca128473f4f679ece48bc8019007200a125c7f85165845e07ccb874f59abca32f465897331eb13fce5f79349181529969478a6499c33fcc6704aa7954e3fceaf28c172df24e7c6004b65a13e3fd47e78ff316ca3a428adc4251585445e0f6815c977702e45dd4c11808e52ac0f9916514a92b9e8ad831f222d03c6078926692eb161c5bc489d8b26165c2cc8c9684ef156c13b457b96fa2dfa078c89d01e215d4608446592ea11945cc8bb50af62ea24c9c99315ca4c7c56c499395ce264a98fc57b15d94c762c0858716fd4c4627b861d0ed14ab69568c1495cf16042ba8ae68347068c50342d585aa32a2985ca231dc52a3e16c8a8f0f09) (q (ReplayFast.packedGroup 6 0x4b3a140c50d02550526081808d078a05546d98249029227442a6854b0376234400082e10ac21f9c14084e52baa1ba437e8a0d12f61df41a180cf1ead25ee8c78c571bde250e987942e8ac30f140dd97768913453c9528a64878b0b6c124814913a215340dd808d00020f14140c2db037600040a9c8c909690526000808d0376152c2a692bd02aa054c0a4851b05020b843c987e711a2122427292bd0a361e4c0a9815511a215845038a2f015a11944ac900f2309158695e821f04e6284496584cb1c1a0eec7ab448989aa12d489480ad25750a0617087930fce0b6c14083c5a1ee3d5c9098c2885030b6c10f824905c2135425a85690502607c1e291f0870b36941ee41bb820606ea0e7d81f2d3e0f3c26782a30b96581a0ddc2e1011a15842a5854d2f0e0554967817102de150c4ee8db30492216416d81cf0002269c4a181bb1196607c34486fd096a34a427241bb811a0b842b0854b0a9a5e1c0aa8001008e06ec124885905b64b3c0b889431b66073c2a189a713ba0c5450b838509ca12246c286fb08ca388450180d5090723b4710843d14090e16000808d0ac2055402392cf05c2152c2a697870376092442c82db02e2250c2a1816f13ba0c5424a84d51412120c28f86fb070a16d4710897f14050e16987838492a70c9ca5e494bb03e0a9488185cb2c0e133a2b0c56107aa0f7c0e780ff172915861ee83d50ece0f7c16d81cf011a000412482e1259e2774bc580470a86152c2a68171134e5e1c4a18a1919d602bc25a84e5099e59f450641cf8206023495e854d0a96150c0aa821b00020b842b0912f2fe609f466f83d503a60ec40e792cb1d9e135424889590feb30a46f44561811a4af42a6854b02a6055410d800104920b84075978705b61582046c10301191f1e6f28b871c8a313a3e1ce2118ea23b45028b8912a5175e99182d922265b2a046c1a901190da62f787f483bf077c7cc8fbd09463eda0efc1df237612948f241df8952129c8da412785b6607a046c39b011a17442a1854b003610d4170854d225e23442ed825b0b92175c12c837b0002252c1ea81d3072e049c04181cb92b220746e541278bb6174439082eb0576234412d825912960f541dc821f07ba006c21a82e1225e000426a96df03be1e2427b408d87360232037c06f1c0d0236093850d0a9609240468285034215342a18001072e0b6cbbc81cb04920da40c187c30f6a1ef4a7b856f0f2211945b2436987aa0f7c3e141cb808e0dec17084e503960da410f821d12f50da61b48f5714fe02ac3b689590af715ec6ff43699eae29fc4ac8dcb250a3d9caf28b988397087c1ea83dd0f0e072c0e786e70dee1e240148a0d06d1049e04681268f870b84a1584e48ac3087c10e83d519b2072c0e7848f009200a2247ce2118ea534447641278342152c1cb854d06f6049c12482e1304650ac3e187b50f8e1ef450d848e824f000416d824905c2147c2a58285072e06842a6854306f6123c093821f043a0e5c0fd837b07aa33640e981cf0a12174c24889591b96339c547408d872e023426a81a10a9a150c000804704920b6cbbc80ff0ac253dc4bdc12112f5158625a981f1eae252c2b480ad043e0f541ee81d303961b9c3c494a900520da688796d2811b0a141cb81a10a9a152c2a184d50002023421881df85c203ac28f81fb1ade1582046c2492ef21354000804705c20064b69842f0b9a0c3c28f850903be0f5491c856080030924000808d0206053ca558368811b040c04649f58a864eea046c54b01190da628c81b0811b146404680010a2e150c2a6850b06d22a7c1a582e113ba4b3c0b882492f164af46d9818305b6269c4a1914f13ea15eca228da71ead27d67ab8f5b2d9a28d21b4c2e10002150c04684e50a16153428b8368939f31d4476843f14090da617089dd259e05c40b782492f164af46d982db134e0da46e189431d960c4c3f383b31ac60a2c2fb877c928717342e2864312850da61ee83d5254648d4267953b1296453c1b485cd0b8a50424d3cd65107f4c8c145408d8002145c124854d0a324b3cbc5816f011a096c4d389f4870b0e1441f49a785b6232c54f834b0501232e1d78d112cf51d7e5c58c6d18ca30fc3af940a870b232c4d38629070a27dcbc28c2a907f232c6ac89a6876f45cc768843f22c10236000851909664af4285856d04925e2c2a6854309aa104c20884950a2e0d1c04691f105030b842b0408d9ce20d1c96794b302be0924bc592bd03060b8407582db2f0e252c1ee83d503760edc3ba92c507460a7c36685dd0bfa15847488fcf00a2023403d861f05021ffc402921511ee28044e7883f261e47b241fcfdd2bca09a4465858f0cf220fa500d84f2f8a0ac489b4561a61e30d45fd408d868e03ac7488ff51f9e59c42f08ba117d257945004001811a00042b0814f049207e46b38a950662087410f8397255500060008561029e299c28b85430a9615341708d67043a13940fc8285038a087c54a81a106f6092470b800d1ca23954547839b1ff9395610f821d19b23704a9d8e770f292a3e1bd839b151d394617084e5096e0a140d08249030603ac7fa8e911ca2020416d87ff19b21faca998fcf088e2892728c1a1050a0924be4844705b633645124e1785c2139454a837b082a170c24882a71c2e0e6c16d8a251ff9385e1bd82e104f2444c1cd8a25151f) (ReplayFast.packedGroup 6 0x93600082e118ea1544297953f2bca15f43ee864f0c5235146e541b9882e00046ea8c750aa214bc28f84472a7e0ee40dc414580aa041416d80ff000205141c8898902a105161bd824d09aa123c533814500020b84af28c8b16d232c465e823b1489051617081448b6b35ac66c853b09ed0516af29563285e225c0a2892f0cf2593434e448f85c21f9c1bd80012e1e0f6c2da8e0508ca123c5d045b59ad633641da853b1075123eaf2942f2eb644943d086791db625d45eb424d80020e8417087e7082e0dec25d8c75161206cc126941f14ce0ee48d0800105c2579475c8c9f16d230cc5f1889904760594a4f43b9abca558c32788990c52233c5e7935118b5093600085510a660b8427287e706f603acb8783db1c0a0ee44e384330ce20124247824d03730004b8782e12bca06e45b4816518650936af290112eae22543348947049a19944c58c368a6339bc1ee411180020b845a68bdb1922325411d867912d9015608282db01fe0154298839d07323d5c40a811109be1364170874b01b216d240ad843102a1f023ccc6770cd21e62088cf5706f60004170874b0222135406c89a503f21e4cb8792690a823ff45e089a78cd24c2460b4111b03e0b8407584e530fe1e3cb588111102a119489c89d0902b610c30a453180aa234408280ff04f2000429883a114223d5c2bd855109be15cc22c85b5008e289cadb457386c215ca2dac0eb134a1e4c2da47798e6a37fa2dac149141115eeb3a817f0ae706ec116453180aa0b6c13c837b07220d2408280ff1eae2f7c0e5853108b214fc7ab981f1af514c6c21815f1eae607c1a4831511a2000417085510a6e14c42bd84d50f26591c3f3857325ba19c407585b50ef216144e845b58b6a269a3bcc0012e1e0b8467381b88af70c5417080eb09ca61fcb4f968f08ca274202ac10505b603fc13c800100aa0e441cc8a110af61de440a825b06c20d8c116919907aa412c2078c108ef31a441b0822d2c0a58f42a8457b93c2136426f837b01d611645178d6b303e336410d8779295615c42bd4a2f940a23b4028848e93c30dec0008ffd139e33644c4c17f0aa120560758ff50bc211646d64691acea15420bcc361024239641848c0880ab39c408282db01fe0004075805507421c8c0bc8d6b19b2086c348475f80020b842128db88d2307cc5534179939e281463a88ed0c06014403e85e1255d0156738810505b609e41bd839d066205e402a84df000203ac2a885211d9a262202ac3150d22136418a869101d61de402a83cf0dcb0004075853f0dca1d7a3bcc95924621d7e7108a0518ea23b44f0805b29a10156170917f00aa2e6c4178c1080ab377c17080eb0cd22df45f8859301aa0152348cddf05c203ac6e585610cd630145f841798662041407f837b02f119969878cbe8ad731ec9cb8bd68ac7158c232840b881635da2b1c2e101d62e1a0bcc3151ce2000417080eb08b215442858521187213542598413131209641468d6b19b215ac0af821b295614dc0bc85630ac219941e7930f0ebd199629e85b50cd220522b1c00122ca03ac73889891ad615ac18a82e10ac60f3c33281b9abca404464f8bb117c632c444c81b9293d19966ac864fabca2f94659979f1891158e000916501d639c44c48d6b0ad60b843f3891109ee0e8c14f86710d2217f433291a1145e20542b18f590ef2193a517c0eb145e4a245b3cb8d05623e7c21f8e86945f00041708bab0c9e30cc3bf8b668ccb39c46738585102a4a24517865f0cca0ac441e8f6c99cf18a40684c398002154429083151ce20b8407584e5131235acc0f8cd90ad652ac0e782e101d611945c3cb87102926265028c75131223b261ad7f5192a19a46484b4b80020b8468d800105c22d2a4f0ca0518ea23b487d89e0980b03546024c1fa17610fc8504c05a1824294758805129a12fc68dd8cf321392fa6650939717c91c6638c92c697434b442be4b8999a235ca3b9c67b0ee613da5c0cb812e821ffcae696da970f1094a174b81ae8201f25bdcf4f0c0a3ef25b2c6492f412c9e3c592c521a52a3e60f8b3f02da2c9a542c60504d529364dd8a4d0f1529feaed863094d70c944bf4a35844e389a517d1c51df64774859901f22660c7487d4a298f3e1cba50fcc0d05b1184e3098434943710bcb658617055128665148ee4942f17b46f94a09a61a2742350c34f0d410aa605589c70cb20aa223bc09d08ed281e1a9913f218a0c748164a019b5e49fa4fbc28f0cc127468c6919d25e6422a4d3d13921b2205476e97452115205678190bd239643ec8f24721ab9e57c450646e99c9a0ac46c545738ae61ee49884561a61e31b229ed30f18e112264768e21088231d21e2d30f171509261ee83d507721e2a0e5c0ab02420eec68a41bb81560eecaa690f8834348cc29e40d982421222046c66105ee3ffca4690528003040c000808d029e0924a559788800302340a78249259a02340a78249000252ac0d84001873606841bd854d0a9602340a78001008e299c124854301d603fc40a81bb145a05449f392ef14aa29ac18581c504b217442ed80d9086a1c846b787890f0e13dc5f984b5039506ee04681a101fe205416d8049002e0a8400080eb091d05260a4931d170105266028b7b180103f61be838b1871036e5428bf081b3579450f408d811a06ec46881490446036406d8a0701fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa531c0ad1b1d29368b584ee948b605c4734a3fa50e13ba517cb0507160e24587478d91a21f8431c863b0f1928964d680f6943f1f643974a11962637a2504d29f03f127de2998e7a93c30b8c13882d884df09bc17149d1859e0a2a4e3c78b06b21d8c3b08014937b37040f9498b8a7649424c4c68d05c507debb19250823707dc0e2811a92f74a841d049758c52193a4b6d129290513062f883252916097a237c10f005e180c3f588d325fe210ca998a3f08de562c26048f3a91e20fa3d5cf7f1f760c9479b47198e321eaa41dc103005520ce3df982b099d1e3e120920882af055c0234779a2560b8a3b5c21d038e287a1dfcbf7017a2afa092c3bf02491b9614286e48ebf07eca2293ec82330fdc08c413985c204e23a0cc5d11cd1b9613e916a8d8f098416146c38d66043464d43958ec21d8c00a83948d1708ec3838665871e543a327c38f232916ee11c80790fb20e3cbdd81b485eb033491b82f5102516d6bab88991036233cafb80f68b47240cb3c458f8c0a275a2bed0731bee3dda2b4d3f322d9158e7878f21055a3c2a29dcf611c7113969d989bc891f090c11d8b48881f304c1c48b6887832d241c48c0087730004170972087635df4a8f8d2086f30e0c1c48bea86cf51b441f436189ee0d8c36343498642568a035c53500d50a7e0178d52849b1e54267821d042a088cbfc8d628383087436140579df6015c743416398b6035c5e74153a54e12d2041c40f008d015624d90de808b436c88f918880570704015824705b6058a015c08303820154000802b073a0b6c07f8105106601140a941c1850a020c02a81c105b603fc12384df03da13540758519161212d4c0f8a2e81070a14126824705b6058c126824705b600ac02a837b05c207b41a483610fc25ec496292a30ec61d843b282790bf61524272829f12b2020c26283f886c30dec02a802b073a09341a4874b0e7e0f5c0f6824705b60b842fd82790a92139414f89591fce131c2628cd124ca0fe43b58082853f372c14f8d6b09110a7e6e5883b1bbd093602a802b0382152417085190f2625ea0e0c02b073a303a0a5c7af29690236121823b163900ae16d827900560154046800102b60e840a5815909aa091c17084df01fe146425a81c111a207dc3c98ebf2552480cba787e71cb237642e59675085d07060009117131208b2046c02b09be000402a802b04f20b6c0e083a100b20b8426a80ff020a20cc022808d0f261f9c760815d161215a4219408d8a4e0f5482e84b50ece4b1404641c1867a3d5cc0f815d8a3212d2015c2850055046e4688cb88057093400083a1005601541bd827901fe0b6c082811b02ba3d5c2b98333303e200c15282a10cb25f7c1e3821b06f24e8423287410ef10576000804502ba058e1998f5682231964152402b849a01541bd800101d609e407f82db020a0e8408d834d0056075c0ac81ed045a05ec0bf836106ce058c12c8d6b303e394c993809506922564088940501b20a8c2e985090aa210e422783b103820a7c83143b1a13e3dc46f08e5d005a2e048dd429f838239741588ea5207242548309097005a329a0e0ce792e865af4be58f9c8223000416d8163303e0154015827901fe04140f6822d049a0e840bf836702f6056412c8e53069225646b5932706f60b841eb87e721a245fc088829f09ee1b4cbae81c10b761364af2942f16f90d2628c805482c7015412680ff020a00ac00083a103da08b40bf80eb0a3215442278a2e8057015407f81050236093400083a105b609e41bd815d0a4e0f54015804520ba59d41a4981f12b25c3c06c85512bca10e40b1434987aa1d9c96296a2849b01540ad824c8667480c95487c0849b0154126833d0f250936126810505b609e402a839108b20ccc18a837b089e158c372424d80aa0cf43c98055067a1464170897a84933c5456f8f2c80ab0a1402a41cf8f4a586a0dcc5f7082906563f0878f24b22ffa0c0cb7902f319e4bad416380020b840758b991692322c5318bd707ca04dc3ee8679112a2264448819519b620ac41a88630412058c0b095e7058a01f404d87fe828b5ba466d40d9abca3002046d81f2d4501ae035818080ab09e407f82db020a01540468145073a0e642278f57102a0b843a580d909aa0f0432a96fa81b31d2c39f837b05c2139426592dd19a20aa44d28941256a052406c4145889e3d5c0008145074215ec2a841459eae0b841c8834917be14ec0358c6725ba1e4c3f340d982f23c1a046c055089e015408282db01fe05141ce839906f60b840dc87e1011a135426584c50b6a33445078767144a0924987800105c230043358db8811b1f8417084e50976036458481cf011a09269878c1317c627dc62341cf84361854124408d8fc212ec58489bb092a1dd41ea81d7038a4a8c52684172bca558c44a889911c2233c0e7852f011a312a0e7cff309e202362d1808d11e6163a0dcc3dd295605420bcd6ad0ebd051602a810505b603fc13c814503720e440bc84cb098a0dec00082e10aa214cc29a852f2cea08b4a9f81210d160ec427b87cb2bca0f9c44888832e26073c5f18cb12826311a0e7cc5d0c9d05e60bc8cd90af652ca0bcc41706f600041708c7516121544299852f2cea4664090817907aa49cc3e595e507720f9c5f1915d193d06e61bd800107420f4c1e781b909aa131412681cf19b1) (ReplayFast.packedGroup 6 0x181412889d70efe362c337948712424e3c6b844998282179c734446d8d2605040038d0104a234d47318cef1abe39ac2f0804f04fe211442392232fe210fc71a84471c860fd404e87e9021a043c6f194871c9905060a0835d8a2e001a0a0d481043e0da4bd481410f7a0f7c3da878b07b60d720a0c14106d233d20a0c287199252040758d01005e0b041428d0f1cbe0634402882302820c8c67d43698a32001a160c10d021e342ca438d2484d70634553418787ea0274478411994f65d245aa4091810a02240144007800e02446988091000e1262048c091050604643238ccf02d30ac467741198122191c1418cc88123024468780911aea0ac46fe409184d60464000816901220da468b94950002060c0c38d2b034e0ac41f78d5e830f00e43498d0107be0f8c6cd84a7095610ec0c38d831a82535c5c08da108da35c41a783190d2a523c9dd85cb09a60b02135cdd719f609ac1928d3a88db0f7c1f0923a8233345c003864b062a09ac01c8d0104c20a2c30283df07c20f8c695846d1b361a846d0902f0e5219fc21c843b1b06040c0c391c1230e57041a38d410a5e3d949248d8b023235b2350cd17062a09ac01c8d011a5617941b48341067235046b8834f0dea1a846c1843b2a025c02350d1c10d2b14842978d8b27ee1ae4aa2964288db345c32583151a5625fa135cd010c0a345c2368dd719f600fc47d88451a76342c90a834f04d519fe2f293c88c97001c1f08b13205e0da41ef86ed07ad191e68b803306d2001c68083e111c6191c2368dd719f6330c6988d3b1a16110418f8c7904325c5c68781830e46367a323c00711c634040278d17006601c41b4826107c21264220864701d600041d6807d0e462024454828b07420c5419e833f24b6350447c8da08c8f345c00388e309325254680844100661a4c6dc80bd154512ee19e8d408933365c1588e6282d3001c0b48d008763040c14543ad809e00cc2f28605088229fa1b4cd1306bb3844133c2b11af1061e21d8d8300c65312003c187000e35e20c3c007030e344a09dc10d0275061e00382b11c21001e68b828729020a1437280eb000e33ec6678d751a02013c1ef83e107c6366c2538e032d7a0a841518439087a005c00f97f31b06232c391874528de35c46d086a10dd1001ea4080eb050a0a1c68b83df07c20f8c00382b1055637f46e794ad05420ec400f88cb04ce378a003ccdd1a2e34043da821707c6375c69d8d0f08da34d46648d0b064a2464ba282ad069e061c42284391a0a52bca7f8d1d115612643248007297212ea160c2a307c6380c8c98dce84c71f74aac42318e5254b20eccdb3201904c60f08f02813f17a4359802f06d223e4b9f877b0eee227c04f88a0814b0fd405293d0812f00f41f886b3021a129c5d78957133a312c3bd8777113e229411881d92506249c46d834928c205949c08709110e222c442887b041e24541ae80970c8e098a04fc88d026208c49418349036e236c359810d04aa00f41f882c1075a192c421809f107217fcb00409f8096027c3f442c18e1205940868255007a0fc4443888b110a21ec4a3820f122a513cb25958b0bfe1a5432382c10cfd36e622084aa9b673e3c0f0919e8273103409c494f896a134cac848399072253cb254d49896a1344ac8436986d2157a1afc5e506bd2ebe2f486dd25be255a148c3f3052120565d78814945325047ab46619ef628640c68d2285ef198417b890913f60abc1a942c78cf20b1a1cac3951a911e5e3cb8a2884d753fc002826a93b70e645078cd08cc73ce433185191e3d20f617c8c748cc736b42238fa107e617b46d6866318ea3e34953981f07460ebc1648f6f1e9a0c7430489db107a3efc2888fb09b5b36b4250849d1f6d36be08686b32af936b67d484a923a9369635384ee99d70ca42f486b12482234c49b91f2969712545a54c1187ee33aa604c21d1811195632a8c108b9b1794b7345058b9a1412067c7ad019d36160889338889b010c22646e5850e1b9229dc4010a75122e07097b285ab08dc245406580ca0b526bdc54d1b7d0e960078e3086af0e941ab4d77a3d640426b9c315220d1ee68dc83dc8a0b171428240cf8f72033a6b7c85d0549359e9198a230aa1358e021845f0125354e1228a549a8b1f643ef8c6e944b09049ae8a249a530e0c0114d21868e5a4c0944d1ba05a3c8c1588fda9a2b0c5c5824b919722161c2c08b8a97232e4463841e583ca42ea688c21d042a07ca2ebd32322265e5c2eb4bab97565d42679d1b71e0610f48e54ceb84aa532a071c0e306e5338e0bd837099b72c345b68965166d046608c889e99370004a4a4c95a29a451c3bf914a8eb748a4a9842f18eb60bc49e74c6798260b845614c4b807a050c94d925098730b241454c3398ea281421d8e2098230b34bb44c098436087c66c4c059dae0c7c76241258cf604925ffd0db05623d0a5f8c3430a3a0d125efc15b068d2f065d0829b05fa1efc3dc96a2975b338c42e4ba1803e003c14d8784973749241938bad11492e36730887506ed02064d7818d01012e1e2fa94d897030c9c4ce49198be200c4a694081923202025bec6050bce00c40278631123a0b8c40380eb00f92ab60178aac919b54b4a72953328fa2334a5f4b4d889e5f0a226c063089a024a582d06f160a3dca587c44f30412c16158913e95bf1c546864aa783c2)) (q (ReplayFast.packedGroup 6 0x314c2ca85970b2612cc22388ad0416012464084a91c92364c6758d5a809360944c380492f1e235c47a842998f2330a024c5430a8238ac5648db504ae012472585f70c2248cc3b486430d4a15ba024c5990b2e180ca3e842919ca01240818d62841716542cb8593194a12cc22394830b2a164c6418c3109521504659854316c238bc10588ad915a2364158978f1b19082e1c3820304161e742cb8ac912c650cca3e93ee8847108c64d4cc598a6331464d4cc78b2a165c2c997d71901331625085992a5222f447b966119870ac46c94ac98b32165c5644c9b9936388c28c8d61006a396c0f085191ac2314c2858d9d1c9e0ca4aa4978e9937314c64d8e4f2f1e2364452957f1cb5326e72d8c530b2a164cabf84a5114a23dc2c581e10a1e358263cc4a92cc1108621084590fdf388c211c2b11afd1086211844f0872314c01c84210fde38da210c039094e31e444f88a50fd623dc21096611c5d108e2278039087211842318e331cca33b463c92550845173e280889c8abf01042e7411d8bde157c08e924286bb14bc1ae47ef88761fba629ce6d18a6368a63fc03918f317aca9044238b32165c028843d08452446054891098a70ac469e424da9060932601c6590f2d2ebeb568c030cda30625d6c00105c21d648268eee972b1f048b54b898e524e444db4431847e5e32174c79505d10da600080bf011202141b4405380a610c25c0d0ff12892df633b933c96cb54cc0288dd296770ebc1b04b29817e0b8c346864c85a30b441714b0980a23f7a553d15715512a8e2b182af05623f12550d53d1ce52a668148fd705623c7a53fcf3d03c242fa53dd0b303c23f4a4c7cd4b131e346c18e8b04931f0c7c4c74a63a0863c9481f9045207640f42f48b6493ef39cca9e8e8e82633a5c0988e8a840b0e7410249db826e05b2003c00713b52676003966a92c3001c5d64957800e363a48ac007253124460038a6290bb001c42e48f1800e27da2b4c0070ad10cce0038332902b001c40a4195800e06521b0c00706c1184e00386128ae7001c2b94125800e0492471c00720b915ee003857a849b001c12641cb800e072a0ddc007037522360038b888ee7001c3b9488b800e4a420d1c0070345221e00392dc90fb001c774486d800e413a067c007019d210e003910e9077001c87c4839800e3592416c0071fdd048600381208ca7001c3294101800e040238bc0070e2d20160038cd88fef001c58447c9800e35ea31ec0070c791f160038b948f83001c55047bd800e3352219c00708651eee0038cf88f6b001c6684069800e01a2278c00709e1014e00380528b8f001c2e347b3800e1fda3cbc0070f911df600387c48eb7001c3e04727800e1eea374c0070f651b5e003877c8d77001c35d46bf800e1b5a350c00724f91a5600386be8cf7001c33d4123800e048a2cfc0070b3d166e003859a8b23001c2c84525800e149227bc00709ed08b6003822c8c972a3c6298c1d1a522cea323d1b729ba42f2304c3251a35173611c936c8b6b08ecc0944bb847e19dc06685b511cd12660c6816c88db038465c44278f6e258220ecb1f26122c720e7d7290c52073a1f1d6e123d6322a1f0c00710750f7e58b837d16510da6003824515310d76262841c85d352b4949416d9f9640341588f1480b7182402d803f04a217ac1f895971c3219fca6e889f0cbe0ab43f592151086241c21395472e024e5c1c082e902da21f4aae4357ac7e1732160d7e3174500ae003802a857f1bd4b8e42bd9e2a3cb41918f74852f135443642959f22424415891a48453001c6b74225810a06c2079c079105a206c07993f4843f213c13f42178f2e1e020b4c23925e24fd20a0c085011227aa052c9af1096249c19187290efe16b2003c0a5000e0f7c10b821f0a2e14640a0834b044a24420a0c0070a32145c0b480a502820f7c11283d71c2a35346f589531c1d089600385172a0905a6052814128ea001a052c35d044a029473582b11a7502961128141014a398c0a082b11a6102961418225014a05a466440a5844a029411483691abe0ac467a42298932001c19497cd1096249c5a882290562142c7264229800e142c69240a5844a00c4680804f09320294114812d0652389ca71846d05620ca4160947a845302941148629044a00c41bd8295281a326c5b44295844a001c28c8cf5056211b2052c7270e4608940188d0109320dec1f0818307420c5412f8845242a54c40b280a504cf4f0c9fc40a59a0200c412f8845242a54dca9892830e4e062413386b3021a0d241f6889111060a5415e82bf01490a5612f884525060d24086884b124e21fc9c08c5884cf0624680803104be211490a95310e4e5174b334229844a00c4680804f0932099c114825e814b001c6808251052a0a5c1ab80a503fe33142238cc684cf00c4680804f0c0a0f8418a832904ce1c8c1d08183000201fca4a88090d2631fa133cd01009e1814018837b07c61d6c3188b7d123a1a4c4038aa300fe08e40b29765032508a692d884701d6488cbf88693292908961418cfb1b4205046cb85e31a0218141bd800704a208943de82290f6a333c0168d9b0f163644254877f0c8e1a4c32584b31b0e0fd4324809d13ae362ca438d710d664f4413394d7292a12ec0a8464ba612323a323c4a907be0f8c3238d87295a380a323c64907ea05046cb85e31a02) (q (ReplayFast.packedGroup 6 0x96c0818307020a03fcac78403045a238c1b6851b0a1a10a491a82d309be1164b8280471cc10b4e0bf800105c226d4bb58550815305dc36083392c0a1e2418680a90022563c20182d306c20d8c214836b0866152c276808922d510ce889829685a71b0418680a90022100c28b84b501d205dc19c960504960b4c26484c70b3a0a5a169c3390d820c3405480110806003c0068517096a05dcb0287890f0e096c2428463050e0a0c219850d246a0b4c6f48c331629121618680a90a36145c023430d890a0c340bb87890f0e123436284290e3e0dac9748550891b1a9c17192d70d1e4ba4274448581d20ce41ea958302ee1e2444586a725ce13aa186c0e90672560c1ea86f706190d8e3df86a705a24cc21b0c88b0efa1a9c96a430d82ee1b0419c96050f121e1c12d854b304a369427784291aa2222c32e836b09922e520fdc6e50dad05de28b86ed0d820ce418780111ad2007c1d781fb2c0a0c1c05481771aba1fd46aa9824860f041407f812082ef096c36086f7141a10a419c8d69075e481428b96050f121e1c07481771c5a1ef412587c90a961f042ad8a4c82ef1bb425b84cd0992256432e915f0d2a30a43e182831bd102a637b87890f0e1b0412d836101521b14346856e8153096c36087870f12145c25a836102ee02a4183868109d90c1e19c80e907aa145c25a878906c2096c3c38d51090a10a438f83630d820ce4b02850d246a05dcac8830d01520c1c3c2802905c645ac2a881ab0b350d8628b84b50d820ce43c3825b240a35a4187875f075e007c5f984290b8e0d8423e84c909a627848af4361896a007c5f984930b961f241d08a108153145c25a86c1067258143c4878709a202a46b4830f0ebe0ebc00f8bf30926171c2e5853f172d02a628b846308c212d436083392c0a1e243c3850d061a48d40548311003e2fcc1b0828a8153145c36083392c0a143491a84b5061a152c23184610f1203a4125828b1116238c0548bf286772c041c58af4861b1e243c3825b0ab60dac329915e85a71e243c386c50dc23fa20bbca0d08fa3542074c5cf07a203a495386c107a60c440088019003e0c34910833b306658143c4878704b628246a9821517e610a41b0836b05b20b8c0bb848d22d613748c341778b9e0f4419d86c107a6282410a98330622007c0748bf3254e0c34214836b05b20b8c38f80110032096c6a986ed09ae1542074c5cf0d820f4c1e88311061a006400f87890f0e05dc1b183610ad203a416986f716510b4e360825b1d0503a616980e925a9114616582a082ef173c36083d307a20c44008830d02ee006400f833b0f121e1c376825b1aa6114425a85f90bde0e9c1b58875230e0a8416e86d7051511462e783d106761b041e98a09042a0c44008801904b6354c1868177003e1bb437b85ef0f7e1c7c43a871d05420b74332864308a213aa332c01f054256f461c45ef8d82096c21483770d020b42074c68501d105361b4814c8b9f146c0fc459998ca4cdc61f4597819628922cac00105c5164e17080bf0d0115be34082e2813f0b34b5840498092027a04bc049012d1566024945e8a8b01249fd420f8092083a251c0491225126e024890e88531e243c384f6884709140f994ab043a0da495e44218fc2271a1c3c7670ab10b0602f93ea851345dc83d831f2235087eb2883dc841b0b845c8930f18e22b445c58c5101721f4c99f80cd09a6316a101cc7115a22e2c3e98a57040e54620fbc5f50c1e1d14a7a40bb864606343fc40498b2a164c10682031752166464c821f0092135405c8ae4809316542c9820d017631940fb821f1906129402482c0817716542c98203041a2ea42cc8c99043e134426c80bb190501262ca85930b32083464c84c503ee16542c98597194a01249da8c311c5e10ec21e8e5719d215042a1828919662d841c38df8858316542c9849b041b080c2c9820d058210a42108423173110a6170859308462b62210c0b9043d0b0610682e10406087c2cc859309a60b02106c1f70802128c2108203043e16642c98ba3193e083415785cf0851128e2cc8593084631ec2c984231916080c5cc84a3198e54fc940820c8947164c21182031732121c262820d285e165c2c98c8114c2012466386f7246a086c0d044298b32164c1018ba30f465114a058c42884311ec25a420d8842087c6b081e11cb5080e10181f7080212d42ca84a30406164c23d84d31962134463284950852012436787a90f4e1e742a095c91965080e251842100921b3c3d38595040608343ce85970b2652ac2118c831902072486b899d16922b641f58899103617346288545191a4604a8744fb8d5a13da251c5950b26166464c889d0842012436787a70406435c5a985410cca328224dcc8303ee087c24d84a51c7d10a62ca85970b262274640847b1949108e0fb821f094e129472d40bb81762b920fbc1f70fde087a210c51b0091087e024821f0a3633da10fc049043e227c46984fb0a1a349a10fc1f71a3200f469695071a6d07de28b8049809207dc10f850b1a4d087e024821f19ee314c2ca924111ba213c13f8cfc843f14640fbc0491a3201240fb803f19f907de62985ef009234dc69684a303ee5982105c21f11b901260248c53193600e42f484a724a2229447b84288093108c2858cc51936314c0248e3b2f1e235c47a8c791c7d01262118c9b0842) (ReplayFast.packedGroup 6 0x25415d82a48493078449388230daa334c09e4237882e2a5c11b8f3302263cf211bc2371a363eb47468fbf021e11c4a4b88c1117a3e143fe884f11b2528c156951704923d8c5828279075e3d44ad98da6846f2a5c20b811308062572089c77f0d6219242aa8471117a22ac49388d911ee248436a84ff09f216242c6866f0e0e044c11b8830830b0fdc738841710fe2a5c7438fb71e3a3eec79b8fa72f9a2ab408783290d62093c3248845109e1dec3bb947b1082234c0c285ff0c0213f429588e5094521fe1fb82b11be642ec7ea8ead217e42ac08786b10c920274a9488bd11b213f42909323207e09449e840a58a1602947d782b12165029628b84490a1614640dc890f093a029443f8447056242a243fc4490a2e142c28c849d0372243c052809d0c92178473882b1217229ec3bf85ad096e11d446088ab1022248406180eb09de1a4c33745ad88926092052cf351f6a3c6c74284470efe029419497cd1f4a3df442586491f12249c2bf887f0b5a18a47b5833117ed1276285895b12c6127425484471f49258e7d784a1088e47424adc5170a32256c24e84a912ba258c20184471e65258e2238fac92bb111c78c495b8a2e14644ad84a10562111c855495b9d0e3c747dd8f370cda2ab24aac449089a150c2e0492d848e2952489c02b05151706a4285c1291d243e85a82b11f6106e622485f70c1e06e4a7a800d0a8251b2471d1e9080640a2456cefd1d2e3c242018f02913b1a1c44480fb1476306a43ad2f72eb520861928d1489870b8c13e84c28ff3306c07d930102311b863708b388feb05b43bf908f0806466a3f7cd810f2d1eee10e8a2a8b1f279c4ea445d88ba3cac285878908ba3dfc7be84030a2e1e9a22ec50b0f12117424a95990bf21e9c2c7907f095241ea2c7c2b10f7645ba22ec5170fde09ec14387a708ba12cc3fa82b120f641f4819907704a2163a22ec7ef0f4e17a43c4803508ba040c13d82872b32170c2e287f5056241ec509907d206641c43bf855704a21814ad289d7062a263c83b9605088e24447f6849125de2e94b408a0e8feb0ac483c47ef8f1245bc28b87c98f4e1eee8ba840320fd1e9e3d390808f53043c6d547a79f0a0ac48be47a3877a0a9a3cec43b09551e26789900105623f223afc6ab170d1cbe1d7898e8e3b00e4019803f1ce51c3635983212e7d1bae375836d1d251bae75095031d1d185e22a8b86886f3fec2ab40e3a49a10dc30b80e28dcb02f49a046e1871e2c920abc15714a91a6e5d28e2886b31a6c37687e106f658d41ac92c50c3e1b8417086e505d64894b4e87590cf22eb2372c69b0dda0dec21046e1817e108234dc69b0b9e1e4a36bc6eb0f851a961398ce28d370f4c987917a8d3344c408dc247023607e2343cb07178d19860db828f149d195693b894485eb059c11c807905e912fe05c84e285af187c08182d6832f059c11d83830e1a1c1444a882b11c212fc0cb45058f425d6a11ec66926fd085e3e7823d128e085c397895d0f4a1a6211ec7cf125a256c34d418f8852431c3dd418b882e1e520bdc4b3099d0546601801480af041430582e10ce21efc30f89b5050a015c32a982504fa1a9416d96df2d865b049388151062a05ec6f48bad06ee2e3410d9369181d05ee0ae8a9e82a34c3c0bd828505c2015c32a982505b637a47ab96c304fa1efc0758c6707725a7c1b986e502a105ee17080570caa60943528f5702f6187c272417b85c2015cc1286a505b65b0c338861f02f641345df97312d3e1b945bc417ba61e2f8a0a8c2fd1a9d015e170861f00021a3c26a8057091e4c3c64584e517ad015e36b82e10d0e135413e84cb0206131c14289b501fe041400080eb0a0a4894b87817b03ae1984b6681b90a16005499a94ab137a054418a8057031637a202bce711696015c85e90b71fb242bc5208f3a831708f40c7818b285e3a5a02bc0eb16961b8402b8f091d2e100c77e46e1ae82389c03d882114ed198650095c51ef62864691866106da28d236bc4d5098e146417089b50c3e19c495189590dad1a9613e800102f65c3c14282e1136a03fc08284d525461d7c370851905b61a92370c7bf0e3a52ac370822c8ebf0b8437294a48e3b52ac1bb46e589aa09f414282e1136a03fc16d863b254a1a9428c94ab2f5229e4370c6a902a105ee000970f050a0b844da810504fa5c74b8792250f7e023454f91f125ca440c8de837702f632e2282c4950ce2187c3709825098e1a1c17089b5261e2a449518959197a50bcb66941b002a141465846e18cd6543236bc00105c2123c987942f2a1a322a352d8250c160b8493884b48d1b4c8c8b5468195a247e45e746658d8a1ed413b828a8c8f1f6421845478a8e4eea321c6a709ed18267978f17063a3da22f7c3cd2dfd173602e84ce8b3b2f3c4df8ad08aff17b413f877f1bb515be27b87691059156e198895489d30d1c1e687268927145c8f344038076100a246cf3b1e423f0473884031f651216857901d080709fc4268825108a234c19494c9248215fc922436f84fe212c493884511a60ca42f8810f0d62532427e90a716a10db6191860886c70dbc1164121813e1ba400f845102410b1e431888327ca0b1a1b0ca37254e1e5219ac0cb0b990c36679864685a7000419a86ed07420b4c08280ff0ae50b4e0548f5682ef38a42a840a9815205dc36083392c0a)))) (q (q (ReplayFast.packedGroup 6 0x538403182870e4213f41fc851924ea0eac22f82ed0cae11f42e397b102b61192176c28700c2118c08197cf017e1c8428c927500c653841fc828305da4c2c2ee8c850ef20c14287814a88bf02fc243847b05da4c2c27743ab87563e5c01b9098875700fc4e5419b83360b02030c53b0b9239c428b85cd0a9a18043d8862b0cc2040c2a685170f62190422e841108be358cad895c100be01841d582dd1102452415096932355190626a86408cc314ec2e48e7108be01d4c12987f0c8313f46b1462b8a82153429d85c91ce2117c28b85cd0c022e940bb862b290a170c2e281031ac6570402f80611fda220435492010bd518ae29d84b30b9118061438e708bd70f742b1417b817e13b40bd84ee8b9b0a0c73845c99ec23cbc01a8fcc8b83180c33f448590c6220c3304289890a0a222dfc715143910161f880350fe21fcc3f4880d1046227c061813d00f210122d8c441006617ac42b9215114e245c203866b2fe1012619080488b5b1ffc44f93bf017a101a2c6c6590f45162e37684208ac70a0c2b145898952155a2b1c5170a32142c0b6810304f6158c2a68d6300be0d2c2c48881235516268a69147228a100c83845638a32145c143834b153e158c60a456f82da48bc1918ffa8ac70a5487b872921e51406534827e857b3e1c7ba8f2d0a0229ac7c885630a360af22b1c97f1f0d14067c58f8689ff05b488a83230632417a27ec0630b9913e627684ef08fe133a0bdca4b02f507360e6986488ab183c22a404d8e520472025c04b009a1512251c1f91d2a155a188c01f17420c4224ec64115bd12366038939182512161bd8821309d116e55e87df1646390453892d116322c5c98c8b1a88ab1154b034449980a3a8220ac1ed03de08b2183c23f019a294499f42a58b96170ca7a4013854a004ca3f4189846e37a40c483271211004e15280bf00261aac28c845b060e07e41eb87ef0d1e13b2183c2a500260f747ab827d017e1d3416687970fde054432c82a70d9261ac2a6854104962582152c2db08b6004c28c80570f2e1d140dc8c0f11a21fbc51440138e8a1d34355851908b617dc1a5834704b6004c1d983050f2e015c4c4426ba52e1a52009c74d0e8a14641a3834b0e921cf4355800d0966104c285801304d615a40e8877284d709f43a68745068e096c3a48cb50e4e0c1cad88a37052d004e22d86ab04fa003402b809f086656c2008d4ab256d0036355800c801f1e5c0fd400d802218e422d84ef00ae60942fb84150026003c006826b086a61fc3a4873d0add09ae2a08010837339bc0fc4011850a116c2fb84150022003c93194f52fe65294b4d860f037213bcc40849104d614041808517068e5114189426b80021542124c7d90fa6330211bcaa30ac63f641558fea84172dbc639807915dd06e628b845b0bee53d4307969b2fe61054007926309de620416d8491303e299c0dc83dd1ead06e63c983d50a1651120c4c32906da1e9a0c2c79729e9044e7bf8f7d1f0a100c795409b813645ba084cdad23c9040627b83b30dd102b68e391e1087e3bf204dc7c9200101d622485190a1601d428b809b015a3ecc8f190b720420ca40808efd04fe2134412880f02122554075899e8213127c22391d2820342dc2f88fb320420784194827f18b221340868825101e44d4135800322de111c8e9849f0aae267c0fc80eb00f20cc41df40ad8136142c03a84490a2e146405693230b8239c424681011fb23ac486290430d6209440278185021e0fdc04e95531b6d0406224851900ea145c04d80ad0b82142c0dc9323091a39c4456810911c617842d684b7088e082c04e855508e6230445e884f11ee528c1b681012bca162a080c1d703c204047f1804f0c0a1ac41fb809d0aaa002465384730ca23fe44608feb009e093c3fe800b2a6254dc083834d0576232c80641098a3201d428b849f088e082a056c5190136142c03a8517015a123428b844900ea142c04d85190372148405681131ce2150c0c484470416027424f8555046e346c080810f03c2497c0848c4f168e202c03c80c2846f155424f809d0d6213e446b88bb08e612dcc12420b890a476a0c4ce971e120ca408786b114fa25e2089ce711be63cec8608fd91d6243140f0810f0d6213f446e88d511ae209c4089223117623d44bc813d0312044c0c2c447215d044e04e849f0aaa53b406184730b1a162c2d880790da6613431540ad889214d429081b90a32026c03a8517290a010c03189550b9224b408080ad1e763f640f080350aae127c223848482033f0468d81e10aae127c22391da815b100c35890291e4200dc089884511a613f427c81070aaa00a424280ad0201044e01b89b70506400204dc50b00ea112428b8fb9217a479c8ef86b10a324094087809b0a42082c27e409b821e0fdc85e8037049e4c8c2e090e91e06013c13f884511a6026c3f49241221a02742a9953b23ad01d603a810312a90296057876d2a7501d6052849d0892146473881b90a16145c22385ad096e061411b81131a36043c0f0855724be092404e85550212296c62782b11016061c75980750185092615890b08227105c2f4811305621dfc35885e907ee3aa47e890ad03d2043c0f090772b4a0c547ff82490a42150c2a084fd074247dc46e834d20761ff4a9842498bd24c8c81d82510c0a013c12488550b7e1fcca9b864520a2) (q (ReplayFast.packedGroup 6 0x13bc6d284fa8f8f06ac42e809086f35a4c1bc47ad847649e4a844419a62e225c497889310be2264462881b0172516c3ee866b1052601c9ba92f5247e1a7433980c70832528c92584ac8d9b1c3c36647ababda31c23d3c0bf033e06ac04480850eb627ac65487c080b35f3c0d380588ef75ffc6e444a580ba124e48482b1106d05ae8c393eb122a05aa049c09309fa13b21f7d81f2d7213f202ed0c5050e1e8c02e850b23c63f0428c84931a360784b42836d0f4d01768df805d08c6040cbe783ee80bb3f0402e8d1b094a46fc24981e1050645f41b6850b23c65a1414387a2894b01741f7cd1b23ce3f0425283ef0f4d017602e805f034e479c28c91bf1f8212943bd897e8f4f0a0c8be477b852a0c543bd47a38bda5d4a3bdc41500b11dde0008b128e5f0004170889d1b9111c65ab84708cc7198c7de4637850a4ac2300c98f0c020c9431b4727a2162dba386cd1b031a3c2230ed20b11d64c822dcc7450ebe4124306860b0851108e0a784228b23145c14a452587aa18741ee4433a35a10ca23acdbd074110ce7438b431e0506560ca921713f50656194831f1e2214647b44095873a0e646aa86cf06f63ff40ca8519012a1c9c16e86a71c521e4c0038d6b05ed0d4e301860521c102560ca86cf050600ac1ce83991aaa13bc2598411092a13b425b85190a160dec7fe80bf04f21cfc3a5874d0e460b8c97382bb0d1e1ed44438ff5134a3a441a9856127e6431c32f8669012a2a2c4b385fd242a22aca9b84751fc2402c5314195873a0e646aa81950e1a1b3c141802b017e0e741cc8d550e7e1d3439186930e4e0b7435385911d32149435a80f10bfa0a8c63a85b91c4106561ce83991aaa1b3c21987270d4e001c0ca44338d9e0a0c0158279073a0e646aa873f0e9613b427782e308661a3c443470d8d9e0a0c01584ef09da09e43a5839d05c610cc34787b50e1a0f2ca0281528e1b0dec1ce8ffd0d9e1c3486391208e4f1c341ce837b0a7a3ff439f874b073a0e6436786a70f6a1c9c71090c7110e4482393c7b5073a1b3c28585190e4e1dfc3fa800706a51c9e17690c722711c362a0837b073e14f41cc87230d9e0f84af28ad1151e57944a287d3184231845a0889504ce21ec38693d8818b0314103922705b10c6e41082c112120c6c4b942ed94060bb415682b11eb91c8626284b48e3b0dec79b8fbb1e3a3ebc3d58500888b30b422245538aa611da2e4c77f2cb1127619e833f0a3d109e1cc849c829b0e6c0a642258f5a109a0b8c171044908c62f182308523094414842598f6e096229dc53b0b9109263ee824888a3029c22846178152382a307c60f0c2d11be1088c08839708740e541bb843a06ea0c2c46103090fde1fb846e8dd72a1c60746d58446252a1d2c02107491b26200898a8d2b1efc446468d801a5902341c82115cd09663d788f0839708440e541bb842206ea0d1c2590345198617e83708caf1cbc54f464194ca0dac080463786360c9c7e3462bacf220643c746019a362c1418c898e8b9b523c34642c193be20841608f3c894702f40608ab4888b3ef433181de858f3e4cbad424d859a0a9c3b184f682d301e4c3e820902d103869878b48814b038435580a505ba01d428c850b0d4e1ab422c98250aa2520c6e48de908ba607c126828a83134c3c8c040e18d5601d42a585190846142c16e86a7304a03842e189872b3248b416340e18a96609435382dd00ea1a4c4178445008602140cf81ab094608a40708188888b152cc1286a70d5601d428c84230516277426782f90312122c163c9cf0f8d06262a598250d561ab435380a505c20b7403a85190846155c163851703061a4c417844500860214a42845d0052177c0838c75031208dc394947b14fd128e26789e50f8111164ee84cf092226ec4e78c5687531464b4942ff851601c491b42c795ba32345ed80b912f9029622c80a483b323b46f4818d046d0296006930f014a153428c81d9078211720ecc0a50a9a145c28c807508ba21841a380430f621c5417f8ee3020605ea052c517174a146403a850b0a9a5ec4052834705ca4c3c6288c8f1692123c3e983eb112a2244459888303b20edc430871505fa0a2c7718c4104c209b46458757058e2f5a0ecc07503b258dc3bf8d1b1f0a063474641d9862a01d40ec877f075241fc758818d1fb10ea61a382e5139e0aacb4983a9188107662008d1b0f4e07840c684451d663bfc2f09684814b02940a4d30f18a1029603a85170a161ec40a482e1310202944e741498a32145c03a854d174a5ec40a48ded0dd6142c1ec81d907820e244c141d981361e9c1db877f132601e45a74149953e0d2c0fc84a317ee155c0a48c1f16ce076223ec5170055117e73e8ea305623b8222dc0cb2b3a4cfc409879b26350f7e19383251fb103f67f28b1f07162dba06dc0fd01b50de61bc83de87570e2458042ed9f720aac88642c186363ca215ec7110c6e1a0a0a5c03f00c21464078c71d1c123a940168f2e807f0a1c03082ed020636540d384632f9e2454bbd828329c20b0444085410a3614641d580630a1e02fc03885fb0f622e9427e83f92a8603c42ee8c8502961f2c9f0845b08be00fc84180390579117e64a8c9318c631c44fc8b44807f00fc01b83251f39116e5fc90f71dde2af422d80b726bd03c62e9847d25f203c2176c103017e0a0c03084632f9e) (ReplayFast.packedGroup 6 0x19a4651400d8a2e026c009800d09aa137c081800105c2126425e8de903b20bb4249877f0a620d649878aff16822da45a98a890c3e18a434d8b6a8a634c3c5b644998136004c081800105c243dc54f834b0f26117c24c85d4897b0b6c04d800d0966135426f846f2f5235ac00085312f6205dc290850b12da1874ac183d5162618041d184bd0f1118761a396931b76232a298ca810a61176e4b085688ab3036c01544b9abca2c7223ec559093630fc3aa86a30971060600082e116822f3c6368c5b260a1c1206ec2b120e901be00083b90cd23b9a009c01308fa0dec00684d509be000417085510a1625b408c80fb0ff6306a009c06f002611f41bd85170d3501be28c806f05b64c3c00681f92f5211bc54a847d06f61354081800105c203740ec8b6881bb02c411d8cda816305e443a406f801a135403780012e1e0b8416d80b103022ec2058cb770fa22ee2037c2db261e003426f82e100de31b49b38bce80df0034009847d06f6135426f810300de44a41dc936716fa2f72037d637026203740f0901880270004037898d01b611f41bd80b1002610843c680250bb6106c37585191d9502c623e800106b2004a037c06f08fa18dc2a0877680df150408280ff08fa0dec081800d09be135413e951305b6104c30f84b300020b8489781710d0e046407d869d1252218c9cb972b051a1b847ab80b1079e01bc116447d8a2e00342598495020603ac0158ed522ce3e0c0168519013a45d43c481e10186202c45588d30a161ea48b7400d88b200321dbc1370aad03768f2843f23950036006809b820611f2006d82501ba12dc0068103000203ac03a85170a3239c404d85510f62133c14582f90227273c50288ed16ca31d204dc2db0a3201d40068103000218742a0850b01361cbc3bb8c232dfe5ea423789ce8137040c28c8e710a2e01d4c1284b7001a03ac04d878902260edc25481e10aae37a4bd481c71b4d0ede8b99161076e2d94768461d80ea00040bf85411d6d185e5ec8c7d192208ec86e461398ba1c12308d3510c6a4a72307cdad2c61163e4ea858f13c50f8e6f483b5254d064e00082e101c2123c0c9882b112a0f8a306c94f24ca054a305c6cd257d15ce08f913d075e07bc2288573061517fe75c88950bef251c39840978642025a2e8c6ad0fcd16e61ce858a8a07319c0bc8bbe886f25c483f43ab8562341c19dc323062e3fe2181cf0509523c02135c08503463d5a117c2cd110d08ae956833b071a0eaa037c21b043a01ba0fdc92b12761bfa0fbc6530969068650f95152a11036e23080da825741c44bf914081b71d7c28686ab0c1e1d1428d81fb017e17d4b4d82a50a2e07dc30f80db050a0a1c0d084b5008e13b427c84670a063bdc4fe847b2f1208bc0958d45171e08ac6398c6f18d236643d08a4282571d142fa875f0c1a1434355860f0a3607ec05f82a5050a0a1c0d0969b0a2e13e4023850313fa18448d892bd0256185c2768a1d196e09ac1b08303261e481a0d0c22313ba06842a840db850e1aac0fd80bf03ee143428b84b509da183c26485f50e8a5a6c27c875f0c1a146c3088285008e287428189fd257a46c4095861721ee1d14355860f03f61b3c30f826b06c20c0ca0180db2f5e481a135c6ab05c607ee23081f705c2183c2fa874509aa0b6c89782a5050a000430f898d276a143428b851b034212d410d981f22ca1fe46f441f7850a1d1423081f70ebe174415285f703f609ac286851b0002145c2fa898d276a0684589920322aa10da135c1fb2eee17dc17084610e8a07ec3af860b05b60a9430687e70a3609ac932863e84d70d0c305860d0ee63d5a0fdc4610e8a17dc170875f0c1617d416d81030002184430685170b72185c214833f06820dcc13585ff03f635ac309889d22a9184e0ec80e08bff0b843f3426b85c20f3453387e704d517de355846109dd11c620a879288db03b40f1444b8bfe156220ec3a107ae222cb3a43e98c3a5c342aa937c870f03942368d1085ab57945e7424d8c0a19fa10ac0630c25065e16a8aa51b8d05c62fb844b29f1025689584ec802b1d8c3b080151749014e0a7824502e24ae40448a2c800f02543768007258a343413c8399029e02fc3c981ef00a5025637680bf0c7618e454640078dda1f841c392c505ea1e4c05f92a308420b8cbd8876304f21dac0f982150c9a0934953839f135a0dec1419635000e13bc27c84b5082e100404a8e911ffa110c45a889b07c9025637697b125461f841c382f50f2602fc21082e30ec609e43b581f3042a193495384ef096a142c27684b706f658d400381971ffa281c04a8d1b160a409c18e90b108e242e20cbc0bf0dda0bd4210837b073e58d40cb83e900f210721f4c37b2bca2b0a0cbc6ed0f2602fc95182f508420e7c1bd97b10fc20e1c4d68285073258d400387511fea15041f480792bca2b14571819715d10fa6af28b5b165e2cdc5b487dd07d10bd637686ab0d4e495c3c9869b2c6a0dec14182dd000e0e7c6b582f5017e1aac376869b073e09e41cc87cb00a71bb43c981ed0d361f8428c854127ce3a645938053099a01ae035822c8f971bb43c981ef048a1aac92b869b05060decb1a86a705ba001c6b582f585ee3ff424489cf00ea134c2a095e515862c7460382f5181502be05380af099d080e106842504051f2610e938c84531d6c74e822889f7))) (q (ReplayFast.packedGroup 6 0x2c7c3fd8b1880af000401c80e109aa008400982e106fa015c3ac8eef166a1e645954057800200e407084d509be00841bd9129002600340818001261e14c48bd808d03aa2d044e1866900ae3222046c01300020b84207406f8cd201ba010c00d011a12d4009802107ba0b6c464408d802600841ee80012e1e023401c82e101c2155c09b816d01621194009800110060f747ab82db1b0902c696880d9191d008600981b9016200e408180210326452c28d802a81b31094645942f058d02c626a84df001a000417084b52bca03640588c6d18b619dc63886692dc9036600684b5024e37a2058c00d0206156416d981f0911023600982e1011a269cb04408d811a00e400980d8811b004c000808d05c21354af2848c8073004c24a82e100722ebc000808d0162306416d8179178502c601c8013092a0b845d782db0026000404680eb14e2140a01cc10500020b84058838916962db45b892d105b600e2058c3890cda02c4009800105c229c4777917b13861c548988b6902264bf494a975b12662d84100970f119e046c1eb86a308ce4c940dc8b531972131c262848a8227000433c82db1619041604080b181621c8c006810301d600ac06d82db04f2484c2c78e2118ea0eb447640e3853615a2058c37b092a0b8405895e5285d02c6009810300561b3c000837b05c202c41aa824907ce224c49d97b916d2304c76c8cba816357941708cbd23160b6c5f3409b80661022040c00d22a90096af28c8a80270204170809b0ac2026c0828013051a020401281131716129c16d82d5030219e426a98071b95026e082809b00260a3401280012e1e02c416d95e50002055c33c82e11aee5d5c4488c5d0cd6218c5f484d5191902c6082809b00260a3401280012e1e0b8408982db303e02c426a80e31915044eaf281058136044c987810482270b6c089801301360a34012930f00025c3c0ab867900021f74bad84e507d619ac31488912302218c26a8be882af2f944ba8b0c8227026c04080010311041600082e119760e3c5b4401ba7661a72009c0130036041416d8081004a040c0ab8de90e5e1354089415780560cfc7ab411380025c3c006810305c2306c07d88890d0e04643fc8c230fb6497430f881d0eba23f2082c08100265a7c006810300020e440ab811309aa44a46f48105103a062698796c68227004cb4f811302af106c1ca41138102609425b80132d3e003408180eb020a1be41c880f10516044cc10932327aa19741804105800218dc2a8408188c20202071c00d12b102c65f18c9f272e49dc6bb409f8cd6169a040c4df09b20094006800105c20b6c058827901360204146923101c63dec2ab80e10c2e579404f40e389b2137c918800d000225640c44081816209e404d82db09be009400081050e5e09cc0c484df004a026c39784d90872003408180eb11da388463a8081127a1262040cf57062a020487d8237140a0cdc0714105816202d613c8de88163004c08186fb1225027e2b59277262d026e00d8013a61e0b8404d8cbd004a2ec418a80012e1e004c04f8c9f2652224443180b1051a4e5c05a40b1804a0004b878013261e026c1708cbd17624ca444c888f07d232c4448888316d2040c0588c47287602d616d8be28163555c3dc8e0503b1027e9948899111e0fa4449885f118a20d417084b709aa322c060858705724dfc05a84af096254943a9924a81370094987801300025c3c04d84d52eb605e43d082db17ae2f9c5bc85870479026e012930f00260004b87806e80af015c3f7406f85b602c2009d30f05c250bc26f809f0dbe027c170942f09aa137c01282db001a040c03783912252004c3348677176a2f9cb9893170c3e226401388cf07b661ecb3b8cae80df01bc04f82e1285e135426f82db004a0004b87800d002619a404d8677176a2f9c5b68c37073a034407f810504c6059416b8899293e06cc3fb409f85c250bc26a82db004a2f8c65e8bb1193e482c43388991122311c467886327324e5c23382af277a1a8c6584025804a040cb7f833f00550096000802506b2027cb7f83cd261e075204fc09f000200941ac800d05c2008426a84b508ce0b6c0ab930f002608ec1f58899119e4e64626866917c5055e3ef87d30fba32f204fc09f004a091c006810305c24c3c11d838f040a05e454883b919761c540ad913102ad0816012809f261e0b6c1c1838f001a2f945e2815b0dea52ac28f8a672a5606162a0955e813f00040128359048e06140ea82db013e4b420eac00105c22da45b68b3705b625945864185879a4aa204fc001004a0d64170809f16e215dc5b1815b14cd027e000802506b200e6000824302f21fec5888b0b0b02135407040259bd20b6c012824706660f346b582a30b96170c04f8184804b075c006810301d60b6cc0f8f7b004a45648bc8f832c42459c01c85e51a5e101a012c00d05b600947668020804b091c1e9815b1029008617089428037006c010969f04ae006c3da83b080431edc102401bad3e1bbc3a687970e7a1d9c00d83d30d32373200dc6ef0e9a5a7c3cb87650ece041407f8001002a008400d802504b627c40ea83470a821eca12bc2570dde040c0158420894f261449a4499a17a3cdc253909887c300041f083a105a609e4b3a4193825a03fc20a815f0325003628c800c813719a433b8b6d197e08ec6734013993e) (q (ReplayFast.packedGroup 6 0x9140a79825033e07e43428d11045a0f8c2674111801a02140d18de8801b0b8400693eb00c6044416e8071024637a4760811282470b8400693eb05ba5704c0f83ef02ba6092006c11105c20b7413d8071001a3274089c6871552306c4cb878e801b37a4088827b0aa2544c00682dd00e2607c089845d1ef612d407089d317d5044e17082dd303e5704150811104f61544a89811302360f3c1e685171b0a12d42328a5e801b0b8413d8111024657046f48789062a0b74c1a82a1303e195c59885170e0612d48aa800c82470c5464e8b1282270444170827b230e048c0898315153e3274b6b411385c2044487b80712b82461c13d812302260d2c16e8f570542607cade85170a1a51144ac894f0ef5044e16e8c1502261544a898e1b061e174cc1a411385c2044a091c11105c20b74038834309fe305487b8113945e45ec31596ec82230b843558013092a1f9439182dd2b82044c80a844d00c65f4402b8111052e56bc2fe853b12621a4c7108c750c5a53f448e411385c209ec15e86ab00260b748c386a7024e048c08985170a32117425984112292046c8d541278fca0b8405f86c530d62e9437a86f1044a1ba2091c2dd0d56004c24a827b0d263b34710858f18ea281421d835e8203040463a403f8c1e348c4a988008073004c17094850a3201d42e185c5304a369422e803f1a221f244ab84cf1fda1f042488771007100fe28c845d05c23694c12850b290a170c2ef80750a2e010c0528013017e00fc27e84cf0f2a587c7338a4b0306041c9ab86ad01220c548d181230e3208dca3d8a9a8247111438e4091879617aa01fc51908ba609428594850b8a170c03a801305c202fc48884c90922511401c819f03561a8404840398a2e0b848c3968106265892009c2e1304a369400995990226170c2e285f90a821edc38a85190a9a142c0bb961f2b8213f42488fed2a86048a009c54d0fca6094170803f12620b7413d95c11b4a1c8c3498127002600e4a6281471c42163c63a86050c5a247445386c8828f0a8408885c70d8a0de2080c6931c4228143ce858e80731a4c1f780631c4228142c7879d18e9004e09387e5304a0b8401f82dd04f6461cae08723017e1a4c03880132f9e0fbc03181df0a36143c2fd8ba526161e2c4c3803902d63d5a01cc31502b6119424c83530071004e3f282e11b4a609405f810124ea1bd43a78ba506960d1c985871511961974243801282031f941708da502ae1ce42e3814730d60404923882d0e69051e17087e51b4a055c39c9825017e3bbc0a3901b098a194c635414785c2051a0abc74f0e2a29947778601028f2af40a3817d12064e9a0a3c0bd01e9049e8aa82e10fca0b74ae08da5304a37a487b82a102220fbc36a83af06ea171ca628601023637b2091c6a90bd5046e30e834a82271f94a3941058592387a081c09522c503ae11a83ea812b040c1438103054a03ac987837b012a5b1c13681732ba2051c33087bf054e505204ac0eb04da0dec08182db259203fc00b8bc128da0252081c0eb04da0dec145837b01d609b44d582bb261e0bac08282db05760bac08195c0820b0244b63410386f603ac13689ab01fe57443df82db25920224279809101be13e207fd30f01fe0b745e740ff8206351411f80ff00e24cac90440ff82063514065837b01fe03ac0b98a57239e0f12081c2e1261e2b4207fc5510a8603fc08184d32c55040e2a196c71a8a03ac1bd92c9153a0b8455585970a860b8405e8aaa81ff150c075837b25922a74a898261167a4a74434890513665b1a075d30f14d903665688acf09c22ada008c14f002102c616f91c9088260e2040c0cb019a2f2a02bc45709ee14cc10a40398bce391a015c5f10a0100962f887a2804306dc1074013830a147a006d5e501c20edc60040018072003404080b100ae32340098c0105c200042478d77112a20ac012810300560384010879301b2155c09b8995190237a4ac1924d24c1036601c80810162015c1708001091e00346bb889111060094081802b00420f446208de9051a4a9c99b97d480af0204af2400d8102579401087e1000200e404080b101c20094009800d05c2300464587051122220c95197b107960ffc3a88765048e31040fe8c8301fe2f5c9f19337184e0a3402b8de905b2147c1b2847081030094010801300020d6404087e1079502c6012800d020600ac8aa402580421bb4367803900020b8404080250872136405880e1091e35dc44c8891119e218caf28c8d18f61a2c2ff82db0c222f5a058c6cf01b202c417080810042004c006800116d232ec3458cab07c2455206cc081004a1364058866b2efe462c16d8bdc81635794040c0390042004c000835922f65ff498a822a804b02c401c800105c25794040802501c231443098c8c8163000400983a100420b4c13c869080734c3c0108103016200e426a84df0042004c081800100560e8416985512cea2d349da40b18042135426f8013001a000405880d90aa212d46f480eb03324a9a075c4b52b2237a206cc00100260084058800d1c521d9c0a98de881633bbc8bd841b0b150236376869a80df1bb41e540578dda4a8c3f084f1024605fc238887c80731bb401540218042004c02b838900724c3c60b403980ae08ec0108039002600043e883c1011a135403740578072004c00082e101c2135402b85d5163a) (ReplayFast.packedGroup 6 0x5fe35587e50e9e0a2c13087110e1e134c6f88ba5029a26c423384b30dad04062e38517020219643e141798dea28c413a8eed0a2e45546e5408d8d560234106414982ae05241064177abca5c4a0a4c693073e0e641bd81572bca31c40a48b4082af1a4c52982e105ea162c376977b073a4a8c29241558cfa0f94815889904c2206c17f414d8d260b745e792d10ac20b74170814d179a15dc2bc8bd305ea2dd20a6c56105ba053452c8bd2829b158417082dd272a2ada0a4c5610072134c16e823b265222444318899120a1f4c2d48147919e08ec6108bcf18b605949cb949f27325cac1468467187e0bb4351855d18c900e62b082e100720b7409f8a710d0104fe60e83831b9500e611d93291122218c0c1856105c200e407f813f028e0c541c882dd011e05243368acd179245ac065828f0d8d05263ab86ab265222443e9895f1daa45e42f1907f2946211c91186330c5e1c9422541478eae4ca444c881b029219b40a6895e827f04fc3368148827f15840c1823b007203fc9948899103604fc4af8edb02aa051c1c8814d85ba05320aac0ff04da09e48a5814d079a30f42c08c3e829b0b843ba814d0da62f4462a414d877e2afcace8bbc827f060c11d8039027d051e355800d051504fe3a8856105c2154438f84fa8073158435582e10fca0b741cc871500723b8c367916b04c209d409f814712be1d4435386c4828f15843f28a530cda148c61e413fa6522244431875712be19b45668bc901961e0a09ed40507a203a43c94113800213ba088c0db051504062a48bfc81a70594385849b0d6e0d6a061c4a10aa5002e79685190202423c25990870c9202741fa908b08b212542b18ea3005a05b40fc922f0a16034c844880b103e043ca7680c3027a230403c807313b2002a080c519211e422c0fc922f0b11034e32488ab29da142c84440af8d4636144a093d68123027408793cb29d902261a697ee810b00e40a7808505c202fc0448d52811f118c01a403f96e62ac49ca8b6a8073118c0064035801a02440d381830d56023c01c81ab007e3f5c79c803518ea049c01e819f05c202fc16e875b02220e8c20f90c2807f1aac01c800d015e09ec0478091034e31d4093803d01a603ac1918101056200fc87541019e9a00fe1a7930f17dd00f68358f6f056244ea01cc101007e129400681a7007200fc7108237015e04fc4a980d3064e1ca4080800d007200fc355909f03061a4c01e8507022649245cd88a51142249c91185b30db5044e24a811d1866414c1ae95c4807f003401c81a7027e040435580af05c20b74048981f0f4e046c269803f185100e600686ab0072051c17082dd0225051e00681a7027e040413d80af0d2617842c782370c0a12943948953064e18b4069891b124e2d442859052827f15340064101801a021408081a3011e0b8405f800d05ba0404088c46f033e06ac3e3875b075e0a02080c00d034e1aac047800d0112021405782e1017e145c29d810101fe048480a86ad00ae1e1c703813f0f81040613d86ab0026044424a8100827f03fc09084cd13e9034e047800d05c202fc069813f06720d0411b819f0356022416e87a7100a14340e0413f81a602440a3813f046d051e0aa800c81d73c7c158902881a7024418a808f0d5600340c1812d01d60ac40698c75027e0ce489d810d0a2e249209fc2dd0235034e13d80eb05620aac01d812d01220c5405786930bce034c02e8729171200ac30290e71a42432a069c0af135e211c911884d104a211494192150bce09ec07582b1062a023c00681830d260ce409f86050c5a1cac0698517225a000c060897e827f0ac40c1923d219d03ae048831504f61aac057800d030603ac7a6858f028e145c7a2813f0a1a3d2a0a3c12d062a3d44690872900563d2a075c6ab152e02bc01d8091011e003434981470c0a2e2407583391f82049c24940eb862a04b41a3851701d5051e3558a97015e340c42688250076024418a808f001a060c63a812729823dba093c1cb075e11443e040eb9a06211c911884d104a2114941921503061a4c302862d0e56034c7b4813f0a1a3daa069c03b021a04ec1a7921d150a0bcc0698485112203aa090c51718650246047827b001a05cc99892cb0f5e1edc0488661066e0ce40908451029a55d41c2412184f60034965808f01220ce426d834d0d561a4c63a858f140a04842f08dd0812309ec00693310f5e4b2c0b98881011e02bc04880ff02431aac13d800d09b60b8405f8c33008600e420884b3171902461d7924f075e0482047c27b001a0b8405f812702e64cc426d92cb0f5e3d5c04881ab028e048404787c6828f3d5c0b99805028e114495382e93049051e7ab980502a5049e3568f57001a0b74093819f0356150c1144127801a0b743558f5705c2004c089c4d30f4d0246006826b0d5a07e428b834b012102be6f482dd015e134c00682e10f4d044600684d30a8d02be00681ab304a1a14089800d05c202fc09381110f121aac0448de9015e11744fe814709923dec2ab8dcb2202078425f4147899e08b46f489a32a75049e0068de9024e17342e581470436088c3e0414790ba60d2093c5430019044e0068089024e044c0319825001a0b8405f8a27099a1f02093cde9001a053c87b814708ba049a0a3c00d1b824bba093cde90cb612d2091c00d05c20b743d34113801a))))) (q (q (q (ReplayFast.packedGroup 6 0xe5c0d883538e6205fa195c54d0d9e05340d8830f8f9a0f741f38013112a17dc0bf42978a9a0c3a10bc1fd0712085c0c1814d03fa50744488863112a21dc1eb83dd04921b3c3a381b107421a2c1ca81a305ca0eccaa8832b02961d541d6895e842f05340fe941d1122218c10b819306a619b40c280db011e0b7414581b904c24a7414b81b286a7085c0c981fd029a1b3c06d941d13de023c44887510eaa218c0a583d90a2245acb1082610356135c0d9929d04970b740dc41e783fa04dc0a686cf0f9a0e340f38352842f1a4c1c38217049605e21a9d4c3029606640d1424b836205343348ed903f9085e0a681930cd20e1c10b81b1049645e4314854b0355092e1c38352842f2cc40d8814d03fa1b3c30f85f5042e34241c6838102f2092c0bf4387870e064a196c37b02f207f4367824907ca225443b86ed03620e843458279034659d417280e9065a04dc0b940afb03e02ba1d6c6690cda0ab40c9818505ba134c0dc939703650e560bc81b104f21a2cb3a81a2870f1bb40a6866903fa1b3c2a68179071244120e6cff703990e1616e949886f3411c1578f2886eb3db478e831d1e6d0d9611f817286bf113c895400180024b8209ec00102790cbe000832e807f000401f40bf817e0e1a1aec0bf0b710d6e00097d0832f00040cb4355800213ea00ac0bf0029001e000800682d700040b54353800247fa02cc00100b10cee0008d3e866702fc8d840938002024a187c00123f50c0605f858a85ff000456042f58002128a179c0011ebd05ee000817a85df02fc3dd42eb8002130a105c001041503a600080e882a302fc0a8419b8002066a174c001154d0b4600082d085c702fc21040678002019a0a0c0bf02810b8605f8d6685bf000496b42db8002138a16bc00112ad0b5600093ea85a702fc6c042c78002113215ec001147d09be000826e857300043bc42ab80021932151c00125cd0a3e0008992850302fc82d40658002019213ac001241d09ce00091a284db02fc8af426b80023e52131c0bf1aa1096e05f871684af02fc6ee424b817e37120dfc001037d092600089ac848f02fc3b4423d817e289a114c0011551089605f8a0a842b02fc2cf420d817e27fa102c0bf13f9080e00084ec8403000412541ff8002266a0fec001158500a605f802883ef000456541d5817e17720e0c001157106e60008aba8367000457041b180022baa0d5c00115a1068e0008ae283270004574418580022b620c0c00115b905fe0008ac482f30004557417780022bc20b9c0011565058e0008aee82bf0004563415780022b6a0aac00109d505360008aec82970004572414980022b5a05fc001017d00ae194802a828f0594333413f9a0e0cec21b4101aa2622042a840ff8cd20362072c00105c50366006856081a745f418f911c8133242424982ee811b0a0c01a408b8506023a037c6ab103900e617080bf1429004e0b9808f239d003616e800d01fe0b846a1800d01fe0b54170800d01fe004c01c808d00de224c49d889110c6226440d8895128e567405e95e51ffa372c63784d318b64e5cb9582af187e26641e88c7081033d2481d82b121c901be75c83e5047e2b4a01ccf57303e004c00680ff0d561a4c87990f70072002cae2828304f203c484184ab206900e635590f3051a179c01c803705621aac879800d0d260a0c13c8ee121b6442471281832ab500e635590f30bce1a4c14182791cfa3d0c0188e1d08b6584a009c06f0eea003407f82e10d26004c2698203007202040708a71168102060378775001a03fc17086ab04060e6c01a82dd0115004e00680ff05c2350c16e800d01fe01bc3ba80130fa60204c3e8431005a5bfc1e686ad0d56003407f806f0eea6094009807101161f4c1f3889110c6226434980990722034c24082a31eae31d419f82790bc2163c88495e5028d034e3e983e71122220c0bb40998d5643dc14585511bd21a9c0828d6b25c5022e1cd814f048a022c1458de9283e387a037c06f05ba02360068d4501fe0b840468b8b15a202e42ce408d801a03fcaf2406f929a003407f86ab18ee31c403791eb0736053c1228895006a21640d8887b051630940af8261286101be63b87ab1689004e1708202801b1f9400982e1029a00341bd8399073a0e7c04682f500dd023617089ad05c20f9404c88991036023204cc7df05c202641aa86e515a9026609f80e0811b2b448b48c508027053416e84d302ae00341bd8399073e052417089ad0d26294c2128ad102c6316c6388c21168261f433e87d3251a059403b8431112a22644488893205621ec467820f10c624ec13080d327324d440d98099058a119c3288417096a0af4208847d148e1e7c6328fab037a07fa006c08d0d561b8c37885930d26294c00680130516609425b854d020205e2046c6ab05c21f940068013051660940a584b71b4a0b7439187131b124c8c07284cf303e23b43e1883d140a14642f081d912d500360a682dd0fca1aac17084d302fe1d3c04687150a9a00341458261135a4b4406c8c5b147a05520bfc17f0a2e1f9439c81f682ff1a4c52986e30de2164c3f28a230a9a145c28d800d261e18340ec8b40811b1f94355869314a61d3c3878711011a47f42ee408d811a023c35587b105ba2e943f2874f0cca006400b87150e1e0b8417a85c3090205fcc0f82a102ba17bc5fc830f0c01) (ReplayFast.packedGroup 6 0x10e420388a91012227c1f886ab00da43cc13c84d7076648c41bd824f056247648758f05013a17cc027810b01de1fa407683e502c21ab43538899041e085c08a803c817f116405640bb815a135c35583b324620422056c6ab015a0b7418180bf00da0dec35580bb01c20e6c1cf98250d0a155c11a90f307ba0f5435a870106a90ede0c28bd704ea56721aad30f2c16323205dc0bb015a1a4c06c86ab06aa01e4987818486ab338475740bf85ba01b43558039304a1a1463a83b1303e02fc1aa81af099d0c0e6d68125b03e0eca05dc28300d902b603682830d5602ec86085170a3247a40569028817702ec355806d21823c1434980d906f63224af286ad0d4e60940c284cd00f203840d6839b035230040929029063a00f20e0c4c5304902ee35581df0d56145c28c90290d5643048f480ada3ca100c28591e080db1aac0568fbd015a1a4c0e080d9011e45ac03686ab1b5a02ecc108d46817702b403686ab0cc502b6355808f060601b40e0869301b20edc78281df00ea145c28c850b218202b4814802501750c0e047806d0d560c0c34981c122d636b4c1084e701b10c0e1dc806d0d56023c0e083b724c612a418185170d1a42ec8118a1703e50ee62ef806d09521aac04783b707721464181868d217607cc81143b98d5601b46d681c1011e45acc10869301b21aac27343b7a2f212a48b941c188b207021d9c6ab18e90426084860e838301b435581de80db023c35582dd038202946ef843922d60e14036861b086a1c7c03783b1a1e635ac63a436b8d5602946ef41c1a2d6029435582dd0d5a1a9c57b83ad03823ce47cc94dd21e60c5418b832318ea03ac6b5836b1edd0eb635386ad0d5646ec86094dd21e60c5418b832318ea03ac6b5913b06d7047c037836b14c9070616e916b014a1aac0e082b12135070607886ab1262098434982b1080e227c45182af1156248c82b981f215a19241b494e70cde1d5487987d31ad601bc380886b03824e545eb4003831a000a1c3c3870af90e561948788870f37ec28c845c86d3128423b4309a386127c8e541099b5a198c084849f23b10a060ea83090501067e0cf836883eb1c1c418820903e90dbe1ae843906dd0e0605e827486eb15241ae836f8fc21bb41b2c00707950d6e101811309661e521a9c057107d0cb602e870c865710a4171405b8876016a190c14f0c790c3e57c800a86170e3c3d642ff80ba3c2217bc06306b50bd621f88cc85d713a41a542e7806616b216bc03b06dd063e39d818e812f17a404b42a38d560baa079c23901e50a8619086c2851317c435e42459d3e112210bc331167507ce0c68b9c835f1edc34a418788720e6c01c8245029e06bc1218285042e044c101849503f212dc151846903e6165413c92a71b8206ec73882bb096a191428b8a071fea3a440c38d1b05120ac4969428993f63ffc1448fc2830f0a845828255021a0c744fd8fff208a013c0c342a186420ca483289fb20620a26a7388532a6d0206503866f124248544559537010254a41ba89fb1ea215fc78642178872090c003803907360dec10b42438736090a10bcc151ab2582201cc039042d01be35686428073053c12286ab0736090c0f981c5038652ac68887e305121534349837b030603641cb836905ba39c418582a10a8600e416b86bb0f0e145c421806e85af1dd492b875105ee305411b809918ea2fb431387d907ce57946d78bef235e2fd2144c14f048a04f4a0f8243842e053c1228a9307ad085e0a781f883eb61249ff41e7846a090c1b24197834a07bc1004181840208b20a4c1810aae09d405c87d7044205220c0c2f50aae02e40c040ab81560b5a09cc1b90296504c0fb408583fa07d40bc80e9029a065c0428139030a19b40f387d3283a225443d83990a8205fc61781a327b20b94133812d140d079e0a681850cda07f40d886d3234a0f5c1d08099075e0e5209cc197010a04e40fa80e9010a05340bc81fd0356079c36981b10732134c2a0817f0366068ca0e889511c24d2a0f3c1f501d2065c0a681fd02f2134c0d982dd037250744488863272e0a3404c408581d205340cb8c9507ba37a40fe80e9029a065c64a81f502f20214ac4828907ae5074448886322d6098416481b908164a7414784d30365065e0cb80e9029a07f40fa8179283a2244431874701d207d40bc8217029a452c1d69070832f03a40fa8179042e173c59881b102f2085c0fe8173032e276c0f388030db103a617f81f504920f9444a887b0e0607dc187817903fa1b3c07486ed065a06c434581a3249a05fc1739666861f1c0c0fb81f504920f94448888324ae1d941a9814a83eb07d4187870303ee2c840a5832b03623ae4448888306a7504c125432b8a9e001a187c1f505ff1f8c1e5830f02961d9417f430f8fc60f2c0b9823507ca1bb40d887d91052061444888631132233c35582dd09a606e426e81b303564e5c9a8828d082e048217fc79107aa02a416e840a83eb07f40a681f50a9a1f4c1f381b1112a1b4c17f41f58a9a07d40fe814d03621b4c18741f583ea053419581b1073e3252195c1f503fa053436987cd229a0f9c44a82ff928e0e5c1a941f5865643dc195814d0fa60f9c449893b073e1b3c0a681f502e61cb40a5839721ea0bfa005c00b210507d6122814f03ea071c1cb82fe86571b3c0a6832b0fa60f9c2a68895128e)) (q (ReplayFast.packedGroup 6 0x28e0b981e710c6224490583eb07ca05343ec837b060206c2050d30f00d20b74050870303ee06cc0dc97912e56119c4329377110a04e2050c0a30116028444c88cf00f62244431930f05ba06e4b95929d03ee09841e6916b06f60212051d30f00d206ca03dd30f00d2000c349845f00f6028c9a881b281474c3c12540a1a61e0534045930f0d4e1ab43e9932907ce0dec124814f239e004c14b816f067607f417586f5036101ee6438db1001501b633e93512ee60b12034c0a1047e01a4987807b00da02f416e8be7270a205c41584d7011a003435386ad014632fc2a68b6d00f216d422f88ed1bea30da051c0a100d24c3c03d806d05ba02945f3407b81424c3c03d806d09ae003416e836f01462de45d980a5819622da051c0a109ae003411f930f00da0b74045809106b202f41f28899103603cc8d340a1a61e01ec03484d7029a05cc046809106b2253407440918072004203dc06d262a075c036807b0182024426b808d001a1aac16e86a70d5a12245c18d4708de35ac037853304b20d4c0d682008123135c355808d00d2053400684d305ba01d428b89cf1466369a03dc4d303ae01a426b800d0d560b741c0807b01222f9a03dc4d30d56075c1c084d7001a0b741b7807b0fb22f94048c08d08b60a34047c48900ea273a03dc4d30d56075c1c0806d09ae003416e86ad268202344148be1015e26ec28b848880db01a426b800d09a60b74001806d0aae4c3c0f383b7030a2f5c647817d01720dbc44b9341191a1cac1f2406d85ba135c269800d00d201b403d8039002645aca4c836a80db03849878185191e0dbc2dd8c8c80d3135c00684d305ba01b43e98069049203849948899120a206cafd8185066a2f5a034c4d300da1f4c26b82dd011e02941bd803903ce155c1f692c100d1023e036807b09a61dd426b800d0d56024401c839b0aae0f74047409180da01ec269877509ae0034355916b06d64c8c1c2871f00260e4c2ab808fa58209d45c1407b89ae0232036c07b09a601d400184d7001a01b421f866d011a0b7435589cf2c6e607c184407b89ae0034336808d09a61aac64481c112b101b633684d7011a01b405e8e8a80db135c046877509a60b74036828f015e23b2036c66d09ae0234781800309ae003421f866d2396135c00680030882134c03a91b68003137426b83dd07aa1d9c16e92570dda02a4205854b00020bb426b84dd07ba0b741ea876724ae1bb4054840b0a960004047807a80031c6404880010b0615d4af68afc800345ec074800100d9024607097fd037e57b4034408f89ba135c91888c680f74b440c28275191a3bcc036d6f90c8d01a644c881b076d00ee032806906c609da01bcf41063a3c3201ad5551d1900c664781850caa15aa016c3dd08bd00262f08de9013223b4502872912d5000e03684dd00da134c00480030d563ce2004c0090062009601a916a80135f0c13d80250d260364001806d092a1aac8518eaf0e6e0fcc028802d096642b485d8649006e142c85a94ed115600244908fd70cde146c3bf90c2801302442db85bd001100de85d85af0a32142c7eb80912169009600186ab2181000e1d9803100da000c26984dd0245000e036808f00f6075c01d86ab000600c48bc803708ce145c285815d004a4784814836d2d09023e01d82dd0142250404740a18ece023e28b925680f700ec355803121e60f741ed8517075100ee01882dd22d61aac001917900da12541d684d309ba332a001c06d092a1a4c01b8649015a1aac01890f3056217b41fa824f07663e0416e80bb1e3e00ec6818845109a21249418825100e248c337877500062a0c1ee83db06720e8c01e810d22320d341a783511e9a09eca4c8e891f42063402880a102761fa403d823301461512001c5ed0d560ac40188f8101763c7c681884d104a02b40eb808f00063a2205dc06d006e119c0ae40ad8d5600c40568325062e0c8c87982b1076603ac7df8d1f1edd02b61588f80806f1aac01b80ad23b100de05686ab05623ea2018c0bb00da1aac05f803101da134c26e82b123ca0ecc879827905060b7435686a721d63c141d8846f09ee013c10b803d006e19149ab877d08220b8201bc09d07ea00dc12780ef004a47a4a5086b3108a213c4208291182217f48e691e10a7210ba077c3f50a3a40a4288809123c103b605f80310d560ecc15891a923b100c63558031015a3ea2018c0bf0d560a0c74480311f6e3ef405d83b321e60b7435686a70762085c01e80ed0a3a144c7df8fb1063e29d2076c06d092a1aac34980bf1f7a19247db80bb1e3e15fc28b8fbe817f1aac79c80ed0d5602fa076c0bb00da12543558693218242ec26e84d3096642b432480ef01da37cc861877f0cde248445594ed0a1642d2077c051009e428cbe1904081db1aac0768279208103b6355806d017614747eb90c1096642b432483f5217600b412880910a2242d205fc2831d5d02ee03684b5015b0b74092406d80da0a0c05684d7076648c405f80bb08721aac34982dd126203c487983b121e2101c45488a3109e248c0768fbd1e723ea4a6e8649062a19bc3ba9589007a528418e8fbf1e3e3edc24b85151f6103b60568439080e228c491889f11560fc4036827909ae0ecc91886ab0d2603b48608eaf208242b41289615009e027432483692a5221e43f4866f037a058437940ed815a) (q (ReplayFast.packedGroup 6 0x20ac0c393f5163903165fd819300f607f403c8b1d072e0e7c5f78c15030e1c243ea8629047e239c5bf83c901a2068444a889911221e8433886790bd221ec41a8883177e295c0a28b8104f2081c10480c503c625a4aae419383fa01ec07c8b1d032630543a0854b17f5064e07c854d1639064624a803e81f307f403d818303223bbc473889510f61f740928bef02ca028c15d80f9032601cc03b8a2104ce0dfc0d6d4332cce193c3028ec2832303e407492e882d3134460340f980f61f740fe823903062fec2dd8079182a0dbc60b97812652028c5bf8895113220ac40d80f9041205a40c88eef025a1c54a5595d2832701ec0fe8239275607f411c80f5246e301c0bdc4d1017a30020b1c0f10906281463a85c11c410586a9b804f1a6502a6965933101524b120afcef11875055e30083150cae553a032c065017201ba05fcde9064608da043d0a5212631fc7984083814605540ab80bf043a070c0e281ed0392021c5f982d90196020c11e40bf8146089497780a302aa0d6417780bf1bd1055e7ab8155827a4a9a0a5ca370145051e81490c123d20a248f040ff81fe14f20a2d2ed03f904ee0568c1b11124c0c114404b929222a4404813703ba076c93d804b00fd04e609b87dd0289049605980c70861008641a81b708da0082091c721007d046e11d83ed112a20ac52481b4822b0e3c0b3868b287255ac011400180020d6a089c001065d042600089a0820b000439340938002024a07ec00102f503ee00080fc81e7000461a40ef8002082a076c00105a103ae000864a81d3000416f40e580022eaa06bc0010579032e000826e8183000415c40bf80020aaa05dc001294902be0008d76815b000407d40a5800229e2051c00101c90286000820281230004655408d80022ec2045c00116d10216000819280f70004609406f8002058a036c00102bd01a6000815680cf000465d406580022eda02ac00102a900fe0008112807700046454039977605da018c0010a7e10b41014027841a0dc2012c36d07be4312009c71f0ee659d2006c9f300aa4392001c3b5045900060128013001a10e401c800100061aac3498a051bd2118c22c860311da24c40788e2100a253945818917123a247c05e87eb100e213c483807f060e0e2423394a32b890096009800d08720dec141802508b203c403d40258026022c476401381160a3400684dd000208fc03482dd0026579401283e48027003422c82dd303e1374000806900260334065895917a9004e1bd916b001a116416e981f051a1374000823f00d2256401380f70172155c987803106b21c0c0098104804f204c0be8863120626cc2b54025adf22264448881b10c603dc05e856a801b00e4355800d011a273c046800d0072000403482dd0d4e1aac146802508a24b6c032876f22d60dec3da95e5007602e490685190a2e344492b803f17660f742dd839b15fd0096146808d001a000403482dd0d4e1ab400180250422086c154846f0eb6185401f837b22d60984987823f2df2009c07b881302fa218c44b82c3128a4e845f34027adf2009a01fc08d001a000403482dd00065794b7c803b004f02e422f8b79174610fc0364025851a02340068039000201a416e80030d56028403780272bca00ec90680250d56000c16e8069000200e4006808d0142009c01f95e52df2019c235987d197d019e355800305ba01a40008039001a02340508027007e0a34af296f900de1c0411f8079087e019c1f2889110c6021436780a50f8a02443be8a82807f000416e806f011a0034353873f0b8e1c4438a916b21ee37ec35f8105032e01e432b96930a9a12e201dd6f9047e03dc323843110261e6c3e98863058a2fa41b78be6804f000401c800d011a00ec01380791dea3a9c1588e80807701a435682dd0d56000c0008039001a0234050806f06f645ac01d8213047e1a9c21f845f032e4c3cb7c80f91026218c01f981f051a609405680350e522fa2013c0690d5a0b743558003000200e4006808d014201bc1bd916b0076084cc0f98250d4e009c0cb930f007e028c05780ad24ad02bec0f8a83015b15c428b894e81470dec8e784b51d6e306a01fc37b06de171c38a8a830236473c777402780d21ab416e806f011a0dec8b5803b0426186400680390d4e000c3558027015e3b4c01f85c70e1e1c5408283c71bce355a01fc37b007e1ca42c8403f807e473c2c2918c81430a346b58941077a117c0138079087e145c14a806706f61ca45d28bf13019019e87b95e50efa5be40524039800201a416e86a70d5a105c050844f169a00348b5837b2bca00e4146806701461df4b7c81af00de35ac22f8079014b2d4c0368b0c8147286c29982a8807302840348b4d22d60decaf2844f001a105c000823f05ba23b403c96f907ca226440d88cf01ee02e40519351161a00e45bc40a396a600e45d1407b8d5624c4000823f00061a4c6f483e504f2226403d858f103602f4ace96128143114c0464085847e543c5f4407b80061a4c71084ab0b1d009628b92c480030284987806905ba06cc0dc817301ae028c9cb828d000205349058899119e00941bd8283010a01ec1cd83911c0a05e40bf814702950096987806903660b740dc80a101464a74130808b22d50006987806903660b740dc80a101464a741309397051a5cac0fb8f57079e0214000837b0049) (ReplayFast.packedGroup 6 0x257a00cc01b05060a1c0c891430f62006403083010146001407f80cb062a0d2c10f8a8318ea163c3c2824d2e2e010c84e401981461ec45d28191000a04b417b855f0082069c0cd850f07f2006410088810a821e142cd851901d6072c2fd860b0969032e03d8059004b009483f839522f902fe05182bb0c0a38f200dd143000a006c145839d01460aec37580b5800a5dec879845f01fe423c86d83fd10a254da00dc0d90c3e036c14282e301fe079c00d406ba2260282014c0c90199002662280e0800b002407b80b504fa31d407680990e5209ec4768133046e07a413c804d1ce2028c16780e9017e03e4002801f074a3b2c3ba86af0d961304829400981ee04cc05f831504fa09ec07680b518ea0264394806b1c4223b411b81e90bc2032c07a800920a607cc08384130051002607b8133017e0c5413c827d04f603b405a8c7501321ca40358e211ce207642ec800880d70264200806a81db03d40028517096902fe09980f901ee03d4002807b014603b413c80e904e202d411b8319064e02fc04c86c1141e197425a85f903a902fe05f8379027d04ce07a800502b903d607a8055099a001426580d6823b146c2fd40f99eae03de16480a281eb001402a8795014503860fd92fc811f0d0c27f807a809b0d1c300807a8097152c0454005811e0be402684b31c420bb405a837b04f6076473888ed046e125413e8c75091224c443c80051c020f0c0f0804a811f09ec047807b009a0be413e80b5096612545878e2118ea23b42d088a9101203c45028163071a53aa047c04d05f209f463a80b51eae12cc18a834101321ca413d806b98ea388424480f10239013602a804d04f60be405a806b096e023c2628a04811f036c04788ed18ea180ca9988b10fd6202448b8951046e14741a0893101e201ec318838d297d01ae17c8f56809b0be404c80b504fa31d413d88ed009a281411889170fd654cc25b8054809b0be4026827d04f602d40478c75062a02643948099088e03c408e8e20809b0be413d88ed04fa02d41bd80a313a203a406580ed013231d40268f5700f60c6c08f96bb01c203d4502806b0f8a2c4a035c54d032e01aa07ac07b1eae07c429083210f8a0f743f08b3281c302d41bd8f5700f6190418d404d84fa09ec17c8c75013208dc05a832706f639c40ec804d00ea0022026ce7105f220f404c808f009a3882064c0a108f600fa03fc07f01c1031e3ef822103d62cb2062c7cf0cd222e204fca9f069601ea03fc07f01174c3c045407f818a05a403f809f16d62bfc9b1837516d903160b4807f017a125404f87d51382271457f803f2f02295c21c9219040e031c06484190e660e2c09993b880ff05a405e866b018a03e41d180a305761f540b49795112e24bc34f869d0ce618a411f88991126206c42f80f501ee486406380c900fe1ffc42d8299056d03e606287d50cd605a405e809f01f20d644e089c504922cdc0928a4511ce5d5c1e48431243222443148625019201fc39988830ffe0bc497f40f9813e2cdc04f80c516da1f543358169017a1d5c4e089c5049225bc9cf932917024c1c52e941b2eb6257c06388990c4218a431280d50ce61b4446284ad121a22ec23c40c5813e05a407c817916d62db43ee979506b2001c1e983d10dda22440628117084e2cdc4418b6127c62cba0bcc09f16d61f3c0b4809f0cd602f4124975b273e4ca45c093070f4a082444a88990bce238440d80f50a8248645ad896b0a5503e63358169017a3e3a04fc169017a027a068d6ff00f5027e051849500aa125404f853f007d027e0bc8169048203445388b5f06b2027c0038b3f039e2d7204fc9b90cd605a4929817904821f6c21c811716b215d4936809f2422169495988fd11fe081c06380c924321e8433a867311d2230c2b385650962179407c40d182d2125401f80d111be23f4bda40d182d219ac0bc843901a216040bd84670106062c2a48b732f6a23fc48188c302fa12b20c5c169048207d42a48b7282f7039c347849501ad0346335925304821f6c975809f2422169495988ff0412031c06492190f4a19d4339885f1186034425884af0bca03e4233818b0a5905e6335817902d202f40b4817b0b064c0a0bdc495007e015457e817b1b521d947148b01032611647cd4193892a05a402a840112b213147d185a302fb1f6c0be892f01ea1a7490c862518bd05ee0b483fb15e626a421c84b704821f6c975809f24224acc2d2890111fe1e9433a86730412031c064921911c2230c25884af0bca119c07c8795082e10ac2968afa82f319ac0b480bd0aea3ee20b4d30f02f10516231827b0aa20a0ca89411781064dda07cc117274611e2068c24f04a60ad2066c1c903f215b428984b480f74c3c066807b182e03141bd80f9163a0dd490380e90151033603d8c17018a0dec07c8b1d01465dec90393a12ba101ee062837b01f22c740fe823f00f61f745c0866926525d6c44987a112761e04394854d182903160c9807b03fa09e406680a3047e239cbab88930cee217c6039113051a0adc03d81fd047e0334bab8677180e05ec06240cd818a01ec3358c01081a0314066807b0cd2305c3358c01028a020c25a40cd83fa01ec06886970cd630040628431019a05a2068c07b0cd63004062807b03fa1344ab48c06818b064c0628bfb00f607f43ee88e7148a06d444a81450412)))) (q (q (ReplayFast.packedGroup 6 0x1f12035c0a3000a01ac0448009004e004405780050222013414580bb054a028c16683af054e007c18880a91d9502be051800505160a9401c82cb1b821f12044c0a3001a00241428039004e0e6c0c3802b005b0e6c05182cb19be1df2015c07b0056117a008c027001200340088285030e0e6c03d802d07ba00ae879830f088206a40b683290b2200aa023c519013d00460238011004e028c002808901b60a9405783db016a0ebc03540b58d120f72057c09f034a3d5c165885d045a0a9c0e9976d01330d148f8807a81130014004828a808f009c0ce81750426004405180050ba200fc02384130a1608140e880a100021a3c5d0886c808f00fc013816f0446002400280a1096a131423f80470665004601380090021009e00680b501de02bc044802701460aec00290db009e026487980db050a423c8d2914b1232211490a826504d20d343039799045102660028027001a02d407780af0112436c00480a30576187c21f95371bde02648c88857088e12dc03a88bf232e3e3c8cf8495013a1544239852f0aaa466a057c0c1001a02d407780270146001404c80e70f261bec37393a1015e0dec1ac8b13040220ec1b940c18aa2003405a80ef004e028c002809922260a743c980db085a09b205ac0270012117a013c0a1016a009c00480a3001a001434780e7222644ac26783af0aa259d401f84b308f603041e683cf0b0a04ec76882850161030623a8b131bf502d600680b500f24c3c5b540b5a61e06c204cc0b502d208ec04c9312816b01e4bc98b54813322644828ebd0361009e04c802706f60034057c0af00f257940d840afabca2daa052c0a3067a15cc23a4099804e0dec20b800d013210041248443116a226c05740998aa2028c03282cb059a009c29785350a660264214849d0a3e25ec20a95828133028c16680050ba2127420e40898cd2041403c8176804f0024002828b02e2006609180a0802f0014a8985d706ce005caa086a480130064032800901120f6c1da80a30596009cc1382010ba208b429b856881130284051806505960b3400c802700120a0c0028201007e022495380c1058e12d2044d82729e20ed41d78215045a013429b842880cb028c01cc00500d5009e051800500d600e402f8027014500e600480190506028c002803907b60f5400080a109b6444c37d81a700c30a0c093804c8073028c002806b004f050416587c080130024141842280130064143828300e2028c0068005001201040218039079a009c0509113075e0074a8995bc804f00640048041008600e41e6807b07a2609ca78828301460184ad780272092055c6f44061879a01ec1e8800522260ebc09f872101e500e6c1382870506009401c8de900bf4a9c02ec4b5007d00e6051800506b2009c88984c5054e172c47995130e4225646e44027882e44a4056815f0452031408c4025800a0092004c019304e0a1c1418071001a0014a448063122a00e402680270d9e04849f9801d07a60f3406092a7264e0174056815f023219dc004405d870e1004089401d80f62c4c1c38401003a0eac6784039a9120064141803900ba0f341d78a1080bb018cc1394f10506003400283130182174c1538de9015a08a4bc981188073522402f8019014653c406f8063050600141bb87bf05b20ebc012c0c10141006e879816d210a002cb4291828033009400d807b2eee158c8c7802b12fe423c00c8f2c804b034400dc28321ee006c02981451665006e18a8283004a006a015c00b1f0e0ac48c4402580b215ba00dc31501463d5c165828321ee0014115837d170a4b2c0dd87c0803301943348038801b00148a18019000e03fc00682850506006c7589043218202fc3a38df28037450c00c8007001a0e74141828501460aec05a83d700f603fc12e801b0d9e0c7c01288ed2b123782012c005004a562401e80bf219d006e14180a3000a006c01282cd031e47a405f90ec804b001463a80bf0b1d006e17f88ed0e861cec071400da286006400380a3057603fc0eb8005001a036c143801b004a013404f807b079a01740308dfb21aa1e248be804f005609fc8b78845011204a2030c01903ae450c00380ff001a036c143801b004a017405182bb000a018417f90ed065a013c10c85ab0215018600c81d72286001c07f800d01b60a1c00d802500ba018474b8b9300563bac2858efc80c317c405182bb000a2464422921500c23f8c0c682272975018602782190706099202ec025000a3ac4821907f1fb2013c0c6829e8037001c0a7801b02b603fc83f86390c760014776908f30d602941eb958904460a8c140401b81b6001c29e80ff02b601ec00d805d192a0c948d2405d80f656246f483250131006e41080d2801b450c00c80050516006c0ad914300320014145801b057e450c2a6805d0032450c00380050516006c1e68315014603fc03080cb2726595c47d97170bfa2dec426858f21c633fc45382c7001a565c86f40cba9e20c5463a82cd254e032c02182c701f9032e8dd860f29b9017600c9143000e0014145801b01fe43047ec854d20fe001482180a30576032c37a805c819725dc48b891d242a229caa388f9214a0b1c84e401b8146001c07f800500f6006c09f80cb2b1201aa065d08f22960c8c0b6401b800a066c0a7888102d63bb487b4019a2860064376853d01fe1b3c06c81e70a0a) (q (ReplayFast.packedGroup 6 0x60bc04240318006004c01385170072002400882bb000a00c4311803b00f6010c01a8519160a39c4b388d1b088e0c740868fff1e7a41141fa809d009e35f2021c013007200240138031007601ec00880030c4e18a428b8401057600143698519032a281c7489671056201d422384951ffe192404084b7014100ee00880030c52145c1bd831507360e4419e808b007600d403c85ff00d900ee2858e710022000c314808b0c4e188c15d803b008609540298e8f1fb23f547858fd300f212a44eb806909663f42029c8fb108a212c90a89272e9a014c158877f1e39014e00295d91d2d010e7fc8fc705623c4201dc011000618a404586270076010c16b913505623daa021cf2920da419c2e4906880770044001862901160aec086804310e621bc43888252436212c0a194a1154201e401d806c80871acc00880030c52022c31382bb0e46236c1a483a3254e010c0eb83db0eea1b742a88937127e148490a88d3109e51ac01d94a11d55010e08682550c4e188c0a18c59103e485401d8eb11d563ab44eb8ea8807754dc4c040318026009c28b8039001200f40158031062a0e6c19e8e7115320434285803b11b6010c0eb8147142e0a8462c90548087000cb879644807704344398871104a212c0a194a103c900c603d85191fe900ae82c90c2804f009c01c401380263d5a00ac2cb076a038c29b822c802302840018723002a004430f800301b25eb4af288e703550046002911300061c8c00a80d90faa57941f380112f5a001430f802722250046008831500061c8c00a80d90faa0aec146839b072206ac1248b4118420f9c4c096450bfe05944e988951122178c13380772a6e21ec441885710aa599c412892710e20434ba683492702050a008c0130012004403d8003035608fc01580ff2d0e14f2015c0030e46005406c87d507ce2244441807b051a00ac2a88475075e552c0e68598805700b41cb83d102aa4ddc6108c3f27c63192014c2cd00061c8c1d085510e3e029423a84290ab6147a00ad30f0205004e009818300120b2c15d80270efa0e6c0d481bb00f63d54015800508be39c40b08014804f002400840258fb21c8c60d80ad04520d649d2862921fa057a009d0f30012117c1658011059a0aec0018723000a154401f80270ba200941d0857b002600a41004027807e000c3918551000a1e4c28b86e70dee12d401892be804b0c5400ec01b2a6e485442294a30016447c796401b800a00565ff9034801f16c4a9b400985060024007801b034e005200dc2cb001e0024141808f07761f0400ac0030e46001487b90f3031218a4056980501f5003e004802705060b2c00292a7054e172c2e9801b011e027c00785170f8253c41899513291e005200dc0050a320bdc00ac4b522566092007c21b254e002401382830596000c3918005011e027c0dd81cb0a2e60b41bb8833126214343b6976d304a075c24a83150256006c04a4009804e0b2c004800f254e0a9c2e9819f0506000c39194f1028a0c4c00a804d122a0b5200ac0030e46145c4ac84b51b924c3c01d8c510e820612007c009004e4fcc1418071059a0b2c0018723079a071c1d783d100f61f042e8814502d6015c09f801d01fd002614182cd0596002403d83dd2b06337c02c83d50c021f0414e84290dee0b82004c02700061c8c004800f054e0f3c2e8400f8f5e0b3432d829d07b610a402e8027050600140218519012628740304009804e4fcc16680570012196c3ca80a08013002401393f3059a0b2c00187231b82096c3e085508013009c14185c3054e0ebcb2486fd0a320132001c0030a9a0022006cf1720260ac47e64007a2a61a0c764400380060a1c0298285001218ec31c80db0146003447687490e7a0b34007832b01c6431c00a8bdf07b5000e0068009000a001c1ce828b29e2609c032800300be0ebc15385cb0ba60c4ca8988f30049000e05182cb000a00241ce828b06ba00340cd8415032e000c1ed405f80122724003c0a3001a0024002805f00c60a2cc138065059a4fcc00385c70099001e00680092b12001cac1406380c6028a02fc053001a0024002816b11da0a2c3a5873f032e0e642a085da80a7028c002807100be014c14580638072002400680a3059a018c86387b480c7002400680a3059a063c3f0836480a70024142830100be028c006800907ae0b4c03182cd00a5017e0388009000a0e74145805f00c7052c050405f80120e7400280710516028c16681110c7218ec02f800d075e1e5c00ac0150cb2091c666405f800a01c4004839d02220a2c026806305a6146402f406380120e74002807101460b343cb828a80a71e5c0044047a61e0534334808480834c3c0b94011800a0a2a006c009001a3d5c14180272206011c0208011007d011e047809f0b1a171a008c00d1eae009c0028009050600442df80470132146c04740479eae440c06781cb0b8e027c0d3811f04020852013c0a7015500460068283001200140299827291216fc03185cf001200147ab800d0506028c166828707f2014c00890f70bf6026425a92a7257e0c148d540118a2e011a006c00d00123d5c008830f1eae0014051828b073a0e643a3874b0e7e01ec14a822f063e47d415891268023036c142874901460264166867b02a1002600280a30012009c008808900d600e416581110e36026404f93310396) (ReplayFast.packedGroup 6 0x59bc48587ed0a421abc08384f5212e0bd40618508801f001422c90368017001c00282b1001611647a2400b8146001c15885ed001e0b34005800508c60a2c2a582bb0872116473f80f121e254dc05f92150e46211412f85d1062a0f5c1d090c72b120a74131811d0c11003e22c8e208017001c00582b108b23e1a003c0a30576001400b801b000e43cc0079034800f006c00b9697000a118c14580a3057610e4003804f001e008416582cd00460f741eb90c7038e1ef479c834d2fde0b9a011c33f067a0cc48618fd7009241aa010c0a30576005c21c800508c60a2c00d8007001e31d2003c0051e4a163c0038c7f03ae227c4549283104e008419f833d066241147e188ef2061008605182cd05960abc002837b07ae431cac483a3038e0a6c3de9031069a00847e18097021a411417d86b90a1a40f2010c41502b2083200dc0172d2e001405182bb08720ac4156801b0042003c79f8023062a56247a08037063e146c7a8402381460aec00782b10066001412f9387089e3d1a010c0d5003f31d418a9589007a0c7418f8a990a3600aa00dd0f3001e006a00ec8a70135005e00b82b101460aec00284631d1239d42278e8100b619ac1ab4017800a118c05182bb08723a6c7398c7f113e113c90a80248003000405140138146000404192d9074e0152004c01f027a004c98780170e0a224c42f80a300020014003801d2226002414682b70cd600442688556803f028c00f8013261e005c3828897125e224444187dd0002046c092807700e6007408b802128b612eca1a82af022e020c1d38c41266e320a010c7051122220c44a887b11c21f7405182bb000a29cc5378ca118863264327926b266e188431282e50526045464b9675185605940d68266803b004c9878017000e516c5d18139003a01ea00fc001000a0d7a00ec31500264c3c00b87dd000e4cfc1048267025a516c382889511c2028c0008419002200246508c7b0a7e1bec64b96a12879005e3ee8183049200141bd8fe5071e306c1ac951324de2ecc6568c49262e5e040b38899031a0082009c0a30002004c04285492bda01ba009d30f014600040c18249087207fc3ee85490a7e06c40d1838f02ce3aec185868b0e0a008c0288895113200bc03e88e1128e233c3ff94392f6e1ac42f183f6802300340f380070146000421c82bb06f6004c00883e50fba04e42a4853f112a01ec0d881a31056251c1c881671c264fe4bdb817f026a56e44c04013830610e42a4853f00ce0244709868b132a1c1c03d89910722178cb09810880230dec00680070146000421c82bb0022152429f813900f60e44a2d8ca1192e30ac1858a391301004605180052226000496c92a707460a341bd800d03ce001c1f287dd02722254449807b083221ec4a3885f073a0e4415982b70a7e30bc0118135025e5ce44229283002232344e68c268023028c2688000801b001c0518001261e152c051800100960034268807e801b152c0b4945b16a50026051800108c6001488984611871001e00480a30002152c0034009802208ec0518001001202e405980bd016e155c98789e9011a27b420685490a7e0f941358ba7112a1c1c0b38e1306161a2c47089910a52008c03986030bc6043c144956b080a197c84e40098146000422c80110026060c051800108c610e415d844f002e0104139800d0012078409b82db061a461403d84b519ae011a006c931000a028c0008463051610e415d82730012003400c83151006143c2a4801e803301ec19e801d21e50036051800108720aec002800d173e2c24ae640178146000423180050516005c00c8040804b551c753401988c623b422f8019025a0cf440185270a1e0dd400fc76d1a92052200cc131056227da00bc0a30002118c21940158a3643b2009c0a308c20002008c0a3000200141bd92e8801300142c788ed173e3882003c16901724c3c57f4003800a0112000c039000201ec00480db00061c8c15280bb050e0a1400880050596004c6e080150c02091416085190f8a001c21e8017258a00641b98b3301ba35ca00bc009000201ec06d828500061c8c05d82a50596004c00a8dc10c02146400282cd002e2e841ee85d1082a07bc071936904ad005e953815301ad00561668005075e0c44153401380f60e2c87b4001801200440008f570596004c22a828501b602641a590f71eae000c39182a5000a005417e9513020230340d288388027002414280db00020d2c28c8f570596026487b80110026005614280db069604b404c80030e4602ec0e591510f8a154460d802503325ddc44482e9018d004e17e8012800300e4001872300120a946e082cb00021f1400a8455082a060200ac0030e4600241528dc1059600043e28519066e004ca4882f30ba20052009c009254e0d84089400180061c8c00482a5059a0b2c06d80bb050e0a1402696932a960a9c00f8313002e133c000811280130024014807a8013004c01c80090022000c0138629006200fc25a92a7079e0f3400c80c901ca02c2013c031000a004c01c8009005201ec016909f004e0cc419e90f1007a2a6408681df12fe0794625402d867e0442014c3150072004c0018723005256241ee8027048611d42a84029807200240098031062a30e40088029030e00b2018c03900260044001802706f600c4198958300f6061c6ac808b0b76))) (q (ReplayFast.packedGroup 3 0x7ca6e80bd2e8d005623180a30576001c0018005051610e477588ed002a0bfc5c98e97067a15cc6f0807a802b0cfc28d807b2b1257fa005c93101460aec00795370016215c00e8f9a801f001486f858f001e3f8c5c990ed067e01ecac490ee801f028c002858f05760cf400c8573219e0c7c00a400b9262028c15d9537017e447c90a87231c422114166825f0ba20c541eb83a1218e562414e8263023a34e2001d0f308be000c7c740078016001c49885171be5001e003800b001e094405182bb08c610e422c8ea501e243c4797804f2a6e584cadc860510ae485490d865f016622bc40388a7117e245c227808707e6) (q (ReplayFast.packedGroup 1 0x118405182bb000a118c00380031e7643048218eb1223e116484e400388b2001c2319639000a0a2c2a580a3057610e44988003002a003c00591bb1f7a) (ReplayFast.packedGroup 0 0x2001497485490006004c0068013261e0044004808c8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37574 : (runProg 6 (evenMask 217) (s37574,get4 s37574 0) p37574).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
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
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h30 h32 h44 h70 h82 h84 h86 h88 h96 h104 h106 h108 h110 h112 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s37574 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,(R Z7116 u118 118),(R u1 Z3 1)⟩,⟨(R u15 Z728 15),Z4340,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1712,(R Z5555 u112 112),Z1712,Z1712⟩,⟨(R u49 Z2596 49),Z6490,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3579,(R Z7237 u82 82),(R Z166 u20 20)⟩,⟨(R u84 Z1006 84),Z4684,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1905,(R Z5803 u112 112),Z1905,Z1905⟩,⟨(R u127 Z2834 127),(R Z6722 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u104 Z397 104),Z3760,(R (R Z7442 u30 30) u118 118),(R u104 Z397 104)⟩,⟨Z1265,Z4919,Z1265,Z1265⟩,⟨(R u106 Z2110 106),(R Z6038 u70 70),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3018,(R Z6878 u110 110),Z3018,Z3018⟩⟩,⟨⟨Z562,Z3996,(R Z7689 u30 30),Z562⟩,⟨Z1398,Z5114,Z1398,Z1398⟩,⟨Z2362,(R Z6196 u82 82),Z2362,Z2362⟩,⟨(R Z3199 u30 30),(R Z6979 u70 70),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3413,(R Z7161 u118 118),(R u65 Z29 65)⟩,⟨(R u79 Z750 79),(R Z4407 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1786,(R Z5613 u112 112),Z1786,Z1786⟩,⟨Z2652,(R Z6562 u118 118),Z2652,Z2652⟩⟩,⟨⟨(R u1 Z207 1),Z3633,(R (R Z7261 u82 82) u110 110),(R u1 Z207 1)⟩,⟨(R Z1070 u86 86),Z4730,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1934,(R Z5833 u112 112),Z1934,Z1934⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6752 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z446 65),Z3810,(R Z7578 u30 30),(R u65 Z446 65)⟩,⟨Z1298,Z4977,Z1298,Z1298⟩,⟨Z2189,(R Z6070 u70 70),Z2189,Z2189⟩,⟨Z3068,(R (R Z6899 u70 70) u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u108 Z601 108),Z4040,(R (R Z7729 u30 30) u110 110),(R u108 Z601 108)⟩,⟨(R Z1443 u96 96),Z5166,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2470,(R Z6230 u82 82),Z2470,Z2470⟩,⟨(R u63 Z3238 63),(R Z7006 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3465,(R Z7185 u82 82),(R u65 Z63 65)⟩,⟨(R u15 Z767 15),(R Z4498 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1834,(R Z5676 u112 112),Z1834,Z1834⟩,⟨(R u84 Z2693 84),(R Z6616 u110 110),(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u22 Z267 22),Z3670,(R (R Z7290 u82 82) u118 118),(R u22 Z267 22)⟩,⟨Z1148,Z4820,Z1148,Z1148⟩,⟨(R Z2001 u40 40),Z5872,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2947 113),Z6790,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z483 u42 42),Z3854,(R Z7633 u30 30),(R Z483 u42 42)⟩,⟨Z1333,(R Z5017 u112 112),Z1333,Z1333⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6102 u82 82),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u108 Z3109 108),(R Z6919 u70 70),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z643,(R Z4105 u112 112),Z7773,Z643⟩,⟨Z1493,Z5428,Z1493,Z1493⟩,⟨(R u113 Z2525 113),Z6292,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3258 127),(R (R Z7036 u70 70) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3531,(R Z7217 u82 82),(R u65 Z117 65)⟩,⟨Z917,(R Z4606 u112 112),Z917,Z917⟩,⟨(R u108 (R u104 Z1861 104) 108),(R Z5775 u112 112),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R u22 Z2762 22),(R Z6700 u110 110),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u79 Z341 79),Z3719,(R Z7366 u110 110),(R u79 Z341 79)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4879 u112 112),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u104 Z2072 104),Z5996,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2992,(R (R Z6837 u30 30) u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z513 15),Z3880,(R Z7656 u110 110),(R u15 Z513 15)⟩,⟨Z1370,(R Z5047 u112 112),Z1370,Z1370⟩,⟨Z2314,(R Z6163 u118 118),Z2314,Z2314⟩,⟨(R u127 Z3151 127),(R (R Z6944 u70 70) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z689,Z4160,(R Z7840 u118 118),Z689⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5499 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2542 49),(R Z6434 u110 110),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3291 127),Z7060,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3359,(R (R Z7124 u30 30) u110 110),(R u1 Z15 1)⟩,⟨(R u15 Z735 15),Z4360,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1736 u42 42),Z5563,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2610 49),(R Z6510 u30 30),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3594,(R (R Z7242 u30 30) u82 82),(R u84 Z181 84)⟩,⟨(R u84 Z1016 84),Z4700,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1912,Z5810,Z1912,Z1912⟩,⟨(R u127 Z2847 127),(R Z6728 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3764,Z7458,(R u1 Z408 1)⟩,⟨Z1274,Z4956,Z1274,Z1274⟩,⟨Z2135,(R Z6044 u70 70),Z2135,Z2135⟩,⟨(R u63 Z3025 63),(R Z6883 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z576,Z4004,(R (R Z7695 u30 30) u118 118),Z576⟩,⟨(R u32 Z1406 32),Z5152,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2369 u42 42),(R Z6204 u82 82),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3216,(R (R Z6986 u30 30) u70 70),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3432,(R Z7170 u118 118),(R u65 Z34 65)⟩,⟨(R u79 Z754 79),Z4418,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1791,Z5623,Z1791,Z1791⟩,⟨Z2664,Z6572,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z233 65),Z3641,(R Z7266 u82 82),(R u65 Z233 65)⟩,⟨Z1075,Z4738,Z1075,Z1075⟩,⟨Z1944,Z5856,Z1944,Z1944⟩,⟨(R u104 Z2902 104),(R Z6756 u82 82),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u65 Z452 65),Z3826,(R Z7587 u30 30),(R u65 Z452 65)⟩,⟨Z1308,Z4982,Z1308,Z1308⟩,⟨(R Z2212 u44 44),(R Z6080 u70 70),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3086,(R (R Z6904 u70 70) u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u108 Z607 108),Z4049,(R Z7737 u110 110),(R u108 Z607 108)⟩,⟨(R (R Z1469 u30 30) u31 31),(R Z5183 u112 112),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6236,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3244 63),(R Z7013 u70 70),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨Z88,Z3491,(R Z7190 u82 82),Z88⟩,⟨(R u79 Z789 79),Z4560,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u108 Z1846 108),(R Z5703 u112 112),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2706 49),(R Z6659 u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3682,Z7295,(R u15 Z305 15)⟩,⟨(R u88 Z1156 88),Z4836,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 Z2007 104),(R Z5954 u70 70),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2956 113),Z6817,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u106 Z489 106),Z3861,(R Z7640 u30 30),(R u106 Z489 106)⟩,⟨(R Z1339 u82 82),(R Z5025 u112 112),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6120,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u108 Z3114 108),(R Z6924 u70 70),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z648 79),Z4112,(R Z7791 u110 110),(R u79 Z648 79)⟩,⟨Z1497,Z5464,Z1497,Z1497⟩,⟨(R u113 Z2529 113),Z6312,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3263 127),(R Z7041 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3542,(R (R Z7223 u82 82) u110 110),(R u65 Z128 65)⟩,⟨(R Z940 u20 20),Z4618,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1873,Z5781,Z1873,Z1873⟩,⟨(R u22 Z2768 22),Z6706,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨Z349,Z3733,(R (R Z7393 u110 110) u118 118),Z349⟩,⟨Z1239,(R Z4898 u112 112),Z1239,Z1239⟩,⟨(R u104 Z2079 104),(R Z6015 u110 110),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u106 Z3001 106),(R Z6844 u110 110),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z524 15),Z3884,Z7666,(R u15 Z524 15)⟩,⟨Z1381,(R Z5051 u112 112),Z1381,Z1381⟩,⟨Z2341,(R Z6170 u82 82),Z2341,Z2341⟩,⟨(R u127 Z3162 127),(R Z6961 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4173 u112 112),(R Z7852 u118 118),(R Z695 u30 30)⟩,⟨(R u32 (R (R Z1629 u30 30) u31 31) 32),Z5511,(R u32 (R (R Z1629 u30 30) u31 31) 32),(R u32 (R (R Z1629 u30 30) u31 31) 32)⟩,⟨(R u49 Z2546 49),Z6448,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3317,Z7073,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,Z7129,(R u65 Z21 65)⟩,⟨(R u79 Z742 79),Z4384,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u106 Z1755 106),Z5580,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2624 113),(R (R Z6526 u30 30) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3614,(R (R Z7247 u30 30) u82 82),(R u84 Z187 84)⟩,⟨(R u22 Z1026 22),(R Z4710 u112 112),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z1922,Z5814,Z1922,Z1922⟩,⟨Z2855,Z6735,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z420 1),Z3771,(R Z7486 u118 118),(R u1 Z420 1)⟩,⟨Z1286,Z4965,Z1286,Z1286⟩,⟨(R u106 Z2170 106),(R Z6056 u70 70),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3049 127),(R Z6888 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4020,(R (R Z7703 u30 30) u118 118),(R Z587 u44 44)⟩,⟨(R u84 Z1422 84),Z5156,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2401,(R (R Z6218 u82 82) u110 110),Z2401,Z2401⟩,⟨(R (R Z3227 u110 110) u118 118),(R (R Z6991 u30 30) u70 70),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3445,(R Z7175 u82 82),(R u1 Z38 1)⟩,⟨(R u15 Z759 15),Z4440,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1813,(R Z5643 u112 112),Z1813,Z1813⟩,⟨(R Z2671 u20 20),(R Z6588 u110 110),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R Z244 u70 70),Z3651,(R Z7271 u82 82),(R Z244 u70 70)⟩,⟨(R u22 Z1095 22),Z4749,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z1950 u40 40),(R Z5863 u112 112),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2920 49),(R (R Z6762 u82 82) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z462,Z3830,Z7604,Z462⟩,⟨Z1315,Z4988,Z1315,Z1315⟩,⟨(R u108 Z2219 108),(R Z6090 u70 70),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3094 u44 44),(R (R Z6908 u70 70) u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z612,Z4084,(R Z7746 u118 118),Z612⟩,⟨Z1479,(R Z5187 u112 112),Z1479,Z1479⟩,⟨(R u49 Z2514 49),Z6260,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3250 127),(R Z7024 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3498,(R Z7194 u82 82),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4576 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z1850 104),(R Z5757 u112 112),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2719 49),(R Z6668 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3688,Z7331,(R u15 Z315 15)⟩,⟨(R u88 Z1162 88),(R Z4864 u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 Z2057 104),(R Z5964 u82 82),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z2966,(R Z6825 u110 110),Z2966,Z2966⟩⟩,⟨⟨Z499,Z3866,Z7644,Z499⟩,⟨Z1344,Z5031,Z1344,Z1344⟩,⟨(R (R u108 Z2293 108) u112 112),Z6132,(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,⟨Z3124,(R Z6931 u70 70),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z659 79),Z4134,(R Z7804 u110 110),(R u79 Z659 79)⟩,⟨Z1536,Z5471,Z1536,Z1536⟩,⟨(R u113 Z2533 113),(R Z6344 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3267 63),(R Z7045 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z141,Z3559,(R (R Z7227 u30 30) u82 82),Z141⟩,⟨(R u84 Z950 84),(R Z4634 u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1892,(R Z5785 u112 112),Z1892,Z1892⟩,⟨Z2806,(R Z6713 u70 70),Z2806,Z2806⟩⟩,⟨⟨(R Z374 u24 24),Z3741,(R Z7419 u110 110),(R Z374 u24 24)⟩,⟨Z1254,Z4903,Z1254,Z1254⟩,⟨Z2083,(R Z6024 u118 118),Z2083,Z2083⟩,⟨(R u106 Z3005 106),Z6850,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z543 79),Z3898,Z7677,(R u79 Z543 79)⟩,⟨Z1388,Z5055,Z1388,Z1388⟩,⟨(R Z2345 u110 110),(R Z6182 u82 82),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3166 127),(R (R Z6969 u70 70) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z718 u70 70),Z4180,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5518,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2550 49),Z6456,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3321,(R Z7096 u30 30),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3395,(R Z7143 u118 118),(R u65 Z25 65)⟩,⟨(R u79 Z746 79),Z4400,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1770,Z5585,Z1770,Z1770⟩,⟨(R u113 Z2635 113),Z6540,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3618,(R (R Z7253 u82 82) u110 110),(R u1 Z199 1)⟩,⟨Z1049,(R Z4718 u112 112),Z1049,Z1049⟩,⟨Z1930,(R Z5828 u112 112),Z1930,Z1930⟩,⟨(R Z2880 u40 40),Z6747,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z426 1),Z3794,Z7572,(R u1 Z426 1)⟩,⟨Z1291,Z4971,Z1291,Z1291⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z6063 u70 70),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 Z3057 127),(R Z6893 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4032,(R Z7720 u30 30),(R Z591 u44 44)⟩,⟨(R u84 Z1429 84),(R Z5161 u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6224 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3233 63),(R Z6998 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3460,(R Z7179 u82 82),(R u1 Z42 1)⟩,⟨(R u15 Z763 15),Z4464,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1818,Z5650,Z1818,Z1818⟩,⟨(R u84 Z2682 84),Z6600,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u22 Z261 22),Z3663,(R Z7282 u82 82),(R u22 Z261 22)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),Z4804,(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨Z1989,Z5868,Z1989,Z1989⟩,⟨(R u49 Z2932 49),Z6778,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z473,Z3843,(R Z7629 u110 110),Z473⟩,⟨Z1321,Z5000,Z1321,Z1321⟩,⟨Z2229,(R (R Z6096 u70 70) u118 118),Z2229,Z2229⟩,⟨(R u108 Z3100 108),(R (R Z6914 u70 70) u82 82),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z622 15),Z4097,(R Z7765 u110 110),(R u15 Z622 15)⟩,⟨Z1483,Z5191,Z1483,Z1483⟩,⟨(R u49 Z2518 49),(R Z6280 u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3254 127),(R (R (R Z7032 u70 70) u110 110) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3506,(R (R Z7200 u82 82) u118 118),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4600,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5763,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u113 Z2744 113),(R (R Z6694 u110 110) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3703,(R (R Z7349 u30 30) u110 110),(R u79 Z328 79)⟩,⟨Z1181,(R Z4872 u112 112),Z1181,Z1181⟩,⟨(R u104 Z2063 104),Z5984,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R Z2988 u42 42),(R Z6829 u30 30),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u106 Z503 106),Z3875,(R Z7650 u118 118),(R u106 Z503 106)⟩,⟨Z1361,Z5042,Z1361,Z1361⟩,⟨Z2302,(R Z6154 u110 110),Z2302,Z2302⟩,⟨(R u63 Z3136 63),(R Z6936 u70 70),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z676,Z4149,(R Z7815 u118 118),Z676⟩,⟨(R Z1549 u96 96),Z5478,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2537 113),Z6412,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7051 u82 82) u118 118),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨Z159,Z3572,(R Z7232 u82 82),Z159⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4648,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1897,Z5791,Z1897,Z1897⟩,⟨(R u63 Z2815 63),(R Z6718 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3747,Z7424,(R (R Z378 u24 24) u40 40)⟩,⟨Z1260,Z4912,Z1260,Z1260⟩,⟨(R Z2104 u42 42),(R Z6032 u70 70),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3009,(R Z6861 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z551 79),Z3978,(R Z7685 u118 118),(R u79 Z551 79)⟩,⟨Z1393,(R Z5098 u112 112),Z1393,Z1393⟩,⟨Z2352,(R (R Z6190 u30 30) u82 82),Z2352,Z2352⟩,⟨Z3183,(R Z6973 u70 70),Z3183,Z3183⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z4316,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5546,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2575 113),(R Z6479 u110 110),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3326,(R Z7105 u118 118),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3353,(R Z7118 u30 30),(R u1 Z5 1)⟩,⟨(R u15 Z730 15),Z4352,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1733 u42 42),Z5556,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2597 49),Z6492,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3589,(R (R Z7238 u30 30) u82 82),(R Z167 u20 20)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4692,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1906,(R Z5807 u112 112),Z1906,Z1906⟩,⟨(R u127 Z2837 127),(R Z6723 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3761,Z7444,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1267,Z4920,Z1267,Z1267⟩,⟨(R u106 Z2113 106),(R Z6040 u70 70),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3019 63),(R (R Z6879 u110 110) u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z565,Z3998,(R Z7691 u30 30),Z565⟩,⟨(R u32 Z1400 32),Z5118,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2363,(R Z6198 u82 82),Z2363,Z2363⟩,⟨(R Z3200 u30 30),(R (R Z6980 u70 70) u118 118),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3417,(R Z7167 u110 110),(R u65 Z30 65)⟩,⟨(R u79 Z751 79),(R Z4408 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1787,Z5615,Z1787,Z1787⟩,⟨Z2655,(R Z6563 u118 118),Z2655,Z2655⟩⟩,⟨⟨(R u1 Z212 1),Z3635,(R Z7262 u82 82),(R u1 Z212 1)⟩,⟨(R Z1071 u86 86),Z4732,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1941,(R Z5834 u112 112),Z1941,Z1941⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6753 u30 30) u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z447 65),Z3813,(R (R Z7584 u30 30) u110 110),(R u65 Z447 65)⟩,⟨Z1302,Z4978,Z1302,Z1302⟩,⟨Z2203,(R Z6072 u70 70),Z2203,Z2203⟩,⟨Z3071,(R Z6900 u70 70),Z3071,Z3071⟩⟩,⟨⟨Z602,Z4042,(R (R Z7730 u30 30) u118 118),Z602⟩,⟨Z1447,(R Z5168 u112 112),Z1447,Z1447⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6231 u82 82),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3239 63),(R (R Z7007 u70 70) u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3467,(R (R Z7186 u82 82) u118 118),(R u65 Z65 65)⟩,⟨(R u32 (R u15 Z768 15) 32),(R Z4500 u112 112),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5683 u112 112),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2694,(R Z6622 u118 118),Z2694,Z2694⟩⟩,⟨⟨Z269,Z3672,(R Z7291 u82 82),Z269⟩,⟨(R (R Z1150 u24 24) u31 31),(R Z4822 u112 112),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R Z2002 u40 40),(R Z5879 u70 70),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2952 113),(R Z6791 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z484 u42 42),Z3858,(R Z7634 u30 30),(R Z484 u42 42)⟩,⟨(R Z1335 u82 82),Z5019,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6104 u82 82),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3110,(R (R Z6921 u30 30) u70 70),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z645 79),(R Z4106 u112 112),(R Z7774 u118 118),(R u79 Z645 79)⟩,⟨Z1494,Z5430,Z1494,Z1494⟩,⟨(R u113 Z2526 113),Z6299,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3259 127),(R Z7037 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3536,(R Z7218 u82 82),(R u65 Z118 65)⟩,⟨Z937,(R Z4607 u112 112),Z937,Z937⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5778,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u22 Z2763 22),(R Z6702 u118 118),(R u22 Z2763 22),(R u22 Z2763 22)⟩⟩,⟨⟨(R u79 Z343 79),Z3721,(R Z7368 u118 118),(R u79 Z343 79)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z4890 u112 112),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u104 Z2075 104),Z6000,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u106 Z2994 106),Z6839,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z517 15),Z3881,Z7657,(R u15 Z517 15)⟩,⟨Z1371,Z5048,Z1371,Z1371⟩,⟨Z2317,(R Z6164 u118 118),Z2317,Z2317⟩,⟨(R u127 Z3152 127),(R Z6945 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4168,(R Z7842 u118 118),(R Z692 u30 30)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5503 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2543 49),(R Z6442 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3292 127),(R Z7066 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3372,(R Z7125 u30 30),(R u1 Z18 1)⟩,⟨(R u15 Z737 15),Z4368,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1737 u42 42),(R Z5573 u112 112),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2621 113),(R Z6512 u30 30),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3595,(R (R (R Z7244 u30 30) u82 82) u110 110),(R u84 Z183 84)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z4704,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1918,(R Z5811 u112 112),Z1918,Z1918⟩,⟨(R u127 Z2849 127),(R (R Z6729 u70 70) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3765,(R Z7459 u118 118),(R u1 Z411 1)⟩,⟨Z1282,Z4958,Z1282,Z1282⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6050 u70 70),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u63 Z3031 63),(R (R Z6884 u70 70) u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z577,Z4012,(R Z7696 u30 30),Z577⟩,⟨(R u32 Z1407 32),(R Z5153 u112 112),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2370 u42 42),(R Z6210 u82 82),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R (R Z3224 u110 110) u118 118),(R (R (R Z6988 u30 30) u70 70) u110 110),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨Z35,Z3434,Z7171,Z35⟩,⟨(R u79 Z755 79),Z4420,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1796,(R Z5628 u112 112),Z1796,Z1796⟩,⟨Z2668,Z6579,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z237 65),Z3642,(R (R Z7268 u82 82) u110 110),(R u65 Z237 65)⟩,⟨(R u22 Z1082 22),Z4741,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z1946 u40 40),(R Z5857 u112 112),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6758 u82 82),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z455,Z3827,(R Z7593 u110 110),Z455⟩,⟨(R Z1310 u30 30),Z4983,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2214 u44 44),(R (R Z6086 u70 70) u110 110),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3089,(R (R Z6905 u70 70) u82 82),Z3089,Z3089⟩⟩,⟨⟨(R u108 Z609 108),Z4052,(R Z7739 u118 118),(R u108 Z609 108)⟩,⟨(R (R Z1470 u30 30) u31 31),Z5184,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u49 Z2509 49),Z6244,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R Z7014 u70 70) u118 118),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3493,(R (R Z7191 u30 30) u82 82),(R u1 Z89 1)⟩,⟨(R (R Z810 u96 96) u112 112),Z4568,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1847,(R Z5704 u112 112),Z1847,Z1847⟩,⟨(R u49 Z2707 49),Z6663,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3683,(R Z7305 u118 118),(R u15 Z308 15)⟩,⟨(R u88 Z1158 88),(R Z4845 u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 Z2009 104),(R Z5956 u70 70),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2958 113),(R Z6818 u30 30),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u106 Z492 106),Z3862,(R (R Z7641 u30 30) u118 118),(R u106 Z492 106)⟩,⟨(R Z1340 u82 82),Z5026,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6124,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u108 Z3116 108),(R Z6926 u70 70),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z656 79),Z4116,(R (R Z7792 u110 110) u118 118),(R u79 Z656 79)⟩,⟨Z1499,Z5465,Z1499,Z1499⟩,⟨(R u113 Z2530 113),Z6316,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3264,(R (R Z7042 u30 30) u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3543,(R Z7224 u82 82),(R u65 Z129 65)⟩,⟨(R Z941 u20 20),Z4628,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1874,Z5782,Z1874,Z1874⟩,⟨(R u22 Z2769 22),(R Z6710 u118 118),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨Z353,Z3735,(R Z7395 u118 118),Z353⟩,⟨Z1241,(R Z4899 u112 112),Z1241,Z1241⟩,⟨(R (R u104 Z2080 104) u112 112),(R Z6016 u110 110),(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨Z3002,(R Z6846 u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z525 15),Z3885,(R Z7674 u110 110),(R u15 Z525 15)⟩,⟨Z1382,(R Z5052 u112 112),Z1382,Z1382⟩,⟨(R Z2342 u110 110),(R Z6172 u82 82),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3163 127),(R Z6965 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z697 u30 30),(R Z4174 u112 112),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32),Z5512,(R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32),(R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32)⟩,⟨(R u49 Z2547 49),(R Z6450 u30 30),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3318,(R Z7080 u118 118),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3392,(R Z7135 u118 118),(R u65 Z22 65)⟩,⟨(R u79 Z743 79),Z4386,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u106 Z1756 106),(R Z5581 u112 112),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2632 113),(R (R Z6528 u30 30) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z189,Z3615,(R Z7248 u82 82),Z189⟩,⟨(R u22 Z1032 22),(R Z4712 u112 112),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1923,Z5815,Z1923,Z1923⟩,⟨Z2859,Z6736,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z421 1),Z3773,(R Z7488 u118 118),(R u1 Z421 1)⟩,⟨Z1287,Z4966,Z1287,Z1287⟩,⟨(R u106 Z2171 106),(R (R Z6058 u30 30) u70 70),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3050 127),(R Z6889 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4026,(R (R Z7708 u30 30) u110 110),(R Z588 u44 44)⟩,⟨Z1423,Z5157,Z1423,Z1423⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6219 u82 82) u110 110),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R (R Z3228 u110 110) u118 118),(R Z6992 u70 70),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3452,(R Z7176 u82 82),(R u1 Z39 1)⟩,⟨(R u15 Z760 15),(R Z4454 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1814,(R Z5647 u112 112),Z1814,Z1814⟩,⟨(R Z2672 u20 20),Z6591,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u22 Z250 22),Z3654,(R (R Z7279 u82 82) u110 110),(R u22 Z250 22)⟩,⟨(R (R (R u22 Z1097 22) u24 24) u30 30),(R Z4764 u112 112),(R (R (R u22 Z1097 22) u24 24) u30 30),(R (R (R u22 Z1097 22) u24 24) u30 30)⟩,⟨(R u104 Z1951 104),(R Z5864 u112 112),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u49 Z2921 49),(R Z6763 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z465,Z3831,(R Z7619 u110 110),Z465⟩,⟨Z1317,Z4989,Z1317,Z1317⟩,⟨(R u108 Z2223 108),(R Z6092 u70 70),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3095 u44 44),(R (R Z6909 u70 70) u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z618,Z4086,Z7747,Z618⟩,⟨Z1480,(R Z5188 u112 112),Z1480,Z1480⟩,⟨(R u49 Z2515 49),Z6264,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3251 127),(R (R Z7025 u70 70) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3500,(R Z7196 u82 82),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4578,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1851 104),Z5758,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2738 113),Z6672,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3697,Z7333,(R u15 Z317 15)⟩,⟨(R u88 Z1165 88),Z4866,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u104 Z2059 104),Z5968,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z2978,Z6826,Z2978,Z2978⟩⟩,⟨⟨(R u106 Z500 106),Z3868,Z7646,(R u106 Z500 106)⟩,⟨Z1349,(R Z5032 u112 112),Z1349,Z1349⟩,⟨Z2295,Z6136,Z2295,Z2295⟩,⟨(R u63 Z3126 63),(R Z6933 u70 70),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4136,(R Z7806 u118 118),(R u79 Z660 79)⟩,⟨Z1545,Z5472,Z1545,Z1545⟩,⟨(R u113 Z2534 113),Z6348,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7047 u82 82),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨Z146,Z3560,(R Z7228 u82 82),Z146⟩,⟨(R u84 Z951 84),(R Z4635 u112 112),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1893,Z5786,Z1893,Z1893⟩,⟨(R u63 Z2808 63),(R (R Z6714 u70 70) u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z375 u40 40),Z3742,(R Z7421 u118 118),(R Z375 u40 40)⟩,⟨Z1256,Z4906,Z1256,Z1256⟩,⟨Z2096,Z6028,Z2096,Z2096⟩,⟨Z3006,(R Z6852 u110 110),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z544 79),(R Z3959 u112 112),(R Z7682 u110 110),(R u79 Z544 79)⟩,⟨Z1389,Z5056,Z1389,Z1389⟩,⟨Z2347,(R Z6184 u82 82),Z2347,Z2347⟩,⟨Z3175,(R Z6970 u70 70),Z3175,Z3175⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z4184,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5519,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2551 49),Z6460,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3323,Z7097,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3397,Z7144,(R u65 Z26 65)⟩,⟨(R u79 Z747 79),Z4402,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1782,Z5596,Z1782,Z1782⟩,⟨(R u113 Z2636 113),Z6548,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3619,(R Z7254 u82 82),(R u1 Z200 1)⟩,⟨Z1063,(R Z4720 u112 112),Z1063,Z1063⟩,⟨Z1931,Z5830,Z1931,Z1931⟩,⟨(R Z2881 u24 24),(R Z6748 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z434 65),Z3797,(R Z7574 u110 110),(R u65 Z434 65)⟩,⟨Z1292,Z4974,Z1292,Z1292⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z6064 u70 70),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3061 127),(R Z6895 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z593,(R Z4033 u112 112),(R (R Z7721 u30 30) u118 118),Z593⟩,⟨(R u84 Z1434 84),Z5162,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6226 u82 82) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3234 63),(R (R Z6999 u70 70) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3462,(R Z7180 u82 82),(R u1 Z43 1)⟩,⟨(R u32 (R u15 Z764 15) 32),Z4468,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1821,Z5652,Z1821,Z1821⟩,⟨(R u84 Z2688 84),Z6607,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨Z262,Z3665,(R (R Z7287 u82 82) u110 110),Z262⟩,⟨Z1129,(R Z4809 u112 112),Z1129,Z1129⟩,⟨Z1990,(R Z5869 u112 112),Z1990,Z1990⟩,⟨(R u113 Z2940 113),Z6781,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z480,Z3847,(R Z7630 u118 118),Z480⟩,⟨Z1324,Z5012,Z1324,Z1324⟩,⟨Z2235,(R Z6098 u70 70),Z2235,Z2235⟩,⟨Z3101,(R (R (R Z6915 u70 70) u82 82) u118 118),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z630 15),Z4098,(R Z7766 u118 118),(R u15 Z630 15)⟩,⟨Z1490,Z5192,Z1490,Z1490⟩,⟨(R u49 Z2520 49),Z6284,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3255 127),(R (R Z7033 u70 70) u110 110),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3517,(R Z7201 u82 82),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4601,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1856 104),(R Z5764 u112 112),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2745 113),(R (R Z6695 u110 110) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3704,(R (R Z7351 u30 30) u118 118),(R u79 Z331 79)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4873,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u104 Z2066 104),(R Z5988 u30 30),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z2989 u42 42),(R Z6830 u30 30),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u106 Z504 106),Z3876,Z7651,(R u106 Z504 106)⟩,⟨(R Z1364 u31 31),(R Z5043 u112 112),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2303,(R Z6155 u110 110),Z2303,Z2303⟩,⟨(R u63 Z3137 63),(R Z6937 u70 70),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z678,Z4152,(R Z7817 u118 118),Z678⟩,⟨(R (R Z1550 u86 86) u96 96),Z5479,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2538 113),Z6416,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3272 63),(R Z7052 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3575,(R (R Z7234 u82 82) u110 110),(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4676,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1899,(R Z5792 u112 112),Z1899,Z1899⟩,⟨(R u63 Z2820 63),(R Z6719 u70 70),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3756,(R Z7432 u118 118),(R (R Z379 u24 24) u40 40)⟩,⟨Z1261,Z4915,Z1261,Z1261⟩,⟨(R Z2105 u42 42),(R (R Z6034 u70 70) u82 82),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z3010 106),(R Z6870 u110 110),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z555 79),Z3980,Z7686,(R u79 Z555 79)⟩,⟨Z1394,Z5106,Z1394,Z1394⟩,⟨Z2356,(R (R Z6192 u30 30) u82 82),Z2356,Z2356⟩,⟨Z3188,(R Z6974 u70 70),Z3188,Z3188⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z4320,(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5547 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6480 u110 110),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3327,(R Z7107 u30 30),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3355,(R Z7120 u30 30),(R u1 Z9 1)⟩,⟨(R u15 Z731 15),(R Z4354 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1734 u42 42),Z5558,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2598 49),(R Z6494 u30 30),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3591,(R (R Z7239 u30 30) u82 82),(R u84 Z175 84)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4694 u112 112),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1907,Z5808,Z1907,Z1907⟩,⟨(R u127 Z2840 127),(R Z6725 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3762,Z7450,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1268,Z4952,Z1268,Z1268⟩,⟨(R u106 Z2115 106),(R Z6042 u70 70),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3023 63),(R Z6881 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z567,Z4000,(R (R Z7693 u30 30) u110 110),Z567⟩,⟨(R u32 Z1401 32),Z5125,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2364,(R Z6200 u82 82),Z2364,Z2364⟩,⟨(R Z3201 u30 30),(R Z6981 u70 70),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3418,(R (R Z7168 u110 110) u118 118),(R u65 Z31 65)⟩,⟨(R u79 Z752 79),Z4410,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1788,Z5616,Z1788,Z1788⟩,⟨Z2658,(R Z6564 u118 118),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z213 1),Z3637,(R (R Z7263 u82 82) u118 118),(R u1 Z213 1)⟩,⟨(R Z1072 u86 86),Z4733,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1942,(R Z5853 u112 112),Z1942,Z1942⟩,⟨(R u104 Z2891 104),(R Z6754 u82 82),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u65 Z449 65),Z3820,(R Z7585 u30 30),(R u65 Z449 65)⟩,⟨Z1303,Z4979,Z1303,Z1303⟩,⟨Z2204,(R Z6078 u70 70),Z2204,Z2204⟩,⟨Z3073,(R (R Z6901 u70 70) u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u108 Z604 108),Z4046,(R (R Z7732 u30 30) u118 118),(R u108 Z604 108)⟩,⟨Z1464,Z5178,Z1464,Z1464⟩,⟨(R Z2477 u44 44),(R Z6232 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3241 63),(R Z7010 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3488,(R Z7187 u82 82),(R u65 Z70 65)⟩,⟨(R u79 Z785 79),Z4504,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5700,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2700,(R Z6624 u118 118),Z2700,Z2700⟩⟩,⟨⟨Z300,Z3677,(R (R Z7292 u82 82) u118 118),Z300⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z4834 u112 112),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R u104 Z2004 104),Z5919,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2953 113),Z6806,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z485 u42 42),Z3859,(R Z7637 u30 30),(R Z485 u42 42)⟩,⟨(R Z1336 u82 82),Z5020,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u108 Z2276 108),Z6108,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u108 Z3111 108),(R Z6922 u70 70),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4107 u112 112),(R Z7783 u110 110),(R u79 Z646 79)⟩,⟨Z1495,(R Z5439 u112 112),Z1495,Z1495⟩,⟨(R u113 Z2527 113),Z6303,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3260 127),(R Z7038 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3538,(R Z7219 u82 82),(R u65 Z126 65)⟩,⟨(R Z938 u20 20),(R Z4608 u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u108 Z1864 108),(R Z5779 u112 112),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u22 Z2766 22),(R Z6703 u118 118),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u79 Z344 79),Z3722,(R Z7375 u118 118),(R u79 Z344 79)⟩,⟨Z1235,(R Z4894 u112 112),Z1235,Z1235⟩,⟨(R (R u104 Z2077 104) u112 112),Z6007,(R (R u104 Z2077 104) u112 112),(R (R u104 Z2077 104) u112 112)⟩,⟨Z2995,Z6840,Z2995,Z2995⟩⟩,⟨⟨(R u15 Z518 15),Z3882,Z7659,(R u15 Z518 15)⟩,⟨Z1375,Z5049,Z1375,Z1375⟩,⟨Z2318,Z6166,Z2318,Z2318⟩,⟨(R u127 Z3153 127),(R Z6959 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z693,Z4170,(R (R Z7849 u110 110) u118 118),Z693⟩,⟨(R u32 (R (R (R Z1627 u24 24) u30 30) u31 31) 32),(R Z5504 u112 112),(R u32 (R (R (R Z1627 u24 24) u30 30) u31 31) 32),(R u32 (R (R (R Z1627 u24 24) u30 30) u31 31) 32)⟩,⟨(R u49 Z2544 49),(R Z6444 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3295 127),Z7069,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3375,(R (R Z7126 u30 30) u118 118),(R u65 Z19 65)⟩,⟨(R u15 Z739 15),Z4372,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u106 Z1749 106),Z5574,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2622 113),(R (R Z6518 u30 30) u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3596,(R (R Z7245 u30 30) u82 82),(R u84 Z184 84)⟩,⟨Z1023,Z4706,Z1023,Z1023⟩,⟨Z1919,(R Z5812 u112 112),Z1919,Z1919⟩,⟨(R u127 Z2850 127),(R Z6730 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3767,(R (R Z7484 u110 110) u118 118),(R u1 Z414 1)⟩,⟨Z1283,(R Z4962 u112 112),Z1283,Z1283⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6052 u70 70),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u63 Z3037 63),(R Z6885 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z579,Z4014,(R (R Z7701 u30 30) u110 110),Z579⟩,⟨Z1410,Z5154,Z1410,Z1410⟩,⟨(R Z2373 u42 42),(R Z6211 u82 82),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R Z3225 u118 118),(R (R Z6989 u30 30) u70 70),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3437,(R Z7172 u118 118),(R u1 Z36 1)⟩,⟨(R u79 Z757 79),Z4432,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1808,Z5630,Z1808,Z1808⟩,⟨(R Z2669 u20 20),Z6580,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u65 Z238 65),Z3647,(R Z7269 u82 82),(R u65 Z238 65)⟩,⟨(R u22 Z1083 22),Z4746,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z1947 u40 40),(R Z5858 u112 112),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z6760 u82 82) u110 110),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z459,Z3828,(R Z7595 u118 118),Z459⟩,⟨(R Z1311 u30 30),Z4986,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2215,(R (R Z6087 u70 70) u110 110),Z2215,Z2215⟩,⟨(R Z3092 u44 44),(R (R (R Z6906 u30 30) u70 70) u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u108 Z610 108),Z4068,Z7740,(R u108 Z610 108)⟩,⟨(R (R Z1471 u30 30) u31 31),Z5185,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u49 Z2511 49),Z6248,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3248 127),(R Z7015 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3495,(R Z7192 u82 82),(R u1 Z90 1)⟩,⟨Z811,Z4572,Z811,Z811⟩,⟨Z1848,Z5755,Z1848,Z1848⟩,⟨(R u49 Z2712 49),(R Z6666 u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3684,Z7320,(R u15 Z309 15)⟩,⟨(R u88 Z1159 88),Z4859,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 Z2010 104),Z5960,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2961,Z6819,Z2961,Z2961⟩⟩,⟨⟨Z497,Z3863,(R Z7642 u30 30),Z497⟩,⟨Z1341,Z5027,Z1341,Z1341⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6126 u30 30),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u108 Z3117 108),(R Z6929 u70 70),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4120,(R Z7794 u118 118),(R u79 Z657 79)⟩,⟨Z1532,Z5468,Z1532,Z1532⟩,⟨(R u113 Z2531 113),Z6328,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3265 63),(R Z7043 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3553,(R (R Z7225 u82 82) u118 118),(R u65 Z130 65)⟩,⟨(R u84 Z948 84),Z4632,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1879,(R Z5783 u112 112),Z1879,Z1879⟩,⟨(R u22 Z2773 22),(R Z6711 u118 118),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨Z354,Z3737,(R Z7397 u118 118),Z354⟩,⟨Z1247,(R Z4900 u112 112),Z1247,Z1247⟩,⟨(R (R u104 Z2081 104) u112 112),Z6019,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u106 Z3003 106),Z6847,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z531 15),Z3886,Z7675,(R u15 Z531 15)⟩,⟨Z1383,(R Z5053 u112 112),Z1383,Z1383⟩,⟨(R Z2343 u110 110),(R Z6174 u82 82),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3164 127),(R (R Z6967 u70 70) u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z703,(R Z4175 u112 112),Z703,Z703⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),Z5515,(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨(R u49 Z2548 49),(R Z6452 u30 30),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3319,Z7081,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3393,Z7136,(R u65 Z23 65)⟩,⟨(R u79 Z744 79),Z4388,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1761,(R Z5582 u112 112),Z1761,Z1761⟩,⟨(R u113 Z2633 113),(R Z6530 u30 30),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z194,Z3616,(R Z7249 u82 82),Z194⟩,⟨Z1037,(R Z4714 u112 112),Z1037,Z1037⟩,⟨Z1924,Z5816,Z1924,Z1924⟩,⟨Z2860,(R Z6737 u30 30),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z423 1),Z3774,(R Z7567 u30 30),(R u1 Z423 1)⟩,⟨Z1288,Z4969,Z1288,Z1288⟩,⟨(R u106 Z2172 106),(R (R Z6060 u30 30) u70 70),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3051 127),(R (R Z6890 u30 30) u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4028,(R Z7709 u30 30),(R Z589 u44 44)⟩,⟨Z1424,Z5159,Z1424,Z1424⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6220 u82 82) u110 110),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R Z3229 u110 110) u118 118),(R Z6993 u70 70),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3456,(R (R Z7177 u30 30) u82 82),(R u1 Z40 1)⟩,⟨(R u32 (R u15 Z761 15) 32),(R Z4456 u112 112),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1815,(R Z5648 u112 112),Z1815,Z1815⟩,⟨(R Z2673 u20 20),(R Z6594 u118 118),(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨Z256,Z3660,(R Z7280 u82 82),Z256⟩,⟨(R (R u22 Z1099 22) u24 24),Z4766,(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨(R (R (R Z1975 u70 70) u110 110) u118 118),(R Z5865 u112 112),(R (R (R Z1975 u70 70) u110 110) u118 118),(R (R (R Z1975 u70 70) u110 110) u118 118)⟩,⟨(R u49 Z2929 49),Z6769,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z470,Z3832,(R Z7621 u118 118),Z470⟩,⟨Z1318,Z4990,Z1318,Z1318⟩,⟨(R u108 Z2224 108),(R (R Z6094 u70 70) u118 118),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3096 u44 44),(R (R Z6911 u70 70) u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z620 15),Z4088,(R Z7763 u110 110),(R u15 Z620 15)⟩,⟨Z1481,(R Z5189 u112 112),Z1481,Z1481⟩,⟨(R u49 Z2516 49),Z6271,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3252 127),(R Z7026 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3503,(R (R Z7198 u82 82) u110 110),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4580,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 Z1852 108),Z5759,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2739 113),(R Z6690 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3699,(R Z7341 u118 118),(R u15 Z318 15)⟩,⟨Z1167,Z4867,Z1167,Z1167⟩,⟨(R u104 Z2060 104),Z5972,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R Z2986 u42 42),(R Z6827 u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u106 Z501 106),Z3873,(R Z7648 u110 110),(R u106 Z501 106)⟩,⟨Z1355,Z5034,Z1355,Z1355⟩,⟨Z2300,Z6140,Z2300,Z2300⟩,⟨(R u63 Z3127 63),(R Z6934 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z669,Z4140,(R Z7812 u110 110),Z669⟩,⟨(R (R Z1547 u86 86) u96 96),Z5473,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2535 113),Z6404,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3269 63),(R (R Z7049 u82 82) u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z148,Z3561,(R Z7229 u82 82),Z148⟩,⟨(R u84 Z952 84),(R Z4636 u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1894,Z5787,Z1894,Z1894⟩,⟨(R u63 Z2811 63),(R Z6715 u70 70),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3745,Z7422,(R (R Z376 u24 24) u40 40)⟩,⟨Z1257,Z4907,Z1257,Z1257⟩,⟨Z2099,(R Z6030 u70 70),Z2099,Z2099⟩,⟨(R u106 Z3007 106),(R Z6854 u118 118),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 Z545 79),Z3974,(R (R Z7683 u110 110) u118 118),(R u79 Z545 79)⟩,⟨Z1390,Z5092,Z1390,Z1390⟩,⟨Z2350,(R Z6186 u82 82),Z2350,Z2350⟩,⟨Z3177,(R (R Z6971 u30 30) u70 70),Z3177,Z3177⟩⟩,⟨⟨(R Z720 u110 110),Z4186,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5528 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2569 113),Z6464,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3324,Z7098,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3399,(R Z7150 u118 118),(R u65 Z27 65)⟩,⟨(R u79 Z748 79),Z4404,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1783,Z5608,Z1783,Z1783⟩,⟨Z2645,(R Z6556 u110 110),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z201 1),Z3620,(R (R Z7255 u82 82) u118 118),(R u1 Z201 1)⟩,⟨Z1064,Z4724,Z1064,Z1064⟩,⟨Z1932,Z5831,Z1932,Z1932⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6749 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z437 65),Z3799,(R Z7576 u118 118),(R u65 Z437 65)⟩,⟨Z1296,(R Z4975 u112 112),Z1296,Z1296⟩,⟨(R u106 Z2182 106),(R Z6066 u70 70),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3062 127),(R (R Z6897 u70 70) u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4034 u112 112),(R (R Z7727 u30 30) u110 110),(R u108 Z595 108)⟩,⟨(R u84 Z1435 84),Z5163,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6227 u82 82) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3235 63),(R Z7000 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3463,(R Z7182 u82 82),(R u1 Z44 1)⟩,⟨(R u15 Z765 15),Z4476,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1822,Z5663,Z1822,Z1822⟩,⟨(R u84 Z2691 84),Z6608,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u22 Z263 22),Z3666,(R (R (R Z7288 u82 82) u110 110) u118 118),(R u22 Z263 22)⟩,⟨Z1141,Z4813,Z1141,Z1141⟩,⟨(R Z1998 u40 40),(R Z5870 u112 112),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2943 113),Z6783,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z481 u42 42),Z3848,Z7631,(R Z481 u42 42)⟩,⟨Z1326,Z5013,Z1326,Z1326⟩,⟨Z2241,(R Z6099 u70 70),Z2241,Z2241⟩,⟨(R u108 Z3105 108),(R (R Z6916 u70 70) u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z631 15),Z4100,Z7767,(R u15 Z631 15)⟩,⟨Z1491,Z5421,Z1491,Z1491⟩,⟨(R u49 Z2522 49),(R Z6286 u118 118),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3256 127),(R (R Z7034 u70 70) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3527,(R Z7215 u82 82),(R u65 Z115 65)⟩,⟨(R u22 Z882 22),Z4604,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R u104 Z1857 104),Z5766,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2750 u118 118),(R (R Z6696 u110 110) u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z335 79),Z3706,Z7354,(R u79 Z335 79)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4874,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u104 Z2068 104),Z5990,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R Z2990 u42 42),(R (R Z6835 u30 30) u110 110),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z506,Z3877,Z7652,Z506⟩,⟨(R Z1366 u31 31),Z5045,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2304,(R Z6156 u110 110),Z2304,Z2304⟩,⟨(R u63 Z3138 63),(R (R Z6942 u70 70) u110 110),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z684,Z4154,(R Z7837 u110 110),Z684⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5484 u112 112),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2540 113),Z6420,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7056,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3577,(R Z7235 u82 82),(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4678 u112 112),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1900,Z5793,Z1900,Z1900⟩,⟨(R u63 Z2826 63),(R (R Z6720 u30 30) u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u88 Z385 88),Z3758,(R Z7434 u30 30),(R u88 Z385 88)⟩,⟨Z1262,Z4916,Z1262,Z1262⟩,⟨(R Z2107 u42 42),(R (R Z6035 u70 70) u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3011 106),(R Z6872 u118 118),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z556 79),Z3992,(R Z7687 u118 118),(R u79 Z556 79)⟩,⟨(R u32 Z1395 32),Z5110,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2357,(R Z6194 u82 82),Z2357,Z2357⟩,⟨Z3189,(R Z6976 u70 70),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z726 15),Z4332,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5550,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,(R Z6486 u118 118),Z2594,Z2594⟩,⟨Z3328,Z7108,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3357,(R Z7122 u30 30),(R u1 Z12 1)⟩,⟨(R u15 Z732 15),(R Z4356 u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1735,(R Z5562 u112 112),Z1735,Z1735⟩,⟨(R u49 Z2607 49),(R Z6496 u30 30),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3593,(R (R Z7240 u30 30) u82 82),(R u84 Z177 84)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4696 u112 112),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1911,Z5809,Z1911,Z1911⟩,⟨(R u127 Z2846 127),(R (R Z6727 u70 70) u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z406,Z3763,(R Z7451 u118 118),Z406⟩,⟨Z1273,Z4953,Z1273,Z1273⟩,⟨(R u106 Z2116 106),(R Z6043 u70 70),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3024 63),Z6882,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z573,Z4002,(R Z7694 u30 30),Z573⟩,⟨Z1404,Z5148,Z1404,Z1404⟩,⟨Z2368,(R Z6202 u82 82),Z2368,Z2368⟩,⟨Z3210,(R (R Z6982 u30 30) u70 70),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3420,(R Z7169 u110 110),(R u65 Z32 65)⟩,⟨(R u79 Z753 79),Z4412,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1789,(R Z5621 u112 112),Z1789,Z1789⟩,⟨Z2661,Z6568,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z232 65),Z3639,(R Z7264 u82 82),(R u65 Z232 65)⟩,⟨(R Z1074 u86 86),Z4737,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1943,Z5855,Z1943,Z1943⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6755 u82 82),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z450 65),Z3823,(R (R Z7586 u30 30) u118 118),(R u65 Z450 65)⟩,⟨Z1304,Z4981,Z1304,Z1304⟩,⟨(R Z2210 u44 44),(R Z6079 u70 70),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3082,(R (R Z6902 u70 70) u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u108 Z606 108),Z4048,Z7733,(R u108 Z606 108)⟩,⟨Z1465,(R Z5179 u112 112),Z1465,Z1465⟩,⟨(R Z2478 u40 40),Z6235,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3242 63),(R (R Z7012 u70 70) u110 110),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3489,(R Z7189 u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u79 Z786 79),Z4510,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z1845 104),(R Z5702 u112 112),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2701 49),Z6628,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3680,Z7294,(R u15 Z302 15)⟩,⟨(R (R Z1154 u24 24) u31 31),Z4835,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u104 Z2006 104),Z5923,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2955 113),(R Z6816 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z488,Z3860,(R (R Z7639 u30 30) u110 110),Z488⟩,⟨(R Z1338 u82 82),Z5024,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u108 Z2278 108),Z6118,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u108 Z3113 108),(R Z6923 u70 70),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4108 u112 112),(R Z7785 u118 118),(R u79 Z647 79)⟩,⟨Z1496,Z5441,Z1496,Z1496⟩,⟨(R u113 Z2528 113),Z6304,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3261 127),(R Z7040 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3540,(R Z7221 u82 82),(R u65 Z127 65)⟩,⟨(R Z939 u20 20),Z4610,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1871,Z5780,Z1871,Z1871⟩,⟨Z2767,(R Z6704 u118 118),Z2767,Z2767⟩⟩,⟨⟨(R u79 Z346 79),Z3724,(R Z7386 u118 118),(R u79 Z346 79)⟩,⟨Z1236,Z4897,Z1236,Z1236⟩,⟨(R (R u104 Z2078 104) u112 112),Z6008,(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,⟨(R u106 Z2997 106),Z6842,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z519 15),Z3883,(R Z7665 u118 118),(R u15 Z519 15)⟩,⟨Z1377,Z5050,Z1377,Z1377⟩,⟨Z2319,Z6168,Z2319,Z2319⟩,⟨(R u127 Z3154 127),(R (R Z6960 u30 30) u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4172,(R (R Z7851 u110 110) u118 118),(R Z694 u30 30)⟩,⟨(R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32),(R Z5505 u112 112),(R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32),(R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32)⟩,⟨(R u49 Z2545 49),Z6446,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R (R Z3316 u96 96) u112 112),Z7072,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3378,(R Z7127 u30 30),(R u65 Z20 65)⟩,⟨(R (R u15 Z741 15) u31 31),Z4374,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u106 Z1753 106),(R Z5577 u112 112),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2623 113),(R Z6522 u30 30),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3613,(R (R (R Z7246 u30 30) u82 82) u118 118),(R u84 Z186 84)⟩,⟨(R u22 Z1025 22),Z4708,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1920,(R Z5813 u112 112),Z1920,Z1920⟩,⟨(R u127 Z2852 127),(R Z6731 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3769,(R Z7485 u110 110),(R u1 Z415 1)⟩,⟨Z1285,Z4964,Z1285,Z1285⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6054 u70 70),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3045 127),(R Z6886 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z582,Z4018,(R Z7702 u30 30),Z582⟩,⟨(R u32 Z1413 32),Z5155,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2374 u42 42),(R Z6212 u82 82),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R Z3226 u110 110),(R (R (R Z6990 u30 30) u70 70) u118 118),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3439,(R Z7173 u82 82),(R u1 Z37 1)⟩,⟨Z758,Z4436,Z758,Z758⟩,⟨Z1812,(R Z5639 u112 112),Z1812,Z1812⟩,⟨(R Z2670 u20 20),(R Z6587 u110 110),(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u65 Z239 65),Z3649,(R (R Z7270 u82 82) u118 118),(R u65 Z239 65)⟩,⟨(R u22 Z1086 22),(R Z4747 u112 112),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z1948 u40 40),(R Z5859 u112 112),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2912,(R Z6761 u82 82),Z2912,Z2912⟩⟩,⟨⟨Z460,Z3829,Z7596,Z460⟩,⟨(R Z1314 u30 30),(R Z4987 u112 112),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u108 Z2217 108),(R (R Z6088 u70 70) u110 110),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3093,(R (R Z6907 u70 70) u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u108 Z611 108),Z4072,(R Z7744 u110 110),(R u108 Z611 108)⟩,⟨Z1478,Z5186,Z1478,Z1478⟩,⟨(R u49 Z2513 49),Z6256,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3249 127),(R (R Z7023 u70 70) u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3496,(R Z7193 u82 82),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4574 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5756,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u49 Z2717 49),(R Z6667 u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3686,(R Z7330 u118 118),(R u15 Z314 15)⟩,⟨(R u88 Z1161 88),Z4860,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2029,(R Z5962 u82 82),Z2029,Z2029⟩,⟨Z2965,Z6820,Z2965,Z2965⟩⟩,⟨⟨(R u106 Z498 106),Z3864,Z7643,(R u106 Z498 106)⟩,⟨Z1343,Z5028,Z1343,Z1343⟩,⟨(R u108 Z2288 108),(R Z6128 u30 30),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3119,(R (R Z6930 u70 70) u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z658 79),Z4132,Z7795,(R u79 Z658 79)⟩,⟨Z1533,(R Z5469 u112 112),Z1533,Z1533⟩,⟨(R u113 Z2532 113),(R Z6342 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3266 63),(R Z7044 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z139,Z3555,(R Z7226 u82 82),Z139⟩,⟨(R u84 Z949 84),(R Z4633 u112 112),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1885,(R Z5784 u112 112),Z1885,Z1885⟩,⟨Z2774,(R Z6712 u118 118),Z2774,Z2774⟩⟩,⟨⟨Z364,Z3739,Z7411,Z364⟩,⟨Z1248,Z4901,Z1248,Z1248⟩,⟨(R (R u104 Z2082 104) u112 112),(R Z6022 u118 118),(R (R u104 Z2082 104) u112 112),(R (R u104 Z2082 104) u112 112)⟩,⟨Z3004,Z6848,Z3004,Z3004⟩⟩,⟨⟨(R u79 Z539 79),Z3895,(R Z7676 u118 118),(R u79 Z539 79)⟩,⟨Z1387,Z5054,Z1387,Z1387⟩,⟨(R Z2344 u110 110),(R Z6176 u82 82),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3165 127),(R Z6968 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z709,(R Z4176 u112 112),Z709,Z709⟩,⟨Z1659,(R Z5517 u112 112),Z1659,Z1659⟩,⟨(R u49 Z2549 49),Z6455,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3320,Z7095,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3394,Z7142,(R u65 Z24 65)⟩,⟨(R u79 Z745 79),Z4392,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1765,(R Z5583 u112 112),Z1765,Z1765⟩,⟨(R u113 Z2634 113),Z6536,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3617,(R Z7251 u82 82),(R u1 Z195 1)⟩,⟨Z1038,(R Z4716 u112 112),Z1038,Z1038⟩,⟨Z1929,(R Z5824 u112 112),Z1929,Z1929⟩,⟨Z2870,(R Z6746 u118 118),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z424 1),Z3793,Z7568,(R u1 Z424 1)⟩,⟨Z1290,Z4970,Z1290,Z1290⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z6062 u70 70),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3056 127),(R Z6891 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4030,(R (R Z7710 u30 30) u118 118),(R Z590 u44 44)⟩,⟨(R u84 Z1428 84),Z5160,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6222 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3232 63),(R (R Z6997 u70 70) u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3458,(R Z7178 u82 82),(R u1 Z41 1)⟩,⟨(R u15 Z762 15),Z4460,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1817,(R Z5649 u112 112),Z1817,Z1817⟩,⟨Z2678,(R Z6595 u118 118),Z2678,Z2678⟩⟩,⟨⟨(R u22 Z259 22),Z3661,(R (R Z7281 u82 82) u118 118),(R u22 Z259 22)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),Z4803,(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨Z1977,Z5867,Z1977,Z1977⟩,⟨(R u49 Z2930 49),Z6773,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z471,Z3842,(R (R Z7628 u110 110) u118 118),Z471⟩,⟨Z1320,(R Z4998 u112 112),Z1320,Z1320⟩,⟨(R u108 Z2225 108),(R (R Z6095 u70 70) u118 118),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3097 u44 44),(R (R (R Z6913 u70 70) u82 82) u110 110),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z621 15),Z4092,(R (R Z7764 u110 110) u118 118),(R u15 Z621 15)⟩,⟨Z1482,Z5190,Z1482,Z1482⟩,⟨(R u49 Z2517 49),Z6272,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3253 127),(R (R Z7031 u70 70) u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3505,(R Z7199 u82 82),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4588,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 Z1853 108),Z5760,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2743 113),(R Z6691 u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3701,Z7342,(R u15 Z320 15)⟩,⟨Z1168,Z4871,Z1168,Z1168⟩,⟨(R u104 Z2062 104),Z5980,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2987,Z6828,Z2987,Z2987⟩⟩,⟨⟨Z502,Z3874,Z7649,Z502⟩,⟨Z1356,Z5035,Z1356,Z1356⟩,⟨Z2301,Z6148,Z2301,Z2301⟩,⟨(R u63 Z3128 63),(R (R Z6935 u30 30) u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z671,Z4142,(R (R Z7813 u110 110) u118 118),Z671⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5477 u112 112),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2536 113),(R Z6406 u30 30),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3270 63),(R Z7050 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z152,Z3566,(R Z7230 u82 82),Z152⟩,⟨Z969,Z4640,Z969,Z969⟩,⟨Z1896,Z5788,Z1896,Z1896⟩,⟨(R u63 Z2814 63),(R Z6716 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3746,(R Z7423 u30 30),(R (R Z377 u24 24) u40 40)⟩,⟨Z1259,Z4908,Z1259,Z1259⟩,⟨Z2102,(R Z6031 u70 70),Z2102,Z2102⟩,⟨(R u106 Z3008 106),Z6855,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z550 79),Z3976,(R Z7684 u110 110),(R u79 Z550 79)⟩,⟨Z1392,Z5094,Z1392,Z1392⟩,⟨Z2351,(R Z6188 u82 82),Z2351,Z2351⟩,⟨Z3182,(R Z6972 u70 70),Z3182,Z3182⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z4188,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5542,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2570 113),Z6472,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3325,Z7104,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3412,(R Z7159 u110 110),(R u65 Z28 65)⟩,⟨(R u79 Z749 79),(R Z4406 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1785,Z5611,Z1785,Z1785⟩,⟨Z2647,Z6558,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z206 1),Z3632,(R Z7256 u82 82),(R u1 Z206 1)⟩,⟨Z1069,Z4728,Z1069,Z1069⟩,⟨Z1933,(R Z5832 u112 112),Z1933,Z1933⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6751 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z440 65),Z3800,Z7577,(R u65 Z440 65)⟩,⟨Z1297,Z4976,Z1297,Z1297⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6068 u70 70),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u127 Z3063 127),(R Z6898 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4036 u112 112),(R (R (R Z7728 u30 30) u110 110) u118 118),(R u108 Z600 108)⟩,⟨(R u84 Z1440 84),Z5164,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6228 u82 82) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3237 63),(R (R Z7005 u70 70) u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3464,(R (R Z7184 u82 82) u110 110),(R u1 Z45 1)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4484,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1828,(R Z5668 u112 112),Z1828,Z1828⟩,⟨(R u84 Z2692 84),(R Z6615 u110 110),(R u84 Z2692 84),(R u84 Z2692 84)⟩⟩,⟨⟨(R u22 Z264 22),Z3668,(R (R Z7289 u82 82) u110 110),(R u22 Z264 22)⟩,⟨Z1142,Z4816,Z1142,Z1142⟩,⟨(R Z1999 u40 40),(R Z5871 u112 112),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2946 113),Z6784,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z482 u42 42),Z3849,(R Z7632 u118 118),(R Z482 u42 42)⟩,⟨Z1327,Z5015,Z1327,Z1327⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z6100 u70 70),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u108 Z3107 108),(R Z6917 u70 70),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z634 15),Z4104,(R Z7768 u118 118),(R u15 Z634 15)⟩,⟨Z1492,(R Z5427 u112 112),Z1492,Z1492⟩,⟨(R u49 Z2524 49),(R Z6288 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3257 127),(R Z7035 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3528,(R (R Z7216 u30 30) u82 82),(R u65 Z116 65)⟩,⟨(R Z888 u20 20),(R Z4605 u112 112),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u108 Z1859 108),Z5774,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u22 Z2757 22),(R Z6698 u110 110),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u79 Z340 79),Z3716,(R Z7360 u118 118),(R u79 Z340 79)⟩,⟨(R u88 Z1218 88),Z4875,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u104 Z2069 104),Z5992,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R Z2991 u42 42),(R Z6836 u30 30),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z512,Z3879,Z7654,Z512⟩,⟨Z1369,Z5046,Z1369,Z1369⟩,⟨Z2313,(R Z6162 u118 118),Z2313,Z2313⟩,⟨(R u63 Z3140 63),(R Z6943 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z686,Z4158,(R (R Z7838 u110 110) u118 118),Z686⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5495 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2541,Z6428,Z2541,Z2541⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7059,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3578,(R (R Z7236 u82 82) u118 118),(R Z165 u20 20)⟩,⟨(R u84 Z1004 84),(R Z4680 u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1901,Z5802,Z1901,Z1901⟩,⟨Z2829,(R Z6721 u70 70),Z2829,Z2829⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3759,(R Z7435 u30 30),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1264,(R Z4917 u112 112),Z1264,Z1264⟩,⟨(R Z2108 u42 42),(R (R Z6036 u70 70) u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3013,Z6873,Z3013,Z3013⟩⟩,⟨⟨(R u79 Z557 79),Z3994,(R Z7688 u30 30),(R u79 Z557 79)⟩,⟨Z1397,(R Z5111 u112 112),Z1397,Z1397⟩,⟨Z2358,(R Z6195 u82 82),Z2358,Z2358⟩,⟨Z3194,(R (R Z6978 u70 70) u110 110),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z727 15),Z4336,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5554,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2595 49),(R Z6488 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3351,Z7115,Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37574 ok37574)
