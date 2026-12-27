import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s33796 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309875) (lf 8117450174931155845132) (lf 155653)) (node (lf 56628540203047) (lf 1080980471888609364) (lf 8707854102468317904964) (lf 56628540203047)) (node (lf 7047012421) (lf 783718697629237288) (lf 7047012421) (lf 7047012421)) (node (lf 1876069) (lf 122605479002132) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 3482023) (lf 9002947938064399990804) (lf 11476787339)) (node (lf 7315267621) (lf 8855220860888101011472) (lf 7315267621) (lf 7315267621)) (node (lf 8191291231262545068174) (lf 8855256906177794457646) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943791) (lf 1062954526829281322) (lf 16040943791) (lf 16040943791))) (node (node (lf 10403094675) (lf 10939367448) (lf 1062963868517138468) (lf 10403094675)) (node (lf 64324987297813) (lf 819747494782369816) (lf 64324987297813) (lf 64324987297813)) (node (lf 5704818709) (lf 136347495694388) (lf 5704818709) (lf 5704818709)) (node (lf 7986667575) (lf 1004423677276291154) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506572230805) (lf 107215269134388) (lf 1062950674377408560) (lf 121506572230805)) (node (lf 12550824107) (lf 963883575726948376) (lf 12550824107) (lf 12550824107)) (node (lf 9224371956933029675210) (lf 1117005965339394126) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023663) (lf 7674728314962298044424) (lf 2023663) (lf 2023663)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 9002956940865608237068) (lf 7158066364012550996100)) (node (lf 31338833174565) (lf 138551552344160) (lf 1098992666073170000) (lf 31338833174565)) (node (lf 7047094281) (lf 1134999473396023336) (lf 7047094281) (lf 7047094281)) (node (lf 7047274535) (lf 1062972117538930708) (lf 7047274535) (lf 7047274535))) (node (node (lf 702640716170477700) (lf 3391869) (lf 93461709930532) (lf 702640716170477700)) (node (lf 131403384971431) (lf 837748700628860944) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583965261) (lf 1116988373153185838) (lf 7583965261) (lf 7583965261)) (node (lf 132507192107217) (lf 134155384815664) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 83418980840616371454885892) (lf 138551552344088) (lf 828753597881057318) (lf 83418980840616371454885892)) (node (lf 135802102669479) (lf 927837185984806936) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653364932) (lf 9150512904345811009594) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 113643749955258445950943288) (lf 8117197971152999383048) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 221207) (lf 100066497658934) (lf 1062960569982206000) (lf 221207)) (node (lf 138551351525532) (lf 119853210615832) (lf 138551351525532) (lf 138551351525532)) (node (lf 53332555767885) (lf 1135026961187078234) (lf 53332555767885) (lf 53332555767885)) (node (lf 8657838145) (lf 8707529812508821061644) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2617319431) (lf 3359055) (lf 747678905225494548) (lf 2617319431)) (node (lf 57728186064937) (lf 981863889643962384) (lf 57728186064937) (lf 57728186064937)) (node (lf 51132727140427) (lf 9298023796645367906344) (lf 51132727140427) (lf 51132727140427)) (node (lf 7181262891) (lf 122609505796132) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892706443) (lf 783715955024183312) (lf 115454224236580) (lf 13892706443)) (node (lf 62125695688721) (lf 1134986279256686608) (lf 62125695688721) (lf 62125695688721)) (node (lf 1728595) (lf 9298276001523035996206) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 909834889686761540) (lf 16846315731) (lf 16846315731))) (node (node (lf 12282159239) (lf 819747502097350696) (lf 7305739408983605051434) (lf 12282159239)) (node (lf 66524816023607) (lf 136347495333912) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076798001593970114710) (lf 981890278326222912) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315739) (lf 74773770305544) (lf 16846315739) (lf 16846315739))) (node (node (lf 1826967) (lf 107215269232704) (lf 7231952437086679138354) (lf 1826967)) (node (lf 106115624272032) (lf 9150341751067296202780) (lf 106115624272032) (lf 106115624272032)) (node (lf 1135028616763703452) (lf 1004410478170505224) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3375389) (lf 747674510937079820) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2751668233) (lf 3375457) (lf 1098959680723877908) (lf 2751668233)) (node (lf 102816082649227) (lf 6862945479326081286160) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132458639373) (lf 9298122875837170237480) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104396091621) (lf 1004413778718703654) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 114908697059465) (lf 1080971122617221136) (lf 1098979471933243428) (lf 114908697059465)) (node (lf 102816619585683) (lf 9298239956233342550032) (lf 102816619585683) (lf 102816619585683)) (node (lf 8929206034056095482002) (lf 6443073588) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664576213) (lf 1004423676470984774) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14698127515) (lf 819750800632234030) (lf 9003074050948594499626) (lf 14698127515)) (node (lf 136901614297257) (lf 954868679756480536) (lf 136901614297257) (lf 136901614297257)) (node (lf 991329) (lf 117654187327564) (lf 991329) (lf 991329)) (node (lf 16980599005) (lf 891787497708060680) (lf 16980599005) (lf 16980599005))) (node (node (lf 12953329821) (lf 10939531340) (lf 891813888269008952) (lf 12953329821)) (node (lf 1026937276495052932) (lf 981870486714155036) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892581) (lf 882810539720867852) (lf 1892581) (lf 1892581)) (node (lf 3227943) (lf 936825693676109836) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 8117459182130410602508) (lf 1204357)) (node (lf 127005338443943) (lf 117660831187030) (lf 936857581124190278) (lf 127005338443943)) (node (lf 5436399625) (lf 7822203205952626606120) (lf 5436399625) (lf 5436399625)) (node (lf 7047258149) (lf 1004410478975811604) (lf 7047258149) (lf 7047258149))) (node (node (lf 7453250302387237781643) (lf 3277173) (lf 9003001981259928535060) (lf 7453250302387237781643)) (node (lf 1351139265060618276) (lf 864770297587728400) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 1712209) (lf 8855274920576303972398) (lf 1712209) (lf 1712209)) (node (lf 8855513644349823500462) (lf 105015708942384) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161207443) (lf 116553870237720) (lf 1098993765584617508) (lf 14161207443)) (node (lf 1499191) (lf 927833887449874456) (lf 1499191) (lf 1499191)) (node (lf 64327672045589) (lf 864791189114060854) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130743) (lf 1099000918718709842) (lf 16712130743) (lf 16712130743))) (node (node (lf 88521223348365) (lf 117660831105076) (lf 936856480001851440) (lf 88521223348365)) (node (lf 16845856939) (lf 1135020364117164056) (lf 16845856939) (lf 16845856939)) (node (lf 9224371956382669815962) (lf 9150548947436481200212) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958079) (lf 891787499989942280) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630618117) (lf 3473729) (lf 1062926485121990668) (lf 4630618117)) (node (lf 26940786663433) (lf 1135043458626453624) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829979639883) (lf 819747497601056808) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781959) (lf 122606686879780) (lf 16577781959) (lf 16577781959))) (node (node (lf 85771571798148) (lf 3506557) (lf 891806189405683748) (lf 85771571798148)) (node (lf 1071961176664260774) (lf 864770298393133072) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62127843418129) (lf 8043735274921919152174) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175186128) (lf 1004411580500721714) (lf 16175186128) (lf 16175186128))) (node (node (lf 85771907383428) (lf 878301993364799516) (lf 1062940778773151782) (lf 85771907383428)) (node (lf 7010591510958326464662) (lf 1080959575597105176) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 105559559340096) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905708437688) (lf 666607514862911496) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 86441664369572614215221262) (lf 1116992774085738550) (lf 114356189265968) (lf 86441664369572614215221262)) (node (lf 516155) (lf 136347495694360) (lf 516155) (lf 516155)) (node (lf 53332555702301) (lf 1135043453861691488) (lf 53332555702301) (lf 53332555702301)) (node (lf 3260675) (lf 801717702841630732) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208302727) (lf 3539279) (lf 7748398204264028389396) (lf 11208302727)) (node (lf 89464347826477860678582308) (lf 1134986279256260624) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 59928551710789) (lf 92365419806760) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726059) (lf 122610311200804) (lf 15906726059) (lf 15906726059))) (node (node (lf 7600842263877932630150) (lf 878304191582781456) (lf 134148203610148) (lf 7600842263877932630150)) (node (lf 4362477585) (lf 9150512881256066826256) (lf 4362477585) (lf 4362477585)) (node (lf 102158438020455122562727954) (lf 1080963973643681844) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2007157) (lf 1004418178778546244) (lf 2007157) (lf 2007157))) (node (node (lf 1677893641) (lf 878307491728326696) (lf 7674728333653995716650) (lf 1677893641)) (node (lf 35737953542185) (lf 954863182198259736) (lf 35737953542185) (lf 35737953542185)) (node (lf 794711) (lf 1135012667535917120) (lf 794711) (lf 794711)) (node (lf 16846119099) (lf 6567788562548890320904) (lf 16846119099) (lf 16846119099))) (node (node (lf 1318945) (lf 981891934036115520) (lf 8707755013380910923826) (lf 1318945)) (node (lf 614467) (lf 783712103512260636) (lf 614467) (lf 614467)) (node (lf 794719) (lf 1004423672310235144) (lf 794719) (lf 794719)) (node (lf 3490077) (lf 6789167508031340363788) (lf 3490077) (lf 3490077)))) (node (node (node (lf 79174032212100) (lf 3490145) (lf 7674647256766074994708) (lf 79174032212100)) (node (lf 837765199679471754) (lf 7895963147455695224848) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1695823) (lf 1134999473396383784) (lf 1695823) (lf 1695823)) (node (lf 138554573168874) (lf 1062954526560845862) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 114909770817673) (lf 107212852920344) (lf 945863679390810148) (lf 114909770817673)) (node (lf 1089973376620322978) (lf 85765396856856) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7852433491) (lf 1080977167783411764) (lf 7852433491) (lf 7852433491)) (node (lf 139104664461525) (lf 1098987173548294214) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14698111115) (lf 927837191689322542) (lf 936846584397054000) (lf 14698111115)) (node (lf 136352328261814) (lf 1080969471201902616) (lf 136352328261814) (lf 136352328261814)) (node (lf 1794139) (lf 1117012562409111628) (lf 1794139) (lf 1794139)) (node (lf 16980484317) (lf 1062924286098276360) (lf 16980484317) (lf 16980484317))) (node (node (lf 417827) (lf 136352529055820) (lf 891820485338775620) (lf 417827)) (node (lf 6912860231) (lf 927827291588378652) (lf 6912860231) (lf 6912860231)) (node (lf 1876131) (lf 1004413776973873164) (lf 1876131) (lf 1876131)) (node (lf 3391789) (lf 1098955282677366796) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 7674755338759085572108) (lf 1204359)) (node (lf 127005875364007) (lf 1080983768276009050) (lf 1062958370959196230) (lf 127005875364007)) (node (lf 663621) (lf 9297942731852075089960) (lf 663621) (lf 663621)) (node (lf 7852564517) (lf 936853735786283028) (lf 7852564517) (lf 7852564517))) (node (node (lf 1946296333) (lf 3375481) (lf 765703198936973348) (lf 1946296333)) (node (lf 1433647) (lf 963849490866274320) (lf 1433647) (lf 1433647)) (node (lf 44535523155985) (lf 7822284274044454305838) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129722695729) (lf 122609103093808) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7748434236364146507923) (lf 119859854393368) (lf 1099008059235991588) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 92365419511832) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510330785941) (lf 9150449851752004452406) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781943) (lf 134155384815720) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312397) (lf 131954482479156) (lf 1098986069003108400) (lf 10537312397)) (node (lf 9224227823600260169882) (lf 1080980466318344216) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725987057755) (lf 1117009263874277460) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067569) (lf 666609713080860684) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 828743699055018004) (lf 9463472261)) (node (lf 57727112241161) (lf 79168327057424) (lf 57727112241161) (lf 57727112241161)) (node (lf 129206509461643) (lf 9150422822457658785832) (lf 129206509461643) (lf 129206509461643)) (node (lf 8121098345) (lf 14965669924) (lf 8121098345) (lf 8121098345))) (node (node (lf 5301723147) (lf 3408255) (lf 1062942977795899428) (lf 5301723147)) (node (lf 3288719401) (lf 8855301925681393827856) (lf 3288719401) (lf 3288719401)) (node (lf 62128917192721) (lf 9150548926545760272430) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679219) (lf 1098983324385181746) (lf 7852679219) (lf 7852679219))) (node (node (lf 954848892909928580) (lf 963877533110681628) (lf 936842186350526506) (lf 954848892909928580)) (node (lf 9076653868811560468630) (lf 102258474123288) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164807) (lf 8855365002464456196160) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615723) (lf 747672307484622856) (lf 8389615723) (lf 8389615723))) (node (node (lf 1564833) (lf 927843788759089210) (lf 1062964968028782640) (lf 1564833)) (node (lf 1564859) (lf 1135043453861691416) (lf 1564859) (lf 1564859)) (node (lf 68725718556701) (lf 1004384089891045384) (lf 68725718556701) (lf 68725718556701)) (node (lf 3457297) (lf 909804095509135372) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208417415) (lf 3342675) (lf 828743699055116308) (lf 11208417415)) (node (lf 11342758024) (lf 7600761199080276983824) (lf 11342758024) (lf 11342758024)) (node (lf 59928551710733) (lf 927833888658145320) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846250155) (lf 105014500917286) (lf 16846250155) (lf 16846250155))) (node (node (lf 26939175837705) (lf 927831143100301328) (lf 936846584397053988) (lf 26939175837705)) (node (lf 62125695639569) (lf 9150539902853831098384) (lf 62125695639569) (lf 62125695639569)) (node (lf 133605361361107) (lf 954868679756480564) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528305913909) (lf 122608700686404) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1946378259) (lf 981891932425502760) (lf 891806191687614506) (lf 1946378259)) (node (lf 66524279119913) (lf 1135007169977434136) (lf 66524279119913) (lf 66524279119913)) (node (lf 712729) (lf 1080977167783411788) (lf 712729) (lf 712729)) (node (lf 14020102025499227619436) (lf 765686706665242632) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 6509830173) (lf 1080971125838446656) (lf 9002956961756329164850) (lf 6509830173)) (node (lf 1663171) (lf 85767007666204) (lf 1663171) (lf 1663171)) (node (lf 1827035) (lf 860268902083624972) (lf 1827035) (lf 1827035)) (node (lf 3490079) (lf 8117333081340843999244) (lf 3490079) (lf 3490079)))) (node (node (node (lf 92368641532036) (lf 3309923) (lf 7748515297854340235284) (lf 92368641532036)) (node (lf 8633913991695749628042) (lf 9297915697060171284496) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131405666967755) (lf 819750793317351470) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584211023) (lf 860285396771553322) (lf 7584211023) (lf 7584211023))) (node (node (lf 936836693155233932) (lf 107214061027352) (lf 1098986069003108388) (lf 936836693155233932)) (node (lf 31339638579237) (lf 963856087935844376) (lf 31339638579237) (lf 31339638579237)) (node (lf 51132995624981) (lf 1080980466318344244) (lf 51132995624981) (lf 51132995624981)) (node (lf 1117027414004498644) (lf 1004423676739420234) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10477894764999764770828) (lf 981880387217866798) (lf 1098976173398310960) (lf 10477894764999764770828)) (node (lf 1531963) (lf 116553870311448) (lf 1531963) (lf 1531963)) (node (lf 104575551798932480008470554) (lf 138546787385420) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1007735) (lf 7305739390291907379208) (lf 1007735) (lf 1007735))) (node (node (lf 3557105701) (lf 113262784675918) (lf 8117477227315245695044) (lf 3557105701)) (node (lf 127008023109831) (lf 8855392004271011168284) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892515) (lf 122604942589964) (lf 1892515) (lf 1892515)) (node (lf 3408175) (lf 7231952416195958210572) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335435) (lf 3440955) (lf 8117504218126684389388) (lf 1335435)) (node (lf 8486322021408760414342) (lf 131952334995552) (lf 8707800062571324244042) (lf 8486322021408760414342)) (node (lf 565257) (lf 954855485616848936) (lf 565257) (lf 565257)) (node (lf 16443547845) (lf 1004423673115541524) (lf 16443547845) (lf 16443547845))) (node (node (lf 5167620109) (lf 3506553) (lf 882796790993436708) (lf 5167620109)) (node (lf 91277957943850287122169870) (lf 819734302119346192) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192783) (lf 9150449847353957941294) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225344864161882050265136) (lf 14966128688) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 46731190542357) (lf 131954482479128) (lf 936839987327270950) (lf 46731190542357)) (node (lf 101717107957927) (lf 95661001654296) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007206597) (lf 1080963973644025910) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131113) (lf 630578717843881992) (lf 8121131113) (lf 8121131113))) (node (node (lf 8117288054694580748428) (lf 927841589735833654) (lf 1062958370958917680) (lf 8117288054694580748428)) (node (lf 16980123805) (lf 117654187327512) (lf 16980123805) (lf 16980123805)) (node (lf 51133398294557) (lf 1080981565830070358) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658034785) (lf 7305577262904345001996) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13221601413) (lf 3162443) (lf 945837291111481364) (lf 13221601413)) (node (lf 31338833158153) (lf 79169937670160) (lf 31338833158153) (lf 31338833158153)) (node (lf 1053955576127045770) (lf 8043645199630836695080) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 108807751488355205487820840) (lf 108864469516324) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9731956871) (lf 107212047581200) (lf 107756703318052) (lf 9731956871)) (node (lf 35737416622121) (lf 954842291477512208) (lf 35737416622121) (lf 35737416622121)) (node (lf 131955422773392) (lf 1116988373153349678) (lf 131955422773392) (lf 131955422773392)) (node (lf 16443662547) (lf 122607895380024) (lf 16443662547) (lf 16443662547))) (node (node (lf 5838675991) (lf 1116999920441557020) (lf 1098971775351783466) (lf 5838675991)) (node (lf 31339772813337) (lf 117653515960344) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108007568553951430) (lf 8855392024062220468288) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599027) (lf 828737101985251336) (lf 16980599027) (lf 16980599027))) (node (node (lf 1564827) (lf 107214866743354) (lf 1098999263142838320) (lf 1564827)) (node (lf 11806492703664705568800) (lf 7822176177757792567324) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 139103053766813) (lf 860280996443275272) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293461) (lf 76972793561100) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1677795333) (lf 3473755) (lf 945837291111579668) (lf 1677795333)) (node (lf 3959808043) (lf 8855139796094808195088) (lf 3959808043) (lf 3959808043)) (node (lf 59929625501773) (lf 954855486422417448) (lf 59929625501773) (lf 59929625501773)) (node (lf 8389533805) (lf 1004403883113906214) (lf 8389533805) (lf 8389533805))) (node (node (lf 82209907429036952849072140) (lf 981891930814890000) (lf 891813885987192868) (lf 82209907429036952849072140)) (node (lf 32439284441139) (lf 1080943082923098128) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206034056162730178) (lf 1135012667535654964) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 112434676543674628493180980) (lf 1099000917779185732) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 6107389979) (lf 1116985077504344104) (lf 936842187961401386) (lf 6107389979)) (node (lf 66524816023577) (lf 1116994970222805016) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510256153) (lf 116554675683404) (lf 6510256153) (lf 6510256153)) (node (lf 139105067245805) (lf 765686710423339016) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 4362346513) (lf 116553870311459) (lf 7674728341350577111096) (lf 4362346513)) (node (lf 97926681115943859833552900) (lf 7822239228152575868956) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106390194929471084095471648) (lf 860280996711710732) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3309861) (lf 801717702841729036) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9597722763) (lf 3375473) (lf 8707754996888236507156) (lf 9597722763)) (node (lf 2885984269) (lf 7084333429808762830864) (lf 2885984269) (lf 2885984269)) (node (lf 131405532717255) (lf 95663954493486) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194343) (lf 891817740988891178) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422724115) (lf 107214597963800) (lf 1098987168514752548) (lf 3422724115)) (node (lf 64324987412501) (lf 1116978477548142616) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241820741) (lf 119853210615860) (lf 6241820741) (lf 6241820741)) (node (lf 8121147479) (lf 114362027933776) (lf 8121147479) (lf 8121147479))) (node (node (lf 10478164980977407000588) (lf 1116988376039227438) (lf 936849882931986480) (lf 10478164980977407000588)) (node (lf 11584834533905444192282) (lf 131948912148504) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 121510733439179) (lf 8855392031758801862734) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056439) (lf 828737105206640648) (lf 2056439) (lf 2056439))) (node (node (lf 30239724216359) (lf 1135020366734786638) (lf 8707800059272789360708) (lf 30239724216359)) (node (lf 1035945575395639430) (lf 9298140883638609985564) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990851) (lf 122605478903828) (lf 1990851) (lf 1990851)) (node (lf 3178801) (lf 9002839847275296391180) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375413) (lf 882782499758440460) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 1117009268907638868) (lf 9003002007648207601732) (lf 88859811084653856798556166)) (node (lf 4765294601) (lf 6862972514117985091624) (lf 4765294601) (lf 4765294601)) (node (lf 7315726437) (lf 860285395295158292) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624270987) (lf 3506545) (lf 8117513229723985657876) (lf 13624270987)) (node (lf 7315267597) (lf 9150368766067990708240) (lf 7315267597) (lf 7315267597)) (node (lf 8781650092566125297806) (lf 9150404811357684154414) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040911055) (lf 1062972119015325738) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013707411) (lf 13086851096) (lf 1098992666072973348) (lf 12013707411)) (node (lf 11363446580124630417428) (lf 837761893560287256) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 7852433429) (lf 138546787385396) (lf 7852433429) (lf 7852433429)) (node (lf 16712130803) (lf 115461539561554) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537361549) (lf 13086851124) (lf 1098979471933243440) (lf 10537361549)) (node (lf 12550824091) (lf 113256140750872) (lf 12550824091) (lf 12550824091)) (node (lf 8191345281055680184474) (lf 9150666037728258162766) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023647) (lf 882780300735184904) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1089541) (lf 3375425) (lf 990868890815528972) (lf 1089541)) (node (lf 22542605918217) (lf 1117024659922944112) (lf 8707854110164899299410) (lf 22542605918217)) (node (lf 860169) (lf 7084369471799921393704) (lf 860169) (lf 860169)) (node (lf 6912794663) (lf 1098983322371915796) (lf 6912794663) (lf 6912794663))) (node (node (lf 79174300680324) (lf 3416479) (lf 801734195516096548) (lf 79174300680324)) (node (lf 131403384971407) (lf 837748701971038224) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436448785) (lf 927837187193028654) (lf 5436448785) (lf 5436448785)) (node (lf 132507124990160) (lf 860288695843356722) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 83418980840616371656237060) (lf 878294296783290396) (lf 8707691956389057855526) (lf 83418980840616371656237060)) (node (lf 135802102669463) (lf 954858784151683096) (lf 135802102669463) (lf 135802102669463)) (node (lf 990909030104334484) (lf 8043735281518988918842) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905775554745) (lf 630578721601978376) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 221199) (lf 107214598307894) (lf 1098989367538040880) (lf 221199)) (node (lf 16912957596) (lf 1117012562409111576) (lf 16912957596) (lf 16912957596)) (node (lf 68725987057749) (lf 9298276025712291807322) (lf 68725987057749) (lf 68725987057749)) (node (lf 3162371) (lf 747674506507878412) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4765048839) (lf 3408207) (lf 6567788569145960087572) (lf 4765048839)) (node (lf 57727649128457) (lf 79171279847440) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928820162635) (lf 927833887450169384) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040960235) (lf 115461539381284) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745222791) (lf 89619861766160) (lf 120952453464100) (lf 11745222791)) (node (lf 4362477609) (lf 7822347307946563190800) (lf 4362477609) (lf 4362477609)) (node (lf 63228026216531) (lf 864791188308672564) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315699) (lf 1004413780731969604) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429642887) (lf 878301994170105896) (lf 828755796904312874) (lf 14429642887)) (node (lf 31339772715033) (lf 138546787024920) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510272597) (lf 9150566950839874437184) (lf 6510272597) (lf 6510272597)) (node (lf 16846315707) (lf 1062924286098178056) (lf 16846315707) (lf 16846315707))) (node (node (lf 1564815) (lf 927848738507571264) (lf 7305739413381651562546) (lf 1564815)) (node (lf 1597507) (lf 783712100559470620) (lf 1597507) (lf 1597507)) (node (lf 138553297944732) (lf 891817738707189768) (lf 138553297944732) (lf 138553297944732)) (node (lf 3391773) (lf 8707610877302113878028) (lf 3391773) (lf 3391773)))) (node (node (node (lf 92918464454791) (lf 3408225) (lf 6789203541226405904404) (lf 92918464454791)) (node (lf 129205167055019) (lf 7084306408210998558736) (lf 129205167055019) (lf 129205167055019)) (node (lf 59928551661581) (lf 8855419032465845207080) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135039063399416036) (lf 1004418176765280294) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 88520417976457) (lf 1116982327450206224) (lf 891820483057057828) (lf 88520417976457)) (node (lf 133603213631667) (lf 9298275985030361579536) (lf 133603213631667) (lf 133603213631667)) (node (lf 1744981) (lf 131948912148532) (lf 1744981) (lf 1744981)) (node (lf 139104933028069) (lf 108864469794886) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12550627475) (lf 837765199141748782) (lf 828760191729549360) (lf 12550627475)) (node (lf 136902151184553) (lf 963875879145439256) (lf 136902151184553) (lf 136902151184553)) (node (lf 794649) (lf 1117010363385823308) (lf 794649) (lf 794649)) (node (lf 139104664527069) (lf 936823494652854280) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12953329809) (lf 13087014988) (lf 936849884542795832) (lf 12953329809)) (node (lf 1026937276495052932) (lf 85768350040092) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925349) (lf 1004410478438940684) (lf 1925349) (lf 1925349)) (node (lf 3375401) (lf 990868890009862156) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 891789699013197836) (lf 1335429)) (node (lf 100616656707719) (lf 1080981569252753494) (lf 8707800060372300988486) (lf 100616656707719)) (node (lf 860231) (lf 783718700582027304) (lf 860231) (lf 860231)) (node (lf 7315693637) (lf 1004411578487455764) (lf 7315693637) (lf 7315693637))) (node (node (lf 1155085) (lf 3309941) (lf 1062930883168501780) (lf 1155085)) (node (lf 1351139265060618252) (lf 79169937899536) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 5436465229) (lf 9150422825756193669166) (lf 5436465229) (lf 5436465229)) (node (lf 1974385) (lf 107764957872176) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 116561319460888) (lf 1062970465587003428) (lf 12013756563)) (node (lf 31339772796967) (lf 954855485616750616) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 7822284278442500816950) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 122610311299164) (lf 16577880279) (lf 16577880279))) (node (node (lf 10805813397) (lf 10939531316) (lf 990899676335603760) (lf 10805813397)) (node (lf 16845856923) (lf 963886874261880856) (lf 16845856923) (lf 16845856923)) (node (lf 1810525) (lf 981901273442500692) (lf 1810525) (lf 1810525)) (node (lf 1827007) (lf 8707754990291166740488) (lf 1827007) (lf 1827007)))) (node (node (node (lf 2483200005) (lf 3506497) (lf 9003074034455920082956) (lf 2483200005)) (node (lf 57727649128487) (lf 702640708586242064) (lf 57727649128487) (lf 57727649128487)) (node (lf 99740291233316286277107722) (lf 8855256902879259574312) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577781927) (lf 105014769303588) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 3539325) (lf 936842186350477348) (lf 1171471)) (node (lf 1071961176664260750) (lf 7600923328666862616592) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7584096337) (lf 954858784957300782) (lf 7584096337) (lf 7584096337)) (node (lf 16175169744) (lf 105015306682418) (lf 16175169744) (lf 16175169744))) (node (node (lf 954848892909928580) (lf 878307490923020316) (lf 828755793683021866) (lf 954848892909928580)) (node (lf 9076653869361651925158) (lf 1116988373152940056) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653250196) (lf 1080969471202000960) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16712122552) (lf 6567707497755597504520) (lf 16712122552) (lf 16712122552))) (node (node (lf 1319067) (lf 1116999922186387510) (lf 1062963868517138480) (lf 1319067)) (node (lf 516151) (lf 138546787385368) (lf 516151) (lf 516151)) (node (lf 68725987057693) (lf 860264503768612872) (lf 68725987057693) (lf 68725987057693)) (node (lf 3285391) (lf 828739301008506892) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355786375) (lf 3162451) (lf 8707628896098669903892) (lf 13355786375)) (node (lf 89464347826477860678565896) (lf 6198808649475800924176) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 42336231399437) (lf 1080956277062467624) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 12818645028) (lf 16040943819) (lf 16040943819))) (node (node (lf 1187857) (lf 864780748316999696) (lf 828760191729549348) (lf 1187857)) (node (lf 7583834161) (lf 9298086833846011674640) (lf 7583834161) (lf 7583834161)) (node (lf 120410953392339) (lf 1116992771199516724) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727329415221) (lf 990899682979577924) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3825410069) (lf 107213658619944) (lf 882798992432857130) (lf 3825410069)) (node (lf 35737953542169) (lf 100062001020952) (lf 35737953542169) (lf 35737953542169)) (node (lf 8120967255) (lf 9150666030031676768320) (lf 8120967255) (lf 8120967255)) (node (lf 9298289549712696230074) (lf 6789149491433807593480) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 2214830105) (lf 105564055797824) (lf 9002902918560800620594) (lf 2214830105)) (node (lf 680003) (lf 8855220867485170778140) (lf 680003) (lf 680003)) (node (lf 778331) (lf 105012488110088) (lf 778331) (lf 778331)) (node (lf 3522845) (lf 7231889365801174908940) (lf 3522845) (lf 3522845)))) (node (node (node (lf 756683911430455428) (lf 3514795) (lf 7748434233061047418900) (lf 756683911430455428)) (node (lf 1053944579064422562) (lf 756683908678221840) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 100949364644900102929465358) (lf 9150666016837537234984) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 138554371817700) (lf 1098983323579875366) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 720655664502898824) (lf 92369915805720) (lf 990899676335603748) (lf 720655664502898824)) (node (lf 1089971177395601554) (lf 864776894657298456) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 5704933397) (lf 963886874261880884) (lf 5704933397) (lf 5704933397)) (node (lf 9298276040563618513108) (lf 1099000917913403462) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14698373275) (lf 954858789453594670) (lf 990889780730806320) (lf 14698373275)) (node (lf 136351858475176) (lf 1116998268757737496) (lf 136351858475176) (lf 136351858475176)) (node (lf 51133398278219) (lf 1135026961187029068) (lf 51133398278219) (lf 51133398278219)) (node (lf 1139548161054703836) (lf 7674647250169005228040) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1368227) (lf 138551552344140) (lf 8707755023276515573828) (lf 1368227)) (node (lf 5302181895) (lf 8855364982673246896156) (lf 5302181895) (lf 5302181895)) (node (lf 1925351) (lf 1004417075508805644) (lf 1925351) (lf 1925351)) (node (lf 3440941) (lf 6789203536828359393292) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1335431) (lf 3522871) (lf 8117477196528920117260) (lf 1335431)) (node (lf 6715398561535624495238) (lf 1080983770423492698) (lf 1098987168515031110) (lf 6715398561535624495238)) (node (lf 7047094341) (lf 819747494782468136) (lf 7047094341) (lf 7047094341)) (node (lf 6778560549) (lf 945860935041040404) (lf 6778560549) (lf 6778560549))) (node (node (lf 42333143965709) (lf 3408249) (lf 91262686642212) (lf 42333143965709)) (node (lf 26941189349415) (lf 79171280076816) (lf 26941189349415) (lf 26941189349415)) (node (lf 6510223439) (lf 8043645202929371578414) (lf 6510223439) (lf 6510223439)) (node (lf 62129722499121) (lf 115461539381296) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1220629) (lf 10939531288) (lf 8707628905994274553894) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 1080956277062172696) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470319301) (lf 927841585239539766) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577650871) (lf 1099008066416705644) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506572181645) (lf 138551552344116) (lf 936857579513495600) (lf 121506572181645)) (node (lf 12953542813) (lf 1117009263874179096) (lf 12953542813) (lf 12953542813)) (node (lf 53332555816989) (lf 1135023662652194900) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067553) (lf 6272559594774731063308) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 10000343173) (lf 3293509) (lf 882786895388770324) (lf 10000343173)) (node (lf 31339370061861) (lf 819734300642705424) (lf 31339370061861) (lf 31339370061861)) (node (lf 129207314768011) (lf 864783492532666408) (lf 129207314768011) (lf 129207314768011)) (node (lf 66528037642281) (lf 105015708942372) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5301723143) (lf 3506559) (lf 1098971775351734308) (lf 5301723143)) (node (lf 4362477615) (lf 9150449830861283524624) (lf 4362477615) (lf 4362477615)) (node (lf 132505178595473) (lf 981880382721572910) (lf 132505178595473) (lf 132505178595473)) (node (lf 7718199347) (lf 1004411580903374904) (lf 7718199347) (lf 7718199347))) (node (node (lf 116558702747780) (lf 981891931620196380) (lf 990885382684278826) (lf 116558702747780)) (node (lf 1515577) (lf 105557411659800) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 9150512907644345892928) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615707) (lf 765686706262540296) (lf 8389615707) (lf 8389615707))) (node (node (lf 1826977) (lf 954870335869190202) (lf 1098993765584617520) (lf 1826977)) (node (lf 1564855) (lf 6420223628153316507676) (lf 1564855) (lf 1564855)) (node (lf 68725718491165) (lf 105012487553032) (lf 68725718491165) (lf 68725718491165)) (node (lf 3490065) (lf 936825693676011532) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355901063) (lf 3359067) (lf 882786895388868628) (lf 13355901063)) (node (lf 101166412513416) (lf 7822122127965194256400) (lf 101166412513416) (lf 101166412513416)) (node (lf 51132727140421) (lf 8855364989270316662824) (lf 51132727140421) (lf 51132727140421)) (node (lf 15772246187) (lf 860285396503117862) (lf 15772246187) (lf 15772246187))) (node (node (lf 44533509398541) (lf 927848735286345744) (lf 945853783786012708) (lf 44533509398541)) (node (lf 62126769446929) (lf 963849491537641488) (lf 62126769446929) (lf 62126769446929)) (node (lf 120410819158163) (lf 105559559241780) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727329300533) (lf 1062957277017636932) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3959660571) (lf 92369916264488) (lf 8707755008982864412714) (lf 3959660571)) (node (lf 66524279119897) (lf 102259682131992) (lf 66524279119897) (lf 66524279119897)) (node (lf 8120885273) (lf 1117005965339246668) (lf 8120885273) (lf 8120885273)) (node (lf 14020102025499227619420) (lf 7231889363602151653384) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 2214797329) (lf 1116998271643877440) (lf 1098976173398753330) (lf 2214797329)) (node (lf 1728707) (lf 981870486713958428) (lf 1728707) (lf 1728707)) (node (lf 1827031) (lf 105012755988492) (lf 1827031) (lf 1827031)) (node (lf 3522847) (lf 765688909446594572) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1138699) (lf 3342691) (lf 8117450179329202356244) (lf 1138699)) (node (lf 3288686629) (lf 783705503489703952) (lf 3288686629) (lf 3288686629)) (node (lf 131405666967751) (lf 864786790262145070) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584210991) (lf 860288695306485802) (lf 7584210991) (lf 7584210991))) (node (node (lf 936836693155233928) (lf 10939170840) (lf 936857579513495588) (lf 936836693155233928)) (node (lf 64325255864371) (lf 981870486713761816) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135158341) (lf 1135023662652096564) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135041812513980628) (lf 122609103339594) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 85837127537679366701088780) (lf 95668451147822) (lf 882806686598234160) (lf 85837127537679366701088780)) (node (lf 32439015923739) (lf 117653516156952) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961242) (lf 1117024657037197388) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007727) (lf 7453313342881852227592) (lf 1007727) (lf 1007727))) (node (node (lf 6778429477) (lf 1080977171206242382) (lf 8707773037675025088580) (lf 6778429477)) (node (lf 1035945575865442498) (lf 9298113862040845713436) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1990891) (lf 1062972117002059788) (lf 1990891) (lf 1990891)) (node (lf 3440943) (lf 7305739392490930634764) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1597579) (lf 3473723) (lf 936825695286984716) (lf 1597579)) (node (lf 8486322024707295297670) (lf 131954482479200) (lf 8707854105766852788298) (lf 8486322024707295297670)) (node (lf 7046995977) (lf 963862685005807656) (lf 7046995977) (lf 7046995977)) (node (lf 134156258156740) (lf 105013293416468) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 86321394720907) (lf 3187075) (lf 936839987327189028) (lf 86321394720907)) (node (lf 91277957943850287122137102) (lf 819734303461523472) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53331750412305) (lf 9298023799943902789678) (lf 53331750412305) (lf 53331750412305)) (node (lf 111225898279995991998988336) (lf 129755190755376) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 46732801155093) (lf 136350381572120) (lf 91266444820518) (lf 46732801155093)) (node (lf 101717107957911) (lf 837765192095219736) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510330671253) (lf 1116992771199860790) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528306077753) (lf 6789032397843495747592) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 270363) (lf 954870335600754742) (lf 936859778536783920) (lf 270363)) (node (lf 12886425756) (lf 1080981565829988376) (lf 12886425756) (lf 12886425756)) (node (lf 68725718605901) (lf 1117010363385905238) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658034753) (lf 7674512144379207122956) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13221666949) (lf 3391821) (lf 990873288056274964) (lf 13221666949)) (node (lf 57728185999397) (lf 927820693310210064) (lf 57728185999397) (lf 57728185999397)) (node (lf 1053962173196812426) (lf 864783493874843688) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1925227) (lf 122608834625572) (lf 1925227) (lf 1925227))) (node (node (lf 11745239183) (lf 878287698908119056) (lf 108856349163556) (lf 11745239183)) (node (lf 62125695688745) (lf 79171280273424) (lf 62125695688745) (lf 62125695688745)) (node (lf 131955422773392) (lf 1135002771931267118) (lf 131955422773392) (lf 131955422773392)) (node (lf 16443662515) (lf 1098983324787834936) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838921751) (lf 1135014318951071772) (lf 7674647268860702900266) (lf 5838921751)) (node (lf 66524279136309) (lf 119852807651352) (lf 66524279136309) (lf 66524279136309)) (node (lf 999917328870719638) (lf 9150539929242110165056) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599019) (lf 882780298319003656) (lf 16980599019) (lf 16980599019))) (node (node (lf 1826971) (lf 1080966176089964602) (lf 129749620686896) (lf 1826971)) (node (lf 11806492703664705503264) (lf 7895963154052764991516) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 139103053717661) (lf 105012487651336) (lf 139103053717661) (lf 139103053717661)) (node (lf 3408153) (lf 1062926485121433612) (lf 3408153) (lf 3408153)))) (node (node (node (lf 22541666230281) (lf 3490139) (lf 990873288056373268) (lf 22541666230281)) (node (lf 3959775243) (lf 9150287701274697891856) (lf 3959775243) (lf 3959775243)) (node (lf 51132727140365) (lf 8855392010868080934952) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584194637) (lf 882810541465698342) (lf 7584194637) (lf 7584194637))) (node (node (lf 82209907429036952849072136) (lf 89619862126608) (lf 936849882931986468) (lf 82209907429036952849072136)) (node (lf 63225878470707) (lf 1116971880478933008) (lf 63225878470707) (lf 63225878470707)) (node (lf 8043744303020015894674) (lf 116553870311476) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 112434676557187076642734132) (lf 1004413780866187334) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10537361555) (lf 1116999921246863400) (lf 8707800044979138199594) (lf 10537361555)) (node (lf 66524279021593) (lf 1135009369000722456) (lf 66524279021593) (lf 66524279021593)) (node (lf 991317) (lf 1080980466318344268) (lf 991317) (lf 991317)) (node (lf 16980599029) (lf 8707628889501600137224) (lf 16980599029) (lf 16980599029))) (node (node (lf 6509830161) (lf 116561319460940) (lf 7748515317645549535288) (lf 6509830161)) (node (lf 125358554259650) (lf 7822284264148849655836) (lf 125358554259650) (lf 125358554259650)) (node (lf 843877) (lf 105012756086796) (lf 843877) (lf 843877)) (node (lf 3326245) (lf 828739301008605196) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10403029131) (lf 3408241) (lf 9002902902068126203924) (lf 10403029131)) (node (lf 7315218469) (lf 783705505100316688) (lf 7315218469) (lf 7315218469)) (node (lf 113813078204559) (lf 1080959575597154350) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194319) (lf 1004411579963850794) (lf 16175194319) (lf 16175194319))) (node (node (lf 5570207763) (lf 102265520603160) (lf 990902974870536228) (lf 5570207763)) (node (lf 31339638464533) (lf 1134992876326060056) (lf 31339638464533) (lf 31339638464533)) (node (lf 7852499029) (lf 1080983764853276724) (lf 7852499029) (lf 7852499029)) (node (lf 8121147447) (lf 122609505992784) (lf 8121147447) (lf 8121147447))) (node (node (lf 10478164982626875768844) (lf 1116999921649516590) (lf 945857082320945200) (lf 10478164982626875768844)) (node (lf 11585104751532957909034) (lf 136347495530520) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 138003542139083) (lf 963883576398102606) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056431) (lf 8707691939896383438856) (lf 2056431) (lf 2056431))) (node (node (lf 30239321546759) (lf 963886881576763476) (lf 9002947964452679057476) (lf 30239321546759)) (node (lf 8486466157489704943750) (lf 1080949679992864796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990819) (lf 860278798225293332) (lf 1990819) (lf 1990819)) (node (lf 3244337) (lf 7305793435686459179020) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 1106053) (lf 3391797) (lf 8707745985290935238668) (lf 1106053)) (node (lf 100617059377319) (lf 1135023667417153620) (lf 1062957271447568452) (lf 100617059377319)) (node (lf 663623) (lf 7084333443002902364200) (lf 663623) (lf 663623)) (node (lf 7852597349) (lf 860288693830090772) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476885643) (lf 3539313) (lf 9002956945263654748180) (lf 11476885643)) (node (lf 7315169293) (lf 9297942718657935556624) (lf 7315169293) (lf 7315169293)) (node (lf 8781650092566125265038) (lf 7822257252446690033710) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040911023) (lf 1098983323848310826) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 113262784528408) (lf 990907372917112868) (lf 14161191059)) (node (lf 11363716797751741530148) (lf 864783491727163416) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 64327672045637) (lf 1135039055815114804) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130791) (lf 122609640210514) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506572230797) (lf 116559171977268) (lf 891820483057057840) (lf 121506572230797)) (node (lf 16845856947) (lf 1080977167783411736) (lf 16845856947) (lf 16845856947)) (node (lf 9224371956933029675162) (lf 963886874932985940) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023615) (lf 8707745983091911983112) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2483101701) (lf 3408193) (lf 8707854071681992327180) (lf 2483101701)) (node (lf 57727112241189) (lf 1117024662070427760) (lf 9003002015344788996178) (lf 57727112241189)) (node (lf 1663051) (lf 819747496258879528) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 1099000914557960212) (lf 16040911047) (lf 16040911047))) (node (node (lf 85771571798154) (lf 3441021) (lf 828755793682972708) (lf 85771571798154)) (node (lf 131403384938639) (lf 8855274904083629555728) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192781) (lf 8855364992568851546158) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175186156) (lf 882810542271004722) (lf 16175186156) (lf 16175186156))) (node (node (lf 117108525670547) (lf 783715955829489692) (lf 882796793409601574) (lf 117108525670547)) (node (lf 100617327796375) (lf 981880382318559256) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653364884) (lf 1116994970223116346) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712122612) (lf 8707493781512778776584) (lf 16712122612) (lf 16712122612))) (node (node (lf 188431) (lf 1080963977066709046) (lf 945870276460675120) (lf 188431)) (node (lf 16913006748) (lf 1135026961187029016) (lf 16913006748) (lf 16913006748)) (node (lf 53332555767837) (lf 1117024657037197408) (lf 53332555767837) (lf 53332555767837)) (node (lf 3195139) (lf 765688905285795852) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3457359) (lf 6567806583544469602324) (lf 9597689991)) (node (lf 57728185999369) (lf 1080943082922508304) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535388921869) (lf 963862685006004264) (lf 44535388921869) (lf 44535388921869)) (node (lf 16846266603) (lf 122609640030244) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892706439) (lf 819744752043212816) (lf 6979715108) (lf 13892706439)) (node (lf 3288670225) (lf 927820694518611984) (lf 3288670225) (lf 3288670225)) (node (lf 50033618214931) (lf 954863182198259764) (lf 50033618214931) (lf 50033618214931)) (node (lf 16309182643) (lf 1004417079266902084) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429905047) (lf 837761900606865448) (lf 8707691958588081111082) (lf 14429905047)) (node (lf 66524279136297) (lf 864791188308672536) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120885333) (lf 1080969471202164800) (lf 8120885333) (lf 8120885333)) (node (lf 16846250203) (lf 1098953083654012936) (lf 16846250203) (lf 16846250203))) (node (node (lf 1826959) (lf 954870336271843392) (lf 7748461271151486107698) (lf 1826959)) (node (lf 565315) (lf 7084333436405832597532) (lf 565315) (lf 565315)) (node (lf 1135028616763703452) (lf 1004411577682149384) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3440925) (lf 765688905688498188) (lf 3440925) (lf 3440925)))) (node (node (node (lf 92918464454789) (lf 3440993) (lf 7231925398996240449556) (lf 92918464454789)) (node (lf 129204361715851) (lf 756683907336044560) (lf 129204361715851) (lf 129204361715851)) (node (lf 59929625468941) (lf 1080956277062631464) (lf 59929625468941) (lf 59929625468941)) (node (lf 1135039063399416036) (lf 1004423674323501094) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 114908697043081) (lf 1116999919636250640) (lf 909834881834975268) (lf 114908697043081)) (node (lf 133603213598867) (lf 756690501989793816) (lf 133603213598867) (lf 133603213598867)) (node (lf 6241820755) (lf 138546787221556) (lf 6241820755) (lf 6241820755)) (node (lf 139104933028053) (lf 122608834904134) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14698111123) (lf 864786796906020910) (lf 882803388063301680) (lf 14698111123)) (node (lf 105565532897448) (lf 981890277923356696) (lf 105565532897448) (lf 105565532897448)) (node (lf 8120967193) (lf 1135024762163740748) (lf 8120967193) (lf 8120967193)) (node (lf 16980549869) (lf 990866690986606600) (lf 16980549869) (lf 16980549869))) (node (node (lf 303139) (lf 131952334995532) (lf 1062950674377801784) (lf 303139)) (node (lf 1630279) (lf 1116978477548535836) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 891817738975625228) (lf 1990885) (lf 1990885)) (node (lf 3424553) (lf 76972793659404) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 8707754992490189996044) (lf 1597573)) (node (lf 127005875314855) (lf 1135024766928781398) (lf 9002947965552190685254) (lf 127005875314855)) (node (lf 581641) (lf 8855220874082240544808) (lf 581641) (lf 581641)) (node (lf 7315693605) (lf 909832138022010900) (lf 7315693605) (lf 7315693605))) (node (node (lf 1946263563) (lf 3342709) (lf 1098959680724336660) (lf 1946263563)) (node (lf 1351139264657915916) (lf 927820693310439440) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 53331750412365) (lf 864786791067549742) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946281) (lf 122608700391472) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161240211) (lf 117658683621400) (lf 129749620686884) (lf 14161240211)) (node (lf 30239992635415) (lf 963862685005709336) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330785989) (lf 864791190456238134) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577880247) (lf 129757338239080) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805813389) (lf 13087014964) (lf 107759119401008) (lf 10805813389)) (node (lf 102816351084699) (lf 981901273039798296) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555817045) (lf 9298140914424935563348) (lf 53332555817045) (lf 53332555817045)) (node (lf 1126035162746568894) (lf 936823496263729160) (lf 1126035162746568894) (lf 1126035162746568894)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 765693303332306964) (lf 4630683653)) (node (lf 31338833174537) (lf 756683904919994384) (lf 31338833174537) (lf 31338833174537)) (node (lf 129207314800843) (lf 9150404808059149271080) (lf 129207314800843) (lf 129207314800843)) (node (lf 15503777959) (lf 122606955348004) (lf 15503777959) (lf 15503777959))) (node (node (lf 3154255887) (lf 3359103) (lf 945849385739436068) (lf 3154255887)) (node (lf 1071961176664227982) (lf 7822284257551779889168) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510223377) (lf 9150539919346505515054) (lf 6510223377) (lf 6510223377)) (node (lf 1990771) (lf 122607492726834) (lf 1990771) (lf 1990771))) (node (node (lf 116558702747794) (lf 107212853313564) (lf 882798990016774186) (lf 116558702747794)) (node (lf 9076653869361651925142) (lf 1135002771930857496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 1116998268757835840) (lf 1761367) (lf 1761367)) (node (lf 16712106168) (lf 6789068426640514777096) (lf 16712106168) (lf 16712106168))) (node (node (lf 1319063) (lf 1135014320695902262) (lf 1098992666072973360) (lf 1319063)) (node (lf 516143) (lf 1117024657037197336) (lf 516143) (lf 516143)) (node (lf 68725718556749) (lf 1004379691844468744) (lf 68725718556749) (lf 68725718556749)) (node (lf 3293443) (lf 882782497342259212) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3277139) (lf 9002776801278559600660) (lf 11208351879)) (node (lf 101716168335497) (lf 6420169578360718196752) (lf 101716168335497) (lf 101716168335497)) (node (lf 59929625469003) (lf 1116985074618302504) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943787) (lf 14966128676) (lf 16040943787) (lf 16040943787))) (node (node (lf 26939175854093) (lf 79169938022416) (lf 882803388063301668) (lf 26939175854093)) (node (lf 7583703057) (lf 954842292282884112) (lf 7583703057) (lf 7583703057)) (node (lf 133605092925651) (lf 954865381221548084) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727597867093) (lf 1004423676336767044) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 84626873552489231146975240) (lf 954855490918711336) (lf 8707746001783609655338) (lf 84626873552489231146975240)) (node (lf 66524816023605) (lf 1080963973643681816) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510272537) (lf 954876376337989708) (lf 6510272537) (lf 6510272537)) (node (lf 2072701) (lf 747672311913824264) (lf 2072701) (lf 2072701))) (node (node (lf 2214830097) (lf 107215269396544) (lf 8707800049377184710706) (lf 2214830097)) (node (lf 1614019) (lf 9150368772665060474908) (lf 1614019) (lf 1614019)) (node (lf 778327) (lf 122604674154504) (lf 778327) (lf 778327)) (node (lf 3359007) (lf 7305676342096147333132) (lf 3359007) (lf 3359007)))) (node (node (node (lf 92368171745412) (lf 3539297) (lf 801722104512135188) (lf 92368171745412)) (node (lf 1053937981793255562) (lf 8855193839290336739344) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 100949364644900102929432590) (lf 9298239969427482083368) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554573168868) (lf 1099000915765919782) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 7674566190327676371080) (lf 107213658325016) (lf 107759119400996) (lf 7674566190327676371080)) (node (lf 1089973376418857106) (lf 85767007469592) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51132995625029) (lf 981901273039798324) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982863588) (lf 1004417079669555274) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 8043618171440365453450) (lf 963865988708352046) (lf 97863514603568) (lf 8043618171440365453450)) (node (lf 1116998273120780456) (lf 1135012667535654936) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 67626206978123) (lf 131948912312396) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056891) (lf 9002812823478508863496) (lf 1056891) (lf 1056891))) (node (node (lf 1400995) (lf 981897979403911246) (lf 9002902928456405270596) (lf 1400995)) (node (lf 47834057990151) (lf 8043735265026314502172) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990887) (lf 945860934504169484) (lf 1990887) (lf 1990887)) (node (lf 3457325) (lf 8117369110137863028748) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 8707773006888699510796) (lf 1597575)) (node (lf 8486322024707362447522) (lf 1117012567442522202) (lf 9003074066341757288518) (lf 8486322024707362447522)) (node (lf 5436383241) (lf 864783491727261736) (lf 5436383241) (lf 5436383241)) (node (lf 16443613413) (lf 1004418175557320724) (lf 16443613413) (lf 16443613413))) (node (node (lf 5167521805) (lf 3424633) (lf 801731996492808228) (lf 5167521805)) (node (lf 91276186993368266130636814) (lf 1080943082922737680) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7583965263) (lf 864786792409727022) (lf 7583965263) (lf 7583965263)) (node (lf 62129454063665) (lf 122609640030256) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 29139004465171) (lf 13087014936) (lf 828753594659766310) (lf 29139004465171)) (node (lf 93696104730989123407855638) (lf 1116985074618007576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 117112149942421) (lf 8855364996966898057270) (lf 117112149942421) (lf 117112149942421)) (node (lf 9150697582724241866934) (lf 630578717038575624) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14832345237) (lf 864791194952532022) (lf 990900775847247920) (lf 14832345237)) (node (lf 16980123835) (lf 1135023662652096536) (lf 16980123835) (lf 16980123835)) (node (lf 51133398294605) (lf 981902372954128470) (lf 51133398294605) (lf 51133398294605)) (node (lf 8658067521) (lf 666609713886167052) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221568645) (lf 3342661) (lf 891794094777729044) (lf 13221568645)) (node (lf 26940786647049) (lf 837748699420622864) (lf 26940786647049) (lf 26940786647049)) (node (lf 1053962173398212802) (lf 7600923341861002149928) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584161833) (lf 107764957872164) (lf 7584161833) (lf 7584161833))) (node (node (lf 5301985295) (lf 3539327) (lf 97859890708516) (lf 5301985295)) (node (lf 3288719377) (lf 9298023783451228373008) (lf 3288719377) (lf 3288719377)) (node (lf 16107839694) (lf 9150566940944269787182) (lf 16107839694) (lf 16107839694)) (node (lf 16577896691) (lf 936853738202202168) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 107212853477404) (lf 93465468076074) (lf 1237015)) (node (lf 35737953558581) (lf 5100699672) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116164759) (lf 7896161332227578953792) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389615675) (lf 74770012209160) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269911) (lf 963877535123947578) (lf 120953259130928) (lf 1269911)) (node (lf 1564847) (lf 756690502795198492) (lf 1564847) (lf 1564847)) (node (lf 139103053766869) (lf 122604673597448) (lf 139103053766869) (lf 139103053766869)) (node (lf 3522833) (lf 945832893064970252) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 909808493555744788) (lf 13356032135)) (node (lf 12349415560) (lf 7895909104260166680592) (lf 12349415560) (lf 12349415560)) (node (lf 59928820162629) (lf 9150512894450206359592) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 1004400584578973734) (lf 1941613) (lf 1941613))) (node (node (lf 44533509398537) (lf 954870333050617872) (lf 97863514603556) (lf 44533509398537)) (node (lf 91882494649641645491159056) (lf 9150548910053085855760) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 133604958691475) (lf 1080969471201902644) (lf 133604958691475) (lf 133604958691475)) (node (lf 68727329169461) (lf 1062972120760156228) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6107144219) (lf 1080956280485314600) (lf 9002902914162754109482) (lf 6107144219)) (node (lf 35737953443865) (lf 954865381221548056) (lf 35737953443865) (lf 35737953443865)) (node (lf 794709) (lf 963886874261880908) (lf 794709) (lf 794709)) (node (lf 14020102025499227553884) (lf 7305676339897124077576) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 4362346521) (lf 1116999922857476160) (lf 9003074055346641010738) (lf 4362346521)) (node (lf 1613893) (lf 85768349843484) (lf 1613893) (lf 1613893)) (node (lf 1827023) (lf 122604942032908) (lf 1827023) (lf 1827023)) (node (lf 3178789) (lf 8707628891700623392780) (lf 3178789) (lf 3178789)))) (node (node (node (lf 5033271307) (lf 3178857) (lf 8707745989688981749780) (lf 5033271307)) (node (lf 3288686605) (lf 6715398548333900709904) (lf 3288686605) (lf 3288686605)) (node (lf 114912858267791) (lf 927837185984856110) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449731119) (lf 882810541734133802) (lf 7449731119) (lf 7449731119))) (node (node (lf 936836693155217544) (lf 13086654488) (lf 108858631045156) (lf 936836693155217544)) (node (lf 29140480991253) (lf 85768349646872) (lf 29140480991253) (lf 29140480991253)) (node (lf 46734814781461) (lf 981902372551442484) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982748884) (lf 1062960575552520266) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10478164982626875818004) (lf 107214061436974) (lf 891813885987192880) (lf 10478164982626875818004)) (node (lf 67623924949035) (lf 119852807847960) (lf 67623924949035) (lf 67623924949035)) (node (lf 104576584825608357357895706) (lf 1135043453861691468) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 974959) (lf 7674674271766769500168) (lf 974959) (lf 974959))) (node (node (lf 88255274414891845003001860) (lf 1080977173353726030) (lf 8117504248913009967172) (lf 88255274414891845003001860)) (node (lf 963883583311200390) (lf 963856088607408156) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925315) (lf 1098983321835044876) (lf 1925315) (lf 1925315)) (node (lf 3457327) (lf 828739304229896204) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335443) (lf 3506491) (lf 8707800028486463782924) (lf 1335443)) (node (lf 1384489) (lf 136350381572192) (lf 9003002014245277368400) (lf 1384489)) (node (lf 860241) (lf 92365419610152) (lf 860241) (lf 860241)) (node (lf 1892455) (lf 122605479460884) (lf 1892455) (lf 1892455))) (node (node (lf 86321394720901) (lf 3219847) (lf 91266444738596) (lf 86321394720901)) (node (lf 91277957943849737030778894) (lf 8855256889685120040976) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843434513) (lf 95663954690094) (lf 62127843434513) (lf 62127843434513)) (node (lf 111225898279995991730552880) (lf 129757338239024) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 46732801187861) (lf 136352529055768) (lf 1062940778772693030) (lf 46732801187861)) (node (lf 135802102669491) (lf 864786790262095896) (lf 135802102669491) (lf 135802102669491)) (node (lf 134705007206549) (lf 9150666024534118629430) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121131065) (lf 7305541231908302716936) (lf 8121131065) (lf 8121131065))) (node (node (lf 270359) (lf 963877534855512118) (lf 990902974870536240) (lf 270359)) (node (lf 16913006778) (lf 1117010363385823256) (lf 16913006778) (lf 16913006778)) (node (lf 51133398229021) (lf 1135024762163822678) (lf 51133398229021) (lf 51133398229021)) (node (lf 8657969249) (lf 7748299120674179547148) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 882786900221427845) (lf 3457357) (lf 81370840072212) (lf 882786900221427845)) (node (lf 57727112224777) (lf 954842291477086224) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634058124478159274122) (lf 8855301938875533361192) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742795) (lf 111063492804644) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892722831) (lf 756694357259911184) (lf 111055640854564) (lf 13892722831)) (node (lf 35737416622097) (lf 1080943082922934288) (lf 35737416622097) (lf 35737416622097)) (node (lf 131955422773392) (lf 9150666020136072118318) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577880275) (lf 891820491177246788) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282159251) (lf 783718705078321192) (lf 8707664936990316838954) (lf 12282159251)) (node (lf 35737953558569) (lf 6442876952) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568553951382) (lf 963875879816708160) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599003) (lf 891787497707962376) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237135) (lf 1116994973108994106) (lf 134148204068912) (lf 1237135)) (node (lf 96718788228421268019740704) (lf 756690505747988508) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 138553297944788) (lf 1004400582565707784) (lf 138553297944788) (lf 138553297944788)) (node (lf 3424537) (lf 1098955282677268492) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1677860873) (lf 3539291) (lf 81370840170516) (lf 1677860873)) (node (lf 7181131819) (lf 6420223621556246741008) (lf 7181131819) (lf 7181131819)) (node (lf 59928820162573) (lf 963862685677174824) (lf 59928820162573) (lf 59928820162573)) (node (lf 8389501005) (lf 1004410480183771174) (lf 8389501005) (lf 8389501005))) (node (node (lf 79724190736521) (lf 107212048171024) (lf 101162049536036) (lf 79724190736521)) (node (lf 92487031301390908245950482) (lf 1134986279256850448) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929188018558074372242) (lf 117653516156980) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028083) (lf 1004417079401119814) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537361547) (lf 1135014319756378152) (lf 9002956957358282653738) (lf 10537361547)) (node (lf 106115288719529) (lf 105558217064472) (lf 106115288719529) (lf 106115288719529)) (node (lf 696345) (lf 1135023662652096588) (lf 696345) (lf 696345)) (node (lf 139105067180253) (lf 828737101985349640) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6510092321) (lf 117660831105100) (lf 882806689014251576) (lf 6510092321)) (node (lf 116561454579844) (lf 864776896805077020) (lf 116561454579844) (lf 116561454579844)) (node (lf 942183) (lf 860285394758287372) (lf 942183) (lf 942183)) (node (lf 3162407) (lf 882782497342357516) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11476770955) (lf 3441009) (lf 936830093333495828) (lf 11476770955)) (node (lf 7315218445) (lf 7600842263873569800208) (lf 7315218445) (lf 7315218445)) (node (lf 131405532717199) (lf 7822239238048180518958) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194287) (lf 1004413778987139114) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570453523) (lf 107214866432024) (lf 1062960569982205988) (lf 5570453523)) (node (lf 64325255864357) (lf 783718697226534936) (lf 64325255864357) (lf 64325255864357)) (node (lf 6241820693) (lf 1135026961187029044) (lf 6241820693) (lf 6241820693)) (node (lf 7986896951) (lf 1062972121565462608) (lf 7986896951) (lf 7986896951))) (node (node (lf 86322065875085) (lf 1135002774548742190) (lf 990893079265738800) (lf 86322065875085)) (node (lf 11585104751532957909018) (lf 138546787221528) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 138003407855819) (lf 9150548944137946316878) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056415) (lf 9002839845076273135624) (lf 2056415) (lf 2056415))) (node (node (lf 56628540153895) (lf 981901280086278228) (lf 8117513256112264724548) (lf 56628540153895)) (node (lf 5436399685) (lf 1116978477548699676) (lf 5436399685) (lf 5436399685)) (node (lf 1597603) (lf 860280997248581652) (lf 1597603) (lf 1597603)) (node (lf 3162419) (lf 7453367388276404027404) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 1138821) (lf 3424565) (lf 9002893890470824935436) (lf 1138821)) (node (lf 96218610196615) (lf 981902379597906006) (lf 1098986069003403332) (lf 96218610196615)) (node (lf 7047094343) (lf 783718699239850024) (lf 7047094343) (lf 7047094343)) (node (lf 7047258181) (lf 882810540257738772) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624500363) (lf 3178869) (lf 8707854076080038838292) (lf 13624500363)) (node (lf 1351106279309082636) (lf 819734300642934800) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 8781650092016033906830) (lf 837765194645454894) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 105015306240048) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013723795) (lf 116559171977240) (lf 1062964968028782628) (lf 12013723795)) (node (lf 11363716797751741530132) (lf 92364077334552) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 51132995510293) (lf 7822257256844736544822) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130775) (lf 1062972121699680338) (lf 16712130775) (lf 16712130775))) (node (node (lf 14832345243) (lf 116561319460916) (lf 909834881834975280) (lf 14832345243)) (node (lf 12550758555) (lf 1117005965339246616) (lf 12550758555) (lf 12550758555)) (node (lf 9224371956933029609626) (lf 8855401042256591503444) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1958111) (lf 7674737322161552801800) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 9003001976861882023948) (lf 2483134469)) (node (lf 31339370061863) (lf 1135039060579942512) (lf 9003074078436385194076) (lf 31339370061863)) (node (lf 50033081294923) (lf 7822239234749645635624) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911015) (lf 105014500835364) (lf 16040911015) (lf 16040911015))) (node (node (lf 85771370446980) (lf 3473789) (lf 882798990016725028) (lf 85771370446980)) (node (lf 855780147877691534) (lf 9150422809263519252496) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750395921) (lf 9150512897748741242926) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507124990160) (lf 891817741525762098) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 117108525670533) (lf 107212853116956) (lf 936839988938145830) (lf 117108525670533)) (node (lf 135801968320663) (lf 95663954444312) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098995421161226388) (lf 927847081589702720) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905708437688) (lf 666607514057605128) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 778263) (lf 1080971125167358006) (lf 990906273405468720) (lf 778263)) (node (lf 532543) (lf 131948912312344) (lf 532543) (lf 532543)) (node (lf 68725987057741) (lf 1135039055815114848) (lf 68725987057741) (lf 68725987057741)) (node (lf 3219847) (lf 76969035464716) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3490127) (lf 7305676346494193844244) (lf 10134560903)) (node (lf 89462576903014139050622984) (lf 1116971880478343184) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 51132458688581) (lf 981877083783921704) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906726091) (lf 120959097602084) (lf 15906726091) (lf 15906726091))) (node (node (lf 13892968591) (lf 837759150552727568) (lf 129749620228132) (lf 13892968591)) (node (lf 7583703081) (lf 8855364976076177129488) (lf 7583703081) (lf 7583703081)) (node (lf 102158438002440724053245970) (lf 100062001020980) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9224480056519836713138) (lf 945863686705791044) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 963870385950048390) (lf 864783498371137576) (lf 7305793452179133595690) (lf 963870385950048390)) (node (lf 66524279136281) (lf 100060658843672) (lf 66524279136281) (lf 66524279136281)) (node (lf 5839167513) (lf 1116998268757999680) (lf 5839167513) (lf 5839167513)) (node (lf 16846250171) (lf 747672308155727880) (lf 16846250171) (lf 16846250171))) (node (node (lf 8191210140627507527822) (lf 963877535526600768) (lf 9002893911361545863218) (lf 8191210140627507527822)) (node (lf 581699) (lf 7822203199355556839452) (lf 581699) (lf 581699)) (node (lf 138553297895580) (lf 1004413776705437704) (lf 138553297895580) (lf 138553297895580)) (node (lf 3473693) (lf 6567806579146423091212) (lf 3473693) (lf 3473693)))) (node (node (node (lf 756683911430455428) (lf 3473761) (lf 7305712375291212873748) (lf 756683911430455428)) (node (lf 129205167022219) (lf 7600815242275805528080) (lf 129205167022219) (lf 129205167022219)) (node (lf 100344827939109294114897932) (lf 1116985074618466344) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131957302051044) (lf 105014501376038) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 114909770817677) (lf 1135014318145765392) (lf 936856480001851428) (lf 114909770817677)) (node (lf 837769598262853778) (lf 783712100156669976) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5704933445) (lf 113256140750900) (lf 5704933445) (lf 5704933445)) (node (lf 136905641205973) (lf 1062972120894373958) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12550627467) (lf 95668450983982) (lf 909824986230177840) (lf 12550627467)) (node (lf 1116998273120780456) (lf 105559559241752) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 991257) (lf 119853210615884) (lf 991257) (lf 991257)) (node (lf 16980549853) (lf 74773770403848) (lf 16980549853) (lf 16980549853))) (node (node (lf 319523) (lf 131954482479180) (lf 7674737355146901635140) (lf 319523)) (node (lf 5839118407) (lf 1134992876326453276) (lf 5839118407) (lf 5839118407)) (node (lf 1876163) (lf 1004411577950584844) (lf 1876163) (lf 1876163)) (node (lf 3375405) (lf 1062926485121531916) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138823) (lf 3473719) (lf 9002902897670079692812) (lf 1138823)) (node (lf 100617059360903) (lf 119859854442586) (lf 8707809067571555745862) (lf 100617059360903)) (node (lf 7047012361) (lf 9150368779262130241576) (lf 7047012361) (lf 7047012361)) (node (lf 7852564549) (lf 1004413777510744084) (lf 7852564549) (lf 7852564549))) (node (node (lf 1140957189) (lf 3252619) (lf 9003074038853966594068) (lf 1140957189)) (node (lf 1351139265060569100) (lf 954842291477315600) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 62127843434573) (lf 7600923345159537033262) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722695761) (lf 122608834625584) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161436819) (lf 117660831105048) (lf 134148204068900) (lf 14161436819)) (node (lf 65424633258023) (lf 981877083783626776) (lf 65424633258023) (lf 65424633258023)) (node (lf 134705007206611) (lf 8855301946572114755638) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577781975) (lf 134153237332072) (lf 16577781975) (lf 16577781975))) (node (node (lf 14832378013) (lf 131952334995508) (lf 1062957271447273520) (lf 14832378013)) (node (lf 138001260044443) (lf 116554675683352) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555817037) (lf 1080980466318442580) (lf 53332555817037) (lf 53332555817037)) (node (lf 8658067577) (lf 1062924286098735112) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 81367081975828) (lf 4630814725)) (node (lf 57728185999399) (lf 783705503086870544) (lf 57728185999399) (lf 57728185999399)) (node (lf 120410416439435) (lf 8855274917277769089064) (lf 120410416439435) (lf 120410416439435)) (node (lf 1108016365720617126) (lf 12818186276) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 5301739535) (lf 3383707) (lf 93465468026916) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 864770299735310352) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965201) (lf 963865984212058158) (lf 7583965201) (lf 7583965201)) (node (lf 7852679251) (lf 1062954527366152242) (lf 7852679251) (lf 7852679251))) (node (node (lf 116558232961156) (lf 927831143905607708) (lf 891806189405732906) (lf 116558232961156)) (node (lf 9076653869361651826838) (lf 100059182432280) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5839151175) (lf 927847082797678656) (lf 5839151175) (lf 5839151175)) (node (lf 2056315) (lf 9002677715489687502856) (lf 2056315) (lf 2056315))) (node (node (lf 1319055) (lf 878307492936286266) (lf 990907372917112880) (lf 1319055)) (node (lf 1581247) (lf 1135039055815114776) (lf 1581247) (lf 1581247)) (node (lf 51132995575837) (lf 860268901815189512) (lf 51132995575837) (lf 51132995575837)) (node (lf 3326211) (lf 891789696731217932) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355835527) (lf 3293523) (lf 801722100888240148) (lf 13355835527)) (node (lf 12349415590) (lf 702640710196887568) (lf 12349415590) (lf 12349415590)) (node (lf 51132458688525) (lf 1134999473396219944) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846250187) (lf 129757338239012) (lf 16846250187) (lf 16846250187))) (node (node (lf 26939175854089) (lf 107212048007184) (lf 891810587452260388) (lf 26939175854089)) (node (lf 62126769446953) (lf 8855391997673941401616) (lf 62126769446953) (lf 62126769446953)) (node (lf 118211795902611) (lf 105558217064500) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727597867061) (lf 107764958167108) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1269787) (lf 963877533915988008) (lf 7674737340853250474026) (lf 1269787)) (node (lf 31339638497305) (lf 1116992771199516696) (lf 31339638497305) (lf 31339638497305)) (node (lf 991319) (lf 113256140750924) (lf 991319) (lf 991319)) (node (lf 68727329366109) (lf 8707610875103090622472) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 4362346525) (lf 1080969474624847936) (lf 9002947954557074407474) (lf 4362346525)) (node (lf 1630403) (lf 864776894657495068) (lf 1630403) (lf 1630403)) (node (lf 778319) (lf 1099000913752653832) (lf 778319) (lf 778319)) (node (lf 3440927) (lf 7674611223571009454092) (lf 3440927) (lf 3440927)))) (node (node (node (lf 92368641532038) (lf 3162467) (lf 8707664924895688933396) (lf 92368641532038)) (node (lf 1053944578863022218) (lf 9150341744470226436112) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912858300615) (lf 9298275998224501112872) (lf 114912858300615) (lf 114912858300615)) (node (lf 1957999) (lf 105014769352746) (lf 1957999) (lf 1957999))) (node (node (lf 936828446616682632) (lf 95668450738200) (lf 1062957271447273508) (lf 936828446616682632)) (node (lf 8929061901273685835922) (lf 954848888546885656) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045651) (lf 116554675683380) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982863572) (lf 1004418179181199434) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1286173) (lf 963877534318641198) (lf 1062947375842476080) (lf 1286173)) (node (lf 136352328261800) (lf 113254932774936) (lf 136352328261800) (lf 136352328261800)) (node (lf 51133398212635) (lf 136347495694412) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056879) (lf 7231952413996934955016) (lf 1056879) (lf 1056879))) (node (node (lf 1466531) (lf 113260637192270) (lf 7674755369545411149892) (lf 1466531)) (node (lf 98531217821735768159698950) (lf 954848889352650780) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892547) (lf 105012756545548) (lf 1892547) (lf 1892547)) (node (lf 3359023) (lf 8707664920497642422284) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204363) (lf 3391803) (lf 9002920912068589207564) (lf 1204363)) (node (lf 8486285992611741450374) (lf 1135026965952036954) (lf 8117504252211544850506) (lf 8486285992611741450374)) (node (lf 860229) (lf 927833887449972776) (lf 860229) (lf 860229)) (node (lf 15906676933) (lf 990896931314827284) (lf 15906676933) (lf 15906676933))) (node (node (lf 1946263557) (lf 3449251) (lf 828753594659684388) (lf 1946263557)) (node (lf 91277957943850287122169894) (lf 7084369458605781860368) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5436465169) (lf 8855301942174068244526) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991999184976) (lf 12818645040) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 29139004497941) (lf 131952334995480) (lf 882796790993518630) (lf 29139004497941)) (node (lf 93696104730989123407757334) (lf 1134999473395925016) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470319253) (lf 9150539923744552026166) (lf 134704470319253) (lf 134704470319253)) (node (lf 2039929) (lf 6272523563778688778248) (lf 2039929) (lf 2039929))) (node (node (lf 14832345229) (lf 878307492667850806) (lf 108858631045168) (lf 14832345229)) (node (lf 16980074653) (lf 981902372551442456) (lf 16980074653) (lf 16980074653)) (node (lf 68725718605909) (lf 9150566962934502342742) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658034801) (lf 6567707499954620760076) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 10000375941) (lf 3211591) (lf 936830091722522644) (lf 10000375941)) (node (lf 57727649128485) (lf 864770297587499024) (lf 57727649128485) (lf 57727649128485)) (node (lf 981897982089117834) (lf 7822284270745919422504) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121032745) (lf 122608700391460) (lf 8121032745) (lf 8121032745))) (node (node (lf 9731956875) (lf 89619861536784) (lf 101158828245028) (lf 9731956875)) (node (lf 7583703087) (lf 927820693310636048) (lf 7583703087) (lf 7583703087)) (node (lf 14027440272) (lf 1080959575597514798) (lf 14027440272) (lf 14027440272)) (node (lf 16846332147) (lf 105015709335608) (lf 16846332147) (lf 16846332147))) (node (node (lf 3691192343) (lf 1080953531236483100) (lf 1062942977795948586) (lf 3691192343)) (node (lf 31339772813353) (lf 116553870114840) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116066455) (lf 954868680561950784) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255135803) (lf 801715503818375176) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269903) (lf 102265520914490) (lf 1062970465587003440) (lf 1269903)) (node (lf 1581121) (lf 7084306414808068325404) (lf 1581121) (lf 1581121)) (node (lf 121510733455517) (lf 1004393985495842824) (lf 121510733455517) (lf 121510733455517)) (node (lf 3277077) (lf 990868890009763852) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1122313) (lf 3440987) (lf 936830091722620948) (lf 1122313)) (node (lf 1400875) (lf 702640713149677584) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 7896161319033439420456) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930637) (lf 860288695038050342) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 82209907356971112272592904) (lf 963877532305375248) (lf 882806686598234148) (lf 82209907356971112272592904)) (node (lf 1466419) (lf 9298122862643030704144) (lf 1466419) (lf 1466419)) (node (lf 133605092909203) (lf 1116998268757737524) (lf 133605092909203) (lf 133605092909203)) (node (lf 112434528969722038816768052) (lf 1098986074036666436) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3959644179) (lf 1080971124227833896) (lf 8707773023381373927466) (lf 3959644179)) (node (lf 66524816023593) (lf 102261024309272) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120967253) (lf 981901273039798348) (lf 8120967253) (lf 8120967253)) (node (lf 14020102025498824900700) (lf 7674611221371986198536) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 6509830169) (lf 1135014321366990912) (lf 7305793459875714990136) (lf 6509830169)) (node (lf 5704884293) (lf 1080949679992504348) (lf 5704884293) (lf 5704884293)) (node (lf 6510321745) (lf 1004393985764278284) (lf 6510321745) (lf 6510321745)) (node (lf 3260709) (lf 9002776796880513089548) (lf 3260709) (lf 3260709)))) (node (node (node (lf 5033517067) (lf 3285391) (lf 9002893894868871446548) (lf 5033517067)) (node (lf 7315267627) (lf 6862972500923845558288) (lf 7315267627) (lf 7315267627)) (node (lf 131405666967695) (lf 954858784151732270) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194347) (lf 1004410480452206634) (lf 16175194347) (lf 16175194347))) (node (node (lf 1204243) (lf 100066497314840) (lf 1062958370958917668) (lf 1204243)) (node (lf 64324987412517) (lf 1080949679992307736) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135158293) (lf 117654187327540) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023543) (lf 1062972121162809418) (lf 2023543) (lf 2023543))) (node (node (lf 10478164982626875817996) (lf 1080959579020197934) (lf 909828284765110320) (lf 10478164982626875817996)) (node (lf 67623924883483) (lf 6443073560) (lf 67623924883483) (lf 67623924883483)) (node (lf 104576584825607806998102042) (lf 954876377143345230) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 115457138689183988937637950) (lf 8117396129536604045320) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1368103) (lf 1117005970372755534) (lf 936856481612562500) (lf 1368103)) (node (lf 1035941177349128326) (lf 981870487116922908) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925283) (lf 105013292859412) (lf 1925283) (lf 1925283)) (node (lf 3506479) (lf 8707691942095406694412) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1597587) (lf 3522875) (lf 9002947933666353479692) (lf 1597587)) (node (lf 26940786663461) (lf 136352529055840) (lf 1062963868517335120) (lf 26940786663461)) (node (lf 663561) (lf 1080956277062271016) (lf 663561) (lf 663561)) (node (lf 7047274567) (lf 1062954525352886292) (lf 7047274567) (lf 7047274567))) (node (node (lf 702640716170477700) (lf 3375485) (lf 1062940778772611108) (lf 702640716170477700)) (node (lf 96218744414351) (lf 9150404794865009737744) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510223437) (lf 1080959575597350958) (lf 6510223437) (lf 6510223437)) (node (lf 111225898279994892218925104) (lf 134153237332016) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 83418980840614172431630340) (lf 138549404860440) (lf 1098969576328527910) (lf 83418980840614172431630340)) (node (lf 101717107859607) (lf 95662612267032) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470204565) (lf 927843784262795322) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121032761) (lf 7674476113383164837896) (lf 8121032761) (lf 8121032761))) (node (node (lf 270351) (lf 981891933365026870) (lf 111057654333488) (lf 270351)) (node (lf 138551351525532) (lf 1135024762163740696) (lf 138551351525532) (lf 138551351525532)) (node (lf 68725718605853) (lf 1117012562409160794) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657969217) (lf 666609717644263436) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1105927) (lf 3490125) (lf 1062930883167944724) (lf 1105927)) (node (lf 31339370061833) (lf 963849490866044944) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535388921925) (lf 9150449844055423057960) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742763) (lf 122609103093796) (lf 7315742763) (lf 7315742763))) (node (node (lf 11745222795) (lf 878294295977984016) (lf 114354578391076) (lf 11745222795)) (node (lf 62126769446959) (lf 1116971880478769168) (lf 62126769446959) (lf 62126769446959)) (node (lf 16107839632) (lf 9298239972726016966702) (lf 16107839632) (lf 16107839632)) (node (lf 16577880243) (lf 1004411581708681284) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429642899) (lf 92369915904040) (lf 9002812842170206535722) (lf 14429642899)) (node (lf 35737953558553) (lf 131948911951896) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108007568553853078) (lf 9150548936441364922432) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980598971) (lf 936823494652755976) (lf 16980598971) (lf 16980598971))) (node (node (lf 1564823) (lf 1116999922454822970) (lf 1099008059235991600) (lf 1564823)) (node (lf 12953526433) (lf 8855193845887406506012) (lf 12953526433) (lf 12953526433)) (node (lf 121510666338460) (lf 860288693024784392) (lf 121510666338460) (lf 121510666338460)) (node (lf 3490073) (lf 747674507178983436) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2751602697) (lf 3318163) (lf 1062930883168043028) (lf 2751602697)) (node (lf 32438747488267) (lf 756683905725431824) (lf 32438747488267) (lf 32438747488267)) (node (lf 59929625468997) (lf 9150548923247225389096) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104396091627) (lf 1004411579695415334) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 114908697059469) (lf 1080953530431176720) (lf 1062950674377408548) (lf 114908697059469)) (node (lf 92487031319405306755432466) (lf 9150666003643397701648) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8929206032956583854226) (lf 119852807847988) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905641320661) (lf 1004418178912763974) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12550643867) (lf 95668450787374) (lf 1062942977796407338) (lf 12550643867)) (node (lf 136902151184567) (lf 927847081589604376) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120868889) (lf 981902372551442508) (lf 8120868889) (lf 8120868889)) (node (lf 16980599021) (lf 882780298319101960) (lf 16980599021) (lf 16980599021))) (node (node (lf 10805813393) (lf 119859854393420) (lf 7674737348549831868472) (lf 10805813393)) (node (lf 125357547602052) (lf 954848888547278876) (lf 125357547602052) (lf 125357547602052)) (node (lf 106994141370981130044981282) (lf 860288693293219852) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211559) (lf 909804095509233676) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13624254603) (lf 3457393) (lf 8707800032884510294036) (lf 13624254603)) (node (lf 3288637453) (lf 783705506442493968) (lf 3288637453) (lf 3288637453)) (node (lf 8781650092566125297862) (lf 819750796135940142) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943823) (lf 122606955855914) (lf 16040943823) (lf 16040943823))) (node (node (lf 10134659219) (lf 105564055535640) (lf 114356189265956) (lf 10134659219)) (node (lf 64325255864341) (lf 92362466721816) (lf 64325255864341) (lf 64325255864341)) (node (lf 7852433477) (lf 131948912312372) (lf 7852433477) (lf 7852433477)) (node (lf 7986798647) (lf 1099000918584492112) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537361557) (lf 107214597963828) (lf 101162049536048) (lf 10537361557)) (node (lf 11585104751532957843482) (lf 954876376337989656) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 138003407855771) (lf 1080977167783559246) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056383) (lf 7305793433487435923464) (lf 2056383) (lf 2056383))) (node (node (lf 30239724199943) (lf 116561319559252) (lf 9002956971651933814852) (lf 30239724199943)) (node (lf 581701) (lf 1134992876326617116) (lf 581701) (lf 581701)) (node (lf 8929278100447367282850) (lf 105013292957716) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195187) (lf 7674728317161321299980) (lf 3195187) (lf 3195187)))))))
set_option maxRecDepth 524288 in
private def p33796 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcba198c3b306610e461d88390843307ac10c421583d6085210dc1eb043509be0f6826ea493020492442e783de0b9a175c1ef05d513861e984e089b70f4c26d421383d6084a1fcc3cf07f115062e985408a7f174c29f453d8ba614f2194c3b306510cb61d9832c85df07bc17742e983de0ba2176c1ef05d909c60f6827087f70f3c1fd43f7879e0fda1f9c3cf07e50fd61e783f488730f4421c443b87a210ea26fc3d309bd14e62e985388a77174c29d45898ba216222c2c5d10b09160e2e885828b0f17442c3523d87a248f297bc3cf261913661e984d8a5db07b497645fd8bfa4bda93ac5d324e94a760f7929ca4ff0ecc93f47ff80761ffa992c67d0d514c8e079804d042d1ef644b87bc8557084c10c862705554c860828130a63f07143c6531d854e030c05d80668fcb225c3f2480d912e203298dc04d038d498693082dc9117222c36b53198cfa1a92445c83311151f8e3f787e2a62f1ee444553158c561c9a989c61707c54c4632f86610bfd05a60b48132a61f1e3415281c6a61b015431683faa617030c05f8020a58312949605309858a0b1c558530789d2140c27f9070a60b0ed405d926ca60713dc8fe50e983a221b40ba87cb905e1f2a81cd03921d240cc27890ea87c300d41f045458abe155c2a28b98a60319e433b85fe912b225c44a4345868a4c04582834116014c061ac834718450d161ad834506ae2d1297fd07709d647fa901d089240613d491252f58ef21daa616cc2d25e94bf61e983cd0a4d4bee4ad891d00b6239297cc3d10ca617fa97bc5ef002a0862688c04900cd30b66888355067e30b2688cc3f0686344297acb4f162a0cf45b552f3820a137a978c00d002a019a977d03b220b012410c44d98ba2174c26c503b8c56189c3c642dd83d20b7281cd105207213b481d51058a0e13d488244dd87a61372976c653010e09ba975c78f0d9e1d4a156c3b505594ba615492e78d0a1a042ff5025a5ce4ba4800844920494ba697392e9088e4012974c44d25cf4054809845f1ff9335e22d8457088a47c2665d13725ce335c66183591995335e19f834719ad4b9e89b8b41165e0d0459952e58ef21caa7c7cf4f1ed208ac7c75201889e112c90052e38052182c1ec483390be20ca3dcc85f0f714b8630a87650dd94b7e2f585ed0e954b762f185e50e95494e3169252a5b719cc1d682c1015a0a6296cc7910e66195c2cd87550d362284451887aa5af02ec07843bb8f260e9c0ee83baa5ab19cc32c869aa5a71e541dc52d18b921e7425885d8a59f4adc3c652cd879e17542e983faa5971ac428180f90db2498416f47fd91361ff207ac6590cb635c2077c0f5035e03ba076c0bd01d94b2608784e0862b0eac18a52c78a8615345b852c580fe10da961c5d30cda00840ad81c6a58312c424c8ab6a57f208c3f7c8af0fdd4af68178223208105ce2e485d902e64aee43192b991461f0a95bc73b0e7217fa95ac1e3017603ca054d0bf2232088c7b140a5814a001c054421783d6085a957c07f0871494e0f5925287830ebc1af83c0a43348648fc92af23dd486690c844b0892407290cd21908c64042959c3af07814ac60aa8574a55f11442248ffe890717540638482a55b01fc21d52a98b92077495485d9255720ac434c86b10d14aa60ee83bca54f0eac0fc86730536069418b52a5806e499401052a38e6e05641be52a187621d1c94fc6770f190f7e01d83dea53b1b1408782eaa53702ec94cc1e301d54a5e35a85ff0e0a1bc294ac2f90a1603e40904d0986aa0d0c68452938c1207d2948c67d0d4d4a3e01b8128a51b0394050528b820600dc0c88128a5131cfc3c652878ed219a2942c5e70bc20fda941c387038d4a060c680e3013d49fe3898145065949f6007800700d149ee00d800707bd49e6361874905d949de27b80fb024149d638981450a7949ce09087b78fae21dc3db527180720f7a937c1af035a0ab43c0832ea4db19f415641338e7a1612096c133001204b2935d26b050209fc792526b9e2a0a0c7a1407180fa027a037c071000a01ba933c3d124cd49a69328128a4cf194c0438438a4cb040407f81c6a4c714dc38a52618ffa226c443525f879a185c1ef44838d0e120a920c3b5055522762ea8687090d21360f79240907b17542414839913620e241bc88110791ffe1e6925e8f571eac42647a78f4e20da3efc7df113a1ffa92fc6190a3e0f82153c3b5054d49761e683dea4b71fb444087c68fbb226c3ee525990ce1ec644087b08cdb04fc0a180208cd319b42f186688283050409e8020a4af174405e80b90042134c2c285830c9e10e292ac73d02c21612929c0550431494640a88af113d493e1d383baa49b040c17546f580c6019401046ef8dea1794377524ba4960d3419a83491859492e9258d11066e30fa925c33b06a2308a89bd13724960d4c19d8b44a49744dc688833916d544de1a6833506962d3a7e2cfd51f8a0a1489b4fd5850209fc1398fd4a1433e9c863827d214149260f5829f04d1491e88890c905063ef2922c28505023fa2921c5590aae150c5ce524182061aec175523f96f635bc2a68d62a47b05740b0843aa4770c641b45239888e15ac4ef5235a46a48de25084ab092a353a91ad2331ada12b455e5233893e128c2458ac4a463013402881c6a45f00e41f1522d806e04c2915c4e709f2420a914c1dd0771) (ReplayFast.packedGroup 6 0x132c29e40cd82a60ea40e680cf02e2033406887cd0f7a0532067c7c50f821ef43d780cf02994f2e9e5816505cd4f6e30a86eca5b71a1c96d53d9854e06f419853cba53a4f2c17453d78ca209ba9eac1a106fd4f4e08b81cb02e94f460e884a526f54f3e3998754a79b4f345fe85b31add4f362d585a717c94f2e3618584a79300cc03453c7854e09840a053c58fa201a29e1c2e126154f0616c92a28b9b04ec2e653bf82060b9a9dec1450a7d4eee97187528b9b17341d4870105b20c544098776a77302bc0568ca6a6a31e4c9a853b7855a081c107836aa76b0f4c1e88582a5b7031c156529584b24b6c94a837ea7671c0418a53b189064bb40a853af802204a29d6c6d5023a4222424c7cf10914ba69ae8176a5a31f2440e5295902e1fc23ddc14d0f7605ea433c659059a12c43c992d125d2219c3b99294a75700dc03847c38b561f0a977c20505520a9c3c092eea753081415692ef837a0cba0a8c0c725dd045608a8150a74f00e498953a580661f4401053a380664bfa9d0c1b701e54e7e01a83dca73b194c41e539b8c520fe29ccd2b902ed4cd60ee9334a72f178c2f986f090ab215443153959ec6462420d91a8a727056c0ae86f4a7230274961538f82b60574010538d90aa210a9c5cfe31fba111c7ef53898896463a9c3c70b0f194e1621393838cea11aa35fc6bf0f194e0633a8298a6ff04dc18b537da6fa11842279186a6fb462c225919ca6f716ac3c985d8a6f3054c39a837ea6ef192413553758c320f8a7e7c27f1f9d4dce4448824a5d31e7497492d0a6e300e41ee536f854e0ab4340826e906b1f6c41a536d8e6e109c2ba536b816a11b29b4c7490b1105460a881748edf074425882cd01224b443b7886703461ec406c53678b12161c26585c68d3b02bc236840f0d394d967d98fcf04e63f829b1c03701414d0e927934301b10b963a1816305ca0e429a3c673057e4d1c994869aa6c30fdc29c8146a6bf214c3e0535d8f9622aa9adc0bd01e54d661428fcea6af116c14553558092085a9a9c7930b4e19749a8d2e90bb14d3e0cd837ea69b185c1ed534b82c2161a9a4c62d07f14ce63b2852a8edf074499c469f82d61d242c346998d3e1dbc34c5347839e4d163cf924ea6871ecc41553418ba6132c92a533f8176490299ec7a1249d4cee374876aa6734b4495d81768fef21a43fb53378176340299ac7a1249e4aae95585d8a667054c0bb5331a316115c7f1532f80fe029a996c4551fb94cae95d85d8a65320b4442530f8132196c14747bba5721eea984c66b26314bfe3e8806a9a0319f49204b419a022d02977c68724810a6e33a829a9a03158c68052e98eaa4b8e4448862a5ab02440528fa6a5a708c486252cb83c24aca3e8c045008e071a3d6c7ad0fa106a60d488708f6b036434d87b511094ac63f4828ea55319ec24252a7801e019a94fc67b0d514a5643f869aa52719f41545281821e49be36282eca4af02dc92b5229876a4c3a155c1eb055548061da92e8985b07ac97748b583d24b2a0b9c1d102e522ce15d92a691634c1c97f48af8f224b52456c3a72551228e161930891431144900489b88c64b8a44bc73b253d0d161a28c2c911f0e9c96948818b964ac2435c1b124dd217e0f2929290b700c4940402d805a4a521dec3a707790a661d682988bb317242ec431787560c5a101c1e704050a6e1d6829a852b0eb414a431387560c4a188c3ab06210dee1d4837a853b0eb414e4297875a0a5a0fac1e503e90b7e0f482de905f0e9c91443b9874e0ee21ecc3c507b1131e1e584c687df0f1c1f745718b9615c22bac5cb0ae911ae2e7846a8f9f20bc3e7482d905e20b240fc82f103d204e41788128f6b20bc3da41a990d606a23e4c86b0f9120fe435883e908f21ac423482190d6216a3d9c86b0f651efe43587be8007208400147db90421f6a3d6c85f0f59213e42f884e90ff220443f4845910221123fac8810fe91fb644087ec900f225c40348899146228242ac8a310a920ee451883a902f228c40b4805914620123f4c8a30fd121be457886e8f5f22bc3d74853915e214a420c8af108120564578814901322bc404487790ee22223fdc88f0ff5177e44d85de8f47226c3d1484b9136212a3bbc8b50eed21ce458877690e322cc3bb486f915a1dda2efc86f0bbd1f4e43985de8fa321c42ef41a98fa206a23e7c7d303511f363e781a88f5f1f340d440038f5e000a3d6c7ad00051ea63d480028f4b1e9400147a38f46000a3e1c1d10b92176443188a30f86054c0ba88a10e6a1d4c43088af102a0be41be53278076146c1f1437987520de21bec3a906f90dfe1d4837e8aef172c2bb45738b9615ca236c5cf08d910ae1e4842a89930f2c264522b8a0248aa989c3cd262505a62e8816887c30f341f041338ba204ca882c1eb220948be1e6922ea5f307b497c52f387a64bca968c1db25a14c360f192d6a58b0f4496252c98d8a4b22956c3d125594a160259284a4f307bc93c52a387524a8a957c3d1255d0f7e1e683dea4e30f34938526d876a49b292ac5b924a90aa61da82a8855f0ed415744878baa121a134c1ed04d109b60f6826c84d707b413545818ba216021eec3cd07b90f8e1e683e287b70f341ed443d87a210f221bc3d1086d10d61e88434a49b07bc92644818baa120223fc5d508fd12162ea848486570ecc195432f8766)) (q (ReplayFast.packedGroup 6 0x52f610f82211d1152ae1d883b529553b0638d86d68c7f105c16b83b1076618fc9df8ecf0602381a31fc2ef1d8e0f2c6f08c710c42089416b81e707620ecc1da82e7277e0ba476780f7002e381c35685f3005613dc138885f1cea1f5442585df099218fc32085691da6525c76054bb85263a2a215c56b085552e6140827b1cdd52de0a5811ea96b0ad41648c969c0b0bf41808e04a967064405354b187660ebc66554998bd619aa75ec3b107660ed46d5c26b293209a2638cdab1d7a31c23e6c80d0f9952be2f5866282570654095546fa8de304aa4dc7270e362d02755c6631d4f17cc3764e3987620ebca568e39295e51a476b4e39a9363a9c71c8e4a9d4f0ec41d78ea728d23aaa774c005002204ba755d49b1dd210047874ea7a95a526c17b8ea708023aaa735c3b3075e39aaa57ce3505ee3a92a56c3b107660ed4a54c2e905ce17b4a3ec01104353b3e1d883b31dae51f47524ebd9d7a52a476754ab80fa09c2a54d49b1dc70ffc7714ebda936105c2058ebc9c73100471c4dc38ca6021c1384dab98e236ac1da83b30bc2086c024949b1b8610342118ee29b87370c2058dca821b528c6b0810d16e5529e2b28d60a94b1e8c3ea81f4a94714b491f854b0aa62ddaa50c5eb0871527e10d949d800a49726d5cc711b56497273cc5651b2939a61d883b328f9379630282f91bc937be5d18ad58a9a367a569c5530aca2b4a3d3cad5148e153456d47a58f4e1e926dcc3b107660ba26d9c0f905ea39a26d5d49b07620ecc1da8005000e00d401c821b0bd609c46d58db31cf209e471c4db387620ed4138840d1b6609e46dc4de58d62523a6d5cdef1bca103c6d5549b87660ed475dc62d00aa086a75bceb70e3e1c747874eb79d6e1c6475d54998bd6003c10d54978c8e4ab2a4ac069001e0282a49c04b07f152463b481970741523e38c85030dad523630c8519245d0bbe1d883b3021e1b14177548b8c8e198aa44cd4b068e343aa43c4b301e552161d883b528f1520e1d883b526ed52060c8839aa8ff0ec41d7839ca8fb1aec1744e2787620ebc1cd4c7198e2389a733c017025d396e1d983af06d131c67338c71082e396aa3dc7251ca31c645a04c7198e23944128547980fa09a2728c0351ca24972734c11f0f6e217a728ce510c2e0a047344e578d6603f42634e53820a04ba6fdcb3d167616445a14c719cae394c6fd8c70a8cf21dc3eb4e579c4e0ecc1d7946718e30ecc72b83af1986304c1da8c70a8ef1d340b7839e9cd751ac1b34c719cd631c2a3ac03524b9395e1d983af06ca395aa39c61907c151c635886d6a8d31d941ce4e57a8d20ebc72b946fa8de0cf41a18b32a8df2bfc19f8c14a8db0ecc1d78364a8d71e1439254699c4e37ec72983b3075e519e17883651cad39ae15c8e509bf70ec41d982e9277e1aec6fd8e6b0602389aa32c3b3076a518e0248212a55312cc954546187521cd4437545f9012208a9a1c79f03b20b4c9a144d78bda0fdc26b545d83da07ac15444d789ae150235fc6c30d7d516e37d82d906760c4aa2cc7350ea9515e30c9270a8ab1b8437492e6a8a719243315383816a4e0aa28c7810d49513e43488210bb2066c2ba53bb8b221ccc3c981d127764deaa26c16b0e921612a25c6e50e51512605b80b90041511e3888330a88b1e4c2c885d8a887163c213848d242d51060f1943f86c64acaa1ec39326dd50ee12c9378a873203440c4873902e21caa1bc239218950d69718756a86750cca1a90dd046a45faa1ac243047a42daa19cf5d1ef208dc79c52a580fa07b4952543180fa029aa17c59f0b32364a5f5c4ab09262faa9efc1d127bd50b61a381370df60c5aa15d42b050a0a0c862542b9fca0a047dc5429a8523f6c1408faaa8530a1414190b6a84f3fdc13f90de9b4f44348dd827f205103d607a8da70cba35b2a12c50f0b1136162a9855f1b09508ea0f8ba92843153c5cc541f8aa2159c6cd541d8ac215545c9541b8ac6158457c54198cb24d42a07c563281d505e2a48b0ca82b19643ab5413828a150257dc59115f550463999350a81f1584a06c549173947c681288a123e2118c90d410d8aca48fa084c10d0212071aa05c73526a550262d385a90b1e2fe2a03c03500d94ffe9ff865b175d5016141910aa807132c29c5401890e12d29ffc65d0cb22de29fec5a70b5216845f953fb81322b929fcc005001e029a9fbc1d50f2a0d2c1dc53f5a7ea2b6c2468ac8a7eb129c2488d80a7e70ec40af81c6a73b1e7432c87330b221d5295fc26d0cfe4e726c1cd831b49348695f8d20a7d31a1c06384849a4334849f453f184f238ba9d9c13b27654fbe0c59264a7d70dfc40b8824a7d335cc2558d6ea6af01f499e52bf9a424afa99ec64904d90a2e339825905161f9c3f687ef10520a640cf9344a57f127c2508da49a43122494f93e90732077c244932527d6195432f93ed072e348495f849f1a8e32e46c082b304b202d49c087690fe244cc3f49356a57f35bc6a98ca11a5a077433a80b504b20acc99e92bf05314fb6136808100fa03c29f5c4890d55348669284931a414fa69f48adb094635ba9f4c49f095a2afa9f3d3e51b4a12846b753e58956360e6b9848d1b054f8e35d86f0a7c30b140488fa6a52b1cdc94a53df82a61cdc2c9837f25a205da92cc093039a129c9bd925901b14f76061820f05590346018809e819f) (q (ReplayFast.packedGroup 6 0x39fa9c0cb971c9a3ae40e085d30f06175417d82f11c3a3ab4096884d0a2e0cbc97b8f051daf14bc7724d95816a4e026bdc5d30ba236542ea8d7b1ac24b1476b4d658ba617446af85911ac94df617e8e4ca693174c5c54f279e4e3cae0e281b30c2e51d493880ea9e4f1e1c3524f038ba217549628e811be2118c7864ef58e6e21cc9e04b978baa174c5c085d1172e2dcc7818ef5084e37c47868ef304fa499c73f4ef58baa174c5c085d1172e3a0477a4f038baa174c5c085d1172e4b1477acb731daf109c7794ecf80fa3b2e3248669072a09ba763c1dd0f421ccc2c8888f1d6b4dcc3a94eb18ba6153c2b08567173136b66d68df09d5f04142704ea58aa633da26dc5d30ba2136a26cc6b909b1136e08284da9d470f4c9644de7860207d26ebcde725ee375a740c5d10baa39c632384349c8717443b485bc9c7b012c1fa4dad8ba617542008de708360fd40258dac9c471e4c3ab4bf397e616445f64e1fa6fa4e2a70dcf9520aa112c8294e1783d6093a57dc05526912bce5798afb15e9383628983e095a72b4c3d34e0786e209ba701c7b9109e531408f4dfd8086080a215c075089e10aa6fbcdf705ee0be47934df79e560c0479b4df5909e20026e9c4c10b16374a6eec73d0b01374e2c0856b089e355a6e8c56b1aad36fe324866a9b7319243334d078c8e10e23fdc26d0bd6085a3f0c65308751ede0b085888eff0e5c17646db8fae21dca47463f863208621e2c40f1f5d0c2e18c82ea85b71c4ca09425f8bc6178423783f7001e10e2100c7fb0fc107fe00b80a683fb159c5fe41238ac22d0203bc1fd00ee32a431f81ff0246138c683830b0fae21dc3ec87b90c2600bc1d883b3075e380c1cd839d02de1d3409080f91d623a8c66587170db5048e309802f07620ebc1009485024651a41e241238c2600bc271830b0fb220cc1ec81231bee385c16d84471ba63832091c02f06161f643dc83b1075e097c751877f09c6052c091430b8c2600bca5f8c7084bf03e401784e318e21f643dc8121023e1edc185825e8f6f05bc20c84111b7e3b1c75a425f8766158c663420189c631c46ee8dd11bbe03e417a822103ea36e43ec41ff995207f4309802f00ee138c31f8dfd1bba374407c82f503fe37d410087b704bd07fe35882f501f231c4a4a81fe9bfb32a403b8dfd1c8e14ac1d883af2921380e20b8e1a9bfb37f4a428e3d1d0137f6a4294b89a0f390c70183011d610f161e28e1f05ea3aba1e2c3c504f637f21e2c2f504f639c216dce1708be387a12fc3b107660ebc0fa821d073a1b941b3420189c60ec41d983af024205bc10041fd80ee138c654863f1d4a378470394851cea07f413d8ed284030e7c372836883fb03e417a8c711c8e3b5c35894cb03fd01de65480771bc218fc7528e0705ea0ed40fe8c77290a39d4a5d8c7083ff00ac3088d0703e907f6703850309fa3b5c6fb8eca80ef32a431f80771ba2140431f8ddd03fe376407c82f50c2600bc1e28c7107620ecc1da8cc5199a31dc16d81f903ea1f543ed820083f7079c0fd81fd0f5907fe07c82f50a0231c41d883b3076a331466681ff18ed01de03b84f900ee140470b8df709fe388a03bd48500ee37f4a428e7105ea097a683c3b1075e1f643eb87b910ee0484a3b86d884bf0ed41d78cd118ee0acc737407784be01dc7018eb106023a1c63883b5052631da12fc07704be390c683807704e63a7a683c0f90c2600bc1e28c7103ce0ec41da86b11d9e07d468381fb03fa07e4642825b04ba1eb2767c6b101f21f643eb87b910ee047c2b386d684bf09cc6ff41ff84be07fa721c2f705ea388a03bc3b1075e390c03b827b073a1d9470f407780ee31c41da827b1d9e0bd407c8d0718ee07fe309802f078a079c0fc81ff2949341e1d883b3076a341c12c8c7c9d9f0ec41d794691d5d390e7218e4704f63bd2763c0e51cd1391e1d883af28d1390e13d8dd31c7b09cc74d4e118062029a6e9c7651ba537b607e8dec9bef0ec41d781970ece0e7a6f6c6b309911f4e30a86f2840331c40f383b1076a08040ff87d30f4618ec03982709ba71854691c6470cd532a671a84171c951dfe0b7839a8c7f18fc6e982ef07620ecc1da83af05ce4efc17480170be61aec1388e2b073a390c71a8df709ea1dfc1d8878b076a0ebc1cd819724aa391c294876b292e38f42b58d2304b232a26dcc7b9296d18fe16b863f0c261844767463f8c7e36e47818ec7298218fc6dc8dd105de37b40178e1118e2525610f8dda9d0b003c0514e6980625252709c0091c0b005c0504db987620ecc1738daf8012005c051463f9d8e00bca6082ef18e218fc19982211b5e384c7348e231c0a13cc35781f50fae21dca584daf98e218fc1108ec7005e0bec0fa87d710ee36bca618db90be61aeca558e9f04e63a12a61c50b1b721ab4a58c6d70e2e52c2787c7690cd536be638802f04420bec0fa87d90f720bbc6f680fb09ea52da31fcec7005e530431f82ef298636bc6f68dd11c223c0e7348df49b5f36bc01782ef1cd23c0c7878e11860253240fa4daf883236bc07284111c21530e638821f043a0ecc1d783651d113b1ea6082ef05ae31c47638e070056531ca6194c903ea532e10f8e8aa9931abc27b80fb0faa1f643eb884b0f7221dc263811f0aa61b5aa63c3011d9d53162a984c6a9870b5c76754c187620ecc9df54bf83ea) (ReplayFast.packedGroup 6 0x4bdc76d4849909211aa418c5d30baa188430f8e5d25ee3afa2b7c429007e2b542e987830baa1c946f88ec31db21c642b7856b1d92102c2618ebf0bda0fca2b7c5d30ba237bc6cb456d8ade15b40d447a38a4204ba3bec033049a18f6024806c898b174c2ea8e6d25ee3baa261c5d30ba23aba214cad5084610a2215c5d30ba217546cb8d7d084e358a214cdc91e4e102c77043ed80764c4a03ac5d30baa188430f8e6525ee3b8201fcad508562bcc3ff8dcd0c7a3b34225802915aa181c26c8f0100ea0f242e985d10baa1df46aa8d571a9a27641ec84c3098a10a441887a30bbe00fc1f68e448efb13642738f008c7b37343be8df90c0e374c27c844f09b218f45988f069ba713b46e94df9889e13643be85d11d9215ac6e98d670b4635ac3b28ed5050a38da6e6c4d91dde3bc4761846109da373477b8b318ba2355c6ac85910eca3572579c4d9011606cc0dd85d11c32383c0cc8e150ad62bcc2728bec95e7383c70c84d91c2a15ac227877d1ba617442d28d66885710ac6fc827f1c0120e61428df88c7b119401483d9106220e431e442b95aa147c5798b31085638fa722c61d259a3b8271fc2791c9110ae56a84e30a3e145c5798b31085609e471f442b885609e471b442b8c82113c303802907b220c441c842b1c8a09cc74a4e798d76387608182ec9663105c73b4af38a2e147c2e985d115e637c47648ec31d9a15ac4508b309be3105c56a4dcd850a38fa31ec63d08560a147224b319abe359c2a68b7495e718543b28dbe95d317442ea92c495ab2cc45798ad515d2147c70e81491b9a362630c94749b0b36142e98d890a9a36426c2c5d30aca3612579cad515e63b446f887ff1c3937c656a8af31da21864574814907c237322dec7670b7935ee357931724ed2b5656a8b3195e63b4256ace790ba2175456a8efb166237c49628ef31af63c342268f0b24de4df46e68ead81ca12da6bdc5d51cf217445988df1258a3bcc30b93a728ea37349c0937d1e152cc65748b311de611442278f0d1e163c0c30b8e1d28ea05246e64b318ba217547568e81086a3c342f1846528ea3c2c9be8dcc95ab39e456a8df1088a11745984ad59cf22ba42e987830ba217549628ef3088611047868f0b274e14349be872515aa3c146e684271e4e3b942978d7b0f5715946be47a98f561ea29c0cae915aa05242b58e1d1d723c129becae90a36052470e4e79a6e62ba42e98e78a6e7174c3c18725247d2cc65988ef29cf3154ca534ad595d2174c3c185d10e4a39e456a8d969cf3174c2e885531cf14c9e02592cca4df17440cb85be8e9f15ac3a78d6a9e4f174c2ea8e3c95e72bcc1ff8ee49e231784a4c4bd199c22f442c98cde9e07185c9934ed788960f6275cc51509b53ac62f984e09d331d343764e4d8a3616fa5cbc5d10baa021c329843c8b831d9c2e04b3b8d760bb2598ce811e192bce2e985d508320fd40258dcc95d32e5c574854916ed2ba62e88ae915e61d342e185bd16623a047798b3b0a323b442258eb096772e5c3c185d516752cc6579865d1e192bce2ea8b311e1a393477d8af31d323b4425a8f27096d2bce5748b7d172e1d9c5794eb1832e37c2756c5d10baa10dc21a80070bc60f8a74ccf0308923bca726c78709121a8c7268e7f16ee123c5d34e7f891a12645bc4e4d8baa2e0c6f6cb6f094a2e12598c5d10baa3a047798b31174a2e242138b7c96633a047798ae90ec62e5c3c185d516622cee3928b3b084e2e0c2a58b86967717445d08b970f061c949c04b31972e2bce3c1872529452ba678585d115d22bcc59d8b311c9a37b474c4dfba6e61d426f6c27f04e637c473f81910702387417a8eac96773a646f68f0d167639fc1398e4c9bdb0a047264b3b8c9209bc03e8df104fe3932598c5d11bf52ba67268b311c3a3c2c5cb81b3037617442ea8ae903324efc17a8ead1d463c1459d854b174215ac9628ef296773c2c5988e1d16764efc17a8ead1d463c142788ae9072e1aec1748eb91bda52541b08b929bdb2cc470e8b3b277e0bd47568ea31e0a37b45cb4b3b966238747858f1106024e2a574cb311c3a3c2c2e88eb11e220c0459e8b3b0b262ba2758cb311c3a3c2c5cb93bf05ea3ab47518f0509e23ac46f6cded1dad3ac62e894129bdb3c2c5988e1d277e0bd47568ea31e0a17443728ded1de615ac7588ba29d47174c2e88ea29bdb174c2e885d507e60fd42f5800f08792cc67858b970ba21754598812d09c6393493787650a2e147c7868f051da21834297845f005e0f64772883126fa212c00b801102064b3475685eb1bda10f42b58ef2a4df2cc47268f0b0efa1744788876b24de37c401b949702523bcc08281031e0a3ab42b582f7167549bea488e4c966339349378ead032237c41cc83971d720ccc59882f728ee3c42598c5d1167a2cec5988b3302b21cdc3d081dd04f24fac1dc5477832237c43b282851e1949be1cb810305da49bc2f69476a92b07c45855477a8ee2e5aa48c27f1d3151de78285d30baa14bc1f98ee4a703152c5d1537d8baa174c094800507e94c5e98b86d89d734e047888eb91e164df49c5546997562cf43678ba8a7034e049df4af395e651a45d085ab174951a62c9859f1755504e5c68b8f0b262bba9dfcf0b2717174459e8b3b0b1e2cd29c0ceb92702393417d82f11c3a3ab40c886bb020637c4176838104f2)))) (q (q (ReplayFast.packedGroup 6 0x1ac49308de48297123c62840018002052a03ac619245d00067938e3b00023b7403a80e51bae09fc74740759e4e000476e85d5096d00067938e8f0d2a12243c386a91cbe000403a85eb0ba238ec11b82dd007e2bcc6eb84db0b8210f47148ee11db615ac6318cfb041a09344268e1905e218fa16ecf271cbe38ec24487870d523a3c02480750bda1e2c0e282dd05ea0bec31f8e1906320934174838105550b7634a85d519d207062498cfe823f06449b1400180ea17bc262811f1e4e000208fc5d30ba21abc3588e29259218fa000ce3b03ca397c02484c50c0a01d42f885ef0bda17ac00081c105ba00fc5798dd70066130c08f843d1c523b6c1e585df0c8239ec03e802101ee040c1e4863e85bb38ec26283010056181474782370db607d20e0c605110e0704180948e8383221c3ea8e5f0c0a01d42f685e115e61774019811f03ea00bc75f877d1c321c6c36b84e307c5047e17b82fd0c7e386418c924c80eb4c9c71d81c10c7e047c70c93271cbe0b7403a82fd15e6131421584171d7d0b760e0863f023e3864993878305ba3afc2eb8af30856526c262442b8f06186428f872b27c50b760e0863f023e386411d86091d4638a41e59327005e07d43ec88330bb6375c21584f505ba226c76d8e811dcd176e0178609264e17442ea85db258a3b6c21f8ead1db9176e0e0863f1d4638a427383d88baf070431f8ea31c52047c70c802b047618240fa87d90f7203ec27594b689b313dc36b42dd89ea3b5a0e0d3271cbe01240008787038a07043c182d705ba386419682190436087471d8e8f2482182417885db098a175c07c802b03ea1f543ec87b909b238a435983c904fe375a1e4cb971db60f2403e861e89b3136427194b68c3f1ff40f485df05be18ec70345d7972e3b6c2e985d1007e2bcc6eb84db00fa38a42e081911dc203442b580e519f2175c67a45db9c321e0c364949a85bb4c9c72f8e151c76176c72f824d0092174c2e8860905ea00ac747823703ea1f543fe82dd0d5a1acc71484e1001201b230ecc650926314a2eec2371d1d176e72f877d15e5000630e86210c3e108c6db93271cbe000457985db0c7e20043be8e188bb71874310861f084636dc993800115e6047c70c85db0bba131428f8e3e823f4c9c08f40018c42187c2118db70002187472f883900eb0bd417d863f00ea3862400c00105e220e231fc5d30baa38b22eec0010c3e188401f8af31bae20e41788e091d51176e00082fd1071132611e81f485bb0c2418c8ea901f20b720a4d46703e9047e72f8075849a012431f40018c42187c0008e210989000630f8621000238a426c85131c7d000603a80010c3e18842ee861d0ba638fc08f883902922bcc28f84c799de153467541499c022d0407d802b029236dc7938e5f1c2a0c2418c835f1d520b7440087b9109e0484263816f0a9a33bc37283a4823f38fc03a811f0c42187c0a5c4231b6d047e000861f0c42177430e8f271cbe385412680490c7e0c24754883901fa0b7440087b91bde00ac08f40758c3e18842718075098a13640a58e2909ce20c203ac61f0c4213a427d85031c5201d45988af28297138c30f862109b238a427584e5007e01d4a468dd68003187c310814b007e375c7218e290002139427384e900ea20c4a4684c48003188430f8e431c5238640a5883904762bcc01f8dd70e3e1e0c39585db0bba174420b883115d227646b484c51c4a221c446884b0fb607d400084c90ad601d40c98e4c9ad3147c6b44e4382962bcc75c8e3f882e20c2716cea925ee39520a5c61f0c4238640a587830e561c7c5d485d3281938a62e985d51cc64bdc76f4e258bb617747604dc58ba617541f94db78ba617546e292f71b6d3886364878328f538662e985d51d664bdc72c4dd78ba617546eb4e15849a4412707c5f30bca19aa41cc5d30baa20e2705c07d04d9382608181912459175e29785d71db9374627684471ba138062e98df99bf23a9459e4df98a96159459c44db8a2e136a6d6cdad1bc537be3ff8af29ba70c641744dcd8c2e49c221ec5d10baa01fc21e4da385d60e426b1c58f1b4500fe01f8e811ac52bce5798ad49ac7358c215803f172e09f47164d638856393a6afc017025110ae01f8b9708560a1413c8e8288573a0401fcd6304fe00fc2158d631abe0a1474e4d5f9e062b5413f8d5e9b93040c0944d85896a3b126b4cd851725358e6b18d691c9d36c63b485c29b2f12d47764d7d81fa0b7a6b4c03f08562b5420b8f031c6d358e6b1842b007e17440ca85be9ac72b5401f842b0a360a0c6afc4171d1935367938e3a808318840208231040517060ca85d10a3a17025f2c64904dd2cc628884da9073188430f8e2925ee38ea215c03f1c1e20e42158e0908022b52215cad50f0616f47128b3108a2388472187250e321434215852f1c2916f62e885190b792cc656a85d30f0638943928719247d20e67058b311c1220e471086170ba61754a4e83f49663382c56a85d30baa106c1fa804b1b6115be3b386f2807f022c0d981bb007e15bc70c8e0f0332113c7128ad50f061c9438c8b3117ca164c6b74af38846102c6d88f271c1515be01f842915e615bc2279372966317446b4456f885200fc2b78af3089e3ae456a87190ba23c242b58d670ba617442a58d5e95e72b54211840b1b8e3c9c76d49d98ba61754310861f1cc2) (ReplayFast.packedGroup 6 0x1784a3282c7056e0b342f18a5d28be48bc87d869104ee1964a1590af14e20e542f8545f8bc23964909945ea8cb0b1c15b82cd0596298c53c825124260a84a2fd0fb0d2250de13b90aea85f440455e82830be23eca784c0bf1e1137be6f780d51c1650867a1941d84ee3cca7d2c28304ee3e92a0acdf71e8943ce8808abd05060a847058fb2a103178479f90ff157a103c72c922f21e52b1e3cd81d521012af688082772155125e24b8ac709162af224bc2c9092e34c2a09c68704a2081c1508ab721f609dc85790ab08423ccaa08d06906d24efc1ce540d974e155c5c853eb9dce2a029f1c567197941a60db9069054d4f460b5816107452a069e88a6d05622a029e8c2b5058a30329e3ca45056a2ca263dca95056a31ea9e1c38305d94efe9df81bd278d4efe3c487870f02071c9e18330a77b0b2454a53b78ac22eb29d6c56328394eae6a282b3196d4e2e40387c4a70b33541598c7aa70333fc2b18b3e956352d455882b315014df656c856115bd325e16182b1192d3b0676088a314d94dee2658520a6e715945a051f98d2247e283fc565192941f683f907ca6db158c65c5363a5523bca9a3c6db1b214c9e2b38b40a45f1a1c91752f78ace2c7283fc6950d26422a83ed07f0d2241f2966c1df096a03ca964c4b910614aa634384b4a5133bac03752778f021caa939c007001e01b2937c049008e0cc2930c21b000a014490687b8a4af0e0409e82eca4ab443487b840121dd490e1c085f0a47f060c04f4e05806e3812779c5e30bc23bca919c005241948be55b83f3001e030c4ec936f070e0a9a8e7c06d0f121e1c00787d1239e3ae2910c31f043143ae910869321d54886886869522013cf69108f3b07fe3cf2910c40d244148b61c0833106c9488620c90e2a4371e043928368a42711cc02a83f6a41b01ec0c180a6a3a7106487651cf870e4dba772c0391dc943ee8868f811e8543ae34890fea10350b4a2f83b8a0f70ffc87a506da1be1a4486e5069870e02149b74f87870e09ba7c0c40f21ed3c363c4878705d60ba41c18107038d3c2e0ca812c9e1301f41534f07832e14aa782c39505d93c060f080a49d9b3b3477dc1bd01d53bce95a80f31de302f43444eef81aa104c7c24ee58ef608141508e7b0ed6065c1cd8ee5014d3bae0f192b29dcf1a1c25d4ee5802e01ec6d14e7b85421dec3c38781073a0e940af818d1cf648a2770c5e31d7217c403e8393014d38160c88e05025139ee73d83909dbf065c0524edd8212138276cc59b1daf109c90d4ed18f021c92766c5e30bc21e2474180eb0f7202ec3444ec99d9243ac22690e49d93112422f90fa9d830b241628c3c9d7302ec1534eb38542093a757ceaf069a0d2c5d64eaf96820d6459f4ead8c622d02754cd4b056632f2752c2cb056e3262751cc6b059630fa74ec2a10d113a5605d81df01e53a3e03e80a29d0706ac0db80ea9cf7041c1754e6d8062028a732cc4b0cba31b2731c04b07ed398623992849cb3178c2f08e589cbf02ec72ec1df01d5396615082171cab003c1364e4f854209aa257c1b724ad036e25780da9c9b1dec3544e4981864eda722c591282136ce0158db29b4f50ac6d34e438f225052145c2bf051538fe3cf9346985b16c49d648b5a8ca30b2356c2f9116915162a286ac8bbb164c2ee44c98c12132216ec2f905b938ee1d892889c5b164ca174e29816a4e12712c15926d922be15b88ae9c1b18647064e2183a24dea417c7a1105d386605e92a89c13174492a4e07a2b20a4c8934e01835606dc0784def81a6035478a494785660ac44a34dd7873a36de1d2815f0721366e005800d2601364e01c932e89b713dc26d4d7ba86608cc1208f409af315e421d4d69a6de09a2098d2650261353e38993bc99d716dc6754cfb8df60c5267ac07d00f24902675c4cb179d2fce3ce8657286a4f425e7c1610b092e5e3c0877b0d8e4c02598c05307e92ba60da81ad0331135e008813f09ad2ade31283f693b31e243c085d3028614fc487c04f038d12b691984ad1576125c6a744ad895a124c55b44a3894612b4255849f1579128e2518ad909422aea251c4af094635b2486c23f048a50da456c8ad1b2615745d548ad8aaa158c5ca4839825e0662419c1df0172071a418c8ad106220e42078832906322b44188f81080e3e0a456c90d107222b4419490d90623dfa456c8390842479a419c83323ed20e620a88389137100420990f2910f221c20083fd2441221e90984132419213e42782f50602473a427d08105ee41a2426c84d05ee0bd483d484da0ce0c048e5484b9096474c180906c90970bdc17a908c9073106c20192089067108420491e8906320c47c684011f0d20c620983fd1f112006a5e8c708ffb1afc17647b98baa02f40e3478b921a243c2ff46db8e2e507ca1046d78dae1b6c668811716c11b6e08e811916651b5e5758bcf02362f6a359c1d303ae2b6a356d2431752490c2a38d9a8d3b0b6418340db8ce202bc41588290f66211c43f869d01b5190635482510cf2086a31fc67f0bfd18ee3d088ac8c3f19643c8869a8c0b02bc24e867108d917c603e826e8bbf1dec3b545dd82aa176e0e881768baf16ec0cc44db80560c046bd44c583224eaa261c04900d110f6015927303e910ae5f98bee87970e0419643c99af2363c24d8ace8003102c00042f18c3214641f142dd81f2)) (q (ReplayFast.packedGroup 6 0x369c1508e4f04360e0493f83f9092d3ace87980d104823e947598ab0a1ef158c6a34ef18bc6178496b8ef0a1e7010494480e50482018c06885e30bc2093c87990f71c1652e287bc24f0d0e0a841fb9437080e43da944d3c5008141b616582cd15593eee16582cd15653b0613b90a49d47058c37a4cbd832e0e92120c04101a232f49448c9711461e047d28da7297639641208ec11cc252c430c8727248e1c6c7514ec1817643ac078886b20d932f602080d1006232f44518c9701ba038ca464cbd80624acc77592a710b5089e1208227213901060688fbb04aa010243accbd056a2b7a31cc63910ea28c419d8a3290eb0d1c1a98a868c732a7c5a08339148d01069548eeb15020a449358fa51b4e52ec11f8e59285e010431087dd10ea18e4760871b248e1864a4894a500ba2c4aa48c69129213b0653782cd18d518e695981e11dd618043c087170e4e1b9c31c812d1d8152965368adf06b62912954c25525525292a5dd42921bd4aa69548c96a94b03bc4518ab104a60a847d24fbb81a23eec780d2b31dd63c02a4aca4d145e045c5395465a8ca2d046648347167d5196a32835306762d32a32cd1d06722eb292bca6d14ce48be24c8a6a985730ac60f833916253eee06882551f752ac655882cb059a0adc53c50db986a126461d508180a20862836cb13187a0cfc6154fbb81a241b44518c9724ee179c2f18fbb00720d14a5280e728ca5252836cc970d0e228c2f0906d1e7243748408421081e436c86c80e7245d3eee64b88a30bca1e047dd8345294a5194197832b24ae3ae2a52c8a3192e02ec34390eb01e64204435549ba21a52447a14fbba1ae3ce420d90dc9d473a8c16182c71a953e967d28fba9a230efc3c487871a22019c83487d0a92b41a475c93bf0be1080610082d4a1fb178c2f0930d1de33bc407844978816526a068c49701a243f473094a4a1fb0344a4a50f5a756127c770cd2b0566327a068d0f5092e0344032824d0bc6039487e8ee1297552f617c902ca1fb125c06880e521d6037407190f500ca018c12685e321fa52ee7058abd29731074a1b50fd8bce17843c4878720d23ae491781c700fa4a943368021021243f492ad40f283e2e9a87ec7810e4a1b9c30c86e324aa0e9445681970cba43f281ad0f9206a0be486740d1892e52e406850f7a15209dc87b54b99cc252e265fccbf056a2b82a5cd3c5294948fe03d923e81a3125c06890f4a9334a0419840d1849a178c2f0949901a24f146d384070826526c0258069006a52dea5590eea94f00d403453c5a4fa00c491f93c4a93343ac55886872932369ca0984071cc6526aa4cd069278b49f43c487870062216c9e250f5892e43d4a539498a96b0adc1638631181d52c6a4d8da708024954a55c2831f59529e73080e5294b526c2058da6a9472c4c6368e6518ca318ca4ec1d71c89526e7d7828321ed526687a8ee7150150be84f82831f45316e5898c5b0ab23192760c2cd058e51ec52f8a2d022e292a540ca81059a0adc1638a5c91473b0445182cb059a298a87ac497285e43d42f185e129321a241df80bd01e200c43c4878700da48343e85499a61a00c4a4bc0bb077e523287ad42f092e325c05d86870bc652540718031239e01248798ab7083a101487a54959b4e1074a09548d8c7a473aa17c49721d6178c7608a810d0e48d4068cabd285e504c03e839301a1504e88082831f65107e9f5841f08223cea9f5d0e708323cfa64bcc9705960adc1638c04a67735142b18b689bdf31942b18b12892f125c6f782510bc617849f59213267650ac705910aa6771784128933b27d53b96772861aa7d709442f180ef21e6504c705841f284149869308ecca677484c150942aa45b05ac1c850fb807248326f7c4970bc617846f790fb0d12325c1df8ecd27d63bca87ed0391ab521a63bd8c3d18ca312c41787a103ba20ac43485d90b1616842d38c5b267631b287dcdef092e178c2f090fd077e4a6c87d94951cb217c403e922f07264df479e50fd8bc6125c05d8def0d0e420475c90fd20d2179c3c487870f02523430c8725245a3b340e3807d007205041b6522d81ce442e6d3842324d543f63c080ef01e617c40d6922c9d933b2487e90ef088e442aa4ad421048650dea1b910ca1f73bcc76685e30bc2519475c922f0be243ec1ca8e64992f325c61e82b3181951de02a8216a8bf3cc41158f40a103178472c945f0bc643cc30e82c31a6334c42498d449bdf125c87585e30bc242041df8ecd1bde51da910c0512441524620d90eea91b178430d8f3d245e077c1b786e3074951de34493eb9c1611cca15537d8072029a858c6590cb6313a840c2cb056e0b1c6028def8d0e12d48754497a16237bc840849706c64df224bd08104a242c4558868709762ac434385e3092e43ca840d0b11d820efc9f58a810d0e48d48404defa162178ca4682511bde178c12890f30bc251da6f7c0d51bde0a84a10548d858a42c4540868718a612eca46548f8dce2c4c08d8c5aa91b0b14632849b1e7e108c87f547ba07a1a4481f50b1a16243aaa3bd2131dce09442f185e115620d74a158e55043551962f08e5928bf484ca15d42121f609dc857840f215142c615b82cd0bc617843c4878728ca0efca2f836306ba09449098ee70d12086c541847721f6001400780510c6250ac91f81c69f7742c413a8fbaa8bf) (q (ReplayFast.packedGroup 6 0x2ec12880650bd2179c2f1813d01c63c242f8814121f904f605d825100ca09fc14085e90bce1e243c390291bfa3ab40749069248650440e393bf0dd21d9c09e88390735396616582b70bd2008c72c8c94a227125469750fd8f121e1c3c0833121b70e340e3506f89121a546fe8e0b22bd3fde2f185e10d12078c1ae8789049a49827c5c7810e563e2a73dc2a1040a39ec7ea4f8b8bd2145c77582cb0ac63e162b38d469edb0b2c15b8c949e9f16b43ab4f2f8216071a780c7890f0e0394952907c9cb308141b44c3586c2086a28bc0410a2e39642f18f010d0e0a047ea827f156209ac13683930702001c00b8fef18f604a461a4f018082008c28b85e30bc21a241408fd504fe0a842f08da704a2398c779c40b20190cbe0a2832e9daf3c5c7e6840f1fa53b36205920a9d67045c9444e5984fe3f5414085e31bfa12f4343847304da49f46204dfda0521a5480e4defa0560bdc1808fef249a50da1f5c02f03e9080e7e1820320190fa6008806884070fac1f4820298d740747308c63a05252348024c41a0523c94207900c8a2f008c02085e30bc24f1414082730a2e1a247058f5b187a31048ad4c3d8842457a28bc68709721a1c9e292350a2d30ae7ad82a11e9d1f5617a913c8c470944150915b0d2a457a28bd15b05420942100c6231bf9056e0cb85de8047010428b815b1856008c13f82811faa39647e1821f03c643f47668e61201a010c3118489076e032c2f18201052209ac1ca8393070231946368bbf183e3fbc0e882f5251108061008202804709fc1408fd51cb23f0c10f81e321fa3b34730900d0086188c0708eeb0c021e243c382b704061f743ea8c3d1b4e52d4a4b90690046071c1b5831b1fdd30f672c81e31dd617942f1860106be3c347f7802300da473c72a4023804600cc0fa8c3585ea3e82615c15b00820a047ea827f1cb23f0c10f8def04fe0a0464b8687043e0b2c61a8c33091e12d480e41cf839e223a5f9c4b501dd1776373872487ab042426f415b8a2e01042f0828104e6056c1ea821f046a177461585e30bc2382c9aa911287ab056c28b804104e60a042f185e117e6319462583d50d12382c61e80e5093e456a61ec1e3187a3bca620c473041d0f560f18eeb04e60a042f185e10ef61a1c9578c53183e31047598039006e41bc1ea8f011eb6453420d915e87ab2efc62585f1070e0e541ea85c7284a170a620c09b030631aa5f9c15b008209cc14085170bc6178415b8bf30d12382c6058c07094a456c0728c3d88e630e61078f5a97e717845f98c2b80623c04906809b18d52fce343886983c612d477943d58b0e0f54631483b90763e2c1ff8f849077106420691ea87ab167476b420fa2a6103c8af415b992e01040ad820f07aa0b0c0f88cd48bbb3d6c72c8f4e87ab010464b815b041e1a1c0458c3d18a631945df81dd0f42312c2d4848d0bb221a443192b902f20bec60f420f8d0e0a0404585e30ef60b2c163820f18762edc3ce81d1255e30cc2d485d910c64ae441d85dd02ee119c61c814f07aa161c30d86c90ece2fcc620420f8596436a0adc517192e02ec34380410502179c2f185e10f121dec3c381df013602740ad92af041e30ac0c18197038e161c8408f2f1eda08cc10f91229edb314c6258c65091a528a797c2cb058e30ec61a8b05188230e424c949c9d67029c906807d1d663ae26fbcdf71e5e0bd47b64f0183c63bac01880a7241a01f4759931c9ddf4cac2ee4d11a7a2161a635c1e31dd602ec759943c985702ec2f385e10f121e1c0ef809b013a060c1cb81c702b642049b7417982f2066c0bd47c38d9e1e443e287c9112a22a497587570ee23c02107c0bb0bce077c04d809d06ca056e3c4878702824fcc0e3936f02b6083c0104517808231ac28b821f05023f5413f8e591f85145e54088a325c63444a4782811faa09fc72c90690f86145c9598ff710d630aa28bcda70c320a8c3c48787077e071c09a83330d0e314c2e78bbf14da1dec5898117019a3e8461793a3025a145c1ca8eef0a3a1614a51548fa5c61864140827f1b4e401434a901d083649ac730948d88024032a1bcf9f0d223e82688d2e31502228c0f092b3072618642f182811faa09fc6d3900504de001c20d8d1124d54b8e3e1924385023f5413f9243070240ac17b8feea48717942f182811faa09fc137902b002e0bdc1768feea11b423c348908c8f871f0c60f50f387ca14fa635cc6b00813ace3bd87870f0248849144c6b98d643cc0f88eb2a1e70b1c635c8a31c0a43cc9218c1f050209cc63580a4a5770b6489e4c6b8d92178c1cc839318da17c4617904b0e6a523c17a837b18d620543c792a9913e1d42921d0f30d92228c70285e30f860a0413982cd24860292953c5ab1c424b8c721524387320e4c53885f114c21e44825873505ea1d44928837aa1e738142f190f3183e0a04139906fa0de0c0417a916124864752837d08f20960bdc2f8838120dd43ce87980a4a51316ac71092bb02f543ce3e188a30bc60e4c0c885f1050209cc825830122c13c0634887209d670b1454a47c3859a297a24bc7930f850f2e2f080d10bc61784344824187ee030c15340d1a8ee01543438ab6808303440208241092e4acc0d68f011f4a093c2f185e10f0201241508e4f0796086a31cc639059a519224bc241008203448798eb300c63e942f185e1049e) (ReplayFast.packedGroup 6 0x398481b8f8b0796291c51786871f8628cc37d8a3b0b9e28c432a85e5148612647cf8a4907320e543b48a2b014a28e451a82e90b52026416c8fec9f3f1e5c33786cf1f3e28ac1c9901b146941be2d594351c4140de73083cb058e40d41cc8395206d40f6784936ea06f2c1c5888ae5160612949fd85a90f3a07449958c3ca06b19a40114f9f8d9e4a9a570cc6d058a2b825ebd0351f3e2f5a81ac117023233c27cfc11b17e13e6e7cd8695207a09fc7cf4f9b9f3609fc81b50298cde0e4c1cc8aa315ba1cd4a3086cf2551406e39a946125513bd61d58ef4a01b43a42ec4fc9856e0b345394fc386ba3eae102824e9e031e04779c35f0e4d212e85982751f791f7642587dd1e02443a427c84f220640dc17c90d09bef37dca0a4ef184b20b64367913e879739841e580231de63bc25e5cbcb1f5609cc7e44bcb84fe09d48524a5994b20ad45e543cb87963bcc73080231f863bc630a8f8b1d5921a60f183951dd6178c2f0868910d212d405d824d1de217c41534ff784ea3eb27e1cfc3004618543c08e611dd63fbe392836a9f873984775835f1de63ab21e5ca810d0e01bc73080230c2e178425e923510624fac1e580d107ee0a8c002800f287a01c413f8f1f2036106c7ff4ef3804618543c087251de6159c1638f8d8ac6319a780c2f906024352779ce610046185477985671e023e2e3c083630e4d3e1615b82cd150529d615b82cd14e93db616682b714fd3bce73094410ace3bcc15b856319723bac343824d00ca12d405d81e3078e3bc279fc3990cd13bce73080230c2e095412883631de6159c15b82cd15061a1c1038ab725913c3636787509e03158c1668ada9de70944730825503c64d8c7fb4e61804618543c087251cc13b367798b689cc3398476686209de70b245224ee58ac22e9a766c0230c2a1e043928e611d5b158c2b38da49a3b0d6419f8d1c9137226c87f487390e60dea730c2cb004618543c08e610e4a39ee7c28b669cc3008c3fc82cb1cb3158c2964dfd913609cc8a784012291226e44d90e69bdf43b411a8f82909b213412182371e7d36ce09b8cfa9b0f30fc2b28b04987b0744999484da1fe08d47c648398f424aac41747f98c2a3b423eec84b20791ab642690348d2f1bec3cb869710fa203444a945b06261c8435682f72079145e8a5827321d90f6609a90f285ab0944102820f86d20952101d1d31e8101ce3d280730ac64eaa0f2c11702f101ce15b82cb0083158c64a40238bd2145c107883903ca008c775824d076e17843438e63052201cc020827f0502032c10e8c3d170a0b543fc87dd07b2080a61eceeb06ba51042f086871cc6179461e902918c618c430c8def168130f62f086871cc6039461e86951d9930f69088405243d083e10785e9008209fc14085e103ca20e43438e631cb1083e2f081e50bd2145c01188390d0e398c05d806500c601cc0208273050208742f385e30f121e1c07280e3041e01f42f892a50dea058c08481c7020e19b41408c3d170a2e6c1f392112416472483c920f1b66104c27b8c6ba3d6186490a4c3d85962d7c5b1849507ce482a107d15f041e454a41cc5e90046145c0f2806500e6010413f8281043a17942f185e10f121e1c34480bd0f4a3bac0f1835d1e1a20e48148fd51de23fbc1358e61072649a46318fa1273e138c6d948398bd2145c0f2804104e60a0441c47a58f4a0adc1658b1c8f4b2da41598b2883cb17a402080231bfa07941284623a0d2071a310d3b7174d14b62b08b6a83cb0a0413981e488d315346c343d9849a019405d83c79e1250f4053413d805e0f62039c5e100e61a1c2f480410046145c140827304fe04f431183c71cc639641268eb900ca02ec2f485e70bc61e243c380e300fa17c437a8163038e19b42b183ef8aa236621e3c25103cb0a8461e40738c4617a4020827f04e60a040f28517004617942f185e10f121e1c3448469017a37f40318065049a31ac0f1835d1e1a20e47e190291faa3bc47f7862104d609b4730839302ce01cc00b900d0252071c0a383c700863e84296802b01f21e941f74c6b8bd237f428b85e3027a010413f8273050220e47ea826b07023fbc73d848918d6186481582f7270939ee2f480410a2e0a041398dfd107209fc814841d203920e62f18e0b107210748af4dfd8bd2010413f82730502145c01185e30bc2094461e8e0b01de484c6204c3d8bc23d6c8af840f187a454c909915a8c4704f42f4804104e60a0428b80230bc2158c6fe868704aa398c3114dfd8bd2145c77593aa8c47093c1508fd522be454c072820f880e456a09ec5e9008209fc14080230bc20adc1658f8b0ac604f41b1820f0d0e188c7318dfd1cb33bcc8144dfd8bd2008c28b8041056e0b2c10783630c46093475c806301761a1c14085e70bc61e243c380e501c63c242f88f010dea334c697816305ea12540e381072399188e2f282511cf60a843718ee51fa9083e1b18c94827b158c7c585e9008209fc13982810a2e008c2f287890f0e04f40f1835d1bfa02ec107824d20d2071c31190290d2a3ab46f7861918d530ae93281468c47093403285e90bce3c24336941e841f1784128862303ee0a84909820f185537f615b85e9008209fc13982810a2e008c2f18ff720de094441c90290c6232e241cc0e51c16456a09ec5631f1617a402080230a2e39647b683691d72))))) (q (q (q (ReplayFast.packedGroup 6 0x4c9c786865d0ac6178c2f280230cfa19ec3dd84890d420104a208eeb06ba1d343bd8c7f0ace1574a0f8d81175e3644711839310864f345fe92b903cb02640f24baf9a3609ac1748baf1a49388e9c18e29084a388c6cf4f5b84b23d3e213915698ff1d3465c8c7f0f1e1b3c1c98aa317913c362b187bb00825104778c5671add388e9e884cb0b112b2e56582c305622c72565cafd05662c12020c041004619f43c08acb1c460ac459385550e4a1b9c5914a638f26218c44487570daa298c5914e238f022c442aa87250dce2c2a565c023008219f456582b119372c9c647c56116552b2e0208b110ac22c52020c7bb004619f45658c8f19360b0c15880409937158c6058c93856630ea647c0230d4219f42f08eeb06be085464782b100c2158c64e8c790cba07c47c780e5285e08ac8864c8f8f02158c2ae87250dce31625e2cbc505860ac464c4bc5981e0acc61f4acb8ace008c33e8acb05624db2565c5671f192136355867d0bc22a6c9aa884c958309b404080ea93b3398c1f983f7000a013c56089d8958b08dc10f8f4c958348340754a61a3c6477c20091d8910f18544438a609557484c73182509553221c903840723d92a6e54d90ff043e449a550d35526452a6e11b822b213529f61218229046a427253dc2731eb529ce3c786cd1e9d298630a86170d4247ea526ced10c2a1aaa3ddc0230cfa293453087bb056629ca3ddc7bb149a2a24530ca4d0f76008c33d867d14fe298454d82b314fa29ea54dcaab091a2aa2530c67d14fe2a343c08a9b056629ec2b28a6115063c045424a9b83ae1e045548a9b156a15947808ab295371e043c9865d0b4e1764431888914f2388c55986c90e4929fe55782b314fd2a3651782b3146d298e3c085dc94c31e840ea85a725564fda526c7bb004619f452682c9056a31ca526c7bb004619ec33e8781149a0b2415a8b1d193232546478c8d14c23c0464d4a61893602bc0e9877b0cde1e4c530865d0b4e2f1472285d9192621844318161108222242358757084a1b542c385b7192129363dd80230cfa0b2415a92f690df16e49a547bb804629342f285e31e1a1eec24486ab0caa18543308a630cf629444378a8b151a12345494a51a7ea2afa437c67b0cfa21bc1c981e104d64acc1ae82e914a22b2c3c78a9b158a159451d4a9b8b9e123454d86fb205129f653e848d14fd294653d8ac115423bc454c486f90de2944565878f0d9e2a8c51d848d14852b2e565848d15b9294652b848d14a121be55d856514711eee5268a630f762d0478687bb0ace28c23ddca4d14c63f54786886f1f8d05ee04c81cb0b6605ec3dd4fc7957e291c3598adb1f8e0e4c1cc8aa728162b8a7e3cadb148e1acc55f8a5b0132045c2d48eb302f22b8c3e092b9072a20544318aa70bb209640a9876d8eda0dfa5d7c25925752a8e04c8117175d21be7ea83ad1e1a2934011867b0ef619bc5518a3b1472290c2e78799148228ac1c9839903c228d452492b314f21cd41ae889f1fde21ba520c79903a202642d485d910c2218c42092b911124e0c71481790bb629e42128a41023a053c52485870b6a28f2551cf0d149a008c33d8aa307320784959835d0aca2b1455d8a9b15ba173c37d878f0cba40a2551c3531faa3c3452680230cfa178c3c080a515460d7495981ad065a2f2c602c38104d52a8e052867d0bca178c2b28abb14ae2a6c04c8117180a2b741ca826b05d22a8c12c82d91f8d407e37d94609fdf1bec5194fd580462934786867d145e19f453f856514c62a0a78fc6fb1de93c3615a8023149a19f47868f1f14c62caa78fc2b5004619f480d8f0d856a293401185630ace19ec33e84b719721aac30a8f8a98ff0d4c64e8c7f190e3c7c09b8cfb102632ec32e873511561e3c7864f1f98fe0b646434c058f1e1b3c5d7c65d0b6605e49ae875694f31e6432e86cf0b4e1d5a531c78106c61caa530c1d3175d2936011867d149a29765308a5d05860ac453c4a5d94c229741598a6294c30b1416482b51809293603780230cf619f42f18e6114c20b140f882b1145e29f40308a7b091629341c9826b109a5082526ca7b149a029404c8f1494c301bc011867b0cfa178c7f78a5d14ce3c7c1c9839904d62984434825914ca122c32e8fd51eb61a847ab4fd59faa108c8af4fd58c2e1a847d2d15908364522792c14506613c7e011867d1fde297433d8a67016a28b4730806f0cde292c08b81cb014a299424580991f4a21a432e817b1e3e1a847924fa58bc619841ca826b106f3f547d2417b8132122c2d9865d02f61f043e38841106e11b420184669fdf19f415a8afd0ac6302a426c6a110993c0637187249cc3398416282b114e5398652f82b518012ebe04a8eb2970b065c80f486998220ad453843cb8aca28b2101c7990d9e41ba011c3cb10d23984011861504063e2c3104b29872a19a2101c0230c2a1e047308b851dd60f2c4348b1305622ca47f78b3f162607c477586170c2a17947808bad0c6e080c88794970d9e00240198baf1e0a1f725c2c3cb10d2398401193c70d0e2e12688c58b1a212e165c28a45174e126c334839915ee029425d8b790b5202443b490189f3f1f74356840f1bed21a67308f9f206e0adc01186151f160f2c81a8b2b0d0e21a433450359cc240dc7cf82b70796406c34388692069406e2b08b269f3f0b3415b80230c2a) (ReplayFast.packedGroup 6 0x18fe341863e964b209c40383069643003400d80a6963f13445e744d78d0e1e0497384d70de92c6e2668b0f8a7a14e40a183f696070f4c1e785388d8b07bc1e986c50bfd2bae102886a95cf00c40364abd896a4ad2526c1ed03d63ae24ecc7670ddd22a6266853891371a0444cc0230ccd21ce2669274847f35ec11f94329087293415882b3186d14b62968abc907f001410d47bb94fe0ad464a41fd8e6a07f43a8446785b221ca0fec8a511522254423872108164daa0bdc65d091616cc04c87571152211c41f936b07fe119a020c041058a0ac45414041981e0ad45374023804619ec33e877b03fa226c0208b2d0dd21dac2c585b50b761eec5ce817b11320acc5af8b5d15d62d9471481d11085226658e8b1f15ce2c943d081dd01323bba3ddc041165a226c3bd86e90ed616d42c5802303fa19ec33e866f072a1eec5c18b2716ee2e845ab80b5084e122c712938d08d51eee020889b0ef62cb437483950f76078c775876b0b7616d42c5802303fa19ec33e85e10cde1e042e4889916360eb41588b0328820d74587940f0ac2506c4ec853f170e2e8c0e88155026a02d42138848961f17245bd8b47166a2d4c5ba87991e3d2c0e5838ae516062c3c9fd825927bd2c6e5908b1f15ce2c9458d809902aa38949af85da965b008c0fe867d16da2e7459682b30aaa2d82596c0230cfa07f45b68b2d17392db601187bb03fa19f45b68b8f164e0ac4588944117bb156c5d44b6d80461eec0fe867d165a0ac45b6944127592db62aa8b0a965b1554591404180461eec0fe80410cfa2cb415982b116da2c5ca208bb1170b15845d5489b83fa01043dd80230cf619f42f185e10c2e19843508b7d165a2e2415982b116da2c5c77581e306ba4fb43208e63049a122c68841fd804619ec3bd81fd113619843558489170a0acc63586e90ed6162c2da85bb0ac634a46978d4117ba38a40e58843813205549cc884297870d2c5a04aa3810209b244dc1fd0082226c15985631a91226e011867d178517766fe889b04e645620fec0230f0207f455181fd0046381c33086aa8ae7159463741fd8f0231ac2ee8c6b0f76008c3508489170a078c33d85e10ef61e047038399072a1ba43b5858b0b6a158ca0f89d90a7213047788d1f03fa4c9c0f287c11082214c2b94d1f8ace367a2b9c1551c5215cc39b8d1e9c0f01042b185671b51346e2b28d7498d71e046358f0119212ee608d8bb8992707e48214c918aba158c2b38d9098d70104456452d850214b25c2cb850046010433e878117861ba4392856319252f0e2b18cba975f32ec2b28cc0970b008c33e85630aba32aa5b7c11b02322f0a584c6cd0d9e2cda57ec73302aa298e3a98175a6ba05d2526cc9105863022091c123195a221e36a8b408df3407c44f452da2b609cc88041238d9e1b3463b404180461e0402086ab0c2a1c94091417b82f60acc5af848d16b905ee590848d163d048e011867d02f6048c5ce852d004605ec091867d191e2e72091c041004629343dd8eeb02f601043a680230cf619f42f086f906ba1aac3208e6302462e0ca348b770916221a091c02302f619ec0918899893e124c5b7412382461eec37c80230cfa01043558eeb06ba19040bd8e230b4e178433d8e631132093430b86550bc631ac531888704fe0c0457e81d11c0e2be257ed35125121cd457c839316b1226633d867d16422cac58c8493175d1be60bd80230cfa1be4449cb1105622c9a37cc02302f6010433d86ab0caa185437c82b1162a2c24583848d0b4e2bfc367820322064874572827f17091be633d867d15fa2c7c37c8b2082f701040118781154605ea320c0ef0c822264002800f03be029a0bdc17b1125324e2b38cb898ff31fc1588c9298ff32541618c0a97fb0d644474aa9991a0b0c603417b8082008c3c0817b15471aac426c6150e491be6246884c82f74c9c01187bb0082158c37c82b11dd60ccc0f1867b0cfa1784550835d0d56185430b88991cc60934551817b1552122c6c04aa98d9e2aa20bdc0230d562a8c30b867b0cfa178c3378c7f1b02346c443889b016a04dc180817b17fa381e1c9826b1a2337f47034c7f804631ae3558baf8d9e221a551c6170c2a35bc3678aa9110d2a862b38c668df319f463c867d0cf6328c2e78cb90f1e3bac19981e30bc219bc3c086cf193a19745518c7f17920d741c98aa11816321c0f887350ea2229444f880728c20c1437c82d71e4a32ba531c6ab0c2e226a44cc0f3017219022d6c56518990106011867d0f02122402085ad173a226453182b30aaa1c943738b6094c71e4c58e8b1f1632077432e85a714c617625cecb2705662d9a44cc5ad00822264296c2b30a5922662d680230cfa323a2d6c041004619f444c85630b5a0acc3c0855d0e4a1b9c69b45ad8f02325464e8c790f2a19749fb8825111216b42ee8caa8b5b16b436a875691330104449c0230cfa158c2b38d47056632e2020c0410f76008c35084890e9a19ec33e85e10ef63bac0f1944106ba0ccc5d78b9d17062c9c5d48b77169651a43c7865d0df6224c390840b082e276463548938e9a2264449884711124e0c7148757084a34445d04b9d89121eec011804128822ebc71185a70cba1e4c0f1867b0bc21e049d6854913b215845c38b9d0a72132c5d18f8d884e1ccc786d3cf289e22a2711c56116f52ebe3dd80412882)) (q (ReplayFast.packedGroup 6 0x7cc2e6c83701ca09449fc821a8aef19dc011857689a31b1429344c18cee19aa233c467093e124c69344679a5e122c69443b9939a270424689c2875b0d4c60a4169836e0e42091c55b03e64f8c0f980230ef619ec33b83ad0ace25ec4bc8ca72602048c1cc8395179a2d0464581cb022e054c650809902e21f0440a8853077232b437084c1196a16d40b443b98ab232e2091c56702460eb60f9936d08ce19ec0f980230ef60eb483f879b03aa0d642b28c9d077217344158823104220544b98ca312ea2f249808b1f0dc232cc2608397190d0eb601181cb20fe1e6c1ac83b910561f242b285cd12e625d498086770cf61dec64e83ad193a162c2ce8cb302d313440b489d888cf07cc233936c8f7706b4635446783e62ebc011846703e61e3c2b28c9503aa2ff441288890f761dec64e8bc912e625d432e9301163e32cc2cd93ce8f7707cc64e8cab0cba29ca233c1f30aca072c64a8cbb17fa20ac3e48c9d0b660eb60f28c78819b07cc06686b30f760ad415b8a47148a0eb45188a43073228ac33d8a3b0ef628e42468a40875b1eec06682b5056e291401188b711724c041588a2d148e07cc35983ad14562a3452143ad94921e3c33d8a3b0b9e0eb43378393146a28c4555873504b228cc37d8466951b03343dd82b5148e0adc5228a8d1471296e2d5943b14b6207414187c918792a3633d8a3b0ef612345208a308f7707cc0668c9a8d672a3415a82c91639033606681f30f76159c56882b50ab621d43598ae294b750ec528d25128b11ace56d87930d6619ec55f8a510b4e19742ec886311122f3c52d839328b22a9a5e7cabf15b619ec52886b301323acc5a04ad183e6156c06687bb0ace21d4091c1f30cf6008c4bc897b2602330433b86790f0219ac650865d02462c6c53fc55119611eee2b38138819b07cc066813914fe0b242b287ba94ff07cc06681390aca29fa564c00f07ed1e9e3509442827304e454182c9193104e615a82b3156503362ad81f30cde1e041cc856710ea19ec3598b410f4e2f345418ca71972024408b93b90b9e126c06692b3035a0e5464583a902a605c43e088410f5e11b409c813707ca32c4641927f25021502066ca830cf6329c2e7804116820e645e6811706660d746418137019a0e5464547a78046159c15a88e303e6156c43a88e526020e6452d867b15922b6c337878114a215645688abf0b5207943e087a710822f3a56cc2590cba3d3a555c35d15562b625b7c5a70b22337a56cd2b303c20e8a55ec08b1d052aae3c0835d05c64acc0d6832c8d2f1a5c81649d98872160234bc277207d17362af8caa8ab7156c0f982b70596159c64c455b8ab607cc15b8399072a159c5a08bcd1916045c0a98cb90f3a328425285a9013205ca2adc1f30ab60adc163877b0cde159c6078ea50b9a32e2091cb4103e6330465681230dde046c34b908f0726064436d88368b9b3bac5a08b2d19060ccc66087910ab232b42e68bcd1942129404c8d1a8b9b1e441c98c8b0e6a17346588ceb196a4e7492893c08df3458413991108db719341354697825a2dbc847455b9f0a15947b641f380462af40f9867d122e24649738687175a1a143c0855b1636153c5cd455b8cfa50345d641f3957a07cc77782cb16cd135e00780c326dd0f5e6a282c915b107ce33e8abd1dde2e9c55e8eef17520b1c0f9839907262af477786870cde1e5c5c18b1128d22eac5ab85cf1f86196439a8b4b0df21d420f9cabd1dde19f45d38d91157a3bbc01182c709ae07cc1ca8a4d0d0e1dec3378781175224545c18b3d16222d5c3cb92e728aa173c7e18b4b0df63bd478f8ba083e72af433e8023025a2d4c0f98af916822e4c5bd811d0cb60f6c1eb907483e7008c33e8d9109ae2af41ca8b53025a1d3436d855b03e636922adc55b15dd07ce011867d1f862d4c7758333157a1a0434286870cde18c47f7901f1b4e047495a82510be22d245b88489155607dca15865b03e61a5a36dc12d058e2bfc5728b0b160e1b4408e865b0b5e42344ec908689af0b1c6c88abd1dde008c1d18ba9122a2c4426b86da9b4b156c59b4d91957a3bbc33e8ba7157a3bbc1668a42957b3bbc33e8567157a3692631d4b104fe318a55ed0350ace293477786850d0e008c3c08a1f25ce364458d941e89af3f0c7758a4d0d0a2af470a8fc709ad364677785670aba364281ac2cd0ace3bbc56d4fa1850209fc7d050298502423a80fce151d7217c46d34fefa1160a04a3d4fd58cb2196c6724fc784c23ae260cc11918313e3e05188369ddf158c342868700461e047778a4d0ac2247497393ad1636503a78fc5b509a24f2c3634f01873223a255ec67d15793bbe2b1867d0ac22eb41668a46957b1a1c55e486b854221aa714d429284d388e14082732095346e0eb8eb31a3616a499581e49c0f07442ec886510c6203495c83170342176a58fc5b7163d37f6045929a9af7159445c494992922744161895692930b1c16589489a930dac9594d41917e0b344ab4ae183da07ac0f793d894e32b8416382cd14e1347e31292129a23213c6fb84090d592e5e2f685f30d1115de33586aa8983109c0ac8737254615dc26082d7172d31be0de80f2899b0514266833128ee0b6a635c1bd01e12f3e9b583e51151298e2d88a6296db1dec2dd86e10ed52d96321866496bf19347054b538c86199a596c35d1dd5) (q (ReplayFast.packedGroup 6 0x13ec27490828f5b185c5a9404380861eb253eca7d158a517a622cc450a9a2c1a68dcb07189a0d64619460b8c2246fa122c22d04623d04798822f1e7108c6118823b04423d32118cd1b1ef108b61188245045a08e484e42318446425c11890dc844708f411191208c0f182c303910c9a4b182430686132409347631382169a3708947a546d98d621b6268cd1910a06414a675c0370a224c8265acceb1ece32d479a4ceb99d64b4c8494ceb847a088c88d4cc19ece08ec79a4cbba0aa416c8298dd120b107fe00481fe996b08f41128f4695531abc36c446798fe119c24f82b3155132ce7b48f3504f63d42658d1ab04f644c24f2d39513ca104c2108f5e93cb3d9c20a918c93c325640b980f30f72013a2a7c54f093e12ac4f2454f93c2128450c41f383e6153c2b08c5c995f19fc9568a8c95432a842b0856316292a865508b10994f18dc31a8d72985b30b47a98f5908263d5a616cfa5084230b2651c2a105252e160f78b849943504c140901d04fe504a64ed0bf050a3f8264dcc9b232e0ffc8c64c9b8816105c8c24c95992a3d9c20c918c9917322c8624c958846105c7af4c8ba26a09ec8dd4c87a17609ec8974c55990e31548c683fd232d321e8c49193080246a2641c5931aad31be5308413080e475a145c65b051531ae0058019014d0f563c4878707a913ce84184f320e52f769d68c9117ba2e3a1dec79f0779319e69e855316cd317e3cf869a98ab101c20991849873346419f8ba698633c8c8018403201530b620a914a97fb043c29341758e6a054c0ba4a7b8ef6058c571839082eb05d43aa481f87a600341e6801f0252148a409c0cf0b851dde0b28a7a87530ea437d833b05b21ddc409881f179f33ec0d0837c979316d43b548a1a04a47c4450846508c247ca5e0c48d119d2ec60348250975f4a0416d4ba38aca2de25cec7f5101d2e6612a831f04a12e2612a824f00922d6a5c2cae3004129163c48787148a4c6c10d4b6d9c264a3a5adc03100d12d66293852b0996170a53fca7f16af15942a98cae965b04142904b1f8d6235f2356c4010d592c6e3c487870f020cc40e38ae327852be630a866295c71e243c381071e5d2b6e2b08b3c95b3059c7514abf865a09341984aab95562afa568c1ef02161bd255fd3cd1b512aae9e68d75279a358a53dca7b0b112a9e35d82ea951b02f42404a7b8b0e134c2e34a73969a0d045b44a679a3a5222522c051024529066658a3b9a9e246a51ac62507e528ce0d68efa8d13178434449d98da22c245ca49d39de22dda4acc1ad18dd247e29f891ba81e508a2a2c545275a4d1a268c6bb09a1224e698911309321294693482583a24a22344c5e30d111e9e2d9859f1acd13563bd87810bf21b1c26a802082471e243bd87870245192e32584388f3702f425a476d80f601e40e346f9a87a0292311c7890f0e0a8415186228c831e243c386db15464a0a2e6ca6b0926299a2bbc10b0ab70e0c173404f809e0fda1ecca7b1e850a4e326826c83fb50ac1398281187107ce633854918bd05ee04281c6824740ec10d40cd824607cc066817b175a0adc595417b824607cc0bd82b7203505ee0918ee5019b048c0f980cd02f61584449417b96560ac458a40cd83e6048c066817b0ac22e720bdcb2b05662daa066c123019a07cc596817b07320e540fe8b4f16562d0457c8b5916f62ea404c85a904b2054c16c8c3d25a20de20fec123019a2cb40bd839503e63bac19983990ac219ec337878117062c9c5a58b3d16ee2bd45ab848b04b2054c16c8379103220744068847276633ec9b583d9173105ee01181f3019a2cb477583330cee19ec091877b02f6246c48e8b4f16562e1c5a08bb126022ea42498b7b0cd619740fe829315f20e4c58f8b590db62e8c21a8f5a8527169c32e879303a2388404c906f25124d4c43183010ee21fa414682931c0d07f69d68ba882f7008c0f980cd165a19ec091877b0cde156c0bd839303fa2e245a1891f12422eac5a88b5b0b9e4c043cc86fb163e3bd45d241fd9dd60ccc33d866f0ac21e3c5c18b2728d22d2c5bb8b570df6122c32e81fc82f707cc0918b850cf619bc2b0878f17062c9ca348af502f62dda2adc02303e619dc2ad83930db619ac45686ef02462c2437c93ad0cba2dda2adc5c7115a1bbc09193ad025a2e3c57a8c2d167905ce0d593a08247048c2ad8eac824705cc2b386770cf6048c15980230ef615dc1cc89d51a66274c6a39301192216ec58f8b6d1a5a10d43d38d428aef159c09182b321ee008c33b817303e60e4c36d8c910cd615dc0c888368aef19dc011866b03e605cc1c986db0aee366c376925d0a56065c41b45778cf605cc33b80230cd607cc1c986db0ace048c3bd8b1f086a158c6d48d811ade349456c8d9e899b148c29586b90dd905ce2b3867b02460ac406681f3004632442bb8bc5178231547758b4106d6045c266839518ce313461880990b520794246825902a61f040b988150ed913364ac895b260219e43c083a318ce0b8c2a684cd18bd15de2b3867902460acc06681f30aee43dc5968641072a1a8436d85cc8c83008c0668c910aee07cc59686ab0eca1da4320947500ca14ac2908105025115de1d28c910cee19e433d80cd03e6008c3c487870f02078c59683a30aee1e6c0f6826d070e003c00b801b0102071c9808b1b028d1e6e35080cd0cf2) (ReplayFast.packedGroup 6 0xdfe9658399172a2cdc58487170dde0d7458581f107262d5439a837f1722432416282b1147a2c8c99b8b8f04ae2dc427c85a714f219745bf889f091a20549a7935086ff0b1c86442958e6a096414a81a3034a0dfca1c831682f709a4040817a852b096439a82950fe61fc4406881727aa0c5a5cecb9d062534ae1af89038e121caa480c903120200825bdcd2b17862dea695c34d06b22cd2615c64708750b3e61581c6857717dc2f4866a85730ae46198c8d057634aa15cc2cf0572312a769c1ed1a613a2e0bc91c705ea41da73acb410ace2cd2528ca5106f50abe0f682ae9c6b353c701832e9bc30d843954d5d8e120cb25e7d3010d4909de7458bcf1da609dca4282831bc109de5e78ed31d1609dc73a4bcf9d16520c73a82731c692c4e9328033025d2aa60ea81d91485079e5ef8d5d0b563562021c1e7008522462f1927a829318440a48aa8900700dca5947518f0e497c352468d96262efc08b8c1e834f0cec16c87350f1e1b3c5e78803113e0c143a881a7103209ec1bd41a78d9e1cd43c782d906762f3c44f87510caa1bec4488721101a36cc67d81a7075219bc34685610d4a2e9a5e7c809102a2f3a873ce03018e3d4a86ac1ad256542ce37386df0bfd42961da86850f19428e98086a880ff00c403f50a18be61bca84ed2e90ea5426e244929ea0ff29ac2548c6487b718641ed4d5f87a2185483f48a9800e357a219c4cb1152500c29d87790e1e06d433685ff08661622847d47501dd42360b593688e831d043a285fea11702f4242508780760f8a841c3df0a4941fe32385fea0f317ac33345118a224bca03fc07f004141d603c807f107941b630b83de9073077441c4dc38db6370c41e50338dba1b8c31f502387661c243c650098dee1e0418b81f705591f8604387e0a00f12cc05d926d1ea70154836484b8e0e1c9a3e3c0230d511f16425827f200d1ef6005801901451ec6918821a82f340cc18082f720c9035e8a3914b081e3d4a049c05d03a6045c04981790f8a1f1c3de87b1029a069406b4f21a046402420784011e42529c8004fed9f6e0bdc7f64dd38d7e374a836c62d07ed3e261ff8f8880bf018402f8a30a0ab1c3c29f504b87124f5a819d03305f2433235bc67d24da1adc154504384de19443c650378d7e0ba2443d02f05f242d2368c887140a28a43688992910f221c50186cf130d221e3668886a06b46dc8ce84511fc51b0636086bd0f19405e322866aa00f09cc7eb4dd1a02e409c8038dd120411ade05f826e8d6b1adc35a878ca04b1cfc1c8429b824a049c98540b5816a0a6a80fc7050e0617fa80ed3110e061b74393501b897e4ec280ac671093a1a6a78fc7131e3d404638387249fe31b943924fef9f220be47d44fc7a97a428a7e2c1df0ed206627dfc6dd0e493e960cc808b00ed3db6299805307f135ce383853e89f319ec25986a8805b183c01686b1262d08ee8dc84f9232108866b98221047608bc8494f5b8c521e3251acafb055a1a1c51a4f57a8ba00849858049055934e63188c1e8467087c1199120855f07ac1574acf83b22d4a06dc1d90f3e036c9274aad955a0b2469c4aad959e2ab256fc2c915bd2b3e1658ace9a7341b469c4f4f9f76352a7a6cf4d19aa0b345444f4d85964ef27a5c5ed009d366e6cd918b2372142c82d4f478bc252ba7a1c06b008a012c2424f41893a4d0a6b9d17f1ae642da798c03b07b93ad63ca8eb527ed3cbe32286649e471dec3524f1f828a353c93a8e0329313bee3bc87248003000456a4ef5806a18f2778d2b3035e49b234cc6350d3131be7f28279226929868c68fe50896467a1feca6118de47741fe91e089b7184426d4d31906e34c26a2c64d1a893bbe35087ac8c0f184c3034ceb832633aa6d9c3471b6522a638588a89c9f193472744c9804a1322437c73d10dd0cbe389832e9c0718b4a3b456d8b9615b2424c5cf109103ee07d8e029dcb3fd47f984011fe136468bf9173080245d2110d11b04424312068c62701a111ce2398ab69ae7089488a42cf859e0afc6034d6da30245cc2318fda8e3f1c7c6b94d1ba43211566c8845508ba110c7fe4ba39a362e8c7728d2c97470d5c1ad8b5c8e3f2e8c6b6471d8e3a1c7c8de4ee586aa2dea752c0e50d553a8e004801100d9119e23385dc9a6342846988fc504f23f9a6bac2252239350e6a18d75203a09e48804d199a3213fc28090609b233644222845723e53646802843f202935fe6bf91e7081647da6bfc41707fe482254dca9b1b2135466bf92370916124c6a84e9d8016004c0364e1380962ada458c3ff082e104490444e791624c1c28084e7210911a62348d8e85bb46d48dc916b05ba416a6bfd237091635b264fc4a118c90ae615c8c9e891748dc24f848b1afd36a630b947488f3189423c8e629b4b111c8084d9f8b3a16a46c54c439fca08947df461d88b611848c4414b8c3a310c252814a9b37366c830850520a5366e28485072321364685f91a9044a44626bec6a101dd35d66a1915a9ac702ec0754cb58c4e0852234c46917222e6e2a18b9a88d315642344c6798ce351a53eca7d1969317e62f83bc9aaf151c62e4d458c4e3a726a1cd4304f64d626a1cfb304fa42aa699cb0718660cfc6124d31a14209ec7e24c43989212646214d2f891e36025a9cc5f26891a263448b5298bf4ca462f4d2789d613f49124ac58a06)))) (q (q (ReplayFast.packedGroup 6 0x68673f8dec81db02bc7a0408f8bb221542ba4043811e28f40768b0b166e07c4162804325aa2bba0abc1f11e6903b60ab8b9101da2e4c1b1943f035e010c0478907121602945b881a116464c647788d01041240746df86150e5906865c7804315de16a40478a3d0122055c5c880ed172602b415a92591fc62e543b387691f161a920abcb8f011e28f40218aef16e216a43b740ed8e2e2f7205acf531a9d023e05a8b93011e095c07680bb266e490459b8b91019a055c58581f10341067617c90c882af03b40f1808f04ae02ec9208157072a2d5495980b517264cdc5c88797019a19bc75c81f7166e3f0c1268b49256a516c244880f10fe05c434d415783c603b404782570176490495980b5019a2cdc0a88b9300862e5437789d907460a248dc819d219103b60478b2304b22d5405a8b93072a2e543778b0901da055c8748395172a0a2405a86ef17262c2477591b909f21e3c047804315de1d5c45387ed034a0676021812d20c22cdc13c81f105ea3fa4585917103fe0d7494e85c505d642342f992ae81db2e545c88659056e19a48df40b5a8822c2c047825703c60ebc59b80b5172a07c41238b91058e03b405d8eb907820aac5a483950022067417390b481db02d45ca80ed011d091e0478257266e03b61ca8b2304b22d5205ac04315de2cdca208b0b011e095c0f181f101da2e4499b815707822c8c5a481f909f22dfc05a87f10fd206965b880990cba0a3a076d44116162cdc0f8808f04ae078c1d78659058e3bac199835f1692069445387ed051e022c0768b2301763ae494d8049055503b60fc80ec834b2d241998b0b058e19643c88b3703e2010c5778289011e095c0f183af28b21d549e78b550ee21cbc5c685d102d60e4416b90f7164607e4189880b0fd24c3c5b840ed8ce60b1c32c88a5113e229c3f287ef0fda21fc12380b5051e187c02b8b7f01161224076408f811e078c1e08bdc834318cc86241718cb62dc2047c04315de0ebc483890b169206845ca808f17223bac59b839506662d540a982d906f2206440d880d0fea4ecc5c585d302e20c5418981a503ee4c1459181f9161651040d182490f1a1c3c38593110d49092633780cd0531068e3af8f2282e306845ca808f17223bac1998b49166e0e545aa82d900862bbc0a98379103220349d98b8b0ba6206c3fa83af0dee1bec5c994411616096c591867d26321d7c3c6408f83422e545a4804315de05c4a208b3716160cdc16381f1033a023c3ba863503462c8c1ca8b5502a60de440c881b0fca1fb4125828700ae37f20d1c1f9052e1f8c124419d966e0b640ce408f83422e540218aef011e054c0cec39516a9023e0d08b9502e2510458582c71692078c59b8337075e067459180bb072a2d541bc8819101a0c54189808f03ee41a20cec67303f22e7414b4171972618c40f18b9325660ccc5a481a316aa2cdc16c804315de054c1bc8819101a33ec0ce881b0fda20743e488950f2e1bec3908b710132196c146830102e1068e0d083951729068614481a317221e445a481e300862bbc1d789071216196412e82c7056e2c2c591944101762e4c0668b370df60cec0d386cf055a2d540fb87c30eae22944068317033a0684047817715b22af2144c043052a2bba12ecb371692068c5c8825d161619640218aef0f220cdc0f882890fd61f9c3f6880d0fde2054453937916aa0a543aa877111662c8c0218aef0f22196414a93cf171a17440f1812d161607c43a683af053a4f4487b8381110d0a760218aef1c860a562d58b8e84bb010c3a69441172609740968b370dde2c240d3906122722d5417a838122e109765c98b370e9a1b3c37790c883471d3402181a304ba51041d1812d166e2e4c37786cf20c244e41c0917105ea432212ecb0b04ba07c459b425d9616068c5a4804315de097459181f9052a424c65a86a8852b12242598b7f171e36543fb8e2084bb010c5779325171e12247108b7110c6026432e92b084b707e41888313034a1dd414e41a3966e010c5778157029e2e3c585879303a216ac0f89325091217645b88863013219743f4828c82af2c8c1588b0b029f51045ee408f826a04ec9a481c6808707841cc8b9506fe2e4c59b943f25660f041c98b0b06662d245aa82d90e6a0a545918043058a0b1c51e8b91266e2dc45c782570cba169c3c98a5080870e645ca837f17260784a1f8b0b25660ccc1e08b4907262d5459b82d9052a2c8c39a81f1075e0dec12b825b04ba05445bf90f306fa4f040d181a10336053c0ab8b8d0ba243dc51e8043172219f41548dd32169010e2e782d912121e4432c86710fe640543da887d110621e40478807101a211ca3083050622181437e86ff0da6010a87bc0bb1d7249040e38685210143ce1cc8b9506fe2e4c0f0943f16164acc19983c116920e4c5aa8b3705b20a54591837b04ae05445bf81f110361fb443f90f317221e4432c8671202a0a3c30f8a3d0116122496b50f386fe2e4c59b839316aa07841e08b4905b24acc1998819101a4ecc5c58399172a50fc5858295164619f492082a9037a494c6b9437b87322e541bf8b9303c250fc58583c116920e4c5aa8b3705b21cd40f8837b10361fb414490e98cba2dc214ac735056207e412c829506f61dd440d87f5052d29e62f085ed0de51fce2548b7086ff0e645ca8b3706fe2d240d3839316a9) (ReplayFast.packedGroup 6 0x6441be437ba5960ccc36483990d16058400f801b0bea0f3400683cf07a61b441af8393025e17f4137943d0d6e0aa40de87810a82260c6cd89b3130e27f44cd837b13f51a2e0b081e1073250fc34545758d9a0f341e986eb20720b342ba89908dd70b3450046cd879a0f441e98d9b234646e48d9856b13f91a2e2fc85e70dd6006c2fa83cd001a0f441e980a30cd6276c45089df13d627a42cb86cd244e374414191b88143271c00d800d01421a2a687cfed204d298e8b591b905ee430a4c1c2c51a8124b600d85f50ef61cfc13792408d1724b434585e70bea260c53186670ebe0e5400f8015003617d42f786b704de05b410c8d01035e07140de92b319930c849144a6387a20f4c6ee49838bce17d4335494b858a02440f88fa6925b0f341e888a10d1624b44a593e103e2260a345cc23079a0f443458a631846179c2fa866718bf12dc9924a639142279c33e84b70d4d1a2e7e1868b0bce17d433385f9003e0f3400683d1114224b4166809105d6260c7ec8fa705ea04a47ca44f589ea488a36ac11d0daa298a4e3c9cd138e15844ea49c78a922fb44e34c238d0e0f3c1e880c7090d2fb63838b0282c305849da49db879a0f4445089da975f15942a68baf14061c1c4fd4baf8a9a2c0c4fd4b9d818e22725cac01b001a028a57bc35f0e120cb40d683c08daf17842f68bce84571b3c3e240d1845603441bf806f200e1aa2362caf714d512e62b08d2c862f2bec96d8e3c81a308ac02580d1175a02ec03740d180de08ac25c831724a61f347a98f2701a205449398b948d371f7420b8178871f30742b18afe862f2bec92981450f9a3d4c02583cf1e4e07ac87380d102a22b9c31683b50d360c5c1c7878c8d370ed4078930d03be0dbc34d83a489733d4c025822b21ce2bec068925302a21f34573806d0066051431684b9076a49fc5ce87b903c603a40ef883d0ca614f43628aa10e5a1b9c36b8c5a973b2bec929927f1ea63c9c11590e702a20ed40d58b9d24e92eb696d8ab7055912e61158f2709723d4c068925302a21f3493983b5110d2e761929280972b0ed4821457d8f1a15f426f4adb8a562f72409cb410ace2b6a2e3c8130b8d2e3630a8a948fcf078c1e044b984560ed4793804b25b62adc15681b7035e02ec97f80350fce12e45c5422b845601ba5c5c4111535137e36084de97074f441c592de87f712cc355422b87f608ac5504b7f86d63baa115c04b24e62b9c701822b15951f363148713292508ae13f8275050608ac3f946638b1e16a42d08bec805f02f425980f0805316ac0e89350804f009c7d8802921c9009e013802f1ff90fee13883fb0cc6039402584731e4e325c1d7878d0f9a20dc3af86688f9b49cc1388663009611cc79382330f1909c63148707292508ce328838904e1089e11982270f9908ae99e9091045642ba5b0d2730871210e025940687f7198c02584731e4e12cc1fd83f70d4a210c1d7878d16ab1d7c7884acb95961f8e10f87e295973f0411b8fa29087012c33184730966012c1fb86a507f6210c7f88f10908731fc56585591085198e793804b16aa325c1d781e315ce38043dd87b907f638f41fb8ab70e4a17842f585ed0f1a1d6c37980cf25be0e24331883696ab1aa41bfc67b1c2505e60bc837e969b0d2c19c8c229613190c322878c95bf2b7c64b4af7859230ea56fc8a3019a1c8255ec6b90de52a5697385ff0c924902528c64704b218546af86e10cd5276655982c314dd0c9619290da92132f5c57b811d167d241e9c781df038e03c404d81408ebb1d643ae852a91671c24a2546d785961b5c7cd48a5a4aa0b1c0f9489f8c86192499f45738ae62c5a44ac5e31d4d221e825878c84cb0994340933e9107314c24d8c64902b160c08792748feb1fd440a833f067233523b7c5591b31181e35c84de818303043b746039a4a181c877860321d921f636e86e30bfd215667f84a71529206e40d869523f1206e8fb86932409205659f833516d1203e7a78fbb15bd201e96d92668b5b31242d68b068fef1c1c389836a8feb33245a6834b1a1d0fee314870707f51fce3f9822b046e427a3f9d10d043e44a23f8c70906611dde3bb85c28fdb0ab4936802316c91fae28e8f0a8ee319243b847e78fce426411590ec8fcf08dc10f91248fc708ac7dc42df8d620b7a3e6c233212e08ac86e47c9819a1aa2119c23704651f0e67a80a68f6b010c5b047758f021aa207dc4eb01f51dc65f2826b01020ab23b7c43110791d5e94e91688eab1c1c395472181760ab237fc0bd0cf612cc41e46fd8e0e14f237dc1d10b26176234dc69b0e491b4e32485f08d3740cc37192ce8c0b42cc80845838e263c922bdd17105ea41822bac57505ea40a48304575a2e20a048ea437f9d1643c21bed1bf1fd209f489c437b85b24f04a1c93b285af143c16b4317838e03a403743138c9e15ec21d431188de3d4a12fc25f08de4974002800729420fda182c61924b90b5e35c857909bd0afe10282ac855704dc3e68db2853b0cfc15f8c5e852f2ebc93f429584d203046e1428f8bc64282144c3b1075e5202000c0010d690a1e2e9938684bb14d40a3408f884e1cdc0ac8e25011e21640cf884508d5096e1db8ccb111d09662958d790a4d09260a2871324fe0cc4102836e82cb05942698582848f299c5d641a589fa13ec83041a183422e9c5bb848f1705)) (q (ReplayFast.packedGroup 6 0x16249068d30835b0e5400d85f504de4cfc3c380bb26de3bac0f183b5003e17bc0b681c7244205de126816196424a6a0abc395003617d413793370bce199a050cc23011e02844e1801b0bea0f441e981ad13ae055c99b826f138227341dc908d0cba169c3c98f8d1391055e04780a1035a275c0ab8c231386077c05d85e7003617d41e883d313a2199433887910cb205841028eb90e424dbc3c0908d139205dc2c593cf0702065c453832b01e221fc1b08489019a187a0b0c08f014206b44eb89d10cb2308c4e185e70bea19941e883d31292058484689c91382109c8d041619292275c4e887910ce226bc4e0848f0c3e4b6443d89c9111205842c581b2835b179c2fa81ad0cce023c00d85f50ad506b6047801b0bea06b42b5d337038b0e5c13741ad9846023c05089c307a221bc4e489c1084e055c05d801b13a2196c8d08397129208149b74157811e028461189c3003617d41e883d302ae09bc84683971392275c39989c1139a0ee432e859b084e1e4c786417787a23b644e04157811e17e400f9337267e1dec0bb815702be368a0bbc5e70bea065c69887690cc9055e04780a1135e0f441e9933f0ef61edc4e480bb054e07dc99b89971846270c4c0839d2782206440e880d1042516c4ea81570dca27144e085951c49055e2f385f50cce1daa050c1df017617e42f3801b0bea0f341e9839901420584a1e81770bfa0e4ca1f826f0dda055a0bbc0a102c20e642fc85e7003617d41e683d30fce1bb41c9826f02af4cdc99f856b019a14a436886cc8143028405d801b0bea50f40ab933f072609ba0abc1df0f021e1c3bd8eeb063e061c91440a18176006c2f7943d1dd638540cb929a811f271c050817702ae07142ed85e7001a308c00d85f5011e0e5c13784bb0cce028c0d6408f811e162c61185e70bea199400d83cd001a0f4425d80a31a36279c4f1886713d5176e49a856311d1071618485e70cfa07142ed8935124623a42b28939287e1a940d787691b7e34022edc5e70bea0e6498441c5802a17bc10e821925e229f20abc177138e055c05041ad879a0f4468d8d4313c64b044f341578bce006c2fa8157035a07144744575864208620d6cf0102af023c0ab81ad0e6e4bc42ed868b06be15d2345c00d003e0e6449381291246016c1a78f2d1e720c043b38f7c8bb70e6449c41ad82ae0f3c1e9857505b60e640d64575873224a20abc08f0bf2179c34581570e2e1bb42ed85751f8624a42f3801b0bea07120d5c393035515d61a9871725e215d44a1836b00b607c479c4575879e0f4c16d879d00b615d23cec6cf0bf2007c7a281f1124606541c982ed1bed176e1e783d3135a0b6c2ed415782ae1cde7e1892913561bae0f0943e82af1a2c04792f102ae016c97d86eb1245055e0ab892312b61bae4a181e10781055e16281568d170f3c1e9892712fe078416d89890aa60f045a045db8aa628320d6c553126105de4e380a1035a05da2bac553129d07362e7890482ef05dc2f385f5261105de047809102de006c006809f0b16308c2f385f50cca176c7e18177059a3f9c32c857482ef02440b783d107a627d44d38177142642341d14177875602bc2e781cd02aa05dc3e087af026e24622edc08f02de006c006809f0bce17d433280910bb60b347d38fe70cb225740f889928bb7255c4a58990835b271c050816f0036003404f801b0bea06b2047c08f11b907161c98197035719ac0d541ad872a1da40d5c26f1a61023e0d588e1011e06b498c8769074506b60d68863011e22ec61188d3072a239c5e08e20835b023c45d83d307a2423446c8155035906ce32c9458835706cc464879d0b16023c45d81d11846234c24c85d910c64ae40d58c3c8367023c45d8c2311a612641e983d1211a23640aa879d0b1607442ec8863035b4ae42c585db03570264467408f811e35ec472408f835607842fa943f0bfa023c1c986b6811f162c61188d307a22384338879d093206b41cb886f119e232404788d8835b179c00d85f50726199413781971a6106ae0f081ab078223920d5c3cf07a60b6c2a588d68143271c05081ab038a23920d5c737035606b41b188bf25e217f453e41ad8e6e237433e801b0bea4acc0d781e11a0222ec35286a90dd6195424480290d1609ba0d5c67d076a17e400f85f506be1c241e081ab035a06bc0d993b51aba34043c68f0507021d2a39bcc2311a6238446e88b90932075c40f816107320e4c46c88e711921cdc2c89418903f22e42ac881f11a91bae1e883d30e5e160446c87370e662324345c39511cd07166bd88dc8143271c050839903890df61be8a1f0f3a28921bec7970f32286a0e2c37d03c250fc1bd81c48ad7179c00d85f50726064413786651a610df69658161076a17e400a801b0bea17bc1be867d072609bc3a586b724820864190931e86fb05842f385f50cca0df45138a710ad615d632d89ea86fb05841be83cd07a215d41628b951c3e279a2bac16106fa179c2fa866505a219642b5c3cd07a20f4c8d091b1236e48e48c7437d8bce17d433283d107a6255c4ae89511a8219648d091b10ad646da1bdc5f90bce0f341e986ed0a410716345816103c217e400a801b0bea17bc1cc837b0cfa0e4c959826f0e961adc9109241043206dc0e28cc886f7006c2f385f5073219941bd868b02c217e400f86f3072609bc17685751306) (q (ReplayFast.packedGroup 6 0x159c4f44003879e054c581878107a20f4c29d81bd090e06d43bc858903560eac09a8bed0256162c1e183cd011e0df405880a1039a072c0598a1f142a27dc51284a50df6109c430802710a6000a059c1cb07a20f4c2c483c3079a159450789f114360554213848f004e000c42e87cb27a62632058cbed039d023e0958153044205bc1e78b030f020f441e9853b037a121c0da87790b1206ac1d5813517da162c1e183cd0b7e138c0e681cb0162287c50a89f7091a109c013800310b2214c4228861270617644bd87a1011d02c609a83cd07a2159450789f1084e009c058848909221eec46e40b182aa172c0e583ab0786000c42b885910ba203442287cf285a4e0c05781f712ea4c1446e400382aa07a444085710ee603f472b884910a202c40598002839b07a41e183cd07a2245448e8911120a07343cc81d102aa123421386fb004e218442987af0ae202c405980fd0f52395a110cbed0142073e2ae891502eb155c48e40a1879e2c0c3c083d107a614ec0de8487036a1de42c481ab075604d437b8bed0b16028448a88e9121624744888905039a1e642dd848d084e2484399944f102221c433a88f1011e0d0480440a187a62fb42fc85e7079a05d42b2893513fe16ec37680a082eb0f3c581878107a20f4c29d81bd090e06d43bc858917da0b6c5018a1f127228544fb81d70b76073c2468427145221844368841105a4e0c4bd825b011d054e1dc8a090a3a28342fc85e70bea0f342f783d10f16075c110898925fa1b240a989310b6e27743358a070cba1154722415383ae1e4c2c583d107a6045c57e8a07211a26d44ee81530e6a125c0ba845d213914761e683d30ece088429343b993f617e42f385f50bde15743c54307975e242a13ec551122908d62a485f90bce17d42f785630f15073e2ac81d7175e16ec4f48a29091a51120d5c3cf07a62fb416d88f90ace26aa095c58b079a0f3c1e883d3025606ac16d8b030a762fb43bc81b5044216240e787670a4e242c10fcbaf13fd073e2fc85e7079a0f4c37685271336280c48589fd140a1b446d987330f1e1d4c444880a835704ac0d589fb0aa2242a0d5c01f001a167c0d541b3846a087c7a441ab83660ccc2b785f9002a179c2f7800d25fa1b243b386ed0a5e06ac0e7836304320c1c2a8827d129d0c1e2fc85e70ece1bb400a800d11da09f653e83b925e1073e4e38307140e267c9d98809104620bc50741ab8ade06cc97e86c90ece17e42f386ed039e0ccc2fa85ef03561e2c490861f04fa271c1b181f111d906ae2b781b325fa1b243b385f90bce1bb40e7852f066600542f7851d011e271c10d836303561544498894f133a25bc08b8c928357179c00d85f5035514762b4858b04fa176c28e452f8666162c1af89c7060e1474297827d1242176e2a68a208a5f24442a68a0e860f0f441e9908d0b6e0e7a13ec58b1d8e1ccc75a8914839f4bf42fc85e70ece1bb436483330b16007c1e883d305d60bb41af908d138e14740e786cd0a9a283c13e8a20839f073c49d8921142e045c0aa830727164f4a0e7c52f0e6624cc4888117164a073a297c7951d6a1d4c47488ab105a073a28ec5f90bce17d42f7878b140e283413ec7331d6906ce2b785f90bce17d42f785db0a3a1e2c2fc801f05da0e041e7868b0ece06cc13e86d50a5e09e47f982fb1f3114be8a082fb208d09f62f385f507a614bc2fe87371f6a42b413e866b220d1cde1e982fb1f3a09e4824468b8bf2007c176838107a61a2c39b852f2042442413c915c8e6f0f3c80790f904f24552345c3cf0d161b5417e8ff304f2450236ac3cf21523ebc13a90ba8d17179c2fa83d30a5e17f417e8fb5215a09f478791068bfb0f341e983ff23b514762b783cf07a61b542fe861f0a3a1cdc17e868a8e6f0f3c1e991d10a5e472a36ac5db0bf2179c2fa85ef0f151b362fc801f002a179c00d85f5079a00341e882ed072624444908901122a271c335873303ba11549a945fd879e0f4c2fe861f05f61a2e8e1852f2389187e1e783d321a614bc86745db8bf2179c11092fd0d921d9c37685510bb517f61e783d320d614bc83345db8ade162c2fc801f07a20f4c2ed82eb05da22cc8468a0d140e1ccc75a89c7072624c408b81cb15fa1e4c50445db8ade0f342ed90cd2382471c17d81b320c9176e2b785db126206542db8a0913ba281c0eb85bb141a17f47f58f9705f63ea22fec45708c639122edc01f001a0f3c0b7811702520ffc833456f8ade08860ca82208adf15bc09585da8adf17e42f387670dda2fb44c4855111e904ae271801f079a00341e9856f0256139a2b7c4e30bf2179c2b741bb83761e322edd2fd130d167e0ca8128836714740d943eb8c260faa2b5c19725190ee6a20806c8443007c00681288367007c006812a835b149c3b3852282ef1c246f041618ef21ca20abc227044102860ca8526811f023c050815702c226040ab808f0142058461189c3139a124c04780a102ae058449583d307a205dc84689c902aa275c39989cd0f26074436a89c50b3e40349dd81130d924bf20bbc0a1011e055c1cf81619dd6058405d81ad02ee0ab20b0c0bb035a0ab4006863d02c106b600a800d16424a6c03681e3035a188c3c0801f002a3f0c5818146835b2c8433e85e716ca34c20abc0a1011e02ec00d85f5001a0f441e989c7125a0e541378157035a) (ReplayFast.packedGroup 6 0xa04815419d833a42d21d3c21d03d63a7453e439f82660e7a117cc711c9608bc71941bb837206ea155c5e505550dde018856a800331c400042318e7a2f220e7c1cf04610dd6311822885c3058c17042bf8cfa0afa1b9c1dd15510ca63818fbe861f251c00c430d80fa412a060c67f01810b46001829100324c2a157c5fb09a90aae2f684d0847332bc84542298c9a1902111c79314b5072e0e58eb283b31e4c83741cf8472088a0d9c5af1b3d06a62818d2682d3189c5224159867e2b1a09dc1ed01b732c485f40b182b24a52057c0bd1079016e48b8a230aca286200cc01903d607b475c805a815707ac53e405b80b6006405881b30975016e00c81d900b6293411482ab093606cc46f405b83b2016c00c80ab03d607b4526945d25260a9c45e866f11be06bc057943f116e159447140af83da232c0ee82cb226242fc13d8b528157016c00c81ef03d607b4a2e9293054e1e043bd81b715c20e440558955128a2504057893e815700640ec80ab28ba1e0457081ed03d60a9c0d780db132a50fc47b85651351036e00c81d90156036c2b188fe81b707bca2e877b03da07ac15381b7072206bc949943f01b64dcc47940db83de036c51180af1379036e0f78565122e23ec057c2d9059a45a2055c1d90b92006405881eb03da05a405780db28ba0a9c3c0866f01562b840d48998815f0aac0d980af03b607ac0f6945d054e1e04337877b036e06f457089a502760cfc48b413b8f420e9c41788391056162c423846d08d60f94212853f0b0e282c5088701027615b20b4c01903b2073c0f781eb03da517494982a70ef605a44dd42ab816207ac0f6929313e5073e05882d3266a036c4d881cf13da164c2c8892f072e27e206dc2d301b5076600c80b113de016c4a981b3143219c42e781ef03d607b4526945d054e236c11487810ef602ac0db81af15c20e444d089b7075606a44e5943f122628744c581d30f2e0ea416c913b06ee0aaa0d4c3ab03de07ac0f682d30f3e07648b4913122320dcc1ba830d061e06a20d9c1eb03da4a4a02dc01903d607b4949805a815340941cd405b803202c452682af00b608a446f849b13e5016e0f7801928ba1dec0f681eb054e06dc1c8878115c2293410e800b263a02a402d82d1118e231446182d90366434202dc1ef11be26ec4d2891700b6263a157c019149a08740f581ed0016286446d82d104524c74054405b85b2016c7b54229803202c4157822911b50abe00c80b1096212744f7422989322342058c0c70d0e0aba00cc0b1003205d62fb85e90cce3b4a058c0b10032259c4bb865b12ca0b2c2fb85e90cce07bc635819120be431c8b782f512bd00664b380b112ca0ca400c8973266a16a42d385a10b1e24944be896b12e24d044b6854d11dd0066114896703da20dc15d876912e6006449280990b523f441398fb6803302c44b282c9118207b41148837057625cc1948967003217dc27c895f087205d443788390b1e25c2114c329016225944b983b9045220e21dccc6b0f7a25cc4b380190bee169c2c7897d12e213e421c886e8653259c4b984a7091a230427c89688453257c0bac0b112ca0d2c47740b192be0ca44b088ef02ea25e41a380b10772258c16c81a71b6625f44058399100a249408b869c82eb08a449e81eb02e908a619489610772258c11483c312bd08a61e6821d0452257a1e6c21d065225841dc896312be0dac1e1432991de07bc0f5858312da0ca41af855312f10ca60f781eb21aa0ca21e1c2d9079902c64af83c312fa1b3c4bc80b106c608a2058c0b1259624921e6c1ef066e07c48654229927a07c41dc896303de004c0f5800b06be258416c9095216a08a40368f36878702c41cc89248163257c477816f0d9207bc00e81ed0016045c09480b1078640bc13a8c6b1f210f0e0f681ef0d9202c417b8273209d0ee61c9839503da31ac15d8d30839f05ac0e7407b800602f41d981450e262afc3dc8ad100f603c21bec70906c90dee1b1806e85c30b841c843159ade354c24c8d82860f02f4a4342db967e19645a1427d8a324c4a12dc6a10d6908d667784b1151d08860d2905a843f00d403541e98b3216c42d28da0839f07bc0f68749072107367ef918708c646820d5c1790d5a1f720bac363049d055620d915082a7045c81741358cf61a92095c0cd0d4903f62dd8528816340b482282f7209900365e5800c811f44ac85b827b2301007e1a7835b1681003689590b704f23f6a001c01f079a00341e9800301fa023c1838523022604a41e98003079a03f4058808f060e148c5f6812b06f5023e07e80b117da023a095c0b117da0f3c1e982db0006007c1e6800d025e14841cb86c902560e64665412b879e0f4c058853b160604d437b8bed05b6054c4d58b41137e0b64095831482a703f41e783d3016214ec09a82db0aca23e447a815311f903f61e783d3016214ec001813517da0b6c00f83cd001a245450f89a30abe0d1c10f85210a461b2408980fd144204a44c683971372054e16c8cfb0257202c402869c81fb000c1e983cd016224545f68a1f0abe087c29085f90bce3a62059d22b20e613ac8fe40b1846a09f450440a189ca41c2001c0a11642000a050c1970005023e2ac8174804f12d425f801b817a121a001c01b04fa000a00dc5490005005620e91e88007054c001801f002a006c006890117da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17842f587870ebe19aa420d337070e02145f29318906b0ebc190831f103a20ce04281c6905f1c24779417d81c603740be81c690471e0431480af07ed1e2e9258c1316820d0460a403f807e1e2a31fc03f0c7d17d601f85f48c4b00fc312425b807e096a410c03f206d207e01f8b088afb00fc2be44df807e137a40ec03f110d0c9601f83248bdf00fc2f742cf807e0b3a0bdc03f02f5206601f90a4901300fc58947fd807e1ff23b6c03f0ed91b0601f86c08d6b00fc35a47b1807e1ec2400c03f204504c601f81308fa300fc41947cf807e38ea35fc03f0d7d1f2e01f93ee8f8300fc9f944eb807e13aa084c03f0211135601f84d48f7b00fc3e8478d807e225a3c3c03f20751e0e01f88b4892300fc2484751807e4a82379c03f24d11a8e01f92648d1f00fc3c641c7807e071a2eac333121a08fc66045d3807e1b0476e454396ce150c5b145d18ba2174c62c854d18ad174e2ac8d568ba32c2c5868543162105f601f817d24d1164601f863f07ed10d6a048590807f37c401f44298ab233da01fc5d1085236a42e884350f061c9401f8ad50de6174c7288efe8ba7174421a87830e4a1e1c37986a315aa17542e9868f1e261c6418a93e51a5d174e2e884350f061c943c386f30d46174c92a46f3885200d42ea875109691b662588c508ba310a401f85d30baa38f475f87bd0b7b15242b18b38886b16f436c44298ba210a421a8dcf1be20f6c6e04429885210d636486f2885310d42148dcf0a321b623dec03f0ba6175467383e719ed00fe01f86f38f061c943de46d98db22b5201fcad5007e1b6620b86d8807f1f0421a84290ece00fc28c86190de61aec2e88dbc8f832b546f8843508521b6428c94728f7b174c48d45d188462b5201fc03f05ea2b542058d4d084636d22dec4350b7a10a22e0ca43147e152c523403f807e2bca1bbc005275d00fe01f82f7086a10a40ca85d10b820dda2e8c435085217446d843779d421e0c3928ad50f0e174c78986a50d22495201fc03f1baa10d421485c10f061c9401b8ad5032a1e1c2e98e31084636d4094801706ee3904354869524a91ede19c8d0c8f4300cc09446d98816174c2ea8ebf084638f46e0461395ba0b1463443eb8c220bdc36c402d85f200b209ec3eb0c2620d409e449b893635da307c60f111604f221ac4350f422ddc21a87a10ba61ebe2a88d608f572dec6968b5d06a6333a3d0c4350ba6174408687a90f421e0c7f847a9a58e2dcc2ac8d548b23164c5f3859117c11e866b2854d0f3b2df42c88b748b27164c2d58d6a8f231bec672462783ba189a24ec49d0b4a320a24ecbe10b1a2f7a22cc5f30bca199a21ac4350f2217543ce8441088e361422c84350f3a1e442ea84b5089e11043d04459886a1e442ea84b508b110d62e885d51d02127421a479d8f2217543ce8ec308a6365a3cec7910baa12d422c8eed1b9a116c6f447998c2e199a3c8c7870d4a1e1c354879d0baa17443c884350f521e6476147a98f3a17542e88791086a2b542308de9096e039420d8dc68f3b111c22784410f0e1a9456a85d50f3a378c76284b71c6e3a340728dc104e639dc9ab9007081e3afa3cec5d51b9a1e646f5479786022d023c8c7910f2e1e74220844f088e3b143d0cdcd1bd51e763c886470f2e3bb422d8de908a6373476147978f22191c2f587971b8a1e7476d479f800a3a123cec7910c8e1e5c3248e7d1d221e7456a85e324e21004761479d84ea37a23cbc7910baa113c3cb8dad0f333cac25b47978f22373456a85eb088e174c2ea83f3096e3afc072840f1b8111663cb8459089a3bb23cbcef708823bf23c8c5e30bee16fe2f985be893b178c2e885d5258a10dc93d849d1daa11946f1449d88be11846f9422f900208ba24dc49b093a363a3c7c5a710711e2e1d786c08ee70ccc3a9ceeb06891d067018d4e8e6f1cdc5c3854b17011cde2a687aa8e6706340384701849e01ba2fcc5f9027e14ea37dcb6f19c2166c67c46f588ca463a36bc5a726691b5618090628da345a48d682f7217d1b367d38fd905ee3fa2356c5e90bee199a34ed183216e0bdc8b1401380260e9c475856312a503660ed80d88d17132c29d4675a0c2413c17b902e8ce307ac1284013802607ac0058bb08cdb3b4435443ff87fe402a320c1b903623e9231fc053121d189e1658b528c4b13540cc46238b0e0662043c0870ca609b230fcc5d0ac62c32302d3f901d517fe70184831ea517f624e922e8bf314e46a7870b05d50a5e14b8f53065d14563c08726820b00ec0828515025d17d63128f5a8007000c54a45ef8006241a2f3c0031719176e001887c8bb3000c36b45cf800618122e5c003216501fe001807e8b93000c3a04433800610ca2dfc003179d16c600190a28b3f000c7ab429b80060a6a2c4c0032721161e001938e8ae3000c80f456f800640ca2b6c003170915ae0018ad88ad3000c9c94553800618fa297c00328a91476001944889d7000c95244e580064b9a26ac003274913460019310895f000c980449780064802248c003259d123600192c288db000c94b446b80064ada0a0c0030281115600184ae884f000c336442580061bd2010c00300410f9600185fe87a73e1443a43d187a209cc7e743d1a15609d47d943a98752491a1e7cdf916810f367c983011fad0f0e7f78fbc87730a8441b43ab84fe0a0480243a984fe) (ReplayFast.packedGroup 6 0x23f49be830d0d1e01f44808afb062214dc2988287038e07fc185838702da0e8c2c087670b6a139c4a38898920b09441e88931040e095448282d522160a8405d829100320ed401c807d061a00843fa891103be06440cb83dd02121492498c1511ea607f2488c03928612416128820704aa0f441da895112a6240457d841b061a0b543fa90108837369c935841b075652aca4d49019e7a0a0441d48fd83c602ec1488019076a0e4c2c485f10be61c52377c6ef0de20e542f185f091f714c444e489996822cdc2b28cee90473e847c88283207d1fd6391868e8d371c1c34743d191321a6c3fa88230522006448088fd07a249f476548238d3622641268363019a2ca44a247f58d363f0c44c87a3a882078c066872104123854959469b90461e8c34d824f040e0814104889911f62d6c3fa48fb85220064480893e90471a6c12782910032240410480bb11f61cb43d1480f901e09fc772480fa1ae437420090d88f471e8c4078567121d1e8e482829100321a6c480933f1212093c10480bb113e23ec44c8065040e08141da86690ebe1da43478ccb1222208c07481c7126224f41cd813f0a6a1e8c7e2493181760a4400c83b504c20e5c21284f3021224662938bdc90470ed4347933f07fa0c5c411853102661f82488d33f017603940718cf507fa24bc18b48f18a6a148234dc8991b522264126891111e20d847a686690ed21d9434d80450096135c1538397070223ae1bb81aa8d373d3496d806916b60024019869b1c2606ac94e82e711d60e041e6469b806600241da86bf0d35244644c824d019a0aa44a2838107120ab40618721076a01a401986690eca1a3c1b48f4d0f9a06aa44cc25104aa0824102820711320d8c1df80cd1222246430b8dcd12ae054425b893092af0a4400c83b50c92514c1f2875f072a249e143893c9233226412a8363019a24441df8251076a2544484829f038e19a43af83950d1e4bb40298919113a12f2488c927253522661288207040a082416a88990c2e3734488890507a122661da89531132256c4ab866892a305447a9895092b7243c76f8e050cd21d94295855d155922664a983b50176226472e83a512af1d7c4a7495385421a1c55b89519e7a09cc06b494f8d1e1c1c57d894b9e7a09fc4a4cc310846102c78e4899913e02ec4a4889924812526334875f01760ed448482a10da61a3c1cb81ff0e0e051c57d81c701ce20c24a3c1791bee106c3ee47f58fea00324a2c7710551250e1488019049a0da415487110e1a250632483e491e3093447843d182a248d425e83d0927f0a7c47d872c927b0ed414f890917ca071c49dc017028d24e67fc827f21c124d685782751f7124ce1668aae879b09cc13f83cc92230a4400c83b50c920a84488400180024b82498d235111524be1488019076a09bc21388c6925b1d94392492b8f96062c0bf88f692530e1c1cd4909870e02145f248c7870e071a021c8c7059a2f5c4848042924f3b3c99f49258ebe1a3a43dc2b718e5014e029887a924706c40e180f2924306d42b5817a8f13109428e808888071e243524121a62e04820aac4271661035e06b840302aa3d52201c40108063d6239cc66b0e720f9248ec5710e4d246641e8f531061088e6178c0d177e31941118c6c92031a1448049158a2a1a922bac62b0ae9244e35287f4922323b433247f58fea243c16582cd152e0ce4544490f921e0b2c766490f946e0b345b4490d86a60d2c468490b83ee31c40e381410f61241e008859e91e302ec44f88f0920b227c3cc48eba07223aa11ac23519e124063c08023019a190c5b288ff8bb61c9a47eccf51cd923ee1da86b50bcd23e6235828691ef051c0e348f58c2a19ac467c66104b61d6446748f38c2e19aa478c899055923be60a82cb183d23b62b8849091d714a455648e98072028a473cee105960adc64648e580723a3a471c5e10bda16c2470d221042e1f049fc48df83c603c246ec3191d75236e0188e8e91b33d4c03d8eba91af49dc35448d58f0e086a469c76d0145234664c82b71a95233e3c383e491971cac39686150ae1232630a866a8af71f04053419d8af60672289c6190a262af2463c8c7119228c408e8a2a9193046408d8a4e918f28f4547811714a5231617d82ff2191230e8649245237d23066508c9d235522fe7db9405218522f60d881c301e1124e25584929177041c0a3424794ce29cc1234493892634522bdc3010af522e61588c75092631e245bcc87233122d6861913304f646da455ce29115522ce308802b1bcd22aea149180914f01f4010461f982e124c60e43e78c3e15241f3489794d6152453443e787ce314206dc52d01b5222e9b2808b07a242fc13c91309113124c65246bf8d7e0baa443c49517d1070644384950381221e67484ab19cd15fe2a88d9c837715fc0dd48818e7a05b22e9c5d30a4921f60b38163004121ee29b939a90eb144c1ed48718fa24fe2436cfdd231211148c3486798aa384c4f248618d5621766e68617211d11562db845490b3077c3e04857a1163d0a429c85309561254535908b18a1214e6328a6d0926422c62948518c2e000a424c3812501211e347863f08e51416028804d038d13ce01986f289db13cc27690850a0a41c2276c4ed09de41da279c4f3211121161e0927320961e0a420c67d075e078c77580bb260a21040e392210d4a)) (q (ReplayFast.packedGroup 6 0x864478c3270d1d227633e829100320ed42b8868e8f6f0f2c6c34743852200641da867d0cc21d0c35b43cb85920f2c4ec478fa20a03a419381c68e971e1c10c47438d1e1e1c0b6821889d713ac7d6404386421a3a000c0430cfa00040a89337096e1aa22fcd29d0bf11c467fb90a68ab33ebc13a90a887a3332c00643c58a0e13b2143c4ed0a16480a06aced704e624d41e28f1481a7034c06a8f1504e63c5a034ccd30f6e2d9a01fc64500071d0c1f24001808619f41488019076a000403493190c9219843af87690eca51d434785710ab20e5435b92490412000c01f828707a1156603482910032010c98c86610c9219f41da875f0d1e15c400089430ed21d94a3a824f0412134414386c107a314842a240698002010c33e83d11f861a9432480690d6e2f94104855924f901a6021867d07a21a94324800104c20e24021867d076a1a3c35280690cd516d6002890680d3010c33e86a50d5223cc7e18291003217842f286150ab212dc96d82071c2a01a446580330e2a2f74063825911f6149a2acc5b52609104e143870f07c905e63ee81790826213a1e8c39d07120f440008043076a156496d926d01862d6c03482f1006a0ffa2acc39d070e098c1c083a507a20004021867d076a082410282071c2a0a7c5ad8069001200cc01a87110ab219ac30a874b20221c9c1388147101e071c0c781ab0f1e2274164809519a633642d38f20913b2a24518833f150d1e3e66782c915151d2e021867d040a00041048e15040e2d6c388861500d200cc01a829f076a332c2958527031e246c0e38533101d1c464898e288ab30a4400c88cb17b9150e2f9826e87ff150c13f83ff1ff6102c80143ff882e0ffa2a1c54321c6102c8764543882e41ea275cfaf08023ee21e8c0430cfa1a9405d8043074a00040ef8065073a098c13083b50cfa167c08487cb0702018c14880190b0e0afc98282091c2a19ac46d86150e5a0f42273c4e71a6a34dc2a687b489cf150c2ac85471a7909761c4839c8003010c33e829100320ed412882550412081410384e70d4a0efc00081a312090006021867d09ce1a9448483b504a20a7c12a83bf038e07dc1b180010d5219241038205041223cc12e839325da1b4c5f2893d2536001c00b84eb096e22747b6891889d70e4c021867d0d4a23cc1da8255077e071c12881f706c600040ca812f09d623c434744eb808619f412886a511e609540fb83630002148401f84cb0e950976021867d09ce1a9432488f312120ed4128829f04aa0efc0e381f706c6000410382050e220e8c347826117ba13ac29582590a4e1ddc12e44eb8cfa1a9448483b5038e1a3c029864911e613ac4a544e784a2081410482550086139c98c864911fa0da2273c3b5073a0944102829f008619f412a838904c2098c1c083a50666081c1b486a5264a1fd480888f309122bec495878f1cba3c1c273478f874a0e741c4836911ee253a273c29100320ed472e81df013a0644010810909ce06ac6688cf319de1e3c66d490f8b6e4dea482c395124e134247ec67d052200641da866111d923de1d0818d1b5e23da46dc6171b7d20660eb8a368e231d7c1c483a28e1b0a4400c80cd0d021a5e2ed851485cb0b941c8874707c918e656184991599137619484e487a3044429384270a890ee608484dc87430e1c0c183a0862f04240cb852485e317d41fb424787360e9435f902482db1c4438683e480870a4400c83b507a205b41238317049e0954104820705e22d6c41b83b911fa18e4375927d00d2412c01a868f0e0609c444e865325f2010c2e5861a8c7338a47e186388b832b4c2e04317848e05b41e88363019a392434b824d25b620640348035062e369c20984b71941206606688db05511a5e1e8910b04a208241238363019a39241df8fc302da0f441488019076a33d434b839312620bc440e88190be224042f98039091a1c5247ec4bd246a328240cc39303060efc1da829f103a17c40e385f324c5010e021812d10451a5e0b680a48c07388c34b44f58522006434286810b963b421ebc29100321c8c40c85da85e3031c14f84bd246a14b2051cdaf0146051c3b6424782da243c2b183d7059624ca0b6c16d0c06091c0b6806501760f441488019076a23f4482824f0412081427a8911127e15a40e3895315d20bc439649538d4604bc28f872c927f20dc1488019074a0e6c131892f8bb61cb2488cda701d2107465048fd848e05b447e890528ae1cb2482c24d0e42008ca3a48fd82da038c123806300ca02ec1488019076a033499f8cf509d6109408488fd032e4e7ca2b852491fb033467a933f01c602ec1cd82630f4724bc48d424782da091c301cfc30f4516d670a8eea848f0f4412383170757105c6d34317875652da123c16d048e180c03180bb052200641da80e501c601f42da8589062e4fa440dcd511afd180e14880191d724cfc10482051c2a1dec01184e50a2a1aec36e8dd68b6b01f42da424782da0f4406687210412081470a824709eb332c7144247819a1c84102816d0412385499f83d10c06018c05d821d052200641da80e501c601f4275842501ee042447e816f032e162418b83fd048e44dc40d90eb20fa0a0421e850709e923f6066933f00fa05b42dac065014d05b605d83d1076a094412a8209040a081c49882a1120a51040f1929b256a13ac03e830d0d1e) (q (ReplayFast.packedGroup 6 0xa4400c88a3267e3ae43bd8023019a02443c142c3a67e3ae40f18eeb019a1a141e08e14855300a40a882a9266e317a154c02902a20aa4000802905c60b243af82c311360232164c3cb00520004451933f1d72008c340866705910b8e17183cb80524a4c16481511ea625446e680d581aa09fc13a89350ab2103c79942e38052054433482a985920aa41538685009e07f2164c02912610b160f8893504863c5413a8f32858700a41da875f0eca20bc06682a924821a3c0d7832125650a3632f86610ebe09260b6868e81231394194839d05c636da046c3b505524904026874a80e3013410c4029800201c4068808d0052024451d402980e202340008029072601bc93980bb04de50f42f5910483f7003c2da40298002023403880d100520ed40fd806f1d46078c42087a11046092442290690f7a501c1468acb05061fca146cda70d1a1a446314249811a01c40008b7f00dd08463d48d5883f701c403e8e108397438486582f92061024657b882f078208441c081e10eb60e8a038c0710052442a038c08d00020c3403881cb042203349ee88e503f64b6c06381e5012108461e0835f10d620020f2c3bf1069072e038808d000202ec0f187e7019a0ab441a809080e30c3403892db0396079406188e503f700a41da82f11201079603881cb00fa1be404641cb80e241a4186808d00520ed405d81e3256a0ab43c08023108e07ea038c08d005200041da829f24a608440e580710e660792108c29f061a023400083b503c607949fc874a83f749c448041e58726060c2f881c70bd642020eccc6305060a042754097812e252208acda7022a49aa046c08d00524c620e5c0391201024611f8aa0811b000445180bb076a02440ef808d1cba03440ec90690f7a072a0ecc001114602ec048808d1cba0124a03809981a20ffa046c001114602440ef83b50306027404687bd00d9023603e80011146024404e82910032077c1da80bb0306071c0a0808d013200044518091013a01f4148801903be0ed405d8183038e050418685050e95026600088a301760ab41b29276811b0004451809100fa0274148801903be0ed405d8183038e109c0a0819115be494c2829081117617842f585ed04de0e5c3768f9f0119024600088a301760e94048809924e6412c0ec82a110021e0a0ecc2910032079415641cba80e0ffa048c1cb0002228c519809901220ed4384839b07020e2419882a10d1d024600083a501320a4400c83b507360d94131838901221a3c382892e813300040e5802901320e6c1b7838124fe22920e5c3a50522006418693f90396076440081e5804613720ecc3a527f2072c1868001114602ec1da80cd15be0764073839b070e23c40e341d9874a4fe403e80a7007200c40e5800115be084441881d9070209241fc41d9800201f40538031007220c456f92ed0bfd072e1868001114602ec1da874b055a0d940484115812e103c62082811f5d02661b683451c51025e13f82831b4e3e0493540918d0a1c32014c001076a1924014875f01220e545f2800f002e1d0c22c8db91e0a008c34787710e962bdc38988a4812300a43af8649000202640488be5001e1d0a048c00100521d7c04c86610522006432483b50cfa1a3c0b6889d06de23dc99287650ed20e041cb889d052200641da867d0d1e05b4665800106de045404886c5014a0f2c6198097176d0246000867d0176401c048800527f2497c40741158592305457f8c1316824c140fb8158813300a43af890900020ed46dc88a30bc2008c05d868f055a02641cd86d303be39743c780f08133000445180bb1b72008c15680290ebe0ed43478617011a1d941c0839701321c2492988eb0e95026600088a301760ab41da808d11fa09244524097813216a4687409383fe4a3a048c29100320ed434782ad02da18ac10c408d91de0b0c1638cd4805300043db86691e2200a433e8909076a07841c992b317ca1dc491088f2805300043db86690cfa1aa442084890c9219ac30a86011e22195412b83b507460e041c4868f0dee0244162809310021c1c0e5861303e200a455d8a57148616cc04c81e524b60a32014c2c5005228ac2a68a54805307c40e885ab03b200a471086cb0e622194431880d25721fa408a828d0132025c0468a39153223340fd834f26fd184e16280a515162a4c5188a4f150e169c3c9809906861f8c70341cb8c2629242a68ad681270b1400080930e261702049c36b047e44140ab40918cd219f41da868f00021aa442084890caa1fb4400870711f624140488a6b177a31245888c290b660ce40494091814a072c0488ae50a9a2eea048c091104a076408983010785072e5328a2d149602640e5490595fe30742a68c1a91f7184c58b854d18c11fb6334867d076a1a3c00088fb120a1fb2101c6cf12720d4c588820315c9241638981f28fdb0ed41b592b3035e1fb447ec78324a61d2c1bb8f9e91f72bfc9b98c1c8ae715cc30948f3817e071a3dbc9090c9200041ce83a5071219a43358f110cfa185447987b705860b145448ab503e22a2451b834f11f60dbc55986cf21c123ee400836511ef055c3c1823e8f6f000448483a5073a0e243348f1111e619243db42c9982a0b2452f47b78cd20004362867d076a1a3c3db8713100207ca3dbc001052200641b288cb0f6d23ce33e83b50176077c98281c70a0a) (ReplayFast.packedGroup 6 0x1ec2055c25103ee31c412a800126ae02441d2839d031a060c6e680d71ea6237457d8ebb072205147268475038d025e04b80d51466024405581df000220dc11486a481ab024405586ab012e060c20181df0002035435283930f021dec36d884703f903560008091012e077c055809b013a060c355840303f60354183830f0346055426e40d584a22e640b486a48157024404b81df060e02ac0d88e8314661f440e180011cba02dc99e80d48157024404b81df060e022c04d809d03060644055815f1b9a01dc0fd81a307323c442c880d683470c3c0aa80d682bf024404b81df1246106c3309271083d02ae04b8183013a00049ab809b03be0244128825503d607dc6388505004202ac06f81fb12162e641618f10815707dc63881eb0002393447187b106ba0f64170839c812f024400080ab0d561a94011867702be20dc1368007001e4974239809682bf024435286ab00022d7c9fc847303f902ae0af80910002068c0778d7d036212cc15481e301d602e405b933d01563c441fb82cc855300041d2839b061e31fc330865f0f9e15c42b08bc48347024415483af03c60c1c260875f27f2068a260c0910552078c18393f91e2237341fb80d688371aa43e384c08553057c04883a507360c3c3af866107624fe415485b106521f220e1c2f116aa0fda0d8c1b1038603aa166c0d511b6252a154c0910966068e6e682f101ad057e04882cd02be1a940669441073602443528677000220dc72a82a882bf02441668d7d1d060004128825503ee31c420d81e302be1ec478881a305c5106e0fb8c7103d60e943af86610cbe0f643c388ed06d10b3604893f9034e1a94066944107360aa6048800104a20954154835d06420d841d280cd0f9d0aa609186a4834f4fe4000825104aa07dc63880a30ebe0f6446a40a384a20e94788815f043502460008091034e028c15441a78122106c1cc83930002028c54086010b6616d437583d3034e0ad61668aa5056a3222166c2cd056e29da051c0910836028c1d781e114663a0c3dc8bf286f309cc1bc45b394ea16ca20dc00108362a0412a800108362a0404883630d1b0f4c2b3863e8b6b32fc16682b71509106e051809103c603ac05c8e83075e28cc3dc80010b6a0e540bd841a8b6b024405181e301d602e474183af14661ee433483a3022a16d441b463fa78e0b3415b8a2e8c033f2463d443388661802309c3631239180663d93c7022e29622dac38905e116ce54e82b5190110ce16682b72929106e41b80ab81aa1d7c17840a38122000405180ab0553057c54040ab8122078c05183af0002057c05582a907260e6404d809d030619a4134814103f61ee46a8852c855302447758091075e078c051815f015607fc000841b27f21f9c06682a914fa2a8220dc41f01e600e428e40ab803202ac15b8954855315d410b831f0d1e1db40fd838b11022e0a0afc35d04a9028e04883af0002057c01c82a900262a0491f825104aa3aec1df87b108360b8c2f080a501460f8c1c9839908664b7a154c15f1b9a02440f18039075e00049389457241a17842f185e50bd21ec4705825114fa0aa42d981fd13c207440fd813f084e0bac04d809308461f7228bc0db21d61a4c34a827322bd074631f83f882bf0744000815f1501106e002923f0a09074604883af0002078c20d81d1072a0e6477593f903fe084c1738a7d0b66035c20f847316fe024c4a3875b0fe9074600086690b6a074404d82690a2d07462da841b01220ebc0f1841f091207422dac0d701220ebc0f1841f0cd216d428bc517055116d61c993f908e6037c0f183af00fa0e1c0e380531039088e282821283a300049fc821314fa088c15b8c031766302c6088c070e6a07449a945b398020adc60f45178846106428b441f81ae000420f89e104e617ac7058c2c883700040afc2511d76035a048c41b012200040af8c9704a209542d980d52216185c1ec8dbe8b67000464b809104aa0944558815f1ea602f472e83a507b2442a20dc0910002057c64b825104aa106c1ec866881230004558815f192e094412a81f71d7631c406a806b012236ac39f838101320da43c3821b001e0ddc14987f51f3d02460008ab102be325c1288ebb01220352188c1df03310b2600082511d76252a161c1f718e21d7c90682e282bf057c0008ab1192e0b2401c920d04a209542d983d9063208345cc81f718e207ec16181fd204a27840ef839a85870954128830d05850b260008c9702be094412a8ab10b660f640fb8c7106c20334190821f01320c641058b9903d6035c57d8f53017a16d407381fb06221db42c488e70736024c76483870592388a2dac001083e41d495f8273185916ce0008ebb01ae373426ec4dd03f9035e0008f3d120209cc9ab80d689d717ac485415f80022ac464b825104aa07dc63884eb1732083418c8099073a0e940af81df032207ec4f0883128ae3442275c001192e09443348ebb03fa240426ece0b0072178c92e43d98ebe0b0a1e5c779070a0cc2171c7870f610b2613982810fa90b0e0fb8c7106420d84066868e85530f64140941c843f1d8434740299d7a06bc01441fb81ce037c0e34099a70a0b2c43d4091874a01ae75e8e831cba077c014caa30bd61ec2000c0010552024401493370cfa07ec0358031043e0262048c001055200a404882c300dd024600082a90052)))) (q (q (ReplayFast.packedGroup 6 0x6ae0008057007e018c0bb9441074a077c01781ab106e1a940f68781004619e47688229052612bc00b86b926c106ae02b9441000200fc03183a503be00bc1ce83b102ee04e406a80ab267a005c05b80f10f821a8434d8146833710fc809415f82be09cc654415f9c5609fc6ec413980c6070a06ac837007e36a406a413791923a92039c54916c5015e02b803f000201cc558837b075e34ac972824f00922352039c0570002510403941158e4602663b28615103e199204bd3150e4e1c2410d405b8136162202bc0010d1a246c04b8e17000200fc02b805b0132078c1d788371242093c714813707020e4c93f94650052057a04cc0010f4a026448681150271025e000805700b600fc41b80ab03da033448d8097075e078c490868f035e078c1d78001106e021c6d380cd007e1a5465080e1038e014ca00415f9b4e0adc01f800109e6208c3188b411656045c5e6409780ae00fc02d883703da00041b480970766051407480e11242071a09ccff50506479209bc001106e093c6d5814502f5045608a85671d5102ae32880aa822b0b2c31888d0812f369c65086950271016e0cd805b1dd6016c0cd805700021e9404c890d1c2e00fc000824f02be045202dce5b007e066c02d80dd01ca038c02b81ab03da145c09b898f122e0e642798097126d06ae02b803f0336016c07280010356145c0d7cead0c4106ae06e80e30062248403e9479038e05041ca8368833700fc0188001156248fc93e8b5b075e05f642d87bc80b700fc07280e300ae000402d8e17049e057c48d88d9007e039428b852d019a422c0cd415f83ee31c406e80e300622484705807d09d5016e01f80dd01ca038c0318057019a00040af83af06ba05f429681ab00b60e8a0d5c3af0136246c2a7858880b700fc0af80dd01c60ebc02b80e5000203341ae817d0a5a145c018891b0356016c2b58427038d06ae01f80e5019a41d40cdcead034105f606e80e3006207b418689211c1601f434781c70bd617cc213871482bf00fc06e80e500c600c402b947f06d20e942f781ed0a2e04da09cc00121e904de00c82b3139d035e3a4922c80af000406b8ab107a604dc09c876507320e5430093770c7e0d4c170835d00ad04e600080d7007e49f499e800101ae16d409b8ab1075e0f4c06680410456180209bc00101ae2ac401f8669073239a206bc03f1b5204e4334875f026e00fc031824f03ee31c40be40d581aa035c200815e82fb0334347803f0002093c3c3821b0f9a0ffa09cc1370cd205f41ae876500020e549bb87c5019a0ebc410839903c600fc0cd80e109e606ac09c8b4083571f141e683c304ea3f1a0cdc0d503c60ebc70087bb11161ee438c93e682fb19a43af803f026e03341b483b30d1e1f346d483fe82bf1564139827f1f9904de09b83af1b9a00fc06e80e30cd21da43b28399029b13cc56d41379b9a000401f80e500c603343d281370cd21d7c04c824f1c722434347878707fa1f3410d41378002373401f8065019a19a43b2875f01320da41d9868f0f9a0c8c18e817d0355045608a914504e6437a08ac2811d81015e01f8057000218fc1e98601086616cc09b82b505b236cc408880b0f7e201440b814d0606066c1bc40d38c2a3aaa04bc1170c0502463b680a680831ad49ed403f812200fc355809700021a9433b80d303fa010423940d38002024401f86ab16be0a4c08a800f08e50106002800f04da3e3a01fc09102be197c0008097007e29741ca826b0cc20e640528e61058a1d7c3b283af002601042b8868f0cf61a8444580d30b9901060008a5d072a09ac09c804082bf08fc30a815f0122000404b803f14ba0ebc009841b1e2236fc33586a104b6357c322881f0fea1c1c95984b7035e078424380a507f20354002841724ba035a11fc09108361a84788815f047e0b34164861724ba001480883f8859300fc04b80010122297420d86a1047e057c4178f11042a3984164830781aa105c06b42c9a67a19246028771000e005c4a38393025108fe6e683068407003c49d415f8122000404b803f14ba0ebc06686a9047e000404b803f14ba02440af92b303c2033410186a882bf000404b803f14ba0334020815f0592373409c42c9800200fc04b8a5d019a057c0208e6105920c1e01f8001012e398452e83af014a36bc1c981910ffa251a0afc3bf075e19240af836a847f096c97042038912195411f820285c31f1406a871b0019080e05280411cc2080c2b942c9858a1f14367886882bf242455180ab038e0c8c347413981aa1c643e2403f812e004c0488001007e0ebc09c87650ebe198432f8613019a1a3c0b6815f05534974128800511a9069e2fa83f90e1613420afc0970026024409c865f0cc200fc1d7875f0eca184c066868f02da0e6405282c882730954788803f00020d7409c861724ba20fc1284139807e057c1d78001077e0d7409c825105c6060c16441a386ba3aec128415f812e029401f835d059104e678886450cd609443d8838b27a24b7206bc71104e609fc7e540ab871209aa01fc0ab01220004128825503ee31c401f875f0cc20f643c3949f059100fe000809704aa09440558013073a035c30b8f11059a236c01f88dd1b6d035e000809704aa02ac16483610272159c35940d5926a09cc13f8fd281570004128825503ee31c4055875f07b2069c3c3818d0306) (ReplayFast.packedGroup 6 0x12cc6d48139193501ae1548003288201ac3dd86a906ea1e040ef892d074901ae1548649290607b40019441055e0954128836111ea0b141d28e5f00d50b16330815e855f0aa435089092906000c03180e901c2071c1578361049a4c14055933d0d1e005c3838146855f0aa4001864903da232a154c0031a621a9498c86790526003c1548255186a0942154c0030d4a34c40f686ab0c9a4c6414980070cf20fec00783f7002e0004074837505520d840a385cf07ba326a154d4510e5504de33c80cf8bb63b42051cf23005f07dc63888d524660b8a001c2a9005e000c99b800104aa09440f581f718e2028c0b989590d56393443880cf0eca198416686a90f0e0b2c09b831907220e6c04d809d055e0f8c4f240cf83ee31c44388f11043604dc18c8dd681470aa412881eb005e000c99b80df01ce0b8435080cf1e220b149fc80a2819f07dc63880cf17b90b86154825109663d4c01780e700064cdc48d86a51a9e048c9198168858b026c0c1809d12150aa6017827581ca1aac6e6825b80020356354867b10cd023e000808e805f096c01780ef096606c46be8e831466000c99b825104aa2f7419980cf01a904de0f1835d0f6103567a98bdd09120004170891b000a003c3e885050d16497c68381e30b86387c13a40cf83d61d943b4875f0cbe1984347878702da134415486c10a4100be06a8001019e078c354802f10c2219a067c0d5253e04dc12680d50f760da406781ef0589033e09b800304b603541b4824d0f76380406742cd8cc216c2067c06512362f7440a8713019e39c43c44137849e000c99b825b060603547268e17026e000416642e1923628ec82a821a859b218416641379dd601940318e190cf602f475d81370bde0e92166cf5318a90356001825b09661a840748da901c20b34181891b17ba0c1c02082e109e6065429084cb057639c406a4307860601943b283990de60b82166c25b0966018c0018303038607641664303800239bc9f88dda85c3019448d8bdd0a4e14ac26784cb0ed239c42e182bb0ad21e22166c25b0966018c0019337049e3d4c51d82cb83ee31c410d8b5511a90b264368457087e3f7a12dc0031a61035603280630ad2022424640038006035412d82c79b9a0ad60008c9484b74d5c05d807d0c92019407187a281ab000c12d82b501aa4c14102929b06d103566be8a330c92520c0f680ab154603543478e5d03c60da41d2866102d90ad6001825b00c6093498282b4858b1dd419842bf8c2210f215bc41d23190ad604386ff290600046d481c31935096e12a825b264a096c05d82bf00ca3bac001800124be401c6658d9084b7018c001824f0c923014055948304b61eec46a87750659096e05594830d4203a446a868f064e0352001d31904b60ebc0f18eeb06ba0ad45af8e0b28f21a9c2f585e307260e5406f92710126000a15ac25b1dd60d740f183af010e1bfc05586a50d56514433c864d05261b6c1ba823f001e005c1c983951466211c0a393671b4e170c0008b0f056a387c81a8e0d15561c6446142b58b86274c21a840b23290ace5cc8368856309ac141c78d0739096ea28825b010e1bfc1b4891b1476051493a8f5310920cc2140c60d0c1509fe191836884eb274c21a89d30c7612e212dc25b1d4a0952139d173082e45fa12dc24f1156021c37f8f531481032e07180ca847f02147c3422ba82e2c420fec38105d217cc2f841d994760da20d7c14106c905f61d7807d16be20720bccb2716ae32e2095c17b1a6104560c88092819703743518424800731ac0018e0b070e17cc44a81c7019614d448c40cb87ca1c543c680030745015e70580da807f1454390400387621a3c3a8800280472c7c6fa8e56800300fc011806f0046000401f805701963a9464b83af01c600c40d78ae68197008c01f80571b9a00049ab80dd01ca038c065803101a22b9c0958c97075e17743de8183265e120408a80cd10a60b1c1588889196d045601f805701ba039401180d10062038c57380010256325c1d787bd03064cbc24093571b9a17747518eeb0fce4a3c0be855b022a05e2095c057007e00c40118ae701ca038c0688e1902560ebc0d7d20d0f7905f601180011172187a095c023007e015c6e6800126ae0344233411f918e05ea02bc03f004649cc0008057106e09b42f180d128ea076206ad33d1212520c05b81c680af008c01f80d1000249cc99e80d4804700fc02b80230256047c201817c823f008c01f812b1b9a022c93e817d023e01da0bec031247e49f40be8b5a82bf15c439241378096069c347412b8046015c01f800102561a9441b927d052504ae011803f000249f46d4933d060d008e02b803f0046033409580e50d5104ae02b8023019a00fc032806302561a94354875f0966497c09b82f107fd04ae02b815f004604aa0afc05702be0e8c1d88023019a00fc03280630d5212cc92f81c307fd057e02b81df005e008c01f8f111cc6057c0d5c785037e247a0afc05703be00bc01f8023019a1aa47888e63057615a4032925f01c2018c000815f1a9e123410d81ab0c2a093c0d7937707260da20d7c08917ba243c73841ab8cd636fc323808882bf008c48d4137a906057a011c03f00ae008c75280e50d5219dc7688765026d008e01f806500ae06ac19481af106e1a940f68023095d06be01f87650cc21c9492e827107fd)) (q (ReplayFast.packedGroup 6 0x46aa22bc45d08ae463a268d177088a3f6a267d2751235132e1a98d3a89830d341a58b9280d301a42608b3d066a2d2a260c33f0696331a25cc10b038d0ffe1ff8b0a89672d7419e8b4682cf0d5419e8b48802f005c0b38da2893b0c8c55044678f2a37ec447444196ce154469e41b195ea15445fa40cf8bb21a9433b80ce82cb162c21a816503610a1e9018287260613b20d8d3fd0361079e08484de8363079c2d185a517cd066e0d88cd7033510fe2a4856316e510f69398e9d0b9210ea219c66111f21342201c4331c2e100c21e824e8807385c201843e88671aa421986aa887f51442ec89150f1a176a21ec1f718e2198432f88cf123910ce3b28514883f0d645e1441381d203840e3430383ee31c40f58302833b104c34741138226067220dcae305cd103e1cc8368880315c47f843fd8cfa32d21f9c57102be1d6434743e7870a0ba21ecc005241a141210bc505042d0f3611290408787026c04e8020874f0e9442c839c86fb127c99a40a981520e92163c1f7042a0b16638878683a317d40e84275876609d42e942bb8b960f6a13ac7410b0506c68fa8cd7200105560da80890281028e1d981410042071c0858330805f0e9c4a64003800600bc05182bb073231ac1e6400384ea028c001865f0eca0b12001c02f09f209d477581e30782028c00180011e22383c0aa81b107460b1c350884107a6085453e901107e50b1e0f193250d52393407980ef02e619dc55181ff1b4506c60aa80a31c1e3c4401784f904ea3bac0f183c1075e000c00081b10d4221041e9821514fa0b1c80883e6858f013c2c8818301d506c605180010b62185c4f241558786028a017c02f01460b1c7078f11057609d4001800107b206c425986a101be0df439692e50e56179c400870702aa0fce1f983e686fb06c413a80a30d420df41e9c6151c8e0ff21bec00303870df439241b184ea028c16383d2805f028c1638f1104ea000c00083d91afa100430b88db005e19ac99b88010c8e085437f925f036229f4002868f03861c1c1f3c3e7232e10162118f6088030f6415a43ff986e0cfc61343fd805e1fd21fdc45b0882114c7fe43d981460b1c1e1c27507860f4e70782bb0eea21342d843c3814612cc1638f111cc636a416642c787860f3416380a2879b0f0c051875f04ea35f4330865f000206c434785710016497c64a43c38146197c3b2827500063a74162438386f6359c6ac859917c50dee331849c86471754a1942f18002279213ac0a304ea185c01783230146185c92e80050766217425982f1147509d613a82b48647000c5bf832286db2c1c6278c49293a311a191c0030ee609d41b68322802b35fc458840500290de620884171df10d9e8a18ff504f243721abc01f06ae0d241a88b6a86af0d5c5a0435b8e1e18ba1abc35b06ae2cca187cfe9219209e489c427584ea028c18786a100020dfc4308c54861f1aa4259830f0bc24a1451d80a3000649cc3b99105260a4cf41b3430f814612cc00192731a0e3a740748da902720004017868f061e36fc48d87130ee60d9e1b5800c865b310c7d3430f8cbe1da40b68e1f0f0635242d6830786da055a170d0b923220bdc8b242b18762071a135c0011fba42e413c912c8147028c35542298b1a2fe209bc65104d5028e00184b3014608a409b933705c21a9433b867901be039c07283b30562000445b87e71da249dc6a783e714fa0e9c47085db07390b866988137826e01f498c82930d4904de00193190d4a0a4c003800f00da04da114c4b3000208a407280e708064c64352867916be0c9c64582b1081e22da158c47324661642114cd31056204de0f680a314664c6435286770452078c0ef813707490ac60f680030bb24414982830e855f311462442978002376c74d82851c5d09a603692730f7a0e1c13440b5816a160a141c91b14763d4c2c1427b95fe2c141a68b14845b09ac448826882ab0914117815482fb02ac17083b10bea0b841c3859082ab1e1c10a40a380060c1c07380df0806055499b80a30d4a3bac1b5891b17ba05140fd920d000a34744398b1a81470ac40aa8327266e0c1c07384b3000609ec1b380a3011e08b43c54155a8a20c1c1588003000205540be829706de51440be807d080651441418381055e0caa141c2830be105f6001884102f90a5e1b382970baa1e2a14bcf5d22ea103c8bf427b84f6246c1b7814524fe0a5c1c181fa864f0004659415580fa07b406f80e70966401c0aa826d000a17ac1fb4323a8662a8213dc0011cde3a6c13d8e2e860f34c40f683070bc616fa183cd310562000c48d83071082078c56043079a620dbc18388ab070249fc66543078736397c13542b181ca12cc0018d3105620e04a28830710820c3e352927305250c1e1b788ab19960c1c7a9832a85630394698945108060c3c98c82b0861f000c42086db0d490c1e51d834486070834035415580fa51e40aa857a85c309ac13485eb15910b360008c9a855f328c35242a99b9a219a09cd483060501ae32f866108d60922017c75f202d000e001813900d60b1c01742479b9a325209cc00300d600bc00080e51b9a0352017cea50d563c8c98c825504a2039c1b0802e80d7000ca2082a900d64cdc181813914663a0c12a82511afa0d8416580110fa2091a09cc2a9000604e435486430f0224b43fc866a827301ac18182a90002) (q (ReplayFast.packedGroup 6 0x183430a87650999042e085810705620ba21a3c4df07c200d431e845706d60c540ab8b41088a2bfc609834722fd115e2da83e187c2115a18ac315216e4144180918288af0dac29385cf253a12645a04445968218dc69c4439994e312c3188c4c87c3019c1f08439087b07342258a3a87c314d41f084399cea0b5e16b841709b9101e19b8b4e87c3386c2d884490c262982196c32d1fba1bd48c5432d865a117c2308fe6865b46dc2318fe282cf0ae46b6850102cd0ae625988aa84fb0e0469841cd88720732108c5010421089e1a78349066e2d12033c00100ce089c42180d1a352102c8c940678002089c06884df0572019c13e8eeb10861114300427d806a3f6c85b845b08ba45f48c08f0304fa414439685cf0f2e460a033c2b9044e00d406884df00ce01240ab832c8573089c42180d10572101c21e83e1088b422c93b8164887b101c15c80d11dd6137c3004407844e210c0688406883f191c3cc42b9844e00d442180d109be019c024804502ae190c2e69277090907861d787a103c2107a095d0b720a20bd48b140d1857204ac26f806f117a38043dd844506de034442194750bc6186421e8b60888b078c3dc848a81a3005426f82b906de0d9438480d1088a115a221c6e515f10ae603782b9075e1eec70081e30f72137c6a8441f82fe18921f0c0bd11bd0ae626f82b9079b312c2558c488573137c1e680d105724fa46a843cd86de0d9438483b300de3a749398ea31c021eec157841f006a14741e6861907c23fc41d343cd80de1eec700803500da1f4431e884309be0f3421eced121150f360e081a109fe0b5c08b83cd205d107e095836f06ca49cc208841f00de0d943dd836f025649cc751843d18aa1c241d984790fea15f4327927508762bec93c8330887b3a8c9398e9d00de0d941d9836f0dce1b7c2a987f52116193c21e843b0c5a49e4a23441f876610da157c3b3055d10460e1836e87d71c2439241138a7e044c27c43ad83e240ba1abcfff089e47ba196d07f094e12945364315918a40bc17e906085af183c86242af8efa0c54198428f9c7a524c34180ae84f70a3c57c423387d6458a0b2c35704f6107c1d68c3e82973b44310412b800201bc3dd88bd0822134498681e302960e54095414b8296089c421806f09a24c346959463006a22f40f188df016e104422187bb1ae6137c69881ed046605ec2ee83931b4e1ddc157832d05ae0a1407a8165117d1346113884302961344208806f151a00d426f85ac8b9320043a545ad9182180445583650e123fc49ba872489a31044037814b044e210c54687bb09be23046988601074e0e744558045016e02ec1c083650ff61fc2208cda9044f089c15b4315806617646e442b7862a0adc8c443158822105c8d441f3a17a459c17b91a282970c540a580d103e5089e068801483e72a8451d836b044d052e0a585ad0c8616b4037814b10862a3426f81f31a9e0dac3a984d08b5b3bd40a5410382062ff218ac06f0f7622f402485ff123e28ec3bc874a82970b2403784df02960c542d68b8b0b910c567018a3b28c5052e986848306de2e8c8bc917f02960c54319871e8853151c21446438b6a16b41b58156879b08941e6911e8c7f415c18091ac8c5f194432687f48c4320041b2461fa8da1fd2309c3011ca1183e82e8301237918363b180d28c07338c54584b119c11266089867488a3026439244458e561c941b283b30131110e2288443088a3f9a221c45d08863f7a228cfe1233611448d54445888a4682247c5eb113e4d520f9c1f324aa2a6c3018499091e18cc6c046039fca11148cf446f9fca118c8dd444b88de5284731424987660922224cfa72172112c85e443988724e247f344398892180a21bc64b087210dc3a287f48c172f645ed8aef17e20a745e3460388a23f7214ac2951a61145e0a892ed1739101e8bc917f080e45d221fc43f0f5e2dda280c5170a0213e2300c1a111260d540a545fd8bfa2e6c5d345fd8a8e1dba2f3c68f0e4208ca2e9d0570a1246b229fcd190ba6105c28b42d79aea431a09fc53f0a7204fc16b45dd8a3a237a1ffc0871a61059e1ff81671a160d0c3da45db980e30cc6258b07053a30922ecc1df09a913fe5f5888717f512ce2598d328477356455c84b11ab5088611d84ff09f6462a0d2c1a50442140c8dc45d5827224922e4c5c92319174e862918d237a45b4358860e8933126439b45cf8e3a45fc38c91828b9b495c44192570bfa1b622e4d117044a42e22dfc5e120f116d64218a3a8b67417486282f522d916c68c891a308963fa22d2ccdd19c2153459a45998e46207c2e54593a2ee3f6c22591728b13158442843a98752230a2bdc00111690a760ea829c8ae70004645419b8912066a014c29f0051142e2d485928277000409d402d8a1600b2155c5f30555125e2b0849687cf1b0c1f34561949a004a1ddc0010775156e330865f0006004c1f242c583ee0b122acc3af103914d63238258853b19cc14e452d80064b32169c2d3159d0c961d98324879b0c041e6905c89a313448bc42c9859221b48cd844b1fc1032606481c68a2f42e48c782851fb913e6000902f20be0a147ca44eba0a642e417a916489bf000c03744dda32242e418090528967342425943fb8336485c80c844b23e9066e1fd819a878b13c41e291fe88af115c7f3932d1fc1115e22b918908c6) (ReplayFast.packedGroup 6 0x6c60d885630a922bc2026ce03042632d4026848687e30fc46a743e1809a12121adc3f106b50f1613b8419082e372a003c0071ccd0a766698cc718f22cf414e8cfe86630504198438399da163c66d435386a6337c2c68ce0823b0dec08e8382877749d42a24379870616542d78bf686db1bec681436797fe165c5fb43578ef21e040ce43538b42165467c435185d22e5c410434f86f209da085c10b05d506ce0d9860280db33dc2a38b3c80cf08d40368067085212c459e41b3836621521a3cc7319320d4c58e41898312234a1a2c215058a1cfc0fb8c71042a084c11182c5001e00444404341800604d609a86aa86770cec1a0834d066a345a19dc3411a160cec69d4135826a12da1a1c00f17c90d065a08cd10682331219ec4750b210ce61a28e8881030204419433797261ed41a68b36865f45e48b984151eb9097e382825e8647094c00f4155837a0552189c323065e0c4c5b3432f86a60d2c6a343258e7e0e6a191cb4119a60d6459e4313869a2ea2183c769267101ce220856300e50af637086e907c908ae29385330455044e61f82bd181d017e02f811285fb2d042ab855f1679044e089946e85f7111c8d042f388463dfa172c053090d0b6e00184b685731d94335425f8e0e0fe2115c5270a5614c42e342298456158c2a88c5c844f002492e41cf9ed23cd41428f1880bb01745bc41658cb60432089c11302c9017e113805f16660cf4597405f86aa0d0c661405d8cb22df200fc49d0e5a0c8c1c7805d00020c8c00f82b91622155458585191929017602e82e50ac615443aa8c5c80bb1cb400f8229048a07c402f8b3d0aaa16f402e8b3680bf158c2ae855119de33dc02ec50f00b9007e00f849c80bb49d492985390a7618ac840401f85e6007c93b92e505b6000c39588010e0e08a402e81f1039e017c9298f7908163dc202ec229112e174437286e704be017411542db803e0bcc11482fd03e20b6c9c086351ef2018402f8b3d1dd60bea17ec01f05e64b9417e83070e561b9438385d0860f08a412f84230832477493883671fea514c14291e484bf3ddc7bc8417083a102c7b78f751ee2097c93885131ee63c6c2c0844f050a0db217ec6150dce1b8c62d88ad0cb247942118f7a85e70c8c17942fb800215542b18b37167e2ccc37284ab0d322d0c442882d07750b6e16d8cff167a19642ae8d030dca33ba16dc5550ac62cdc37282da85e70e3c15c82e5962215243aa8b0c8573158c19c82b91a5630a215cc34b0ac630ea00fc72d003e2a84409800103e242da114cf390846437200fc72d12362a844098229003e0cdc1a88b4f147649fc93a832f1ea621240a842b185fa0bcc85a42af81762a8a155c1bb05d90a1e8588e6484fb396473d42698e5a2b6a114c91b1542204c71a801f06a2101a0d9c4a9094a2a4a059c1e90b4608a2050d22b016613f4050419b83360fec1348356823b06cc5f7411b823a046c576427b8eb20922134c4611b4909665b1854b16d508460c78187038d00d6000803482af127c64f406f893e33fa01ac25902ae00d4573804b00de0394001803128ae3b4442b8d5101a1055e108806f006a038c959803515ce012c0ab425980de00d4573804b01ca0052108c03515ce012c018863d14760c1c550416382c60b920f3c18d0306071a0f0c315039b173c5a041bb820e12e20c0c6a3025d059e14384ed0a120f120b2cb01066a2c1201ac0010069055e51d836a82270d3c5a6406d8bfa11a2033ca93146215345484035a4e600d47518e9d00ce1e840ca81e080cf00d40198ea3025e01b4025811300ce1cb428f8c9a80cf044c01a8ea30f42019c03780e9006601b426f81651d123f6c8bf87bd030245f421c846108ca45cc6d49180822700d475187a100ce01bc074803300da044c1d7813f82fe1ef2089c0351d461e84033806f01c203a4019806d008e1f040978e9d06de0d94384926f055e39e470e928103021794a3a8520806b044c15880351b121cb201ac06702260ac4a3a86191d4636a401a806f01d251b4768859f04d234c2089c1570376044c037813f1dd6059a09fcc9b02ae0d941d7813f05621c8c0dd806700de012c239825882af0ac448183b3027e06ec158806702ae073419681e7086d055e033806f02260ac43848157037608420abc3b301d203846a7814524ea012c2398157082509c66778563166d079e1898471100106ee09f811309be1d9413d41578376079a09fc2b10e4a09c464d411382ae019c08981cd0896326a089c13f0226055c75185a5055609f459d42ab8b66105c275413f8226055c15880670e0e0aac0e6832d089604fa155c11302ae3a8c158806700de03a407082ab1dd649dc15c8e35065e49fc59d8325267d0aae089815719360ac4a3687071d3a019c03784df009611cc30f8259096a0fc42e587470ca2054478f4259a4a6179c69841138562055c751871705f609640e6811284b3149c29582590af23ac2089c113055609f417642fba0220ac20abc2b100de0d1c37386e50caa019c24484df0886522c5b28645113e123c30f8eeb02ae20042ed84490b26386c17d946e868f0ac4037806709be1cb429a946d1da2038425a848704e21142158cbdd068e362403384df1d460d1c21e8aa70562326c1f0844b0b66073421c443d89be019c1a382b11b4e10f421c43e1888a39d4237918c8563))))) (q (q (q (ReplayFast.packedGroup 6 0x68c418420d80060b7433480d70c36027412881eb00da077c079851d12b23a541b4839d24760c8410682c30039035e16e8197013a09440f5806d03be03cc0b985051d2a2564001866901ae0d7418b839311aa0c2496f845507c5035e001866906d20e7491d832100020b0c1ad80d706da15ea16ec2dd061651041cd873f06c20944162838d03fa0ca476882eb267e51f21c6c30b05ba51041cd806d071a00e4178438da41a0e321c8c07d257d0e36053807d20490c2e16e806d061605cc128875f058a0c5c1cd8369247640941029356862f05cc0f192b508ad0c2e128806d02e60b74185835d06320c841cd80a90e7e01f4651868e861701b44ac817304a20b741b481e3072a4ad4185817b03460b8c3b0873d1f3e0c5a185c31903c64ad424b42dd80da0e940f1944106ba4ad41fc825112b2068c315891e858702ac1ba868e83af4a6c121409183ae0774599406d80da000c128866901220c8449280e79dde0ad2048c06d000616fc22c928701223a0c1888251071a0e443d8800f0022078c99e830b015102461c6806d0006037c073866904a20b0c5cc81e705ba0242161c391000a0b0a1c8c123043618ac23c4243848609421c6c06d000616fc22c80bb0b120ad21b9c05d0ac603d2150c583028a0e340e3405d80064ffc001805c80db0a84128805500da078c0d18d6303d60e8415a42a180da0d740f18251054203ac17ec0291a610a86036835d03c6094415082fc862f0dcc2bd42fd861249c415a42a1856a094410380df00da0d740f1943f007248340fd82a10a7622ea150c1eb0542016c1e183170a890a8601c920d087607fc3e181470f020a840008539072212641d182fd0a1a177a1d0c03901be000c9b884b5062e229c0a843818a4a1512115c22b0a4e0e042954317862e07fa184c5e10c3643ec3d842dd80720ad20ecc4a908161012036c25103b22bec808806d01ce07641288d1f15f6015406f81eb00b60e941cd836924760c245cc8321000207ec10f835b05ba05ac1b941d980da039c06f825103d607641b08efb1da20f64103933f08b60e9465e83a10a5a0f0c22481090b09116e77d87250ed61c1c0cb892903fe051c0fd43d986c2039c06f825107b20e941d381830b0110ee3bd830d267d0f66073857d01360f64001821b024623542f5843b08b516065cc82e304a115f61cd93f9074a1cfc46a4381889e087a036c25100da48ec2be80bb1cba0e6c1c08ed1267d01b65198e8304a2000c2c0857d017639741d3839b01520e24150868f0e0e01b41188557096915f62c0836104a2111c0018d3107fe02ac46a800f194615f22c0c25100020d6c5a08da70e320ea22bec01b096901b60369011087901b6519833309123bec6b9876b0b163e7c273883900da33ba2bcc0011a31113e29886290d7a1c521fcc173089d0f361c08460810b0214317826e847b17d41fc4237846e08f20abc1570799157e98983e31a62178c551455d800612d22a1c619210d10ee39e843a871b02141c685430555155e21e84488aa33a0c05445478006151c077439fa89a0e7a254cf67081a465a1b9c4a906e5125624a8d128a970ebc741929b0445151e3cd80ea8887110c1e7437397aa33e42ce8ce083b70dcc0ed41d386e6151c0e98aae83f32a7c0fc8a828a8f0dcc0ed8b6683f307e45374237846e37ba29fcc6f218914ee6a785f88a6b10bc43744c7898e2cda27bc61509ed144e10292da87070e0c285ccd10c7633ba081c10307610d6e91d849883b7076c40c409f802600841ad809e87630ec435f4189814a00dc0c4450188b2387227bc4590de1110e0008498886b110c243416d82da0da21b6c36d0f221bec2c78cfc82bb057421a8be317fe166c5fb43c9999e20e467040ff825e394c07f435b8b0e0442035c3b300d5058e32f83c882bb142c0ae401d803a058a14bc68306b504e609c8296805306dc01442a38c9a0a8a276c1ed1281126e0f588f488570ecc2f743c983d6233a1b3c1eb121502ce21580b306cd049e1e486390962126a092c127024a008207fc0ff0a8113ae29b81c689b7201c04342a385462a8a1c1c353070633ba17ec2fd113113462729240896712cc5a044cd8b1e2e9225cd27f079d12ce1a38359163111860dd82e682bb1e9c230408982ba0222254cbd10b1e16a45e944a7907a120434183f8894b136c8d2404da4a62e74026449d8ba6469a24bc3e70aee0b8a247d1af20b613dc8dc41aba8d606aa245c4cf06d112167a9848306f111e64928f4688e7160c2a2447196ba158c694413f831604fa1f4c3772791002600483e887630ec4173446f882e3b8a234c277082e3a5a232c24d0069118e1208eba8837148420d84e084830544120443d946a030c06383f4848310f47a985e1048111866b8859d1b4105e60bc8a7f191d117629e854488b7037ca00441b965a14aa152d4a910420a9420d4457875e0d74227c7b104a1112e3398c7884873a0c3d84237848608dc79d444982a21f845ce444784a20d8475d423da172463411e8f5e8887031410d437b863252a2080d28f16da03fc08081fa86f32bec93a8eba823b0dec1bc811c88830c841b440c98a0a0c7c064443d82a23d4c24b8f4b054d10e61028250885310a499891a6885318747ee84531fc1105653e85d0880f42fc8d4823d1ec50fee86191b5047a3d92041c0831a0d) (ReplayFast.packedGroup 6 0xaf417e800300261cf443782c500fe0c8a117c39b07460ebc49241f988be0bea089c79d0b4e133206bc277075e044c06b8c7103ee093a089c2771cd608bc0018c7107661e141da83af0e4a3adc0fc8113067109de3ff83c50ffe09dc1a7846f01ca0b0a1adc001117e3f8c14291b686af2d6c024812e854711fc1518480837306d40dc811e868f13ac347433d803a0dba19bc01d04a90bb61768bb917690bb608b8c1885cb1d9c394427984060202106c779058a0832134c6af09b104861da865f0cc2000c00986a102420d5c21e92db0aae145c104816b072e156c3b483950d7a0e7a115c00108d10886841852083f7191439c40d38eca034a0dfc6151e5e2d943fa80d2835f00048b841ab8e121ca20c9c18d067a079a0c2c4b3068e0d341a58b2a82ef0cdc0bb84c1099505de5a0835919a105861dd8368829b36bc176414b8be208fc0cc40b1951e31dc6768cf101623332097c24f006901de0b0876a80db06f41724011835605dc943801080770ebc01d86f280230044775806d0022510401a841880db004430a861700da0ebc0f1807706ba0eaa03bc36b003a03840a640118c2a004403b80d7876651ac1b4407780ee00440bb8615003a0dbc1b2870908a101de008806d02ee185c30a85e90bca122432a80e501d2038401a819309e609342958001044201dc1b4847305560c6c2b5841280ef3b441b082ad0216182c24c8cd119e238fc63b401180da185420280e501d203840c984f3002101b60bb8669030a01dc1e581ab03be185c30a85e901ae19040cc875f03c209a4036814b06dd035e0c281ab0bd208ac0c28077079606ac0ef86170c2a17a42f283971c3a064c09781af07d60dbc06b8065049a038420982db0282160c4048535083506be1b483650e4a1c1c00e806301c20b3a097c1ab079601dc0c281df03260e5c2f28e1d0c2e1854097937717ca4bb405d800710de071c290841b0a662e742ae412f8e5a17a42f283d124fe077c20280e108261ef401987cb02aa04bc01082db085e106a0c9c615076651aca418ccb06d209e20c2c1ab0136200c0d580e5080a027403b83cb0c2e18542f4864100da483404d809d035e07ea03bc1ab02ee185c30a85e90bc219a42dd81bf0116064c0c280e5013a026c03b81fb080a109c00e9221082906fe0bb81ab0bc606fc05d8aa306b506fe0bb86690b7206ac2dd84391f8a18542f28511037e077c40480ea837f1e140df946b08b910e60d581df0bd206dc0f080ea879705dc79f422b9d0607862b48034835712fc0bbc009080a05dc0198003006a130c127417780121854008c001001f1cb40f040098832178426f824d0012003c2c1949302ee28ea007c41900061a8430a85e90bc608ac9e4800f00220114025837705b6121c91e818b03561352175c79f16b508ae30a86170d4210641758001000614ac76f852b0a4e178409c8c9b250a524c29984752022084411542eb8012106430a86170bc215e400084991936524c80888988013106400185e50796002417543cb88321a8400184df049a17941d9831d0636002434783cb05d9106630b82b4880b095400f43f9a53a51349e543ef8d0e120c3f0924087c3025408643df8cfa2d9216dc2db096904861da868f0f9e11ac10486b681f31ac407c812087b310ec2a543c9806a007a1e1c03501e50e861d083ab0a3e2a848088228875700d415a43a18076078c1d78001025a00d409781910d464a6c2af8c94807700cc01d82b4871b34a45bb834b19c109e66ef8e3304f239ca1bdc0030342224c19f84930006068419f849518710db60018d5080af015c460435ba50e34c218bc03309850c2e283845f02790c26347831d10410bf6360819d09c10b8675d83e104350b7635084328587012c9e44297882e10647c4426d852e10ca121c2791ea10836190821483af14142ba4129946603ac05d817a81cf02e43024043a5b61a1c021401d803a0834077401d800601b406b80e706c2040400e85bf03be090a00ec06d01ce035c00185bf28820e6c1b08459249a0ad400187990076185c324801d025104060c8810081cf075c07382f0846319cc31341d781ce03bc06b81d701ce077c1b08e9507f2178493841d781ce01b404980ee8207065477d876a81cf039c0ef854701ce064403640e780da035c1b0812d02020ddca208003074a0e6c39f90110ed608c428d8ed1020612d411e801b0fc21542048c091167a075466940d7841a03bc106800301ae16fc07381e306ba075a073c36901ae000c334875f0872094410580e7057d035e06b806d1e620ad206bc20d14663a0c036825103d6035c3e882c31cb9035e128820d091201b419988a905ba0bf48258ca304da0c241ae843906320c84043821f1142000406b83ab05c10c261b48029253109b645482511946146c97a855906d210e413685e307bd0bf61068d3085bb09441068a331d060e940f1835d05fa071a161c0b702490afe347832111a9090e6b18242841b045403641a387de2e9a0b9cbdd16b2246a06bc3c90b161daa037c0d7094201ba06bcce10956338a036c06d01de01b416e80d7013a077c10e800304a205cc4ac8e9501e607ac3dc851d01ee05bc0cb839706f6000424c81c1235a127482b82bf217d035e03682dd03be3a5412880030cd2035c1b08447061249c441840d785ba01b474a80d7041a)) (q (ReplayFast.packedGroup 6 0x4c61db837b1ec610348c940f78406120c6c9832e81c7007412440a3803200dc08b815901fe02ec10e806300ca038c09880a325b61c840008bad207a3c241b6856d06e2109488c91ad22d2464c82b80f705f20b7c3ef82008147038c05180bb01fe01940988465048210940dd8203029209c2120ccf50a2a2f72051c0bb040a1c8478487810145080e1348b49066a2cda0acc159003a119416141598e5a2f7201fc205007e05da07fc159017603fc000903d09ae2eb472e939f193503fe0ac8003041203fc74a93b1273e398c40d40ff840e056405d80ff1cba016c21e85170a5903fe103820502b2077c05d806508ca15a407280ff06a210f428b82da81ff077c05d81c70006080c15782f1250e490412083110f0203fa157c3b7109605dc45541f78e5a0cea0acc33703be056404d8261055e4b5a0acc1df017600cc19282ef08ca081410481f7084a06ec08482fb267e0bc482582630c360f9400086c7062a1c0c0ac432580ca0f7217dcca314f50bbe0ef80bb076e1c84153878104c20b64031806501460d4490d87270a890b6600e825284db1a5c20d426986960cfc662411b82362f7a124c0bb0e420bbc15340a380c601940514159966e2d040ac8cc4822f32ac2b18b22806f00dc3da81170ace32b208bc037049251046048c7703c6045c00081f107820e4c63e8269190a0b6485a41178492510401b8c770f6a2f1c08b812d181200041d6403784921ed4136803703c602eca20803501d610ec1e082ed878e48340c0c419087100de0f180bb288200d4075843b078200cc0018005013a10e4153903d00020bc41ca803714fa0bb201bcf2920be4af41434033830200cc01b80ea84db32443da42499a6e158c3da4233891e0bec82c84ef04d9072e192876a835306a4562826c835f09241d841498396052413682f5035d052617b86d4804b3d7485b9183004a18440a481f522f61f5c94e887704650bee24784f10a1246ca09cc13905f504de09c813684d304e4134434782720d1a0c0c139030104c609c813084f304e413c433782720cda19ec139067904fe09c813e832704e40c940818272020216ec13905b9007609c801c820304e4080430982720c2211ec13904790a8609c82a0808704e40214129827204a215fc139057d0f3609c83cc810b04e4042446182721182146c13905190aae09c82aa837704e40dd42118272084202dc13900b5117609c862e877304e41dc41e78272079a228c13908a110de09c843688b704e42e44433827210ca22bc1391249115609c8598882704e4209419d827206721f9c13907e5074609c81d0843f04e410f404182720102223c13912550b8e09c82e2887304e43a5443582721fd2111c1390445058e09c8162884304e424d441b827223b220cc1390a09105609c8846881f04e42794401827220821f5c139103d0b3e09c82ce82f704e40bd43d182721db21e5c1390d690f1609c87b0876b04e43dc43b382721f2a084c13902110ebe09c84d4873f04e43de4375827212421a8c139091908be09c868e838f04e40e341e980064c641179324816702cc71681e91b1a16ac6c540998272026219cce031a3a422a18cc3191aa10bbe00186871a8a093a173c6490583004433542af82a20b6a156c5ab1071046e0b782ad16e2046c59a42ad822e046466d41bf827206fa08fc13906ea0ab408f42a38d5648d2144c21d006a29f2043d3e9010e0a8a06cc00122f1013e06c82af0bd6000406e80bd009e076206cc0dd064e037c06d84210ae502b616080ad01b108ae33e8ee6844b0ce425f4139800238bc09c8e9f0456186474b84231b7636a49388e9b050a376a09cce971c5e04e46ff83010c2200ac638822510be1f5c07d88771d2637941778e8682730a2409c4137810e05ec09b86db00da1a3a134c00305ce15dc1a881070f7103ee3eb88770fb200ac18086af01f609a2065c289019506e60db81b883af1e140eb418985120622036c78100d9076e1b0803483a7076c0e942f180060bc21a7c2190bda07ac2f084d1042503261d980c8834f1e140d3405b83be016a152d4ad05490ce633d82da8633000c25642fb803a0d92178c2f11b520bec17ec001056d0bc617d8db90c2e0bc2066c0cd001d0bee0088db885874b6c16d421783c60ebc01a8a7d25363a0c10b40af8aa602ba154c6171a450a0e380825284f719a422c8daf0efe0292136c00120c1048e7888e0f0cd613b4323846302a210d206bc0d70cc251d412881230d420c0c92e800500060b2c117c121096d048ea3a825104aa497400286a9264a19ec091836106320a0a06bc76904f6088406b86610cbe000c009875f0eca09240af840e81af389c06b82210d52000c25b822f0006004c136422f8442000c330865f002608bc2b8891a845f1f3c11742218d4219ec000886681af09ec12680d70d420bc206bc1f718e2035c330865f0d52126c15482210ab50aa631585d484f7035c13d86a105521de42ea42a984f61a84330865f0006004c12781f7058a31c42ad82bd04431b04110427b8cbe198413d87c901a909ee00180130ae2512a13bc53f0e320c3a06bc27701ae000c05285bb1b9a190213bc2770d4219ec00082a884ef000c05285bb0cc2197c00984011b9a0b0c295827704f6103a161c0031c0909de00180a50b761e7c6d786610cbe004c295875d0a46) (q (ReplayFast.packedGroup 6 0x137406394790af6114c11d408b80f223a2043c08300f200344748057000212640cb808100ce00dc10e800d036612fc85f91a720ae462418591aa8107017c02b839903ce0da40a2831b0885020602f800d00ce0e6402b874d02de1d7c0c68083045e021c0008080810f23a413f83d08107019c3d6800d00ce000402b874d02de020625f827b094600b68b491ad20ae00b48c4406780be015c01b800d0026019c330865f01ae36bc9d3875f044206740d7844280cf056c352405f8002017c3b4805f0e4a1c14194855b001a019c25f82b680cf003402f8725006e1c14194855b00ae3b441b08397080212640d981a50e0e0e64199841f10de019c27085250705019e30b822680bf00dc1b080570666003400983991da21c9406792f50e0e0e5c2c581970b76100400084f90752126428180670a15015e0068057027e4f2202bc05702060e6401b805703220e5c0c5825106d20b5418f817b1a61015e01b800d0732015c0c5817f0ebe0ecc0e3805f0566071c02f836104a21064171814703d21c1c228405f808e4f2202bd06d001a00dc02b825b044a12dc09080c52792094418182ca80af06f40068189097e128c02b808308f6021c4454057801a128c25f81bd031200dc10e819510de00340cd800102b2462485f91a706a604f201bc3c907321042019c39701020a7c5f282110ed500be163862b04320d0c0464025a17e415c25291ac801b015c00680df03ce0e64012802f0dca00cc1b78369001a015c0728b988067015c00680e5003e039412a402f805e009404b8057001a037c04d809d03be0e640c881e70066177c06f80e5003a04e419e831b028220042b0873d04e900ce006805701ca00cc00f402b805603e2019c00d00ae039419b402f804a025c00687651b9a06442954025812e015c00680df01ca022c0ef8003073200cc1cb8025274e11641558037013213dc3918404804b025c0ef839700ae003406f80330136027407283990e9a00bc2ef818303ce0224213814108c204e405c85e10bc617942f883b9267e0d9c16c800100be091424c8233004902e61cc802f00ae003404d809d01be025c0f381df006602240a0839708c2022c1f180378002000c24c8d9b006e336c6788cd105163332044c5e903de00041f184991b362612017c1df00ae003406f8033012e0274072839926ea02240f68671005e017c1b2808e805f17ec0f781eb0b060ee4050802e8113015c00680df0136027404480b78282079a044c00d17ba060c36e86e300ae00340ef80e507321d6c0448404812f065c006408986ca10d412884e502d100360ef8003001a0e5c04485bb250e4e7c0948d3081130e5c00681df011239747418129017202dc0cc8097024a0fb469840978112077c1cb812900061ab46984089801a36a4769803500c601940068da9072e077c1cc81e10c4604cc97a8725020a00d46d4848b1156332c6988fab045900360b381950002003472e8057017a0b6a006c057006a077c070816702fe071c0b8808907660ebc1cb839905b600341968d3125da01b4455812f01e21eac104826511fd003602b82db072e00d4031800305e211643b281510a7e058c006812f02921c6c04b8b408113059c0ef803502fe015c07083b3075e0e5c001824d05b64b6c07882f10b7e1164044843100220f920b8c00302e9059e001816706223a0c0ba81e082cf16ec02b81df05b60e5c3b487670002346401b829101e304dc698405783be015c07880bb0f7605c41cb817b111504ce3ff85d728e5015e02b80b90266000c0b383f70b7e013a0b3c05701ba20c46e6804e80af059c04d813303be0f0c079800302e2015c1cb8063013a0d441fa85f10bc651d400a416783be0f0c079809b000605c402b842503760424031809d06a2032c0cb80db1b521d940b38529109e131a099c17103be000c05e83c301e604cc02bc5f70bd21584333805682e3077c001817106da02f41e180f30a9e04ce0c1819700c602f404d809d03be10941a88109094e04cc95682390bd6524a0b8c0f1017a0db20acc765072e1164251815882c70c5470e81910d3a0ac40a441598da242fc70e863e82a706cc5458ce305a6333a0a4c001061d04c630a82b8807f00fc09888d6807f00fc0a4872307d6185400180130dba12bc1f94149829200fa098c03f02621a841e941498c2a1c8c1f5866a8263052401a803f0646058c350861500061e7c335864502610526001879f007e2d6c350825104aa10843228434807f000c3cf8dcd20223bec11e8b5b007d04c612a845b0645046e226800121821d3c86441178306064a07fd3c904a903de3ac846d045d028e7ea8ce30cba341201fc297007e10342058f82807f0bcc8f44037807e00dc62c8563161501860f88152806f000c01b8b910ac6363a01bc037014601841a48355166d028e0ee81d5171d018601b8001077a20a443f8061171e12ac0b8869880c300dc00083bd104e1f9403086350ac6092c0f88cee807f00dc08b803f0002028a071c11b1975028e05183db1929028e05180bb08ca018c5d694731935028ea3982730666080c1028248807f045c01b83b702b2028c00080e3066600fc0fb40e38176038c96d82a706da0bc446040e381de11948bc836d02a20bc445540a3803200dc08b80a3000203fc0ac80e3040a007407b8f53026245e47ae840922e9) (ReplayFast.packedGroup 6 0x8741df8021072a01d41c98035000200dc0c084190ef60e243a483d90432490453c8049070a00f2024c15d07f500f60de850f0a32044416880a5007900de39183950726087401a8001071605ac11784f50b8a02cc1fd4021877e087400082a5006e001c03b849900ea087401a8007077e0a9492981eb0002145c02481b7037a030c05d8071017e06046b985eb25be29e42db83fb0332014401084d3013d014610e8035007204c421b823703f210fa024c00700f2014420c80851a0206fc0244079800e10e410c834f0bd64b7c53c85b7029501de10e8001077e00dc003925303d605fc0c0841903ae088c10c92df00ee29e4a01829b059d01de10e83bf000200dc0bf8efb030100de15281eb07460d1401b849906ee04b42ba8ff0806f1c8c01b86dd0dc61392033c377115210e4825834e805f1c947688efb005d0136026839500ce054403ac21504462e0c16340678ca608fc1c4818080bf10e421d821280af1de41068575000a0bb2024c1e71a61006634086850522006428a86970c2a0f7a022c03704ba10d2015c0011e6a00ac78c82f1048500ce2b98423064d00c60228486805b000c141402b8002073a012c0a101c500360018013095d001e003800d073200d400f836f004a00ac00980cf0dba1b8c3918397006e15bc27286db097a48d406d402b8eca0092003c0250eca00940158037000200cc01280070dca1b842718031005608740068399072e015c024871319960ba4455808f11ca00b2024c399001a009401580070dca00cc000839700ae074c92a85c100be4d1441587b300ce0c4c0248ccb07c203b405687370a2605e2033c1652301015e3bc836906121c4c1e792550b82015c086405f98ce09642a685651a7d015e32d809522de431c7f382f50322417a024cd2109620d641a68b3e806f1d6c117403380561a92016c8ab22fa460485b91730322117c095813c800f00ac012800d0732001c3ad822f24fa00b2003c02b004a00341cc80071a621d6c1178e6d0059001e1cb8007006200ac012800d00260e6413785eb0bc61cec9cb845d06ea200412a870706ae0d6c45584f909fa080c2734007805600940038033006e4e5c0e281911a6100de012875b086900ce0068ee901fd00b612a8251086a1102015c02d00561a1c1cb8066805b00ac01280330bca186401b8049032200b2024c18d001a004c01286830cfe0af42b783990092079c1ea8109077221bc0a2814300fe083a024c025001a004c341867f057a11f44378daf0c0d00de1cb800d029900b6704800d0026009434383970d0619fc15e856f0cf600041cc8197014200b2019c00d0026009434383970d0619fc15e856f0cf60e642a986b91c12065c0c8803300ea0282019c6bb0d720004016c17701620584095402b805a00ac0068b88805b00ac12783971c9e34c2015c397005600340168d31118208ac36d40318ece0092016c489054500ae3bd8781004a00340098399072e00ac340852f07ae0da416a820500623c241989281077500ae0c68183001a00b4128802b02d100b60068183031a0e7c5ad402b84a22e641e880c8804b00ac0ca8037001a00cc1cc802d1562009425f84a300bd00de015818f030e00340198399005a2ac40128037039a0b940d58705078a093a016c00d026a1da4015c033004a00dc006801300ae00ac0168403049e095402482cb019a0a32016c057004a0034019839915620c54015839726ee00b46e681b3097e222a016c057004a0034019839915620c541cb8d9b005a4a0470480fd016100b602b800d00660e645588025062a1d340b781b3097e00b2015c0570066009400683990bbe01dc1cb86a515620c540158079250212e203cc02500ae003401983990bbe1a945588315072e38241198525016100ae0198037072e009401594a9049d00ae02b8025001a00cc1cc85df0d4a2ac418a80770e9a05bc665917d230642dc82891630c2214240154057804a00dc006824f062e0952019c033004a00dc02b87810bbe19f4340839700f24bbc575820502961404195407980ae009400086870cfa00341cc8515199608ac91a917880af00cc03c805701023c8c3b54081804a01e402b8397006e100c006801301ae251410484330a8901e60198025006e4ea410292f5072e251202bc025001a0e641cb80571996406c25e923501b1015e012872c8067003402b822b043e063c3b085b905b6054496d84490aae14dc01940578ed20e5c94893b100ad017e8d6905705fe45e202bc00d246a1da40cb88c0804b00341cb807900ae017c9d892350049017e03c800d097d009604080251181015e006807901020e5c012805711820a5491a405780be0e641b4800d00f22ac41cb805701061264940831d063614f41c0821f042211dc25d408380be204a040c39700be015c1cc875f01021e04184800109320da438983ce8103003422b822500f2009422b866f001a0e6400087690caa1eb40ac842902a501e61cb802500be00341cc80790cc2197c040845700021a8433e9377111609dc6904081802605b203cc397004a1a9433e80678db634c2012c057001a0e640338397032e020c03c80872502009404081a9155902064748528804b0e5c0439281010602040cb92f500ce017c02b800d0e9a05bc04580fd004a12ec94081bd08ea15042a24025a50208cc0128235024e)))) (q (q (ReplayFast.packedGroup 6 0xfcc5504051802219ac1f587f70451013e350800e809b012c11e4039863200ac84d84a28057013401a82f10056108c01c404d9b9a0eaa022c039082e09aa01ed2751a9e14c403587cf07e24a0405a402180420d9201dc779034d00e6000853e806700647754031897e003a017c01906d100a6251800e804f3b4433f86830b9500660178027005201f4178804f00320dac0188d691c9e0792018c02700520bc402781e3005e00641b58035061a000c03e81ed070e0e540e38141063e051401c8289050e074441d402f83c6006401a802705e200a402780f300fa000438b835f00420e8418681fd005e06d40c08d6907260e540188723082a0762018c0350002000c24c8aff183e2ed461086591ed2431c82f916f237e016414081f50232519ca38402f806a047c0f380e700bd00a600c8035004e00040f18a331d064a6c1da817d03b10066014802f003203ba017c029004e0bc40f1804f003203ca014c02f0032094401381e306ba00a4075807d194600741b18001061a04042ac83cb058a1bbc0ec8053089e0d1c08b838728ae06b41d1402f8032007401381e306ba094401480eb00fa328c1b1835d061a15641e582c50e29009e00c80330032009c018802f06be00841c74031800619a43af8765072a11642df80270002078c018929b01d6085c05e83a10d120c2424c40318eca001c000811503fe3c1424c402f800600640138001088a091c29f4027803a0d8c00180d2804b00040074023809600c2007c023001e46b46c482b6801f008c00791a90e3200d40129057217e0c045a086110a0608741b088b30fae03ec43b91a528e21d5a007c0250d92003a012c2b720da0adc01290bf235218248d58027235a1c6401791690da251c444687db050a13242058fe11ec604ec06d9193108601f406584c4805f46ac85f828525163f82013c7ff056d009615b8025235a13ec27491a7234a3c0c67588c0804b138c2a14023a352108c7b1401b80323bac00080170032006c011803500ca46ec13e84170e5a0c148c740238046196c238402380064cea00dc0010032005c00d802322fe107400d80170046000400c917901ca22aa011c001006a000c18987ab19963abc24f865b23560b6c28982310309006e0008019002e000c00d800700460dcc8c040238036001c00b8019073a000401a8e170006008c051806f004a0cfc0488035000646ac16d8027198e33fc289844b16a5009e2b18025967a2d0c59a85a706f9008e01a8569000e0004032800306960cd402e802309120b6c0728413004a144c0a0802717560e345d38b270ce622bc5a992d910f2067c5d087ef053210bc12b8154804f4cd42c58113085e1a7a012c069168e1b5c5a84023800e0174000803500c601948d58319017a10ac011806880370e940138019002e0e6c39f80351c2e0194097801b058a0c6401280bd04da17cc06080af014e0ffc21683ee804f00d400c8e17002e018c03280e501c203a41cd873f10fa04bc69882c5004a09b4133826306cd0096371872c803300642328017004e0da40f1803b05b6039407092db1a620ffc0dc80ab023e009409b806d072600bc13c936702ba170c1ad403b802e00ec05e80dd0632230201dc019004e0da40f18001006a018c03288df056e4974a2b85e50bd2204c48d810b00b600ec24c402788ca005c01a8065007a009c00c8465002e039407080e9008900f600c8465002e077c01e80e501c201160228d30807b00d4032804d0632230409d80dd007901360ef803500f6246a022c2a1123500961ca81368033000400c8465002e000c0128045000e03d48dd841d2355011601a8065004f006c18c80bd25b610742b983911b4d009600c8465002e0094000803500c6008c460813b01b6037402d84db051e0342011c0030045009601a80650006006c011c4ab093e158c5bc401b918250c406d40198032119416d92db01d2038407281db006a0d8c00b80011a620ffc1d381ed04ba06e4036801b008a117420a86830576326a00dc01701ca0e741b880e901c234c41e683a7074a0ffc0008489006a018c0018ed10752009c00d80a3053a45bc2aa85bd0a92008c29991b080370ea400084990d9a07cc0ca844714c61a7c299801b050a046a00dd0c705ee45ba00cc00708ca0b6c96d80e5006a0d8c00b801903961b941ad83ff07361a7c08e401988ca0b6c96d80e5006a005c03187670e4a3b4412f83ff0035005e00b80030cd2001c6d482fd01c203a42078306802f000c2df82f1006a018c00b824f17ba009410d8019267d009638480990355005e5ee80030cd2013400381db0736000c3348007025a36a41788459006a018c032873f002e1d943b480a7011221f421280a9021e0fe40838c2b082600041648024809b053c01a4049973e15245d5403d813602da01bc0110245008610e8035004229f2017c2930ab10086010821d006a000401b83bf007a0124017877b07fa10e40c081c1000a483494d822b080d00be10e8037077e012401e8021006a000401793190382101c25d854b087602ec02b822e805f0f4c77d802f03020e1c0464049807a494c0268516807b01d40038344806f08741e44021843a00d400f821d00020efc0108393007a01240db8067006e1262024c21d077e00841ca8393006a00040c087491df600dc3f58048807b0f9c2bb8180806f) (ReplayFast.packedGroup 4 0x1012003c07308ce0022002c011000e005c0028dbf0c2e000406a8011000e0b9c002c011000e383c78880170042185c0068003002607ec00a800f1b52094400282be8043005c00880071e22383c00080050046008416b800327923252010c021168200440038e0f1e22008c000801704ee000c1758c948043005c01f8044802b008400b8003096e0052010c1510c92004400382c1002b4c9400b40098092158c2bf400580420014007825100aa002492f801480130b6c007801700420944103820b0022001c788867b024600241704021802e012c0238011000e3c44707802300421dd4336891e80430b0432380208047005c001801327b611543e940218d42008c16d4011802e000c00980210cc2197c00780d7269a096c35080f70022057c1b4803d0a8900460088021801e005c00180210d420e941b1835d008200a401583e902e500ae00b800f04a200841d2835d0d4200dc16d4029802e1a8400786171b52094409182da8043005c12d8617002e19ac33b86a8802f005c0008029097e005e0078017003a1d940df4011801e0d8c00880d717b9004600c84a3097e0092007c00f005612fc01c8024801f00e4000800f0022013c010836a809f014401c8001009e0c84029c3eb08ae0b02028c289002300e4000804f0056004c00880510cbe)) (q (ReplayFast.packedGroup 3 0x49d4242837908c60aa49d88261279229445ee40218006004c01d8456803f001412a4017800a005c00a801f15f6094a00fd49316aa013200bc0150d42005c0294019800a00b200bc70f0006004c16e82c10c9200143898463049d005601a800a80233d4c33d853108ae1aa41f582c0801f03bc003c01b000e0ad2005c005003d002600d8c94800f0b6c00683330032003c008945710ea18641ed925d0016009c21a872f0dca1b2416d80bd0036151c72e8a3303921bf400480068023003c0068019003600740e14009887e01cc00481b10912000c32b82ad0345003e006801900360cf40078875099d003e017800d8036) (q (ReplayFast.packedGroup 2 0xe9439f93f90006010c19c82888007002c049800f000613fc0d08061038100560018157001d004e25180308023001c00d800f26b60c62007c0070049002600080088017006c0074005868200146d480110599001600282550015004600a801f0096005c0018013000a0dfc01080190c5a2bec7a980110eaa) (ReplayFast.packedGroup 1 0x80050026000c0ef80108007003400d8003003a002ca2b80088007001c006803306ca000400580150736)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33796 : (runProg 6 (evenMask 217) (s33796,get4 s33796 0) p33796).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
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
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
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
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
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
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h82 h86 h88 h90 h94 h100 h102 h108 h112 h116 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33796 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3560,Z6997,(R u1 Z5 1)⟩,⟨Z935,Z4664,Z7764,Z935⟩,⟨(R u36 Z1821 36),(R Z5208 u90 90),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2541,(R Z6116 u88 88),Z2541,Z2541⟩⟩,⟨⟨(R u65 Z232 65),Z3830,Z7157,(R u65 Z232 65)⟩,⟨(R u22 Z1089 22),Z4810,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2025,Z5440,Z2025,Z2025⟩,⟨(R u127 Z2847 127),Z6342,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4086 u76 76) u102 102),(R Z7276 u82 82),(R u65 Z437 65)⟩,⟨Z1308,(R Z4924 u76 76),Z1308,Z1308⟩,⟨(R u44 Z2151 44),(R (R Z5582 u90 90) u112 112),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3037 63),Z6660,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z704,(R Z4380 u90 90),(R Z7510 u88 88),Z704⟩,⟨(R u94 Z1478 94),(R Z5030 u76 76),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2342,(R Z5833 u112 112),Z2342,Z2342⟩,⟨(R u127 Z3257 127),Z6841,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,Z7026,(R u65 Z34 65)⟩,⟨Z972,(R Z4720 u112 112),(R Z7831 u116 116),Z972⟩,⟨(R u36 Z1837 36),(R Z5234 u90 90),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2598 49),Z6164,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3874,(R (R Z7188 u82 82) u88 88),(R Z295 u102 102)⟩,⟨Z1168,(R Z4840 u102 102),Z1168,Z1168⟩,⟨(R u36 Z2042 36),(R Z5479 u102 102),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2888,(R Z6400 u88 88),Z2888,Z2888⟩⟩,⟨⟨Z484,(R Z4120 u76 76),(R Z7340 u116 116),Z484⟩,⟨Z1376,(R Z4958 u76 76),Z1376,Z1376⟩,⟨(R Z2183 u108 108),Z5685,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3093,Z6727,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z731 15),(R Z4454 u112 112),(R Z7544 u88 88),(R u15 Z731 15)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R Z5047 u76 76) u112 112),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨Z2359,(R Z5865 u112 112),Z2359,Z2359⟩,⟨(R u63 Z3274 63),Z6899,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3680,(R Z7054 u88 88),(R u1 Z91 1)⟩,⟨Z988,(R Z4746 u76 76),Z988,Z988⟩,⟨Z1926,Z5267,Z1926,Z1926⟩,⟨(R u49 Z2719 49),(R Z6208 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3990,(R (R Z7209 u82 82) u88 88),(R u79 Z341 79)⟩,⟨Z1192,(R Z4875 u102 102),Z1192,Z1192⟩,⟨Z2083,Z5508,Z2083,Z2083⟩,⟨(R u113 Z2955 113),Z6538,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4202,Z7425,(R u79 Z555 79)⟩,⟨Z1401,(R (R Z4977 u76 76) u90 90),Z1401,Z1401⟩,⟨Z2241,(R Z5743 u112 112),Z2241,Z2241⟩,⟨(R u127 Z3162 127),(R (R Z6761 u82 82) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4520 u102 102),Z7568,(R u79 Z753 79)⟩,⟨(R (R Z1657 u88 88) u128 128),Z5071,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R Z2397 u112 112),Z5992,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3451,(R Z6929 u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3758,(R Z7094 u88 88),(R u36 Z161 36)⟩,⟨Z1063,Z4772,Z1063,Z1063⟩,⟨Z1942,Z5302,Z1942,Z1942⟩,⟨Z2790,Z6264,Z2790,Z2790⟩⟩,⟨⟨Z386,Z4040,(R Z7237 u82 82),Z386⟩,⟨Z1273,Z4902,Z1273,Z1273⟩,⟨Z2135,(R (R (R Z5555 u90 90) u102 102) u112 112),Z2135,Z2135⟩,⟨Z2997,Z6588,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z648 79),Z4318,Z7488,(R u79 Z648 79)⟩,⟨Z1429,(R Z5005 u76 76),Z1429,Z1429⟩,⟨(R u44 (R u36 Z2259 36) 44),(R (R Z5803 u102 102) u112 112),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u94 Z3213 94),(R Z6797 u88 88),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4606 u102 102) u112 112),(R Z7657 u116 116),(R u79 Z787 79)⟩,⟨(R Z1762 u100 100),(R Z5160 u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2525 113),Z6062,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3501,(R Z6952 u88 88),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,Z7005,(R u65 Z21 65)⟩,⟨Z950,(R Z4680 u112 112),(R Z7779 u116 116),Z950⟩,⟨(R u36 Z1825 36),Z5215,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2545 49),Z6132,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z244,Z3847,Z7169,Z244⟩,⟨(R (R u22 Z1098 22) u30 30),(R Z4815 u90 90),(R (R u22 Z1098 22) u30 30),(R (R u22 Z1098 22) u30 30)⟩,⟨Z2030,Z5451,Z2030,Z2030⟩,⟨Z2855,(R Z6354 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z447 65),(R Z4095 u76 76),(R Z7282 u82 82),(R u65 Z447 65)⟩,⟨Z1341,(R Z4929 u76 76),Z1341,Z1341⟩,⟨Z2155,(R Z5599 u102 102),Z2155,Z2155⟩,⟨(R u127 Z3051 127),Z6672,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z708,(R Z4400 u90 90),(R Z7524 u88 88),Z708⟩,⟨(R u94 Z1482 94),(R Z5035 u76 76),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2347,Z5841,Z2347,Z2347⟩,⟨(R u127 Z3261 127),(R Z6853 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,(R Z7034 u116 116),(R u1 Z42 1)⟩,⟨Z976,Z4732,Z976,Z976⟩,⟨Z1885,(R Z5243 u112 112),Z1885,Z1885⟩,⟨(R u113 Z2634 113),(R Z6172 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3878,(R Z7193 u82 82),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1177 u88 88),(R Z4850 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2046,Z5489,Z2046,Z2046⟩,⟨(R (R (R Z2910 u88 88) u116 116) u128 128),Z6416,(R (R (R Z2910 u88 88) u116 116) u128 128),(R (R (R Z2910 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4140,(R Z7395 u116 116),(R (R Z506 u76 76) u90 90)⟩,⟨Z1388,(R Z4963 u76 76),Z1388,Z1388⟩,⟨Z2187,(R (R Z5721 u102 102) u112 112),Z2187,Z2187⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z6734 u88 88),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z741 15),Z4462,(R (R Z7549 u88 88) u116 116),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5052 u76 76) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2363,(R Z5871 u112 112),Z2363,Z2363⟩,⟨Z3323,(R Z6904 u82 82),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3688,Z7076,(R u65 Z117 65)⟩,⟨Z992,(R Z4750 u76 76),Z992,Z992⟩,⟨Z1930,(R (R Z5281 u102 102) u112 112),Z1930,Z1930⟩,⟨(R u113 Z2733 113),(R Z6220 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z349,Z4004,(R (R Z7214 u82 82) u88 88),Z349⟩,⟨(R u22 Z1196 22),Z4881,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2108,(R Z5518 u90 90),Z2108,Z2108⟩,⟨Z2965,Z6548,Z2965,Z2965⟩⟩,⟨⟨(R u44 Z580 44),Z4212,Z7446,(R u44 Z580 44)⟩,⟨Z1405,(R Z4984 u76 76),Z1405,Z1405⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z5749 u112 112),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u127 Z3166 127),Z6766,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z758,Z4536,Z7603,Z758⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5098 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6016,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3456,Z6934,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3762,Z7100,(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1070 u86 86),Z4778,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1977,(R Z5309 u112 112),Z1977,Z1977⟩,⟨(R (R Z2803 u86 86) u102 102),Z6286,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z397,(R Z4052 u76 76),(R Z7251 u82 82),Z397⟩,⟨(R Z1283 u90 90),(R (R Z4907 u76 76) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 Z2139 44),(R Z5563 u90 90),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3008,Z6598,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z659 79),Z4338,(R Z7494 u88 88),(R u79 Z659 79)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5009 u76 76),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2295,(R Z5809 u102 102),Z2295,Z2295⟩,⟨(R u94 Z3223 94),(R Z6804 u88 88),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4616 u102 102),(R Z7738 u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1771 36),(R Z5168 u112 112),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2529 113),Z6072,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3528,(R Z6958 u88 88),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,Z7009,(R u65 Z25 65)⟩,⟨Z961,Z4698,(R Z7794 u116 116),Z961⟩,⟨(R u44 (R u36 Z1829 36) 44),Z5221,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u49 Z2550 49),Z6142,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3858,(R Z7173 u82 82),(R u22 Z261 22)⟩,⟨Z1129,(R Z4820 u90 90),Z1129,Z1129⟩,⟨Z2034,Z5457,Z2034,Z2034⟩,⟨Z2872,(R Z6372 u88 88),Z2872,Z2872⟩⟩,⟨⟨Z455,(R Z4104 u76 76),(R Z7292 u82 82),Z455⟩,⟨Z1362,(R (R Z4933 u76 76) u112 112),Z1362,Z1362⟩,⟨Z2169,Z5606,Z2169,Z2169⟩,⟨(R u127 Z3062 127),(R Z6708 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4412 u90 90),(R Z7530 u88 88),(R u94 Z714 94)⟩,⟨Z1499,(R Z5039 u76 76),Z1499,Z1499⟩,⟨Z2351,(R Z5848 u112 112),Z2351,Z2351⟩,⟨(R u63 Z3266 63),(R Z6884 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R Z7041 u82 82),(R u65 Z62 65)⟩,⟨Z980,(R (R Z4737 u76 76) u90 90),Z980,Z980⟩,⟨Z1913,Z5256,Z1913,Z1913⟩,⟨(R u36 Z2664 36),(R (R Z6180 u82 82) u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u15 Z315 15),Z3882,(R Z7200 u82 82),(R u15 Z315 15)⟩,⟨(R u22 Z1183 22),Z4856,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2050,Z5497,Z2050,Z2050⟩,⟨(R u49 Z2921 49),Z6446,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z510 u90 90),Z4168,(R Z7404 u88 88),(R Z510 u90 90)⟩,⟨Z1393,(R (R Z4967 u76 76) u90 90),Z1393,Z1393⟩,⟨Z2229,Z5729,Z2229,Z2229⟩,⟨(R u63 Z3126 63),(R Z6748 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4482,(R Z7555 u88 88),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5056 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2367,Z5960,Z2367,Z2367⟩,⟨Z3395,(R Z6909 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3706,(R Z7083 u88 88),(R u65 Z128 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z4760,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z1934,(R Z5288 u112 112),Z1934,Z1934⟩,⟨(R u113 Z2744 113),(R Z6238 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z365,Z4018,(R Z7220 u82 82),Z365⟩,⟨Z1201,Z4887,Z1201,Z1201⟩,⟨Z2115,(R Z5535 u90 90),Z2115,Z2115⟩,⟨Z2981,(R Z6560 u116 116),Z2981,Z2981⟩⟩,⟨⟨(R u15 Z619 15),Z4236,(R Z7458 u116 116),(R u15 Z619 15)⟩,⟨Z1409,(R Z4990 u76 76),Z1409,Z1409⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z5793 u102 102),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R Z3199 u30 30),(R Z6779 u88 88),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z762 15),Z4544,Z7622,(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5106 u90 90) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6030,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3465,Z6942,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3773,Z7131,(R (R Z193 u76 76) u100 100)⟩,⟨Z1075,Z4783,Z1075,Z1075⟩,⟨Z2006,(R Z5418 u90 90),Z2006,Z2006⟩,⟨(R u63 Z2814 63),Z6298,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4064 u76 76),(R Z7256 u82 82),(R Z403 u88 88)⟩,⟨Z1290,(R Z4915 u76 76),Z1290,Z1290⟩,⟨Z2143,(R Z5569 u90 90),Z2143,Z2143⟩,⟨(R Z3015 u90 90),Z6616,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z692 u30 30),Z4350,(R Z7500 u88 88),(R Z692 u30 30)⟩,⟨Z1447,(R (R Z5022 u76 76) u102 102),Z1447,Z1447⟩,⟨Z2317,(R (R Z5813 u102 102) u112 112),Z2317,Z2317⟩,⟨(R u63 Z3237 63),Z6820,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u22 Z875 22),(R Z4636 u112 112),Z7744,(R u22 Z875 22)⟩,⟨Z1808,Z5175,Z1808,Z1808⟩,⟨(R u113 Z2533 113),(R Z6092 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3538,Z6972,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3593,Z7018,(R u65 Z29 65)⟩,⟨Z967,(R Z4710 u112 112),Z7801,Z967⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z5228 u90 90),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u113 Z2575 113),Z6156,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3863,(R Z7178 u82 82),(R u22 Z267 22)⟩,⟨Z1153,(R Z4829 u102 102),Z1153,Z1153⟩,⟨Z2038,Z5462,Z2038,Z2038⟩,⟨Z2882,(R (R Z6392 u88 88) u116 116),Z2882,Z2882⟩⟩,⟨⟨Z472,(R Z4112 u76 76),(R Z7313 u88 88),Z472⟩,⟨Z1369,(R (R Z4952 u76 76) u90 90),Z1369,Z1369⟩,⟨Z2179,(R Z5647 u112 112),Z2179,Z2179⟩,⟨(R u44 Z3085 44),(R Z6717 u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z719,Z4438,(R Z7537 u88 88),Z719⟩,⟨(R u94 Z1542 94),(R (R Z5043 u76 76) u112 112),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2355,(R Z5857 u112 112),Z2355,Z2355⟩,⟨(R u63 Z3270 63),Z6892,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3661,(R Z7047 u82 82),(R u65 Z68 65)⟩,⟨Z984,(R (R Z4742 u76 76) u102 102),Z984,Z984⟩,⟨(R Z1920 u102 102),Z5263,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2669,(R Z6198 u82 82),Z2669,Z2669⟩⟩,⟨⟨(R u79 Z331 79),(R Z3976 u76 76),(R (R Z7205 u82 82) u88 88),(R u79 Z331 79)⟩,⟨Z1187,(R Z4869 u102 102),Z1187,Z1187⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5504 u112 112),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u113 Z2946 113),(R Z6484 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z519 15),Z4184,(R Z7410 u88 88),(R u15 Z519 15)⟩,⟨Z1397,(R (R Z4973 u76 76) u90 90),Z1397,Z1397⟩,⟨(R Z2236 u108 108),Z5735,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3151 127),(R Z6752 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4500 u112 112),(R Z7563 u88 88),(R u79 Z749 79)⟩,⟨(R Z1629 u30 30),Z5066,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2384,Z5970,Z2384,Z2384⟩,⟨Z3418,(R (R Z6914 u82 82) u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3738,(R Z7089 u88 88),(R u36 Z156 36)⟩,⟨(R u22 Z1025 22),Z4765,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1938,(R Z5294 u112 112),Z1938,Z1938⟩,⟨(R u22 Z2768 22),Z6248,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨Z377,Z4032,(R Z7229 u82 82),Z377⟩,⟨Z1236,(R Z4898 u112 112),Z1236,Z1236⟩,⟨Z2130,(R Z5541 u90 90),Z2130,Z2130⟩,⟨Z2990,Z6568,Z2990,Z2990⟩⟩,⟨⟨(R u15 Z634 15),Z4246,(R Z7471 u116 116),(R u15 Z634 15)⟩,⟨Z1413,(R Z5000 u76 76),Z1413,Z1413⟩,⟨(R u44 Z2255 44),(R (R Z5798 u102 102) u112 112),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3208,(R Z6790 u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z766 15),(R Z4593 u102 102),Z7645,(R u15 Z766 15)⟩,⟨Z1737,Z5120,Z1737,Z1737⟩,⟨Z2478,Z6042,Z2478,Z2478⟩,⟨Z3495,(R Z6946 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3826,Z7143,(R u65 Z221 65)⟩,⟨(R u22 Z1082 22),Z4802,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2015,(R (R Z5427 u90 90) u112 112),Z2015,Z2015⟩,⟨(R u127 Z2837 127),Z6314,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4072 u76 76),(R Z7264 u82 82),(R u1 Z414 1)⟩,⟨Z1298,(R Z4919 u76 76),Z1298,Z1298⟩,⟨(R u44 Z2147 44),(R (R Z5577 u90 90) u112 112),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3024 63),(R Z6642 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z696 u30 30),Z4362,(R Z7505 u88 88),(R Z696 u30 30)⟩,⟨(R Z1468 u30 30),(R (R Z5026 u76 76) u102 102),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2326,Z5820,Z2326,Z2326⟩,⟨(R u127 Z3253 127),(R Z6826 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z922,Z4646,Z7752,Z922⟩,⟨(R Z1815 u100 100),Z5186,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2537 113),(R Z6104 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3545,Z6981,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3563,(R Z6998 u116 116),(R u1 Z18 1)⟩,⟨Z940,Z4668,Z7765,Z940⟩,⟨(R u36 Z1822 36),Z5210,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2542 49),Z6118,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3831,Z7159,(R u65 Z233 65)⟩,⟨(R u22 Z1092 22),Z4811,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2027,Z5441,Z2027,Z2027⟩,⟨(R u127 Z2849 127),Z6344,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4088 u76 76) u102 102),(R Z7277 u82 82),(R u65 Z440 65)⟩,⟨(R Z1309 u30 30),(R Z4925 u76 76),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R u44 Z2152 44),(R (R Z5583 u90 90) u112 112),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3045 127),(R Z6662 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u94 Z705 94),(R (R Z4388 u90 90) u102 102),(R Z7511 u88 88),(R u94 Z705 94)⟩,⟨(R u94 Z1479 94),(R (R Z5032 u76 76) u112 112),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2343,Z5835,Z2343,Z2343⟩,⟨(R u127 Z3258 127),(R Z6845 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z35,Z3614,(R Z7031 u116 116),Z35⟩,⟨Z973,Z4722,Z7838,Z973⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5236,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u49 Z2610 49),Z6166,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3875,(R Z7189 u82 82),(R (R Z296 u86 86) u102 102)⟩,⟨Z1171,(R Z4845 u112 112),Z1171,Z1171⟩,⟨(R u36 Z2043 36),(R Z5484 u112 112),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R (R Z2906 u116 116) u128 128),Z6402,(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨Z485,Z4124,Z7341,Z485⟩,⟨Z1377,(R Z4959 u76 76),Z1377,Z1377⟩,⟨(R Z2184 u108 108),Z5688,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3101,(R Z6728 u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z732 15),(R Z4456 u112 112),(R Z7545 u88 88),(R u15 Z732 15)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R Z5049 u76 76),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨Z2360,Z5868,Z2360,Z2360⟩,⟨Z3317,(R Z6901 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3682,Z7055,(R u1 Z104 1)⟩,⟨Z989,(R (R Z4747 u76 76) u112 112),Z989,Z989⟩,⟨Z1927,(R Z5277 u102 102),Z1927,Z1927⟩,⟨(R u113 Z2727 113),(R Z6210 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z3994 u90 90),(R (R Z7211 u82 82) u88 88),(R u79 Z343 79)⟩,⟨(R u22 Z1193 22),Z4876,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2095,(R Z5510 u90 90),Z2095,Z2095⟩,⟨(R u113 Z2956 113),Z6540,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4204,(R Z7431 u116 116),(R u79 Z556 79)⟩,⟨Z1402,(R (R Z4978 u76 76) u90 90),Z1402,Z1402⟩,⟨(R u44 Z2243 44),Z5745,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3163 127),(R Z6762 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4524,Z7569,(R u79 Z754 79)⟩,⟨Z1659,(R Z5088 u90 90),Z1659,Z1659⟩,⟨(R (R Z2398 u102 102) u112 112),Z5994,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3452,Z6930,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z173,Z3759,Z7095,Z173⟩,⟨Z1064,Z4773,Z1064,Z1064⟩,⟨Z1943,Z5304,Z1943,Z1943⟩,⟨(R Z2800 u102 102),Z6272,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z390,Z4042,(R Z7248 u82 82),Z390⟩,⟨Z1274,Z4903,Z1274,Z1274⟩,⟨Z2136,(R (R Z5556 u90 90) u102 102),Z2136,Z2136⟩,⟨Z3002,(R Z6590 u116 116),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z656 79),Z4322,(R Z7489 u88 88),(R u79 Z656 79)⟩,⟨Z1438,(R Z5006 u76 76),Z1438,Z1438⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z5805 u102 102),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3220,(R Z6799 u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4608 u102 102) u112 112),(R Z7670 u116 116),(R u79 Z792 79)⟩,⟨(R Z1763 u102 102),(R (R Z5161 u102 102) u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2526 113),Z6064,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3508,(R Z6955 u88 88),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,(R Z7006 u116 116),(R u65 Z22 65)⟩,⟨Z951,Z4682,Z7780,Z951⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z5218 u112 112),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u49 Z2547 49),Z6136,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z247,Z3848,(R Z7170 u116 116),Z247⟩,⟨(R (R u22 Z1100 22) u30 30),(R (R Z4817 u90 90) u102 102),(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨(R u36 Z2031 36),Z5452,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2859,(R Z6362 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z449 65),(R Z4096 u76 76),(R Z7288 u82 82),(R u65 Z449 65)⟩,⟨Z1343,(R Z4930 u76 76),Z1343,Z1343⟩,⟨Z2156,Z5601,Z2156,Z2156⟩,⟨(R u127 Z3056 127),(R Z6692 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4406 u90 90) u112 112),(R Z7527 u88 88),(R u94 Z709 94)⟩,⟨(R u94 Z1483 94),(R Z5036 u76 76),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2348,(R Z5843 u112 112),Z2348,Z2348⟩,⟨(R u127 Z3262 127),Z6854,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,Z7036,(R u1 Z43 1)⟩,⟨Z977,(R Z4733 u76 76),Z977,Z977⟩,⟨Z1896,Z5244,Z1896,Z1896⟩,⟨(R u113 Z2635 113),(R Z6174 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z300,Z3879,(R Z7195 u82 82),Z300⟩,⟨(R Z1179 u88 88),Z4851,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u36 Z2047 36),(R Z5490 u112 112),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u128 128),(R Z6438 u116 116),(R (R (R Z2911 u88 88) u116 116) u128 128),(R (R (R Z2911 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R Z507 u76 76),Z4148,(R Z7399 u88 88),(R Z507 u76 76)⟩,⟨Z1389,(R Z4964 u76 76),Z1389,Z1389⟩,⟨(R Z2188 u108 108),(R Z5722 u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R (R Z3122 u108 108) u116 116) u128 128),Z6735,(R (R (R Z3122 u108 108) u116 116) u128 128),(R (R (R Z3122 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z742 79),Z4464,(R Z7550 u88 88),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5053 u76 76) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2364,Z5954,Z2364,Z2364⟩,⟨Z3324,(R Z6905 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3697,Z7080,(R u65 Z118 65)⟩,⟨Z996,Z4751,Z996,Z996⟩,⟨Z1931,(R Z5282 u102 102),Z1931,Z1931⟩,⟨(R u113 Z2738 113),(R (R Z6222 u82 82) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z353,Z4006,(R Z7215 u82 82),Z353⟩,⟨(R u22 Z1197 22),Z4882,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2110,(R Z5519 u90 90),Z2110,Z2110⟩,⟨Z2972,Z6554,Z2972,Z2972⟩⟩,⟨⟨(R u44 Z581 44),(R Z4220 u102 102),(R Z7450 u116 116),(R u44 Z581 44)⟩,⟨Z1406,(R (R Z4987 u76 76) u112 112),Z1406,Z1406⟩,⟨(R u44 Z2248 44),Z5750,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3175,Z6767,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z759 15),(R Z4538 u112 112),Z7604,(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5099,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6018 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3458,Z6936,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3763,Z7101,(R Z190 u100 100)⟩,⟨(R Z1071 u86 86),(R Z4780 u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2001,Z5310,Z2001,Z2001⟩,⟨(R (R Z2804 u86 86) u102 102),Z6290,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4054 u76 76),(R Z7253 u82 82),(R Z400 u88 88)⟩,⟨(R Z1285 u90 90),(R Z4910 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2140 44),(R Z5566 u90 90),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3012,Z6600,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z660 79),Z4342,(R Z7497 u88 88),(R u79 Z660 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5010 u76 76),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2300,(R Z5810 u102 102),Z2300,Z2300⟩,⟨(R Z3224 u128 128),Z6811,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4620 u102 102),Z7739,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1772 36),Z5169,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2530 113),Z6076,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3530,Z6959,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3579,Z7012,(R u65 Z26 65)⟩,⟨Z964,Z4700,(R Z7795 u116 116),Z964⟩,⟨(R u36 Z1830 36),(R Z5222 u90 90),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2551 49),Z6146,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z262,Z3859,(R (R Z7174 u82 82) u88 88),Z262⟩,⟨Z1130,(R (R Z4822 u90 90) u112 112),Z1130,Z1130⟩,⟨(R u36 Z2035 36),Z5459,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2875,(R Z6378 u88 88),Z2875,Z2875⟩⟩,⟨⟨Z459,(R (R Z4106 u76 76) u112 112),Z7305,Z459⟩,⟨Z1363,(R Z4934 u76 76),Z1363,Z1363⟩,⟨Z2170,(R Z5628 u112 112),Z2170,Z2170⟩,⟨(R u127 Z3063 127),Z6712,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z715,(R Z4420 u90 90),(R Z7532 u88 88),Z715⟩,⟨(R u94 Z1529 94),(R Z5040 u76 76),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2352,(R Z5849 u112 112),Z2352,Z2352⟩,⟨(R u63 Z3267 63),Z6886,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,(R Z7043 u82 82),(R u65 Z63 65)⟩,⟨Z981,(R Z4738 u76 76),Z981,Z981⟩,⟨Z1917,(R Z5259 u102 102),Z1917,Z1917⟩,⟨Z2665,(R Z6186 u82 82),Z2665,Z2665⟩⟩,⟨⟨(R u15 Z318 15),Z3885,(R Z7201 u82 82),(R u15 Z318 15)⟩,⟨(R u22 Z1184 22),Z4857,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2066,(R Z5499 u112 112),Z2066,Z2066⟩,⟨(R u49 Z2932 49),Z6460,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4172,(R Z7407 u88 88),(R (R Z511 u76 76) u90 90)⟩,⟨Z1394,(R (R Z4968 u76 76) u90 90),Z1394,Z1394⟩,⟨Z2230,Z5730,Z2230,Z2230⟩,⟨(R u63 Z3127 63),(R Z6749 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4488,(R Z7556 u88 88),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5058,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2368,(R Z5962 u82 82),Z2368,Z2368⟩,⟨Z3397,(R Z6910 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,(R Z7085 u88 88),(R u65 Z129 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z4761,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z1935,Z5289,Z1935,Z1935⟩,⟨(R u113 Z2745 113),Z6242,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z369,Z4020,(R Z7221 u82 82),Z369⟩,⟨Z1202,(R Z4890 u112 112),Z1202,Z1202⟩,⟨Z2116,(R (R Z5538 u90 90) u112 112),Z2116,Z2116⟩,⟨Z2983,Z6562,Z2983,Z2983⟩⟩,⟨⟨(R u15 Z621 15),(R Z4238 u112 112),Z7459,(R u15 Z621 15)⟩,⟨Z1410,(R (R Z4993 u76 76) u102 102),Z1410,Z1410⟩,⟨(R u44 Z2252 44),(R Z5794 u102 102),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R Z3200 u30 30),Z6783,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z763 15),Z4546,(R Z7631 u116 116),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5110 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6034 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3467,(R Z6943 u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z194,Z3774,Z7133,Z194⟩,⟨(R u22 Z1077 22),(R Z4799 u90 90),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2009,(R Z5420 u90 90),Z2009,Z2009⟩,⟨(R u63 Z2815 63),Z6302,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4066 u76 76) u90 90),(R Z7258 u82 82),(R Z404 u88 88)⟩,⟨Z1292,(R Z4916 u76 76),Z1292,Z1292⟩,⟨Z2144,(R Z5571 u90 90),Z2144,Z2144⟩,⟨(R Z3016 u90 90),(R Z6620 u116 116),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z693,(R Z4354 u112 112),(R Z7502 u88 88),Z693⟩,⟨Z1464,(R (R Z5023 u76 76) u102 102),Z1464,Z1464⟩,⟨Z2318,(R Z5814 u102 102),Z2318,Z2318⟩,⟨(R u63 Z3238 63),Z6821,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u22 Z882 22),Z4638,Z7746,(R u22 Z882 22)⟩,⟨(R Z1812 u100 100),Z5177,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2534 113),Z6096,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3539,Z6973,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3594,(R Z7019 u116 116),(R u65 Z30 65)⟩,⟨Z969,(R Z4712 u112 112),Z7813,Z969⟩,⟨(R u36 Z1834 36),(R Z5229 u90 90),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6158 u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩⟩,⟨⟨Z275,Z3866,(R Z7181 u82 82),Z275⟩,⟨Z1154,(R Z4834 u112 112),Z1154,Z1154⟩,⟨Z2039,Z5463,Z2039,Z2039⟩,⟨Z2883,(R Z6394 u88 88),Z2883,Z2883⟩⟩,⟨⟨Z475,(R Z4114 u76 76),(R (R Z7317 u88 88) u116 116),Z475⟩,⟨Z1370,(R Z4954 u76 76),Z1370,Z1370⟩,⟨Z2180,(R Z5648 u112 112),Z2180,Z2180⟩,⟨Z3086,Z6719,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z726 15),Z4444,(R Z7539 u88 88),(R u15 Z726 15)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),(R Z5044 u76 76),(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨Z2356,(R Z5858 u112 112),Z2356,Z2356⟩,⟨(R u63 Z3271 63),Z6894,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,(R Z7049 u82 82),(R u65 Z70 65)⟩,⟨Z985,(R Z4743 u76 76),Z985,Z985⟩,⟨(R Z1922 u102 102),(R Z5264 u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2700,(R Z6200 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z334 79),Z3980,(R (R Z7206 u82 82) u88 88),(R u79 Z334 79)⟩,⟨Z1189,(R (R Z4872 u102 102) u112 112),Z1189,Z1189⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z5505 u112 112),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u113 Z2947 113),Z6490,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4188,Z7416,(R u15 Z531 15)⟩,⟨Z1398,(R (R Z4974 u76 76) u90 90),Z1398,Z1398⟩,⟨(R Z2237 u108 108),Z5736,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3152 127),(R Z6754 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4502,(R (R Z7564 u88 88) u116 116),(R u79 Z750 79)⟩,⟨(R Z1630 u30 30),Z5067,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2393,(R Z5974 u88 88),Z2393,Z2393⟩,⟨Z3433,(R Z6915 u82 82),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z158,Z3739,(R Z7091 u88 88),Z158⟩,⟨(R u22 Z1031 22),Z4766,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z1939,Z5295,Z1939,Z1939⟩,⟨(R u22 Z2769 22),Z6254,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨Z378,(R Z4034 u112 112),(R Z7231 u82 82),Z378⟩,⟨Z1248,(R Z4899 u112 112),Z1248,Z1248⟩,⟨Z2131,(R (R Z5552 u90 90) u102 102),Z2131,Z2131⟩,⟨Z2991,Z6572,Z2991,Z2991⟩⟩,⟨⟨(R u79 Z645 79),Z4248,Z7472,(R u79 Z645 79)⟩,⟨Z1414,(R Z5001 u76 76),Z1414,Z1414⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z5799 u102 102),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u94 Z3210 94),Z6791,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4596 u102 102),Z7646,(R u15 Z767 15)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5141,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2509 49),(R Z6046 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3496,(R Z6947 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3827,Z7144,(R u65 Z225 65)⟩,⟨(R u22 Z1083 22),(R Z4804 u102 102),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2016,(R Z5428 u90 90),Z2016,Z2016⟩,⟨(R u127 Z2840 127),Z6316,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4074 u76 76),(R Z7268 u82 82),(R u1 Z415 1)⟩,⟨Z1302,(R Z4920 u76 76),Z1302,Z1302⟩,⟨(R u44 Z2148 44),(R Z5578 u90 90),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3025 63),(R Z6644 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z697 u30 30),Z4364,(R Z7506 u88 88),(R Z697 u30 30)⟩,⟨(R Z1469 u30 30),(R (R Z5027 u76 76) u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2329,(R Z5824 u112 112),Z2329,Z2329⟩,⟨(R u127 Z3254 127),Z6827,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z925,Z4652,Z7753,Z925⟩,⟨Z1817,(R Z5187 u112 112),Z1817,Z1817⟩,⟨(R u113 Z2538 113),Z6106,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3547,Z6992,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3564,Z6999,(R u65 Z19 65)⟩,⟨Z948,Z4672,(R Z7766 u116 116),Z948⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5211,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u49 Z2543 49),Z6122,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3832,Z7162,(R u65 Z237 65)⟩,⟨(R u22 Z1095 22),Z4812,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2028,Z5447,Z2028,Z2028⟩,⟨(R u127 Z2850 127),Z6346,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4092 u76 76),(R Z7279 u82 82),(R u65 Z441 65)⟩,⟨(R Z1310 u30 30),(R Z4926 u76 76),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2153,(R Z5585 u90 90),Z2153,Z2153⟩,⟨(R u127 Z3049 127),(R Z6664 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z706,(R Z4394 u90 90),(R Z7522 u88 88),Z706⟩,⟨(R u94 Z1480 94),(R Z5033 u76 76),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2344,(R Z5839 u112 112),Z2344,Z2344⟩,⟨(R u127 Z3259 127),Z6846,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,Z7032,(R u1 Z38 1)⟩,⟨Z974,Z4724,Z7839,Z974⟩,⟨Z1871,(R Z5238 u102 102),Z1871,Z1871⟩,⟨(R u113 Z2632 113),Z6168,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3876,(R Z7190 u82 82),(R (R Z297 u86 86) u102 102)⟩,⟨Z1174,Z4846,Z1174,Z1174⟩,⟨Z2044,Z5485,Z2044,Z2044⟩,⟨(R (R (R Z2907 u88 88) u116 116) u128 128),Z6410,(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R (R Z2907 u88 88) u116 116) u128 128)⟩⟩,⟨⟨Z492,Z4130,(R Z7359 u116 116),Z492⟩,⟨Z1381,(R Z4961 u76 76),Z1381,Z1381⟩,⟨(R Z2185 u108 108),(R Z5703 u112 112),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),Z6729,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z735 15),Z4458,(R Z7546 u88 88),(R u15 Z735 15)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R Z5050 u76 76),(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨Z2361,(R Z5869 u112 112),Z2361,Z2361⟩,⟨Z3319,(R Z6902 u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3684,Z7069,(R u65 Z115 65)⟩,⟨Z990,(R Z4748 u76 76),Z990,Z990⟩,⟨Z1928,(R Z5279 u102 102),Z1928,Z1928⟩,⟨(R u113 Z2731 113),(R Z6212 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3998,(R (R (R Z7212 u82 82) u88 88) u116 116),(R u79 Z344 79)⟩,⟨(R u22 Z1194 22),(R Z4879 u112 112),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2096,(R Z5514 u90 90),Z2096,Z2096⟩,⟨(R u113 Z2958 113),Z6544,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z557 79),Z4206,Z7432,(R u79 Z557 79)⟩,⟨Z1403,(R Z4980 u76 76),Z1403,Z1403⟩,⟨(R u44 Z2245 44),(R Z5747 u112 112),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3164 127),(R Z6763 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4528,Z7572,(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5091,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2399 u102 102),Z5996,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3454,(R Z6932 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z179,Z3760,Z7097,Z179⟩,⟨Z1065,(R Z4775 u102 102),Z1065,Z1065⟩,⟨Z1944,(R Z5307 u112 112),Z1944,Z1944⟩,⟨(R Z2801 u86 86),Z6280,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z392,Z4044,(R Z7249 u82 82),Z392⟩,⟨Z1280,(R Z4904 u76 76),Z1280,Z1280⟩,⟨(R u44 Z2137 44),(R (R Z5558 u90 90) u102 102),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3003,(R Z6592 u116 116),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z657 79),Z4326,(R Z7491 u88 88),(R u79 Z657 79)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5007 u76 76),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u44 Z2261 44),(R Z5806 u102 102),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u94 Z3221 94),(R Z6802 u88 88),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4610 u102 102),(R Z7685 u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1765,(R Z5163 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2527 113),Z6066,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3510,(R (R Z6956 u88 88) u116 116),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,Z7007,(R u65 Z23 65)⟩,⟨Z952,Z4692,Z7781,Z952⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5219,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u49 Z2548 49),Z6138,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u22 Z255 22),Z3849,(R Z7171 u116 116),(R u22 Z255 22)⟩,⟨(R (R u22 Z1101 22) u30 30),(R Z4818 u90 90),(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨Z2032,(R Z5455 u102 102),Z2032,Z2032⟩,⟨Z2860,(R Z6364 u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z450 65),(R Z4098 u76 76),(R (R Z7290 u82 82) u116 116),(R u65 Z450 65)⟩,⟨Z1355,(R Z4931 u76 76),Z1355,Z1355⟩,⟨Z2167,(R Z5604 u112 112),Z2167,Z2167⟩,⟨(R u127 Z3057 127),(R Z6704 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u94 Z711 94),(R (R Z4408 u90 90) u112 112),(R (R Z7528 u88 88) u116 116),(R u94 Z711 94)⟩,⟨Z1490,(R Z5037 u76 76),Z1490,Z1490⟩,⟨Z2349,Z5846,Z2349,Z2349⟩,⟨(R (R u127 Z3263 127) u128 128),(R Z6866 u116 116),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,(R Z7038 u82 82),(R u1 Z44 1)⟩,⟨Z978,(R Z4734 u76 76),Z978,Z978⟩,⟨Z1911,Z5245,Z1911,Z1911⟩,⟨(R u113 Z2636 113),(R Z6176 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3880,(R Z7196 u82 82),(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),Z4852,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u36 Z2048 36),Z5492,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2912,(R Z6440 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4156 u102 102),(R Z7401 u88 88),(R (R Z508 u76 76) u90 90)⟩,⟨Z1390,(R Z4965 u76 76),Z1390,Z1390⟩,⟨Z2189,(R Z5723 u102 102),Z2189,Z2189⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),Z6736,(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z743 79),Z4468,(R Z7551 u88 88),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5054 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2365,Z5956,Z2365,Z2365⟩,⟨Z3325,(R Z6907 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3703,Z7081,(R u65 Z126 65)⟩,⟨Z1004,Z4753,Z1004,Z1004⟩,⟨Z1932,(R Z5283 u102 102),Z1932,Z1932⟩,⟨(R u113 Z2739 113),(R (R Z6224 u82 82) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z356,(R Z4015 u102 102),(R Z7217 u82 82),Z356⟩,⟨(R u22 Z1198 22),(R Z4885 u112 112),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2112,(R Z5525 u90 90),Z2112,Z2112⟩,⟨Z2977,Z6556,Z2977,Z2977⟩⟩,⟨⟨Z586,Z4226,Z7451,Z586⟩,⟨Z1407,(R Z4988 u76 76),Z1407,Z1407⟩,⟨(R u44 Z2249 44),(R Z5789 u102 102),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3177,(R Z6776 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z760 15),(R Z4540 u112 112),Z7616,(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5100,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6020 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3460,Z6937,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3764,(R Z7104 u116 116),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1072 u86 86),Z4781,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2002,Z5311,Z2002,Z2002⟩,⟨(R (R Z2805 u86 86) u102 102),Z6292,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z401,(R Z4056 u76 76),(R (R Z7254 u82 82) u116 116),Z401⟩,⟨(R Z1286 u90 90),(R (R Z4912 u76 76) u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2141,(R Z5567 u90 90),Z2141,Z2141⟩,⟨(R Z3013 u90 90),Z6604,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z669,Z4346,(R (R Z7498 u88 88) u116 116),Z669⟩,⟨(R Z1445 u76 76),(R Z5011 u76 76),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2303,(R (R Z5811 u102 102) u112 112),Z2303,Z2303⟩,⟨(R u63 Z3232 63),Z6817,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4630,Z7740,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1783,Z5173,Z1783,Z1783⟩,⟨(R u113 Z2531 113),Z6078,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3531,Z6967,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,Z7014,(R u65 Z27 65)⟩,⟨Z965,Z4704,Z7796,Z965⟩,⟨(R u36 Z1831 36),(R Z5224 u90 90),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2572 113),Z6148,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3860,(R Z7175 u82 82),(R u22 Z263 22)⟩,⟨Z1150,(R Z4823 u90 90),Z1150,Z1150⟩,⟨(R u36 Z2036 36),(R Z5460 u112 112),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2878,(R Z6380 u88 88),Z2878,Z2878⟩⟩,⟨⟨Z465,(R (R Z4108 u76 76) u112 112),(R Z7308 u88 88),Z465⟩,⟨Z1364,(R Z4935 u76 76),Z1364,Z1364⟩,⟨Z2171,Z5629,Z2171,Z2171⟩,⟨Z3068,(R Z6714 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u94 Z716 94),Z4426,(R Z7535 u88 88),(R u94 Z716 94)⟩,⟨(R u94 Z1530 94),(R Z5041 u76 76),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2353,(R Z5853 u112 112),Z2353,Z2353⟩,⟨(R u63 Z3268 63),(R Z6887 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,(R Z7044 u82 82),(R u65 Z65 65)⟩,⟨Z982,(R Z4739 u76 76),Z982,Z982⟩,⟨(R Z1918 u102 102),Z5260,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u36 Z2666 36),(R Z6194 u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u15 Z320 15),Z3886,(R (R Z7202 u82 82) u88 88),(R u15 Z320 15)⟩,⟨(R u22 Z1185 22),Z4858,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z5501,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2940 113),Z6466,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z512,(R Z4176 u112 112),(R (R Z7408 u88 88) u116 116),Z512⟩,⟨Z1395,(R (R (R Z4970 u76 76) u90 90) u102 102),Z1395,Z1395⟩,⟨Z2231,Z5732,Z2231,Z2231⟩,⟨(R u63 Z3128 63),(R (R Z6750 u82 82) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4492,(R (R Z7561 u88 88) u116 116),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5059 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2380,(R Z5964 u82 82),Z2380,Z2380⟩,⟨Z3399,(R Z6911 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R Z7087 u88 88),(R u65 Z130 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z4762,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z1936,Z5290,Z1936,Z1936⟩,⟨Z2753,Z6244,Z2753,Z2753⟩⟩,⟨⟨Z372,Z4024,(R (R Z7224 u82 82) u116 116),Z372⟩,⟨Z1207,Z4892,Z1207,Z1207⟩,⟨Z2119,(R Z5539 u90 90),Z2119,Z2119⟩,⟨Z2984,Z6564,Z2984,Z2984⟩⟩,⟨⟨(R u15 Z622 15),Z4242,Z7460,(R u15 Z622 15)⟩,⟨Z1411,(R Z4995 u76 76),Z1411,Z1411⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z5796 u102 102),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R Z3201 u30 30),Z6784,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z764 15),Z4548,Z7632,(R u15 Z764 15)⟩,⟨Z1712,(R (R Z5111 u90 90) u112 112),Z1712,Z1712⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6036 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3488,Z6944,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3793,Z7135,(R u1 Z201 1)⟩,⟨(R u22 Z1079 22),Z4800,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2010,(R Z5423 u90 90),Z2010,Z2010⟩,⟨(R u63 Z2826 63),Z6310,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4068 u76 76) u90 90),(R (R Z7262 u82 82) u116 116),(R Z405 u88 88)⟩,⟨Z1296,(R (R Z4917 u76 76) u112 112),Z1296,Z1296⟩,⟨Z2145,(R Z5572 u90 90),Z2145,Z2145⟩,⟨(R Z3017 u90 90),Z6622,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4356 u112 112),(R Z7503 u88 88),(R Z694 u30 30)⟩,⟨Z1465,(R (R Z5024 u76 76) u102 102),Z1465,Z1465⟩,⟨Z2319,(R Z5816 u102 102),Z2319,Z2319⟩,⟨(R u63 Z3241 63),Z6822,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z888,Z4640,Z7750,Z888⟩,⟨(R Z1813 u100 100),(R Z5179 u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2535 113),Z6098,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3540,(R Z6979 u116 116),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3595,Z7020,(R u65 Z31 65)⟩,⟨Z970,(R Z4714 u112 112),Z7829,Z970⟩,⟨(R u44 (R u36 Z1835 36) 44),(R (R Z5231 u90 90) u112 112),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2594,(R Z6160 u116 116),Z2594,Z2594⟩⟩,⟨⟨Z284,Z3868,(R (R Z7185 u82 82) u116 116),Z284⟩,⟨Z1155,Z4835,Z1155,Z1155⟩,⟨Z2040,(R (R Z5477 u102 102) u112 112),Z2040,Z2040⟩,⟨Z2884,(R Z6396 u88 88),Z2884,Z2884⟩⟩,⟨⟨Z478,(R Z4116 u76 76),(R Z7318 u88 88),Z478⟩,⟨Z1371,(R Z4955 u76 76),Z1371,Z1371⟩,⟨Z2181,Z5650,Z2181,Z2181⟩,⟨(R u44 Z3087 44),Z6722,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z727 15),Z4448,(R Z7542 u88 88),(R u15 Z727 15)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R Z5045 u76 76),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨Z2357,(R Z5859 u112 112),Z2357,Z2357⟩,⟨(R u63 Z3272 63),Z6895,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3675,(R (R Z7050 u82 82) u116 116),(R Z87 u82 82)⟩,⟨Z986,(R Z4744 u76 76),Z986,Z986⟩,⟨Z1923,Z5265,Z1923,Z1923⟩,⟨(R u49 Z2706 49),(R Z6202 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3982,(R (R Z7207 u82 82) u88 88),(R u79 Z335 79)⟩,⟨Z1190,(R Z4873 u102 102),Z1190,Z1190⟩,⟨(R (R Z2081 u100 100) u112 112),Z5506,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u113 Z2952 113),Z6534,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4194,Z7421,(R u79 Z550 79)⟩,⟨Z1399,(R (R (R Z4975 u76 76) u90 90) u112 112),Z1399,Z1399⟩,⟨(R Z2238 u108 108),(R Z5739 u112 112),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3153 127),(R Z6755 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4506,(R (R Z7565 u88 88) u116 116),(R u79 Z751 79)⟩,⟨Z1631,(R Z5069 u112 112),Z1631,Z1631⟩,⟨(R (R Z2395 u102 102) u112 112),Z5980,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3434,(R Z6916 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3741,(R (R Z7092 u88 88) u116 116),(R u36 Z159 36)⟩,⟨(R u22 Z1032 22),Z4769,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1940,(R Z5299 u112 112),Z1940,Z1940⟩,⟨(R u22 Z2773 22),Z6256,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨Z380,(R Z4036 u112 112),(R (R Z7235 u82 82) u116 116),Z380⟩,⟨Z1259,(R Z4900 u112 112),Z1259,Z1259⟩,⟨Z2133,(R (R Z5553 u90 90) u102 102),Z2133,Z2133⟩,⟨Z2992,Z6576,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z646 79),Z4252,Z7478,(R u79 Z646 79)⟩,⟨Z1425,(R (R Z5003 u76 76) u102 102),Z1425,Z1425⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z5801 u102 102),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3211,(R Z6794 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z768 15),(R Z4600 u102 102),(R Z7649 u116 116),(R u15 Z768 15)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5144 u112 112),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2515 49),Z6050,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3498,(R Z6949 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3828,(R Z7155 u116 116),(R u65 Z226 65)⟩,⟨(R u22 Z1086 22),Z4805,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2019,Z5436,Z2019,Z2019⟩,⟨(R u127 Z2841 127),Z6320,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4076 u76 76),(R Z7270 u82 82),(R u1 Z426 1)⟩,⟨Z1303,(R Z4922 u76 76),Z1303,Z1303⟩,⟨(R u44 Z2149 44),(R Z5580 u90 90),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3031 63),Z6648,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z702,Z4366,(R Z7508 u88 88),Z702⟩,⟨(R Z1470 u30 30),(R (R Z5028 u76 76) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2338,Z5826,Z2338,Z2338⟩,⟨(R u127 Z3255 127),Z6828,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z926,Z4656,Z7755,Z926⟩,⟨(R u36 Z1819 36),(R Z5188 u112 112),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2539 113),Z6110,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3553,Z6993,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3566,Z7000,(R u65 Z20 65)⟩,⟨Z949,Z4676,(R Z7767 u116 116),Z949⟩,⟨(R u36 Z1824 36),(R Z5213 u102 102),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2544 49),Z6130,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3842,Z7168,(R u65 Z239 65)⟩,⟨(R (R u22 Z1097 22) u30 30),(R Z4813 u90 90),(R (R u22 Z1097 22) u30 30),(R (R u22 Z1097 22) u30 30)⟩,⟨Z2029,(R Z5450 u112 112),Z2029,Z2029⟩,⟨(R u127 Z2852 127),(R Z6350 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4094 u76 76),(R Z7281 u82 82),(R u65 Z446 65)⟩,⟨(R Z1311 u30 30),(R (R Z4928 u76 76) u102 102),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2154,Z5591,Z2154,Z2154⟩,⟨(R u127 Z3050 127),Z6668,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4396 u90 90),(R Z7523 u88 88),(R u94 Z707 94)⟩,⟨(R u94 Z1481 94),(R Z5034 u76 76),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2345,Z5840,Z2345,Z2345⟩,⟨(R u127 Z3260 127),Z6849,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,Z7033,(R u1 Z41 1)⟩,⟨Z975,Z4728,Z7851,Z975⟩,⟨Z1873,Z5240,Z1873,Z1873⟩,⟨(R u113 Z2633 113),(R Z6170 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3877,(R Z7192 u82 82),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1176 u88 88),Z4847,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2045,Z5486,Z2045,Z2045⟩,⟨(R (R Z2909 u88 88) u128 128),Z6414,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨Z503,(R Z4136 u90 90),(R Z7380 u116 116),Z503⟩,⟨Z1387,(R (R Z4962 u76 76) u112 112),Z1387,Z1387⟩,⟨(R Z2186 u108 108),(R Z5717 u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6731 u82 82),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z737 15),Z4460,(R Z7548 u88 88),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5051 u76 76) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2362,(R Z5870 u112 112),Z2362,Z2362⟩,⟨Z3320,(R (R Z6903 u82 82) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3686,Z7073,(R u65 Z116 65)⟩,⟨Z991,(R Z4749 u76 76),Z991,Z991⟩,⟨Z1929,(R Z5280 u102 102),Z1929,Z1929⟩,⟨(R u113 Z2732 113),(R Z6218 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4002,(R (R Z7213 u82 82) u88 88),(R u79 Z346 79)⟩,⟨(R u22 Z1195 22),Z4880,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2107,(R (R Z5517 u90 90) u112 112),Z2107,Z2107⟩,⟨Z2961,Z6546,Z2961,Z2961⟩⟩,⟨⟨(R Z562 u76 76),Z4210,Z7444,(R Z562 u76 76)⟩,⟨Z1404,(R (R Z4982 u76 76) u102 102),Z1404,Z1404⟩,⟨(R u44 Z2246 44),(R Z5748 u112 112),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3165 127),(R Z6765 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4532,Z7596,(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5095,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2400 u102 102) u112 112),Z6000,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3455,Z6933,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3761,Z7098,(R Z188 u76 76)⟩,⟨Z1069,Z4776,Z1069,Z1069⟩,⟨Z1950,(R Z5308 u112 112),Z1950,Z1950⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6282 u116 116),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z394,Z4048,(R Z7250 u82 82),Z394⟩,⟨(R Z1282 u90 90),(R Z4906 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2138 44),(R (R Z5562 u90 90) u112 112),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3005,Z6596,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z658 79),(R Z4334 u102 102),(R Z7493 u88 88),(R u79 Z658 79)⟩,⟨(R Z1442 u90 90),(R (R Z5008 u76 76) u112 112),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u44 (R u36 Z2262 36) 44),(R (R Z5807 u102 102) u112 112),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨(R u94 Z3222 94),(R (R Z6803 u88 88) u116 116),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4612 u102 102),Z7734,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1770 36),(R Z5164 u102 102),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2528 113),Z6068,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3527,(R Z6957 u88 88),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3577,Z7008,(R u65 Z24 65)⟩,⟨Z960,(R Z4696 u112 112),Z7785,Z960⟩,⟨(R u36 Z1828 36),Z5220,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2549 49),Z6140,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u22 Z259 22),Z3854,Z7172,(R u22 Z259 22)⟩,⟨(R (R u22 Z1102 22) u30 30),(R Z4819 u90 90),(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨Z2033,Z5456,Z2033,Z2033⟩,⟨Z2871,(R Z6368 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z452 65),(R Z4100 u76 76),(R (R Z7291 u82 82) u116 116),(R u65 Z452 65)⟩,⟨Z1356,(R Z4932 u76 76),Z1356,Z1356⟩,⟨Z2168,Z5605,Z2168,Z2168⟩,⟨(R u127 Z3061 127),(R Z6706 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u94 Z713 94),(R Z4410 u90 90),(R Z7529 u88 88),(R u94 Z713 94)⟩,⟨Z1493,(R (R Z5038 u76 76) u112 112),Z1493,Z1493⟩,⟨Z2350,(R Z5847 u112 112),Z2350,Z2350⟩,⟨(R u63 Z3265 63),(R Z6881 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R (R Z7039 u82 82) u88 88),(R u1 Z45 1)⟩,⟨Z979,(R Z4736 u76 76),Z979,Z979⟩,⟨Z1912,Z5255,Z1912,Z1912⟩,⟨(R Z2645 u116 116),(R (R Z6178 u82 82) u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u15 Z309 15),Z3881,(R (R Z7199 u82 82) u116 116),(R u15 Z309 15)⟩,⟨Z1181,(R Z4855 u112 112),Z1181,Z1181⟩,⟨(R u36 Z2049 36),(R Z5495 u112 112),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u49 Z2920 49),Z6442,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4158,(R Z7402 u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨Z1392,(R (R Z4966 u76 76) u90 90),Z1392,Z1392⟩,⟨(R u44 Z2191 44),(R Z5728 u112 112),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3124,Z6747,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z744 79),Z4472,(R Z7553 u88 88),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5055 u76 76),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2366,Z5958,Z2366,Z2366⟩,⟨Z3327,(R Z6908 u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3704,(R Z7082 u88 88),(R u65 Z127 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z4754 u90 90),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z1933,(R Z5284 u102 102),Z1933,Z1933⟩,⟨(R u113 Z2743 113),(R Z6228 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z359,(R Z4016 u102 102),(R Z7218 u82 82),Z359⟩,⟨Z1200,Z4886,Z1200,Z1200⟩,⟨Z2113,(R (R Z5533 u90 90) u102 102),Z2113,Z2113⟩,⟨Z2978,(R Z6558 u116 116),Z2978,Z2978⟩⟩,⟨⟨Z618,Z4232,Z7454,Z618⟩,⟨Z1408,(R Z4989 u76 76),Z1408,Z1408⟩,⟨(R u44 (R u36 Z2250 36) 44),(R (R Z5792 u102 102) u112 112),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3194,Z6777,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z761 15),Z4542,Z7617,(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5104 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6028,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3463,Z6939,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3765,Z7105,(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1074 u86 86),Z4782,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2004,Z5312,Z2004,Z2004⟩,⟨Z2806,(R Z6294 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R Z402 u88 88),(R Z4062 u76 76),(R Z7255 u82 82),(R Z402 u88 88)⟩,⟨Z1287,(R Z4914 u76 76),Z1287,Z1287⟩,⟨Z2142,(R (R Z5568 u90 90) u112 112),Z2142,Z2142⟩,⟨(R Z3014 u90 90),Z6608,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z671,Z4348,(R Z7499 u88 88),Z671⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z5021 u76 76) u102 102),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2304,(R (R Z5812 u102 102) u112 112),Z2304,Z2304⟩,⟨(R u63 Z3234 63),Z6819,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4634 u112 112),Z7741,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1791,(R Z5174 u112 112),Z1791,Z1791⟩,⟨(R u113 Z2532 113),(R Z6090 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3536,Z6969,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3591,Z7015,(R u65 Z28 65)⟩,⟨Z966,Z4708,Z7799,Z966⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z5227 u90 90),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u113 Z2573 113),Z6154,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u22 Z264 22),Z3861,(R Z7176 u82 82),(R u22 Z264 22)⟩,⟨Z1151,Z4827,Z1151,Z1151⟩,⟨(R u36 Z2037 36),Z5461,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2880,(R (R Z6390 u88 88) u116 116),Z2880,Z2880⟩⟩,⟨⟨Z471,(R Z4110 u76 76),(R Z7310 u88 88),Z471⟩,⟨Z1366,(R Z4936 u76 76),Z1366,Z1366⟩,⟨Z2172,Z5636,Z2172,Z2172⟩,⟨Z3071,Z6716,Z3071,Z3071⟩⟩,⟨⟨(R u94 Z717 94),Z4428,(R (R Z7536 u88 88) u116 116),(R u94 Z717 94)⟩,⟨(R u94 Z1536 94),(R Z5042 u76 76),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2354,Z5855,Z2354,Z2354⟩,⟨(R u63 Z3269 63),Z6888,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,(R Z7046 u82 82),(R u65 Z66 65)⟩,⟨Z983,(R Z4740 u76 76),Z983,Z983⟩,⟨(R Z1919 u102 102),Z5261,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u36 Z2667 36),(R Z6196 u82 82),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u79 Z328 79),(R Z3974 u76 76),(R (R Z7203 u82 82) u88 88),(R u79 Z328 79)⟩,⟨(R u22 Z1186 22),(R Z4868 u102 102),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z5503 u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2943 113),(R Z6482 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4178,(R Z7409 u88 88),(R u15 Z518 15)⟩,⟨Z1396,(R (R Z4972 u76 76) u90 90),Z1396,Z1396⟩,⟨Z2235,(R Z5734 u112 112),Z2235,Z2235⟩,⟨(R u63 Z3140 63),(R Z6751 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4498 u112 112),(R Z7562 u88 88),(R u79 Z748 79)⟩,⟨Z1606,Z5062,Z1606,Z1606⟩,⟨Z2381,Z5968,Z2381,Z2381⟩,⟨Z3417,(R Z6913 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z141,Z3737,(R Z7088 u88 88),Z141⟩,⟨Z1023,(R Z4764 u112 112),Z1023,Z1023⟩,⟨Z1937,Z5292,Z1937,Z1937⟩,⟨Z2767,Z6246,Z2767,Z2767⟩⟩,⟨⟨Z375,Z4028,(R Z7228 u82 82),Z375⟩,⟨Z1235,Z4893,Z1235,Z1235⟩,⟨Z2125,(R Z5540 u90 90),Z2125,Z2125⟩,⟨Z2989,Z6566,Z2989,Z2989⟩⟩,⟨⟨(R u15 Z630 15),Z4244,Z7466,(R u15 Z630 15)⟩,⟨Z1412,(R (R Z4998 u76 76) u112 112),Z1412,Z1412⟩,⟨(R u44 Z2254 44),(R Z5797 u102 102),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R Z3203 u30 30),Z6786,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z765 15),Z4552,Z7643,(R u15 Z765 15)⟩,⟨(R u36 Z1723 36),(R Z5112 u90 90),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u44 Z2465 44),Z6040,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3493,Z6945,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3823,Z7136,(R u1 Z213 1)⟩,⟨(R u22 Z1080 22),Z4801,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2013,(R Z5424 u90 90),Z2013,Z2013⟩,⟨(R u127 Z2834 127),Z6312,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z406,(R Z4070 u76 76),(R Z7263 u82 82),Z406⟩,⟨Z1297,(R Z4918 u76 76),Z1297,Z1297⟩,⟨Z2146,(R (R Z5573 u90 90) u112 112),Z2146,Z2146⟩,⟨Z3018,Z6624,Z3018,Z3018⟩⟩,⟨⟨(R Z695 u30 30),Z4358,(R Z7504 u88 88),(R Z695 u30 30)⟩,⟨Z1467,(R (R (R Z5025 u76 76) u102 102) u112 112),Z1467,Z1467⟩,⟨Z2321,(R Z5819 u112 112),Z2321,Z2321⟩,⟨(R u63 Z3247 63),Z6825,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z917,Z4644,(R Z7751 u116 116),Z917⟩,⟨(R Z1814 u100 100),(R Z5183 u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2536 113),(R Z6102 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3542,Z6980,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3596,Z7021,(R u65 Z32 65)⟩,⟨Z971,(R Z4716 u112 112),(R Z7830 u116 116),Z971⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z5232 u90 90),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u49 Z2597 49),Z6162,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3873,(R Z7186 u82 82),(R Z294 u86 86)⟩,⟨Z1167,Z4836,Z1167,Z1167⟩,⟨(R u36 Z2041 36),(R Z5478 u102 102),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2885,(R Z6398 u88 88),Z2885,Z2885⟩⟩,⟨⟨Z483,(R Z4118 u76 76),(R Z7319 u88 88),Z483⟩,⟨Z1375,(R (R Z4957 u76 76) u102 102),Z1375,Z1375⟩,⟨Z2182,(R Z5683 u112 112),Z2182,Z2182⟩,⟨(R u44 Z3091 44),Z6724,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z728 15),Z4452,(R (R Z7543 u88 88) u116 116),(R u15 Z728 15)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z5046 u76 76),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨Z2358,(R Z5864 u112 112),Z2358,Z2358⟩,⟨(R u63 Z3273 63),(R Z6898 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z88,Z3677,(R Z7051 u82 82),Z88⟩,⟨Z987,(R Z4745 u76 76),Z987,Z987⟩,⟨Z1925,Z5266,Z1925,Z1925⟩,⟨(R u49 Z2707 49),(R Z6204 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3984,(R (R Z7208 u82 82) u88 88),(R u79 Z340 79)⟩,⟨Z1191,(R Z4874 u102 102),Z1191,Z1191⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z5507,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2953 113),Z6536,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4198 u90 90),Z7422,(R u79 Z551 79)⟩,⟨Z1400,(R (R Z4976 u76 76) u90 90),Z1400,Z1400⟩,⟨(R Z2240 u108 108),Z5741,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3154 127),(R Z6757 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4508,(R Z7566 u88 88),(R u79 Z752 79)⟩,⟨(R u94 Z1644 94),Z5070,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R (R Z2396 u102 102) u112 112),Z5982,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3437,(R Z6918 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3756,(R Z7093 u88 88),(R u36 Z160 36)⟩,⟨Z1037,(R Z4770 u90 90),Z1037,Z1037⟩,⟨Z1941,Z5301,Z1941,Z1941⟩,⟨Z2781,Z6260,Z2781,Z2781⟩⟩,⟨⟨Z383,Z4038,(R Z7236 u82 82),Z383⟩,⟨Z1260,Z4901,Z1260,Z1260⟩,⟨Z2134,(R (R Z5554 u90 90) u102 102),Z2134,Z2134⟩,⟨Z2994,Z6580,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z647 79),(R Z4314 u90 90),(R Z7486 u116 116),(R u79 Z647 79)⟩,⟨Z1427,(R Z5004 u76 76),Z1427,Z1427⟩,⟨(R u44 Z2258 44),(R Z5802 u102 102),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u94 Z3212 94),(R Z6796 u88 88),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4604 u102 102),Z7653,(R u79 Z786 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5158 u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2524 49),Z6054,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3500,(R Z6951 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3829,Z7156,(R u65 Z227 65)⟩,⟨(R u22 Z1088 22),(R Z4809 u112 112),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2024,(R Z5439 u112 112),Z2024,Z2024⟩,⟨(R u127 Z2846 127),(R Z6340 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4078 u76 76),(R (R Z7275 u82 82) u116 116),(R u65 Z434 65)⟩,⟨Z1304,(R (R Z4923 u76 76) u90 90),Z1304,Z1304⟩,⟨(R u44 Z2150 44),(R (R Z5581 u90 90) u112 112),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 Z3036 63),Z6652,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4372 u90 90),(R (R Z7509 u88 88) u116 116),(R u94 Z703 94)⟩,⟨(R Z1471 u30 30),(R Z5029 u76 76),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2340,(R Z5832 u112 112),Z2340,Z2340⟩,⟨(R u127 Z3256 127),Z6839,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z934,(R Z4660 u112 112),Z7758,Z934⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5189 u112 112),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2540 113),(R Z6114 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3555,Z6994,Z3555,Z3555⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33796 ok33796)
