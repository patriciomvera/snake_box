import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s40191 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490073) (lf 990907372917112868) (lf 57349)) (node (lf 8117414157133615939724) (lf 100066027552796) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 138551150198940) (lf 990873288258060308) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925351) (lf 6567707499954620760076) (lf 1925351) (lf 1925351))) (node (node (lf 79791760605869320014209028) (lf 3359055) (lf 8117477213021594533930) (lf 79791760605869320014209028)) (node (lf 127005338443943) (lf 8265123222106065813544) (lf 127005338443943) (lf 127005338443943)) (node (lf 7315529741) (lf 7248535600) (lf 7315529741) (lf 7315529741)) (node (lf 1957999) (lf 9002857861673805905932) (lf 1957999) (lf 1957999))) (node (node (lf 26939175854093) (lf 3506557) (lf 9002857882564526833714) (lf 26939175854093)) (node (lf 33538393350157) (lf 116553870278708) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132995624981) (lf 120953527591004) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577650871) (lf 990873288056373268) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838659591) (lf 123154966773776) (lf 1098981670956924988) (lf 5838659591)) (node (lf 101717107957927) (lf 138555109113976) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605909) (lf 7305676339897124077576) (lf 68725718605909) (lf 68725718605909)) (node (lf 1139548161054572732) (lf 93461709930532) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 729663413244969092) (lf 3309861) (lf 1044926379994775590) (lf 729663413244969092)) (node (lf 1826977) (lf 123155772080156) (lf 1826977) (lf 1826977)) (node (lf 1867988) (lf 111063492804644) (lf 1867988) (lf 1867988)) (node (lf 1892455) (lf 846753699786424332) (lf 1892455) (lf 1892455))) (node (node (lf 10403029131) (lf 3473751) (lf 990889780730806320) (lf 10403029131)) (node (lf 57727649128487) (lf 1008900880973856812) (lf 57727649128487) (lf 57727649128487)) (node (lf 8781650092566125297862) (lf 1044938474623066172) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577896691) (lf 936825695555420172) (lf 16577896691) (lf 16577896691))) (node (node (lf 88520417976457) (lf 116553870114851) (lf 990889781804892210) (lf 88520417976457)) (node (lf 11142328842871013425166) (lf 16912449588) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 16443416725) (lf 6272523563778688778248) (lf 16443416725) (lf 16443416725)) (node (lf 17249018101) (lf 936849887495585812) (lf 17249018101) (lf 17249018101))) (node (node (lf 3959660571) (lf 94561490010136) (lf 1098987168515063878) (lf 3959660571)) (node (lf 16644513974) (lf 891787499385962504) (lf 16644513974) (lf 16644513974)) (node (lf 123709890978005) (lf 1098953083654111240) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056439) (lf 114354578391076) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1543577607) (lf 3211569) (lf 8117504232420335550502) (lf 1543577607)) (node (lf 2214797329) (lf 783718697629237288) (lf 2214797329) (lf 2214797329)) (node (lf 126458200178887) (lf 105015709843494) (lf 126458200178887) (lf 126458200178887)) (node (lf 9076870068535266164902) (lf 7305676342096147333132) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321394720907) (lf 3195235) (lf 1044938474622779440) (lf 86321394720907)) (node (lf 1044936279962468488) (lf 8265069181109560524844) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12396644407632502259728) (lf 990902975072010314) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 68727329169461) (lf 846758097832935444) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5570453523) (lf 6346436645261274316816) (lf 114361558204496) (lf 5570453523)) (node (lf 11215841098488869093392) (lf 1135023662652096584) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711868629) (lf 6567707497755597504520) (lf 16711868629) (lf 16711868629)) (node (lf 16980599027) (lf 8117459186528457113620) (lf 16980599027) (lf 16980599027))) (node (node (lf 1286173) (lf 1008922871206674456) (lf 8560235120479169036368) (lf 1286173)) (node (lf 102816351084699) (lf 1004384090159480844) (lf 102816351084699) (lf 102816351084699)) (node (lf 794719) (lf 8117414143935113560072) (lf 794719) (lf 794719)) (node (lf 17249050873) (lf 103366441533476) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 990885382684278826) (lf 13356032135)) (node (lf 1466531) (lf 837761894499958824) (lf 1466531) (lf 1466531)) (node (lf 99740291233317385788735498) (lf 1004423674591936554) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355080093864) (lf 828760197366693900) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 3154239499) (lf 3178869) (lf 114356457701424) (lf 3154239499)) (node (lf 8633859947400709554314) (lf 11677368366) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102158438002440724053245970) (lf 1044957723055947856) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982748884) (lf 765693303735009300) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 46732801187861) (lf 95667175669776) (lf 7748542341442337062972) (lf 46732801187861)) (node (lf 33538661834773) (lf 117661971955796) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510733439131) (lf 891787497707962376) (lf 121510733439131) (lf 121510733439131)) (node (lf 68726792364093) (lf 8560280123490093989908) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103914386186389) (lf 774704901304713244) (lf 1098999263142969436) (lf 103914386186389)) (node (lf 68723570860061) (lf 76973062479884) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101304993) (lf 8560226073697495678984) (lf 15101304993) (lf 15101304993)) (node (lf 3211529) (lf 936857579513495588) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155655) (lf 3440925) (lf 120953527566372) (lf 155655)) (node (lf 270359) (lf 10469572636) (lf 270359) (lf 270359)) (node (lf 1564859) (lf 1044957719029415956) (lf 1564859) (lf 1564859)) (node (lf 1990819) (lf 7453151215494289850380) (lf 1990819) (lf 1990819))) (node (node (lf 79174032212100) (lf 3244369) (lf 8117504234619358806058) (lf 79174032212100)) (node (lf 100617059360903) (lf 9298167911833444024360) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535523139655) (lf 909832140035276850) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943823) (lf 8560181039900245147660) (lf 16040943823) (lf 16040943823))) (node (node (lf 44531361882121) (lf 3408255) (lf 9002902918560800620594) (lf 44531361882121)) (node (lf 59927477723173) (lf 13825065012) (lf 59927477723173) (lf 59927477723173)) (node (lf 14832804051) (lf 127556167499880) (lf 14832804051) (lf 14832804051)) (node (lf 70926621122665) (lf 828760197903564820) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12282159239) (lf 774704900767711256) (lf 9002920943954426413126) (lf 12282159239)) (node (lf 135802102669479) (lf 860268901815189512) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605853) (lf 8560054936911655288840) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056879) (lf 891806189405683748) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2483101701) (lf 3227943) (lf 936849888703545382) (lf 2483101701)) (node (lf 1826971) (lf 6420241649148895789096) (lf 1826971) (lf 1826971)) (node (lf 15302557828) (lf 115455096930340) (lf 15302557828) (lf 15302557828)) (node (lf 7047274535) (lf 945832893064970252) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476885643) (lf 3391835) (lf 103366441533488) (lf 11476885643)) (node (lf 57727112224777) (lf 100067101294636) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092016033906830) (lf 990900782491205702) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 945832894810177548) (lf 16577880275) (lf 16577880275))) (node (node (lf 720655664502898824) (lf 589859) (lf 936852088934760508) (lf 720655664502898824)) (node (lf 131403384971407) (lf 116560447045686) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761367) (lf 7305541231908302716936) (lf 1761367) (lf 1761367)) (node (lf 16712114361) (lf 101165002752020) (lf 16712114361) (lf 16712114361))) (node (node (lf 6107127819) (lf 1008900880973791256) (lf 9002947967751213940810) (lf 6107127819)) (node (lf 1531963) (lf 990896930509520904) (lf 1531963) (lf 1531963)) (node (lf 121510733455517) (lf 9002812823478508863496) (lf 121510733455517) (lf 121510733455517)) (node (lf 2023663) (lf 7248150564) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4764852231) (lf 3195187) (lf 945847188461338662) (lf 4764852231)) (node (lf 6509830161) (lf 92363808997416) (lf 6509830161) (lf 6509830161)) (node (lf 1035945575865442438) (lf 945860936248999974) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 66527500738633) (lf 9002776796880513089548) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 95117487743109) (lf 3342691) (lf 990900775847247920) (lf 95117487743109)) (node (lf 90068884478223274941366282) (lf 8265096202707324796972) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027440272) (lf 1044957722653294666) (lf 14027440272) (lf 14027440272)) (node (lf 112434676543674628493180980) (lf 945837291111481364) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14161191059) (lf 7822176171160722800656) (lf 1098993770148298834) (lf 14161191059)) (node (lf 92487031301390908245950482) (lf 1135026961187029064) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15034138836) (lf 7453151213295266594824) (lf 15034138836) (lf 15034138836)) (node (lf 16846315739) (lf 7748542319452104507412) (lf 16846315739) (lf 16846315739))) (node (node (lf 18143888187405) (lf 14630469656) (lf 990906274479308880) (lf 18143888187405)) (node (lf 7010609527555859234970) (lf 105012756086796) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843423) (lf 7453376393276635529224) (lf 1843423) (lf 1843423)) (node (lf 3162371) (lf 120958627840036) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40133315338247) (lf 3506497) (lf 8117369126630537445418) (lf 40133315338247)) (node (lf 88255274378863047984037892) (lf 1008898681950765096) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119860593516682) (lf 105015306240048) (lf 119860593516682) (lf 119860593516682)) (node (lf 7315742763) (lf 9002812825677532119052) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301985295) (lf 3252619) (lf 1098993765584617520) (lf 5301985295)) (node (lf 26941055131685) (lf 113261375242286) (lf 26941055131685) (lf 26941055131685)) (node (lf 133605092925651) (lf 1098992671106433104) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147447) (lf 7453250299084138692628) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108525670547) (lf 9664102416) (lf 7748569363040101335100) (lf 117108525670547)) (node (lf 64324987412501) (lf 9298167936022699835476) (lf 64324987412501) (lf 64324987412501)) (node (lf 120410684874907) (lf 1044909887320260616) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792886373586534460) (lf 9003056024455457079316) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 88521223348365) (lf 8264916049926136627228) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094009373) (lf 860280997248581652) (lf 4094009373) (lf 4094009373)) (node (lf 17248821409) (lf 8560235080896750436360) (lf 17248821409) (lf 17248821409)) (node (lf 3375377) (lf 1098987168514752548) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138821) (lf 3408159) (lf 134148204101668) (lf 1138821)) (node (lf 221199) (lf 8265096193911231774748) (lf 221199) (lf 221199)) (node (lf 175930450870320) (lf 105014500835364) (lf 175930450870320) (lf 175930450870320)) (node (lf 7852597349) (lf 8559955859918876213260) (lf 7852597349) (lf 7852597349))) (node (node (lf 92368641532036) (lf 3227987) (lf 990885383758381098) (lf 92368641532036)) (node (lf 8486285992611741450374) (lf 8264925065921484406828) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912858300615) (lf 1044940128856637490) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040714415) (lf 7748542315054057996300) (lf 16040714415) (lf 16040714415))) (node (node (lf 82209907356971112272592904) (lf 3539327) (lf 9002920932959310135346) (lf 82209907356971112272592904)) (node (lf 103365704237196) (lf 1135023662652096564) (lf 103365704237196) (lf 103365704237196)) (node (lf 14832804051) (lf 1099005860212703327) (lf 14832804051) (lf 14832804051)) (node (lf 1693423836756607080) (lf 7674647256766074994708) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 13745439023113) (lf 774711497837576216) (lf 936857581392625734) (lf 13745439023113)) (node (lf 7010591510958326464662) (lf 74773166325768) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389402717) (lf 101164196954120) (lf 8389402717) (lf 8389402717)) (node (lf 974959) (lf 1044928579017981988) (lf 974959) (lf 974959)))) (node (node (node (lf 9463472261) (lf 3424553) (lf 7674737338654227218470) (lf 9463472261)) (node (lf 1564815) (lf 774711499716657192) (lf 1564815) (lf 1564815)) (node (lf 47834057990151) (lf 127556167467044) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577798375) (lf 1098955282677268492) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155085) (lf 3375457) (lf 120958627840048) (lf 1155085)) (node (lf 101716168335497) (lf 9297996777246626889772) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436465169) (lf 1044943972181205062) (lf 5436465169) (lf 5436465169)) (node (lf 16309182643) (lf 9003001976861882023948) (lf 16309182643) (lf 16309182643))) (node (node (lf 936836693155233928) (lf 15033720928) (lf 1098987173078532166) (lf 936836693155233928)) (node (lf 1071961176664260750) (lf 12482838586) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430134423) (lf 8117197971152999383048) (lf 14430134423) (lf 14430134423)) (node (lf 16712016057) (lf 7674692292762348781588) (lf 16712016057) (lf 16712016057))) (node (node (lf 12550643867) (lf 4832264216) (lf 9002956974950468698186) (lf 12550643867)) (node (lf 11585104750433446281242) (lf 1044909887320743944) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 139103322218653) (lf 945857085945036808) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445859000902036996286) (lf 891810587452260388) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 9597689991) (lf 3424567) (lf 1044926380263669798) (lf 9597689991)) (node (lf 15100813457) (lf 981877083783725096) (lf 15100813457) (lf 15100813457)) (node (lf 57729796874249) (lf 1044940128051331110) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751456828358694338600) (lf 891789696731316236) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 702640716170477700) (lf 3309929) (lf 936859778536783920) (lf 702640716170477700)) (node (lf 129204361732267) (lf 8265123224305089069100) (lf 129204361732267) (lf 129204361732267)) (node (lf 1728595) (lf 1098989372571549770) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 1098959680723779604) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161240211) (lf 6715389541134645952528) (lf 127555697737832) (lf 14161240211)) (node (lf 133602945163411) (lf 16912449608) (lf 133602945163411) (lf 133602945163411)) (node (lf 16644833492) (lf 666607518889443336) (lf 16644833492) (lf 16644833492)) (node (lf 16846119099) (lf 9002920916466635718676) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569869) (lf 16912449560) (lf 1098992666073202768) (lf 51131384569869)) (node (lf 9224227823600260169882) (lf 909832137485139980) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843297) (lf 9002902895471056437256) (lf 1843297) (lf 1843297)) (node (lf 3260675) (lf 891816085010481188) (lf 3260675) (lf 3260675)))) (node (node (node (lf 40133852209157) (lf 3211591) (lf 101166479147050) (lf 40133852209157)) (node (lf 30239724216359) (lf 7896134297435675148328) (lf 30239724216359) (lf 30239724216359)) (node (lf 6241787979) (lf 111063492804656) (lf 6241787979) (lf 6241787979)) (node (lf 16846250187) (lf 990893082487259148) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892722831) (lf 3506553) (lf 127550597431344) (lf 13892722831)) (node (lf 33538124898341) (lf 123156980039726) (lf 33538124898341) (lf 33538124898341)) (node (lf 133605361377491) (lf 1044950575089516626) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130803) (lf 9002776801278559600660) (lf 16712130803) (lf 16712130803))) (node (node (lf 116558232961156) (lf 102264245534736) (lf 9002947960054632546364) (lf 116558232961156)) (node (lf 64324987297813) (lf 123159664394326) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956933029675162) (lf 828753600028393480) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719069) (lf 101166210138148) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121508719763613) (lf 837755296490618908) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570810909) (lf 891817739512496148) (lf 68723570810909) (lf 68723570810909)) (node (lf 876647) (lf 990866692060708872) (lf 876647) (lf 876647)) (node (lf 3178773) (lf 1044946171204288548) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 846767993437683750) (lf 1204359)) (node (lf 1319067) (lf 117658213859356) (lf 1319067) (lf 1319067)) (node (lf 581699) (lf 12819300388) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 765688905285795852) (lf 7852564517) (lf 7852564517))) (node (node (lf 2885804043) (lf 3391829) (lf 101167015542832) (lf 2885804043)) (node (lf 26940786663461) (lf 94562832252972) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912858267791) (lf 115461540216914) (lf 114912858267791) (lf 114912858267791)) (node (lf 7852679251) (lf 9002920912068589207564) (lf 7852679251) (lf 7852679251))) (node (node (lf 82209907429036952849055752) (lf 11543085091) (lf 9002947954557074407474) (lf 82209907429036952849055752)) (node (lf 12617883788) (lf 1135026961187029044) (lf 12617883788) (lf 12617883788)) (node (lf 16443482325) (lf 134155384815724) (lf 16443482325) (lf 16443482325)) (node (lf 16712130793) (lf 9002812830075578630164) (lf 16712130793) (lf 16712130793))) (node (node (lf 1261021641035644936) (lf 981877083783626776) (lf 990900776921169990) (lf 1261021641035644936)) (node (lf 9076653868811560468630) (lf 105012487651336) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820701) (lf 945830694041813000) (lf 6241820701) (lf 6241820701)) (node (lf 2105591) (lf 12348424228) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1155205) (lf 3309867) (lf 7748542329347709157414) (lf 1155205)) (node (lf 2214830105) (lf 8043555127638289121320) (lf 2214830105) (lf 2214830105)) (node (lf 98531217785703672605851654) (lf 134153237332004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 8560036924712169029644) (lf 16040911015) (lf 16040911015))) (node (node (lf 1946296333) (lf 3490145) (lf 891816085010481200) (lf 1946296333)) (node (lf 101166412513416) (lf 11543314476) (lf 101166412513416) (lf 101166412513416)) (node (lf 6510223433) (lf 1098987168514957382) (lf 6510223433) (lf 6510223433)) (node (lf 68727597867093) (lf 765693303332306964) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1812111379) (lf 954842291477086224) (lf 111063023321162) (lf 1812111379)) (node (lf 3288719377) (lf 123157785346106) (lf 3288719377) (lf 3288719377)) (node (lf 118211661586583) (lf 666607514057605128) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615707) (lf 846758101054357524) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627467) (lf 12482723864) (lf 1044946171472969802) (lf 12550627467)) (node (lf 103916399648923) (lf 1098953083654496264) (lf 103916399648923) (lf 103916399648923)) (node (lf 1135030266232520860) (lf 1098979473275912200) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056893) (lf 990889780730806308) (lf 1056893) (lf 1056893)))) (node (node (node (lf 11208351879) (lf 3391803) (lf 846770192460939306) (lf 11208351879)) (node (lf 352291) (lf 819747495990444072) (lf 352291) (lf 352291)) (node (lf 6107553867) (lf 860285396771553322) (lf 6107553867) (lf 6107553867)) (node (lf 136355080093924) (lf 990868890009862156) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 774704907479523460) (lf 3260781) (lf 1098989367538040880) (lf 774704907479523460)) (node (lf 129205167055019) (lf 9150593961442522431532) (lf 129205167055019) (lf 129205167055019)) (node (lf 50033483997203) (lf 945870277333106768) (lf 50033483997203) (lf 50033483997203)) (node (lf 1135043461982863588) (lf 8117315071340380995604) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 46730922074131) (lf 7822194185559232315408) (lf 8117459208518689669180) (lf 46730922074131)) (node (lf 1089971177395601554) (lf 123159127523406) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 50033349713947) (lf 74770012209160) (lf 50033349713947) (lf 50033349713947)) (node (lf 70926889558125) (lf 936830093601931284) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85837127663781805736280076) (lf 8043537106642709839900) (lf 1044950569519480914) (lf 85837127663781805736280076)) (node (lf 4094124061) (lf 1004423672578670604) (lf 4094124061) (lf 4094124061)) (node (lf 106390194929471084095471648) (lf 909801898767892488) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3350935) (lf 1044938474622779428) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926082057) (lf 3457353) (lf 891806191956049962) (lf 40134926082057)) (node (lf 88859811084653856798556166) (lf 8265096200508301541416) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6241738765) (lf 122610311200816) (lf 6241738765) (lf 6241738765)) (node (lf 8389501035) (lf 7748479264659274694668) (lf 8389501035) (lf 8389501035))) (node (node (lf 13892706439) (lf 3375485) (lf 990893085037396018) (lf 13892706439)) (node (lf 59926403964941) (lf 12214255668) (lf 59926403964941) (lf 59926403964941)) (node (lf 1089990970819895442) (lf 1098993765584724050) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 16577880279) (lf 891794094777827348) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677910035) (lf 113259361976336) (lf 990895279363031100) (lf 1677910035)) (node (lf 1499191) (lf 9150593986731289870426) (lf 1499191) (lf 1499191)) (node (lf 6510321755) (lf 8560036922513145774088) (lf 6510321755) (lf 6510321755)) (node (lf 1153060609606975708) (lf 990883183660941348) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 121508719730829) (lf 1008892084880834588) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100906021021) (lf 1004413777510744084) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892581) (lf 1098953083654602760) (lf 1892581) (lf 1892581)) (node (lf 3375385) (lf 990906273405468708) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 155653) (lf 3522841) (lf 115455969345572) (lf 155653)) (node (lf 8117414155484147122316) (lf 102265050841116) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1135011022429847708) (lf 1004423673115541524) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1990887) (lf 828743704692031500) (lf 1990887) (lf 1990887))) (node (node (lf 92918464454791) (lf 3440975) (lf 8560199070791429079082) (lf 92918464454791)) (node (lf 100616656707719) (lf 119858042454056) (lf 100616656707719) (lf 100616656707719)) (node (lf 7315628045) (lf 134153237332016) (lf 7315628045) (lf 7315628045)) (node (lf 7449960527) (lf 7453376395475658784780) (lf 7449960527) (lf 7449960527))) (node (node (lf 26939175854089) (lf 3539325) (lf 7453376416366379712562) (lf 26939175854089)) (node (lf 59927477755949) (lf 123151745351732) (lf 59927477755949) (lf 59927477755949)) (node (lf 64327135158293) (lf 122610311331932) (lf 64327135158293) (lf 64327135158293)) (node (lf 9150697582724241866934) (lf 1044916484390125588) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838921751) (lf 9150593946049359642640) (lf 7674755370644922777670) (lf 5838921751)) (node (lf 101717107957911) (lf 12818571312) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398294557) (lf 7453250292487068925960) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609204125884) (lf 801734195516096548) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 1089541) (lf 3326245) (lf 91266713255974) (lf 1089541)) (node (lf 1269911) (lf 9298167905236374257692) (lf 1269911) (lf 1269911)) (node (lf 1736836) (lf 111057050353700) (lf 1736836) (lf 1736836)) (node (lf 7449944167) (lf 891789696731217932) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476770955) (lf 3490135) (lf 1044932977064558640) (lf 11476770955)) (node (lf 57727112241161) (lf 11543150636) (lf 57727112241161) (lf 57727112241161)) (node (lf 8191291231262545068174) (lf 909835989198389318) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846332147) (lf 9002947933666353479692) (lf 16846332147) (lf 16846332147))) (node (node (lf 114908697043081) (lf 116553870278691) (lf 9003001997752602951730) (lf 114908697043081)) (node (lf 11142328842320922066958) (lf 102266795671606) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16443482325) (lf 630578717843881992) (lf 16443482325) (lf 16443482325)) (node (lf 141303956283577) (lf 945857086750343188) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6107144219) (lf 94562832187416) (lf 7748569370736682729546) (lf 6107144219)) (node (lf 136351858475176) (lf 909832137216704520) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103322218715) (lf 7453286321284087955464) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056431) (lf 115454224236580) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2617319431) (lf 3244337) (lf 8560226090190170095654) (lf 2617319431)) (node (lf 270361) (lf 95668786282536) (lf 270361) (lf 270361)) (node (lf 117661570228358) (lf 860290894061338662) (lf 117661570228358) (lf 117661570228358)) (node (lf 1908841) (lf 7453250294686092181516) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743115) (lf 3228003) (lf 103361341259824) (lf 95117487743115)) (node (lf 127555698237576) (lf 113261241024556) (lf 127555698237576) (lf 127555698237576)) (node (lf 123709085573265) (lf 1004423676739420234) (lf 123709085573265) (lf 123709085573265)) (node (lf 112434676557187077582389332) (lf 891794094777729044) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10134659219) (lf 6420223621556246741008) (lf 1098992670636671056) (lf 10134659219)) (node (lf 1466419) (lf 14362001480) (lf 1466419) (lf 1466419)) (node (lf 16711950551) (lf 828743704423596040) (lf 16711950551) (lf 16711950551)) (node (lf 16980599019) (lf 891794097328144404) (lf 16980599019) (lf 16980599019))) (node (node (lf 15944730714125) (lf 14227767320) (lf 945870278205522000) (lf 15944730714125)) (node (lf 138001260109995) (lf 105012755988492) (lf 138001260109995) (lf 138001260109995)) (node (lf 778331) (lf 8560136001704948105224) (lf 778331) (lf 778331)) (node (lf 17249050849) (lf 108863999754276) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 7305658333200028598407) (lf 3408193) (lf 1044928579018031146) (lf 7305658333200028598407)) (node (lf 29140078370853) (lf 102265856147496) (lf 29140078370853) (lf 29140078370853)) (node (lf 129207314800843) (lf 1044940128319766570) (lf 129207314800843) (lf 129207314800843)) (node (lf 136355080077480) (lf 7674647252368028483596) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 5301723147) (lf 3277173) (lf 1098992666072973360) (lf 5301723147)) (node (lf 8633913990596238000266) (lf 100067235512366) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102158438020455122562727954) (lf 114362027966544) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2023543) (lf 6567806583544469602324) (lf 2023543) (lf 2023543))) (node (node (lf 83417800140907063963435012) (lf 79169669464080) (lf 8117477222917199183932) (lf 83417800140907063963435012)) (node (lf 64325524299827) (lf 8265123246295321624660) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003542139083) (lf 909801896485879816) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658419772) (lf 990873289130475540) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914386186381) (lf 774704902646890524) (lf 1099005860212736104) (lf 103914386186381)) (node (lf 4094074925) (lf 1098955282677751820) (lf 4094074925) (lf 4094074925)) (node (lf 141302345474257) (lf 936823496532164616) (lf 141302345474257) (lf 141302345474257)) (node (lf 3293449) (lf 990900775847247908) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155659) (lf 3490077) (lf 1098999263142838308) (lf 155659)) (node (lf 270351) (lf 1134992876326420508) (lf 270351) (lf 270351)) (node (lf 1564855) (lf 81371108990996) (lf 1564855) (lf 1564855)) (node (lf 1089999768121016482) (lf 7674512144379207122956) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 756683911430455428) (lf 3342673) (lf 8560226092389193351210) (lf 756683911430455428)) (node (lf 127005875364007) (lf 136350717116456) (lf 127005875364007) (lf 127005875364007)) (node (lf 100949364644900102929465414) (lf 945860937054306354) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943791) (lf 891789699281633292) (lf 16040943791) (lf 16040943791))) (node (node (lf 44533509398541) (lf 3441023) (lf 7748542335944778924082) (lf 44533509398541)) (node (lf 59926403915789) (lf 981901273039798324) (lf 59926403915789) (lf 59926403915789)) (node (lf 1745107) (lf 127550597431391) (lf 1745107) (lf 1745107)) (node (lf 1693423836756623476) (lf 6936777493816350752788) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 14429642887) (lf 85766739034136) (lf 7748569368537659473990) (lf 14429642887)) (node (lf 135802102669463) (lf 666607518017028104) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321749) (lf 765686710691774472) (lf 6510321749) (lf 6510321749)) (node (lf 1056863) (lf 909820588183601188) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1409392645) (lf 3260711) (lf 1044936279760633894) (lf 1409392645)) (node (lf 1237135) (lf 774711498374479912) (lf 1237135) (lf 1237135)) (node (lf 1630279) (lf 120959097602084) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 990868890009763852) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624369291) (lf 3490139) (lf 108863999754288) (lf 13624369291)) (node (lf 57727649128457) (lf 9297978762848117375020) (lf 57727649128457) (lf 57727649128457)) (node (lf 1712209) (lf 990900776048754758) (lf 1712209) (lf 1712209)) (node (lf 16577880243) (lf 9002956940865608237068) (lf 16577880243) (lf 16577880243))) (node (node (lf 7674566190327676371080) (lf 1335368) (lf 1098981675520393276) (lf 7674566190327676371080)) (node (lf 131403384938639) (lf 8265123229802647207990) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856248672278) (lf 7453115184498247565320) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018089) (lf 1098979474081218580) (lf 17249018089) (lf 17249018089))) (node (node (lf 6107389979) (lf 11543085080) (lf 8117513259410799607882) (lf 6107389979)) (node (lf 33539064487979) (lf 990866691188293640) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053766813) (lf 846777894142705672) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023615) (lf 134148203610148) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4764917767) (lf 3309875) (lf 8560280133385698639910) (lf 4764917767)) (node (lf 794657) (lf 927833887449972776) (lf 794657) (lf 794657)) (node (lf 57729796874311) (lf 945847187588923430) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500509225) (lf 801717702841729036) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 95118293082253) (lf 3178857) (lf 1044943972181000240) (lf 95118293082253)) (node (lf 90068884532266470469812234) (lf 116559775957036) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 123159329751184) (lf 111063493083210) (lf 123159329751184) (lf 123159329751184)) (node (lf 139104933028083) (lf 990873288056274964) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013723795) (lf 92368640737296) (lf 1044956072177893468) (lf 12013723795)) (node (lf 92487031319405306755432466) (lf 15033172040) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 136354475983060) (lf 7674512142180183867400) (lf 136354475983060) (lf 136354475983060)) (node (lf 16846315707) (lf 8117477200926966628372) (lf 16846315707) (lf 16846315707))) (node (node (lf 33537050976269) (lf 15033171992) (lf 9003002014245277368400) (lf 33537050976269)) (node (lf 9224227824150620029098) (lf 860285394758287372) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827035) (lf 7748524298456525225992) (lf 1827035) (lf 1827035)) (node (lf 3187075) (lf 127555697704996) (lf 3187075) (lf 3187075)))) (node (node (node (lf 22541666164743) (lf 3522881) (lf 9002812842170206535722) (lf 22541666164743)) (node (lf 88255274414891845003001860) (lf 11274879016) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128656686538890) (lf 12819300400) (lf 128656686538890) (lf 128656686538890)) (node (lf 7181262891) (lf 909828289194442764) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731956875) (lf 3375481) (lf 1044956066809086000) (lf 9731956875)) (node (lf 33538393350187) (lf 116559910174766) (lf 33538393350187) (lf 33538393350187)) (node (lf 118211795902611) (lf 1098992666073096272) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986896983) (lf 8117333085738890510356) (lf 7986896983) (lf 7986896983))) (node (node (lf 117108525670533) (lf 819734301850910736) (lf 8117504244514963456060) (lf 117108525670533)) (node (lf 33538661720085) (lf 136353669906516) (lf 33538661720085) (lf 33538661720085)) (node (lf 138003407790235) (lf 74774038741000) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067245789) (lf 1098959680724369428) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 103914654638229) (lf 94568469331996) (lf 103914654638229) (lf 103914654638229)) (node (lf 8389107757) (lf 105013292957716) (lf 8389107757) (lf 8389107757)) (node (lf 9445746397716005126304) (lf 945830695786921992) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3440913) (lf 936859778536783908) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1204357) (lf 3440927) (lf 765703199339659302) (lf 1204357)) (node (lf 188431) (lf 116558702215196) (lf 188431) (lf 188431)) (node (lf 175930450870304) (lf 105014769303588) (lf 175930450870304) (lf 175930450870304)) (node (lf 7047258149) (lf 666609717912698892) (lf 7047258149) (lf 7047258149))) (node (node (lf 1138699) (lf 3277139) (lf 1044928579286925354) (lf 1138699)) (node (lf 8486322021408760414342) (lf 95669054717996) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405666967755) (lf 105015306715186) (lf 131405666967755) (lf 131405666967755)) (node (lf 1076488969238724782) (lf 8117477196528920117260) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 82209907429028706310520840) (lf 10939924496) (lf 7748569357542543196210) (lf 82209907429028706310520840)) (node (lf 12617883818) (lf 14362001460) (lf 12617883818) (lf 12617883818)) (node (lf 16443416787) (lf 1099005867393450088) (lf 16443416787) (lf 16443416787)) (node (lf 136905775554793) (lf 8117369114535909539860) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 18143619751945) (lf 92362466721816) (lf 9002947965552190685254) (lf 18143619751945)) (node (lf 9076653869361651925158) (lf 122604673597448) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321693) (lf 846751500763267080) (lf 6510321693) (lf 6510321693)) (node (lf 974943) (lf 93465736462372) (lf 974943) (lf 974943)))) (node (node (node (lf 10000343173) (lf 3162411) (lf 8117459196424061763622) (lf 10000343173)) (node (lf 1826959) (lf 7600833269868454576168) (lf 1826959) (lf 1826959)) (node (lf 56630687883271) (lf 127550328922148) (lf 56630687883271) (lf 56630687883271)) (node (lf 15638257863) (lf 747674507178983436) (lf 15638257863) (lf 15638257863))) (node (node (lf 1140957195) (lf 3408225) (lf 127555697705008) (lf 1140957195)) (node (lf 128105521160359) (lf 927836086473392172) (lf 128105521160359) (lf 128105521160359)) (node (lf 53331750412361) (lf 108864469827654) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224480056519836713138) (lf 1044912086612508684) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 936836693155217544) (lf 702640708586242064) (lf 936859785516154954) (lf 936836693155217544)) (node (lf 1071961176664227982) (lf 1135009369000837178) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16577650887) (lf 8559919828922833928200) (lf 16577650887) (lf 16577650887)) (node (lf 9445854497302812360888) (lf 7748479269057321205780) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698127515) (lf 116553870114840) (lf 8560280153176907939914) (lf 14698127515)) (node (lf 11585104750433446215706) (lf 105012488142856) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 139103053717661) (lf 990893082218823688) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105473) (lf 909824986230177828) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10134560903) (lf 3506487) (lf 9003056034351061729318) (lf 10134560903)) (node (lf 123156108116112) (lf 1008898681950601256) (lf 123156108116112) (lf 123156108116112)) (node (lf 1477224663142154248) (lf 105014501408806) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 13282196222757233557544) (lf 909804095509233676) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 774698310208405636) (lf 3342697) (lf 945866977925742640) (lf 774698310208405636)) (node (lf 102815948431499) (lf 119858310889516) (lf 102815948431499) (lf 102815948431499)) (node (lf 50033618231379) (lf 1098989367538212938) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028053) (lf 747678905225494548) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14161436819) (lf 6862963493724590800912) (lf 1099005864776204392) (lf 14161436819)) (node (lf 133603213598867) (lf 116562057658446) (lf 133603213598867) (lf 133603213598867)) (node (lf 1794139) (lf 9002677715489687502856) (lf 1794139) (lf 1794139)) (node (lf 9298289549712696230074) (lf 7748569341049868779540) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85835946946058649289785356) (lf 756690502795198492) (lf 8560280157574954451026) (lf 85835946946058649289785356)) (node (lf 1548349) (lf 936825694683004940) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450695248) (lf 7748542312855034740744) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3285391) (lf 909830483788398628) (lf 3285391) (lf 3285391)))) (node (node (node (lf 22541666230281) (lf 3260743) (lf 7453331375972059414570) (lf 22541666230281)) (node (lf 56627600613383) (lf 113260972589096) (lf 56627600613383) (lf 56627600613383)) (node (lf 7315529803) (lf 114362027737136) (lf 7315529803) (lf 7315529803)) (node (lf 16846250155) (lf 1044936278015803404) (lf 16846250155) (lf 16846250155))) (node (node (lf 11745222795) (lf 3539321) (lf 1099005860212703280) (lf 11745222795)) (node (lf 24741897609229) (lf 136351119769646) (lf 24741897609229) (lf 24741897609229)) (node (lf 133605092909203) (lf 1044950569250971730) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130791) (lf 801722100888240148) (lf 16712130791) (lf 16712130791))) (node (node (lf 954848892909928580) (lf 954842291477479440) (lf 8117513251714218213436) (lf 954848892909928580)) (node (lf 11363464594523139899412) (lf 136353804124246) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 9224371956933029609626) (lf 6936723444023752441864) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719037) (lf 846767993437601828) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 103914386137229) (lf 85766739230748) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570745373) (lf 891794096455729172) (lf 68723570745373) (lf 68723570745373)) (node (lf 942183) (lf 9003001974662858768392) (lf 942183) (lf 942183)) (node (lf 3277077) (lf 111057922768932) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 909818389160394790) (lf 1335431)) (node (lf 1319063) (lf 8265123215508996046876) (lf 1319063) (lf 1319063)) (node (lf 614467) (lf 12348809252) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 76969035464716) (lf 16443580645) (lf 16443580645))) (node (node (lf 5033287691) (lf 3424597) (lf 846774590507466800) (lf 5033287691)) (node (lf 22542605918217) (lf 927836086473228332) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405532717255) (lf 127556168122472) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679219) (lf 7748569336651822268428) (lf 7852679219) (lf 7852679219))) (node (node (lf 79724190736521) (lf 11544059948) (lf 8117513246216660074546) (lf 79724190736521)) (node (lf 1433647) (lf 15033172020) (lf 1433647) (lf 1433647)) (node (lf 14832803989) (lf 5460866824533992112136) (lf 14832803989) (lf 14832803989)) (node (lf 136905775456441) (lf 846777894948012052) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1261025489527685128) (lf 1008898681950502936) (lf 9003002008747719229510) (lf 1261025489527685128)) (node (lf 136901614297257) (lf 860285394489851912) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725718556701) (lf 990866690986606600) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105583) (lf 103358119936036) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1220741) (lf 3326251) (lf 8117477210822571278374) (lf 1220741)) (node (lf 2214830097) (lf 8264916056523206393896) (lf 2214830097) (lf 2214830097)) (node (lf 98531217821732469624815622) (lf 134148203995172) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 747674511205515276) (lf 16577781959) (lf 16577781959))) (node (node (lf 3020038157) (lf 3514795) (lf 909830483788398640) (lf 3020038157)) (node (lf 127555698237606) (lf 1116987273641525292) (lf 127555698237606) (lf 127555698237606)) (node (lf 5436416017) (lf 936859779543466058) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867061) (lf 81367081975828) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3422724115) (lf 1008885487810838544) (lf 1098989372101787722) (lf 3422724115)) (node (lf 3288703017) (lf 13825065032) (lf 3288703017) (lf 3288703017)) (node (lf 135804116066455) (lf 6124985639985762959368) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615675) (lf 9002857866071852417044) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111115) (lf 116553870278680) (lf 9003056054142271029322) (lf 14698111115)) (node (lf 138001394393267) (lf 1099000913752653832) (lf 138001394393267) (lf 138001394393267)) (node (lf 1135028616763703452) (lf 7305757404690416893960) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658034785) (lf 1044932977064558628) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13355835527) (lf 3440955) (lf 891806189405732906) (lf 13355835527)) (node (lf 417827) (lf 7896026211044618059816) (lf 417827) (lf 417827)) (node (lf 7181295691) (lf 891817740988891178) (lf 7181295691) (lf 7181295691)) (node (lf 1117020816129425576) (lf 1044912086343614476) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1171471) (lf 3342701) (lf 945870276460675120) (lf 1171471)) (node (lf 129205167022219) (lf 9298167914032467279916) (lf 129205167022219) (lf 129205167022219)) (node (lf 63228026216531) (lf 990906280049344592) (lf 63228026216531) (lf 63228026216531)) (node (lf 1135043461982863572) (lf 8560036929110215540756) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 29139004497941) (lf 8043555114444149587984) (lf 8560181066288524214332) (lf 29139004497941)) (node (lf 1089973376418857106) (lf 136353267253326) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 104576584825608357357961242) (lf 801715503818375176) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366109) (lf 9002947938064399990804) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663780156267462668) (lf 8264898035527627112476) (lf 1098993765584830546) (lf 85837127663780156267462668)) (node (lf 8389107771) (lf 1044940126306500620) (lf 8389107771) (lf 8389107771)) (node (lf 12987084341976450596896) (lf 9002920909869565952008) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3408135) (lf 103361341259812) (lf 3408135) (lf 3408135)))) (node (node (node (lf 79790579942186610048679940) (lf 3539273) (lf 9002902914162754109482) (lf 79790579942186610048679940)) (node (lf 88859811120682653817520134) (lf 116559507521576) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7315480589) (lf 127556167467056) (lf 7315480589) (lf 7315480589)) (node (lf 68726792478765) (lf 8117414146134136815628) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13892968591) (lf 3391869) (lf 101167016017970) (lf 13892968591)) (node (lf 33538393350181) (lf 954865381221548084) (lf 33538393350181) (lf 33538393350181)) (node (lf 1089990970954113170) (lf 1044956072647655516) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16577880247) (lf 909808493555744788) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677910023) (lf 116557896908816) (lf 9003002003250161090620) (lf 1677910023)) (node (lf 1396146124410372118) (lf 136354072559706) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 68725987057755) (lf 747672312182259720) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606975676) (lf 1044926379994693668) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 6936696433977169445004) (lf 10469408796) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139100905906333) (lf 936853735786283028) (lf 139100905906333) (lf 139100905906333)) (node (lf 1925349) (lf 666609713080860684) (lf 1925349) (lf 1925349)) (node (lf 3408153) (lf 1044949469739221028) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 286725) (lf 3375389) (lf 1098993765584617508) (lf 286725)) (node (lf 8117414157133615890572) (lf 9297996768450533867548) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1135011022429847708) (lf 1044940126843371540) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1892515) (lf 6936642381429482881036) (lf 1892515) (lf 1892515))) (node (node (lf 92918464454789) (lf 3457359) (lf 909820590465564714) (lf 92918464454789)) (node (lf 127005875314855) (lf 9298140890235679752232) (lf 127005875314855) (lf 127005875314855)) (node (lf 1495245659191197708) (lf 134148203995184) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 7449927727) (lf 7674737324360576057356) (lf 7449927727) (lf 7449927727))) (node (node (lf 44531361898505) (lf 3359103) (lf 7748524321546269409330) (lf 44531361898505)) (node (lf 59926672416781) (lf 589876) (lf 59926672416781) (lf 59926672416781)) (node (lf 64327672045589) (lf 1098999263142862940) (lf 64327672045589) (lf 64327672045589)) (node (lf 2039929) (lf 81371108605972) (lf 2039929) (lf 2039929))) (node (node (lf 12282159251) (lf 136349106503696) (lf 8117477228414757322822) (lf 12282159251)) (node (lf 135802102669491) (lf 860264503768612872) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389369947) (lf 7674611221371986198536) (lf 8389369947) (lf 8389369947)) (node (lf 1056891) (lf 101166478606372) (lf 1056891) (lf 1056891)))) (node (node (node (lf 872488965) (lf 3162407) (lf 1098969576328527910) (lf 872488965)) (node (lf 1269903) (lf 136349911810076) (lf 1269903) (lf 1269903)) (node (lf 1867908) (lf 114362027737124) (lf 1867908) (lf 1867908)) (node (lf 7986815079) (lf 909804095509135372) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624254603) (lf 3539287) (lf 97863783039024) (lf 13624254603)) (node (lf 26940786647049) (lf 1135001672419278892) (lf 26940786647049) (lf 26940786647049)) (node (lf 8781650092566125297806) (lf 909835982755938374) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662547) (lf 8117513225325939146764) (lf 16443662547) (lf 16443662547))) (node (node (lf 114909770817677) (lf 116559171977288) (lf 9003056040948131495986) (lf 114909770817677)) (node (lf 96218744414351) (lf 963870381587365942) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832803989) (lf 828739306377019400) (lf 14832803989) (lf 14832803989)) (node (lf 16712114409) (lf 990893083024130068) (lf 16712114409) (lf 16712114409))) (node (node (lf 3959644179) (lf 927836086473162776) (lf 8117504252211544850506) (lf 3959644179)) (node (lf 136351858475176) (lf 909801897895477256) (lf 136351858475176) (lf 136351858475176)) (node (lf 123709890977949) (lf 7748434226463977652232) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056415) (lf 120952453464100) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4764803079) (lf 3326257) (lf 936839989206581286) (lf 4764803079)) (node (lf 6509830169) (lf 819747494782468136) (lf 6509830169) (lf 6509830169)) (node (lf 126457663250566) (lf 891817740720455718) (lf 126457663250566) (lf 126457663250566)) (node (lf 66527500755017) (lf 8560054939110678544396) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 95118293049483) (lf 3260771) (lf 1098981670956531760) (lf 95118293049483)) (node (lf 1400875) (lf 9150512896649229615148) (lf 1400875) (lf 1400875)) (node (lf 15034097870) (lf 1044946177043005514) (lf 15034097870) (lf 15034097870)) (node (lf 112434676557187077582389300) (lf 909808493555646484) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10403094675) (lf 756683905725431824) (lf 990907379091210322) (lf 10403094675)) (node (lf 32439284441139) (lf 1008926169741606984) (lf 32439284441139) (lf 32439284441139)) (node (lf 16711950549) (lf 6936642379230459625480) (lf 16711950549) (lf 16711950549)) (node (lf 16980599003) (lf 9002902902068126203924) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537051025429) (lf 14362001432) (lf 9002956978249003581520) (lf 33537051025429)) (node (lf 138001260109979) (lf 76972189581324) (lf 138001260109979) (lf 138001260109979)) (node (lf 778327) (lf 846751503984590856) (lf 778327) (lf 778327)) (node (lf 17249018081) (lf 111063023042596) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1122313) (lf 3440961) (lf 93465736511530) (lf 1122313)) (node (lf 88253503491431971867082756) (lf 954855485617012776) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 120410416439435) (lf 105014769844266) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925227) (lf 8117369110137863028748) (lf 1925227) (lf 1925227))) (node (node (lf 3154239495) (lf 3309941) (lf 990907372917112880) (lf 3154239495)) (node (lf 8633913991695749628042) (lf 102266258800686) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020456222074355730) (lf 114356457824336) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147495) (lf 828755799856988180) (lf 8121147495) (lf 8121147495))) (node (node (lf 83418980840614172431630340) (lf 954842291477315600) (lf 909830486070214716) (lf 83418980840614172431630340)) (node (lf 29140480991253) (lf 119860995244116) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733373595) (lf 936823494652755976) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658288700) (lf 9003001981259928535060) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506572230797) (lf 7822194192156302082076) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094074909) (lf 105013292859412) (lf 4094074909) (lf 4094074909)) (node (lf 17248821457) (lf 9002947931467330224136) (lf 17248821457) (lf 17248821457)) (node (lf 3326217) (lf 1044943972181000228) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522845) (lf 127550597431332) (lf 77978150488493595035746308)) (node (lf 778273) (lf 113260167282716) (lf 778273) (lf 778273)) (node (lf 1564847) (lf 122605479493652) (lf 1564847) (lf 1564847)) (node (lf 1876069) (lf 7748299120674179547148) (lf 1876069) (lf 1876069))) (node (node (lf 92368171745412) (lf 3162451) (lf 936842188229836842) (lf 92368171745412)) (node (lf 6715398561535624495238) (lf 138549740404776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100949364644900102929465358) (lf 990896933328093234) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 9002902897670079692812) (lf 16040911055) (lf 16040911055))) (node (node (lf 44533509398537) (lf 3473791) (lf 8117477217419641045042) (lf 44533509398537)) (node (lf 59927477723149) (lf 1008922871206674484) (lf 59927477723149) (lf 59927477723149)) (node (lf 16443416787) (lf 127558314983528) (lf 16443416787) (lf 16443416787)) (node (lf 1693419988264583272) (lf 7305712375291212873748) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14429905047) (lf 954848888546885656) (lf 8117504250012521594950) (lf 14429905047)) (node (lf 100617327796375) (lf 1004384089891045384) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057749) (lf 9002776794681489833992) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007735) (lf 936842186350477348) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2483134469) (lf 3309863) (lf 8117414160427787976742) (lf 2483134469)) (node (lf 1564823) (lf 6715389554328785485864) (lf 1564823) (lf 1564823)) (node (lf 47834058006599) (lf 120952655151140) (lf 47834058006599) (lf 47834058006599)) (node (lf 6912794663) (lf 1044912086343516172) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624500363) (lf 3244381) (lf 114361557975088) (lf 13624500363)) (node (lf 10920940892388331929608) (lf 7822257251347178405932) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 5436465225) (lf 1004423676470984774) (lf 5436465225) (lf 5436465225)) (node (lf 16846315731) (lf 8560280119092047478796) (lf 16846315731) (lf 16846315731))) (node (node (lf 936828446616682632) (lf 589891) (lf 990900782021443654) (lf 936828446616682632)) (node (lf 855780147877691534) (lf 123157516910646) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12618104422856248573974) (lf 7674476113383164837896) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141303956185273) (lf 7305757411287486660628) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537361555) (lf 1135001672419213336) (lf 8560235117180634153034) (lf 10537361555)) (node (lf 67624059232307) (lf 1004423672310235144) (lf 67624059232307) (lf 67624059232307)) (node (lf 139103322218709) (lf 909828288926007304) (lf 139103322218709) (lf 139103322218709)) (node (lf 1958111) (lf 101167015542820) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4765048839) (lf 3424565) (lf 990883184735125542) (lf 4765048839)) (node (lf 10805813393) (lf 954855485616848936) (lf 10805813393) (lf 10805813393)) (node (lf 44535120453641) (lf 990896932522786854) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282196222757368004648) (lf 101164465389580) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 95118293049477) (lf 3211625) (lf 108858899480624) (lf 95118293049477)) (node (lf 102816082665643) (lf 9298113870836938735660) (lf 102816082665643) (lf 102816082665643)) (node (lf 123159329751184) (lf 111057922941002) (lf 123159329751184) (lf 123159329751184)) (node (lf 136905641320661) (lf 1044916484390027284) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14161207443) (lf 6420241635954756255760) (lf 120958627971164) (lf 14161207443)) (node (lf 102816619585683) (lf 1117015860944044104) (lf 102816619585683) (lf 102816619585683)) (node (lf 16644751572) (lf 8117233999950018412552) (lf 16644751572) (lf 16644751572)) (node (lf 16846250203) (lf 8560199058696801173524) (lf 16846250203) (lf 16846250203))) (node (node (lf 51129237020685) (lf 1117015860944044056) (lf 1044949470007853136) (lf 51129237020685)) (node (lf 9224227824150620029082) (lf 891817738975625228) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827031) (lf 8117459179931387346952) (lf 1827031) (lf 1827031)) (node (lf 3195139) (lf 12348915748) (lf 3195139) (lf 3195139)))) (node (node (node (lf 40133852209159) (lf 3547567) (lf 909828291207708714) (lf 40133852209159)) (node (lf 88255274414894044026257412) (lf 1116985074618269736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128657491845258) (lf 105015977410608) (lf 128657491845258) (lf 128657491845258)) (node (lf 16040943819) (lf 936849886958714892) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956871) (lf 3424633) (lf 120953527566384) (lf 9731956871)) (node (lf 26941055131661) (lf 117659421818926) (lf 26941055131661) (lf 26941055131661)) (node (lf 133605361361107) (lf 990907373118521426) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986798679) (lf 8560054943508725055508) (lf 7986798679) (lf 7986798679))) (node (node (lf 85771907383428) (lf 100065222246416) (lf 8560226102284798001212) (lf 85771907383428)) (node (lf 64325524299813) (lf 138552693194836) (lf 64325524299813) (lf 64325524299813)) (node (lf 9224371956933029675210) (lf 1098953083654012936) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245757) (lf 765703198936973348) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 103914654638221) (lf 9297933718055750565916) (lf 103914654638221) (lf 103914654638221)) (node (lf 8389107741) (lf 860285395295158292) (lf 8389107741) (lf 8389107741)) (node (lf 843877) (lf 9002956938666584981512) (lf 843877) (lf 843877)) (node (lf 3457297) (lf 945866977925742628) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 7453250308979743342630) (lf 1335429)) (node (lf 778263) (lf 9150539909450900865052) (lf 778263) (lf 778263)) (node (lf 1441222253529661472) (lf 12818186276) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 7852630117) (lf 9002677717688710758412) (lf 7852630117) (lf 7852630117))) (node (node (lf 2885787659) (lf 3293523) (lf 9003056036550084984874) (lf 2885787659)) (node (lf 8486322024707295297670) (lf 819749693805723692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912858300559) (lf 1098983324385181746) (lf 114912858300559) (lf 114912858300559)) (node (lf 1990771) (lf 8560199054298754662412) (lf 1990771) (lf 1990771))) (node (node (lf 82209907429036952849072140) (lf 1335320) (lf 8117504239017405317170) (lf 82209907429036952849072140)) (node (lf 11611226252) (lf 1008926169741606964) (lf 11611226252) (lf 11611226252)) (node (lf 14295916693) (lf 134153237332076) (lf 14295916693) (lf 14295916693)) (node (lf 16712130805) (lf 8560090972305744085012) (lf 16712130805) (lf 16712130805))) (node (node (lf 10330320810210796666888) (lf 927833887449874456) (lf 8560235114981610897478) (lf 10330320810210796666888)) (node (lf 9076653869361651925142) (lf 860278797419986952) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057693) (lf 909801896485978120) (lf 68725987057693) (lf 68725987057693)) (node (lf 14093889000144529899614) (lf 1098971775351734308) (lf 14093889000144529899614) (lf 14093889000144529899614)))) (node (node (node (lf 1122437) (lf 3195179) (lf 9002902911963730853926) (lf 1122437)) (node (lf 8191210140627507527822) (lf 7822194198753371848744) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98531217821735768226848834) (lf 12818677796) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638257831) (lf 7674593209172499939340) (lf 15638257831) (lf 15638257831))) (node (node (lf 1946263563) (lf 3440993) (lf 12348915760) (lf 1946263563)) (node (lf 128104447402121) (lf 981879282807144492) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535523123217) (lf 108858899685446) (lf 44535523123217) (lf 44535523123217)) (node (lf 2007157) (lf 9003056020057410568204) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 774698303697911824) (lf 990902981044699210) (lf 1204243)) (node (lf 3288719405) (lf 8265069188806141919290) (lf 3288719405) (lf 3288719405)) (node (lf 14430036119) (lf 630578721870413832) (lf 14430036119) (lf 14430036119)) (node (lf 8389615731) (lf 8117414150532183326740) (lf 8389615731) (lf 8389615731))) (node (node (lf 12550627475) (lf 426008) (lf 990902975944425546) (lf 12550627475)) (node (lf 11585104749883086422042) (lf 74774039224328) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1135030266232520916) (lf 1044936277747367944) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8658067577) (lf 936846584397053988) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11208302727) (lf 3522871) (lf 1098969576329019430) (lf 11208302727)) (node (lf 303139) (lf 11274715176) (lf 303139) (lf 303139)) (node (lf 1477237857751474184) (lf 1098983323579875366) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 136904835915945) (lf 936825693676109836) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 774704907479523466) (lf 3178861) (lf 990902974870536240) (lf 774704907479523466)) (node (lf 129205167038635) (lf 9298140892434703007788) (lf 129205167038635) (lf 129205167038635)) (node (lf 63227757764691) (lf 1099000918181838922) (lf 63227757764691) (lf 63227757764691)) (node (lf 136905641205973) (lf 6567788569145960087572) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7748434236364146507923) (lf 774698305577123856) (lf 134152767570028) (lf 7748434236364146507923)) (node (lf 837769598262853778) (lf 117661569302606) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51133398278219) (lf 747672307484622856) (lf 51133398278219) (lf 51133398278219)) (node (lf 2072701) (lf 8117504222524730900500) (lf 2072701) (lf 2072701))) (node (node (lf 85837127537679366701088780) (lf 756690504137375772) (lf 990907373990936658) (lf 85837127537679366701088780)) (node (lf 4094124085) (lf 945832893937762316) (lf 4094124085) (lf 4094124085)) (node (lf 12986944728738600452128) (lf 8117477194329896861704) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3293443) (lf 936852081955274788) (lf 3293443) (lf 3293443)))) (node (node (node (lf 40133852274697) (lf 3293511) (lf 846770195682263082) (lf 40133852274697)) (node (lf 56628003266567) (lf 9150512894450206359592) (lf 56628003266567) (lf 56628003266567)) (node (lf 5436432397) (lf 115461539381296) (lf 5436432397) (lf 5436432397)) (node (lf 15772246187) (lf 101164465881100) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892706443) (lf 3187075) (lf 134148204101680) (lf 13892706443)) (node (lf 59926403964965) (lf 138550143057966) (lf 59926403964965) (lf 59926403964965)) (node (lf 981902380739747986) (lf 115455969452114) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16712130775) (lf 101165002260500) (lf 16712130775) (lf 16712130775))) (node (node (lf 116558702747780) (lf 9664266256) (lf 945859283089244220) (lf 116558702747780)) (node (lf 11363716799950764785700) (lf 138552827412566) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 9224371956382669815962) (lf 7674593206973476683784) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224522429) (lf 909818389160312868) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121506572181645) (lf 954848888547082268) (lf 121506572181645) (lf 121506572181645)) (node (lf 103916399599773) (lf 909832138022010900) (lf 103916399599773) (lf 103916399599773)) (node (lf 942187) (lf 1044909887589253128) (lf 942187) (lf 942187)) (node (lf 3293461) (lf 1098989367538040868) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204363) (lf 3227941) (lf 936839987327270950) (lf 1204363)) (node (lf 1319055) (lf 119857237147676) (lf 1319055) (lf 1319055)) (node (lf 680003) (lf 108864469516324) (lf 680003) (lf 680003)) (node (lf 1908965) (lf 801717702841630732) (lf 1908965) (lf 1908965))) (node (node (lf 5033517067) (lf 3359063) (lf 936846584397054000) (lf 5033517067)) (node (lf 57727112241189) (lf 954857684640104492) (lf 57727112241189) (lf 57727112241189)) (node (lf 113813078204559) (lf 134153237889140) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986896979) (lf 8117504218126684389388) (lf 7986896979) (lf 7986896979))) (node (node (lf 114908697059469) (lf 11543273516) (lf 8560235103986494619698) (lf 114908697059469)) (node (lf 26941189349415) (lf 1135030259721961524) (lf 26941189349415) (lf 26941189349415)) (node (lf 2007253) (lf 630578717038575624) (lf 2007253) (lf 2007253)) (node (lf 16712130745) (lf 891813891221798932) (lf 16712130745) (lf 16712130745))) (node (node (lf 1261025489527668744) (lf 11274616856) (lf 1044943972449714246) (lf 1261025489527668744)) (node (lf 12416630952) (lf 105015709597704) (lf 12416630952) (lf 12416630952)) (node (lf 8389369885) (lf 1044909887320358920) (lf 8389369885) (lf 8389369885)) (node (lf 2105567) (lf 108856349163556) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1105927) (lf 3359023) (lf 8560199068592405823526) (lf 1105927)) (node (lf 270365) (lf 94569274638376) (lf 270365) (lf 270365)) (node (lf 98531217821735768159698950) (lf 105014500917286) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781927) (lf 9002758782482003574796) (lf 16577781927) (lf 16577781927))) (node (node (lf 3020136461) (lf 3539297) (lf 936852081955274800) (lf 3020136461)) (node (lf 127554691580040) (lf 1135001672419442732) (lf 127554691580040) (lf 127554691580040)) (node (lf 6510223377) (lf 1004417079669555274) (lf 6510223377) (lf 6510223377)) (node (lf 66528306044981) (lf 801722100888141844) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 5570207763) (lf 9663873040) (lf 945870283305795664) (lf 5570207763)) (node (lf 3288702993) (lf 1008922871206674504) (lf 3288702993) (lf 3288702993)) (node (lf 9076798001593970114710) (lf 6272559592575707807752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255332411) (lf 7453376399873705295892) (lf 8255332411) (lf 8255332411))) (node (node (lf 14698373275) (lf 589848) (lf 1098989367538319434) (lf 14698373275)) (node (lf 103916399583387) (lf 860268902083624972) (lf 103916399583387) (lf 103916399583387)) (node (lf 1135030266232471708) (lf 7453331357280361742344) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1056889) (lf 97863783039012) (lf 1056889) (lf 1056889)))) (node (node (node (lf 11208417415) (lf 3506491) (lf 909820588183650346) (lf 11208417415)) (node (lf 1368227) (lf 8264961092519480180776) (lf 1368227) (lf 1368227)) (node (lf 7181393995) (lf 909832139498405930) (lf 7181393995) (lf 7181393995)) (node (lf 128108541542568) (lf 76973062094860) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 3154255887) (lf 3285391) (lf 990906273405468720) (lf 3154255887)) (node (lf 6862972516324592599178) (lf 136350985551916) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 102158438020456222141603906) (lf 990906273606893648) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1117027414004498644) (lf 747678909252026388) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 46731190542357) (lf 8264916043329066860560) (lf 9002902924058358759484) (lf 46731190542357)) (node (lf 8929061901273685835922) (lf 138552290541646) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357895706) (lf 101164196855816) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366077) (lf 8117513229723985657876) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736230924) (lf 92369446043676) (lf 1044956067077619804) (lf 85837127663781805736230924)) (node (lf 33539064504349) (lf 1044912086343999500) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101305041) (lf 7748569334452799012872) (lf 15101305041) (lf 15101305041)) (node (lf 3457287) (lf 1098981670956531748) (lf 3457287) (lf 3457287)))) (node (node (node (lf 79791760605864921497911300) (lf 3162443) (lf 7674755355251759988778) (lf 79791760605864921497911300)) (node (lf 100617059377319) (lf 9298113868637915480104) (lf 100617059377319) (lf 100617059377319)) (node (lf 7315628113) (lf 127550328922160) (lf 7315628113) (lf 7315628113)) (node (lf 8389500973) (lf 8560136003903971360780) (lf 8389500973) (lf 8389500973))) (node (node (lf 7600842263877932630150) (lf 3416479) (lf 1098979476094484530) (lf 7600842263877932630150)) (node (lf 26941055082509) (lf 12482723892) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 1044956066809110620) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 936830091722620948) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691192343) (lf 117657408552976) (lf 1044938474891575356) (lf 3691192343)) (node (lf 1396180759362289686) (lf 136354475212896) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 53332555816989) (lf 9002758780282980319240) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513900345000124) (lf 91266713174052) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8117288054694580748428) (lf 1134992876326256668) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 103916332482716) (lf 936830092729516052) (lf 103916332482716) (lf 103916332482716)) (node (lf 1990885) (lf 6272559594774731063308) (lf 1990885) (lf 1990885)) (node (lf 3424537) (lf 114356457701412) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 90119) (lf 3391773) (lf 1044956066809085988) (lf 90119)) (node (lf 270363) (lf 981870486714122268) (lf 270363) (lf 270363)) (node (lf 138551150084252) (lf 1044916484390510612) (lf 138551150084252) (lf 138551150084252)) (node (lf 1990891) (lf 7305577262904345001996) (lf 1990891) (lf 1990891))) (node (node (lf 756683911430455428) (lf 3490127) (lf 9002920928561263624234) (lf 756683911430455428)) (node (lf 127004935774343) (lf 123156577386536) (lf 127004935774343) (lf 127004935774343)) (node (lf 1695823) (lf 891817741525762098) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 8117459182130410602508) (lf 7449731119) (lf 7449731119))) (node (node (lf 26939175837705) (lf 3383707) (lf 8117459203021131530290) (lf 26939175837705)) (node (lf 33538124849165) (lf 138546787188788) (lf 33538124849165) (lf 33538124849165)) (node (lf 1531287651155091476) (lf 1099000919389798492) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 66528440393833) (lf 1098959680723877908) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14429642899) (lf 138548129792016) (lf 8560199086184591867974) (lf 14429642899)) (node (lf 101717107859607) (lf 630578720997998600) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241869853) (lf 8117333079141820743688) (lf 6241869853) (lf 6241869853)) (node (lf 1056887) (lf 846770192460890148) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1409359877) (lf 3211559) (lf 9002812839971183280166) (lf 1409359877)) (node (lf 1564827) (lf 138548935098396) (lf 1564827) (lf 1564827)) (node (lf 15302557828) (lf 114355585286180) (lf 15302557828) (lf 15302557828)) (node (lf 7047274567) (lf 936825693676011532) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476787339) (lf 3359067) (lf 1098976173398310960) (lf 11476787339)) (node (lf 57727649128485) (lf 8264961094718503436332) (lf 57727649128485) (lf 57727649128485)) (node (lf 8781650092566125265038) (lf 945864779774967878) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662515) (lf 8560235083095773691916) (lf 16443662515) (lf 16443662515))) (node (node (lf 114909770817673) (lf 117653516124227) (lf 1098976173398786098) (lf 114909770817673)) (node (lf 131403384971431) (lf 12214403126) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443416725) (lf 6936606350433440595976) (lf 16443416725) (lf 16443416725)) (node (lf 136905641238713) (lf 1044936278552674324) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3959644171) (lf 954857684640038936) (lf 8560226109981379395658) (lf 3959644171)) (node (lf 16644513960) (lf 945830694914506760) (lf 16644513960) (lf 16644513960)) (node (lf 139103053766869) (lf 8117369107938839773192) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056383) (lf 127550328537124) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2617368583) (lf 3162419) (lf 8117513239619590307878) (lf 2617368583)) (node (lf 270353) (lf 837761893560385576) (lf 270353) (lf 270353)) (node (lf 126458200121478) (lf 936853736994242598) (lf 126458200121478) (lf 126458200121478)) (node (lf 66527500754985) (lf 765688909715030028) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 86321394720901) (lf 3309923) (lf 936857579513495600) (lf 86321394720901)) (node (lf 32438747504683) (lf 8043735273822407524396) (lf 32438747504683) (lf 32438747504683)) (node (lf 123159329751184) (lf 1044946171204460618) (lf 123159329751184) (lf 123159329751184)) (node (lf 112434528969722038816768052) (lf 936830091722522644) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12013707411) (lf 756683907067609104) (lf 115461069832274) (lf 12013707411)) (node (lf 63225878437907) (lf 14630469704) (lf 63225878437907) (lf 63225878437907)) (node (lf 136354475983060) (lf 7305577260705321746440) (lf 136354475983060) (lf 136354475983060)) (node (lf 16980598971) (lf 7674755343157132083220) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129237069845) (lf 1008926169741606936) (lf 8560280156475442823248) (lf 51129237069845)) (node (lf 138001260044443) (lf 860280996711710732) (lf 138001260044443) (lf 138001260044443)) (node (lf 778319) (lf 9002857859474782650376) (lf 778319) (lf 778319)) (node (lf 141304157634784) (lf 114361557975076) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 13745036271623) (lf 3473729) (lf 7453286339975785627690) (lf 13745036271623)) (node (lf 88255274414894044227608610) (lf 963862685005971496) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 128657491869899) (lf 1098983323848310826) (lf 128657491869899) (lf 128657491869899)) (node (lf 7315742795) (lf 801717706734059532) (lf 7315742795) (lf 7315742795))) (node (node (lf 5301723143) (lf 3342709) (lf 115455969345584) (lf 5301723143)) (node (lf 1417261) (lf 11677532206) (lf 1417261) (lf 1417261)) (node (lf 120410953392339) (lf 122609506025552) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147479) (lf 6936741465019331723284) (lf 8121147479) (lf 8121147479))) (node (node (lf 83418980840616371454885892) (lf 1008885487811067920) (lf 9002920938456868274236) (lf 83418980840616371454885892)) (node (lf 64324987412517) (lf 123159530176596) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003542139035) (lf 990866690986508296) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672121417788) (lf 1044916484659019796) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121508719730843) (lf 8043555121041219354652) (lf 121508719730843) (lf 121508719730843)) (node (lf 8389107765) (lf 860278798225293332) (lf 8389107765) (lf 8389107765)) (node (lf 15101206689) (lf 8117513223126915891208) (lf 15101206689) (lf 15101206689)) (node (lf 3293453) (lf 108858899480612) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 1099005860212703268) (lf 1106053)) (node (lf 221207) (lf 8043735265026314502172) (lf 221207) (lf 221207)) (node (lf 175925887369248) (lf 1098983322371915796) (lf 175925887369248) (lf 175925887369248)) (node (lf 7315726437) (lf 8117234002149041668108) (lf 7315726437) (lf 7315726437))) (node (node (lf 92368641532038) (lf 3195219) (lf 8117513241818613563434) (lf 92368641532038)) (node (lf 8486322024707362447522) (lf 783720896652492844) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100949364644900102929432590) (lf 1004423675128807474) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911023) (lf 7674755338759085572108) (lf 16040911023) (lf 16040911023))) (node (node (lf 82208726765350394861289480) (lf 3506559) (lf 8560199075189475590194) (lf 82208726765350394861289480)) (node (lf 103915460059277) (lf 14227767348) (lf 103915460059277) (lf 103915460059277)) (node (lf 14295916693) (lf 1099005865245966440) (lf 14295916693) (lf 14295916693)) (node (lf 1693423836756623464) (lf 7453286327881157722132) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 963870385950048390) (lf 10469212184) (lf 8560226107782356140102) (lf 963870385950048390)) (node (lf 135801968418983) (lf 105012487553032) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555767837) (lf 801715503818473480) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007727) (lf 990885382684229668) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2483200005) (lf 3326247) (lf 8560136018197622521894) (lf 2483200005)) (node (lf 1826967) (lf 6862963506918730334248) (lf 1826967) (lf 1826967)) (node (lf 47833655336967) (lf 122610311200804) (lf 47833655336967) (lf 47833655336967)) (node (lf 16040927463) (lf 76973061996556) (lf 16040927463) (lf 16040927463))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 115461069619248) (lf 7453250302387237781643)) (node (lf 10920940892388331913224) (lf 102266124582956) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 6510223439) (lf 1044943978019749958) (lf 6510223439) (lf 6510223439)) (node (lf 16846315699) (lf 990868891083964428) (lf 16846315699) (lf 16846315699))) (node (node (lf 936836693155233932) (lf 138549404860488) (lf 108864000065606) (lf 936836693155233932)) (node (lf 1071961176664260774) (lf 138550679928886) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134471) (lf 7748263089678137262088) (lf 14430134471) (lf 14430134471)) (node (lf 17249018041) (lf 7453331363877431509012) (lf 17249018041) (lf 17249018041))) (node (node (lf 10537361547) (lf 11677319192) (lf 945866979670638666) (lf 10537361547)) (node (lf 11585104750433446281258) (lf 1044940126038065160) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 123709890928797) (lf 936849886690279432) (lf 123709890928797) (lf 123709890928797)) (node (lf 1958079) (lf 846774590507466788) (lf 1958079) (lf 1958079)))) (node (node (node (lf 79187223900077411688054791) (lf 3359031) (lf 9003001991155533185062) (lf 79187223900077411688054791)) (node (lf 15100813469) (lf 963862685005807656) (lf 15100813469) (lf 15100813469)) (node (lf 57729259986953) (lf 1004423674323501094) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282128667113555558440) (lf 846753699786522636) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 6346382602072256233604) (lf 3260777) (lf 1098987168514752560) (lf 6346382602072256233604)) (node (lf 96218878664843) (lf 117659287601196) (lf 96218878664843) (lf 96218878664843)) (node (lf 15034097808) (lf 122609103372362) (lf 15034097808) (lf 15034097808)) (node (lf 139104664576213) (lf 81371108507668) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013756563) (lf 774698304234946576) (lf 1098999267706437724) (lf 12013756563)) (node (lf 133603213631667) (lf 16643981384) (lf 133603213631667) (lf 133603213631667)) (node (lf 16644833494) (lf 8559955857719852957704) (lf 16644833494) (lf 16644833494)) (node (lf 16846250171) (lf 909808495837659156) (lf 16846250171) (lf 16846250171))) (node (node (lf 51131384569877) (lf 16643981336) (lf 9003056057440805912656) (lf 51131384569877)) (node (lf 9224227824150619963546) (lf 891789698409218060) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827023) (lf 891787500258377736) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 134152767569956) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13745036271621) (lf 3162439) (lf 936849888971980842) (lf 13745036271621)) (node (lf 1368103) (lf 1134999473396187176) (lf 1368103) (lf 1368103)) (node (lf 1053962173398212746) (lf 108864469516336) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16040943787) (lf 945857086213472268) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745239183) (lf 3449251) (lf 1098999263142838320) (lf 11745239183)) (node (lf 59926672416811) (lf 119858445107246) (lf 59926672416811) (lf 59926672416811)) (node (lf 120410819158163) (lf 1004423677276291154) (lf 120410819158163) (lf 120410819158163)) (node (lf 7986667575) (lf 765693307761541140) (lf 7986667575) (lf 7986667575))) (node (node (lf 116558702747794) (lf 837748700360425488) (lf 936852083834486844) (lf 116558702747794)) (node (lf 64325524299797) (lf 119861129461846) (lf 64325524299797) (lf 64325524299797)) (node (lf 8191345281055680184474) (lf 747672308155727880) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067049149) (lf 91262686642212) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121506840682637) (lf 95667980976156) (lf 121506840682637) (lf 121506840682637)) (node (lf 33538661785629) (lf 105015709696020) (lf 33538661785629) (lf 33538661785629)) (node (lf 876645) (lf 8560280116893024223240) (lf 876645) (lf 876645)) (node (lf 3490065) (lf 990902974870536228) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138823) (lf 3522847) (lf 101166210220070) (lf 1138823)) (node (lf 10551960966120767406094) (lf 9298113862040845713436) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 175930450772000) (lf 105015306240036) (lf 175930450772000) (lf 175930450772000)) (node (lf 7315693605) (lf 747674506507878412) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033271307) (lf 3342675) (lf 1098971775352274986) (lf 5033271307)) (node (lf 1384489) (lf 837764092583641132) (lf 1384489) (lf 1384489)) (node (lf 131405666967751) (lf 114362028589136) (lf 131405666967751) (lf 131405666967751)) (node (lf 8255348851) (lf 909804097791148044) (lf 8255348851) (lf 8255348851))) (node (node (lf 82209907429036952849072136) (lf 11274838056) (lf 936846586276347954) (lf 82209907429036952849072136)) (node (lf 103365704237196) (lf 14630469684) (lf 103365704237196) (lf 103365704237196)) (node (lf 1810645) (lf 134148204101727) (lf 1810645) (lf 1810645)) (node (lf 136905775554745) (lf 801722104780570644) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1261025489527685140) (lf 954855485616750616) (lf 8560280150977884684358) (lf 1261025489527685140)) (node (lf 9076653869361651826838) (lf 860280996443275272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369941) (lf 936823494652854280) (lf 8389369941) (lf 8389369941)) (node (lf 2105595) (lf 97859890708516) (lf 2105595) (lf 2105595)))) (node (node (node (lf 10000375941) (lf 3244331) (lf 7674755353052736733222) (lf 10000375941)) (node (lf 1318945) (lf 7895981175048344272936) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 7248535588) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911047) (lf 8117315066942334484492) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740957921293) (lf 3473761) (lf 134152767569968) (lf 24740957921293)) (node (lf 128105521160329) (lf 1008900880974020652) (lf 128105521160329) (lf 128105521160329)) (node (lf 53331750412305) (lf 1098987173548294214) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727597867123) (lf 1098955282677858316) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1543675923) (lf 79168327057424) (lf 1044946176573243466) (lf 1543675923)) (node (lf 3288719401) (lf 116560715481146) (lf 3288719401) (lf 3288719401)) (node (lf 16577650839) (lf 9002641686692668473352) (lf 16577650839) (lf 16577650839)) (node (lf 8389615723) (lf 8560136008302017871892) (lf 8389615723) (lf 8389615723))) (node (node (lf 14698111123) (lf 12214255640) (lf 9003002010946742485066) (lf 14698111123)) (node (lf 103916399648939) (lf 1098983321566609416) (lf 103916399648939) (lf 103916399648939)) (node (lf 1008927827197329564) (lf 101164197445640) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8658067553) (lf 945853783786012708) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13355786375) (lf 3359035) (lf 101166478655530) (lf 13355786375)) (node (lf 319523) (lf 1134999473396023336) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 105014769352746) (lf 1663051) (lf 1663051)) (node (lf 136904835899561) (lf 945832893065068556) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 774704907278172292) (lf 3244397) (lf 111057922768944) (lf 774704907278172292)) (node (lf 102816082649227) (lf 123156845821996) (lf 102816082649227) (lf 102816082649227)) (node (lf 63228026200147) (lf 945870283775557712) (lf 63228026200147) (lf 63228026200147)) (node (lf 139104664461525) (lf 7453232284685629177876) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1220629) (lf 7600833256674315042832) (lf 7674737350748855124028) (lf 1220629)) (node (lf 1089973376620322978) (lf 9298122896727891165262) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 67626072694859) (lf 765686706262540296) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727732084845) (lf 8560226080294565445652) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127663781805736280084) (lf 7822176177757792567324) (lf 9003002015344788996178) (lf 85837127663781805736280084)) (node (lf 4094124077) (lf 990868890211549196) (lf 4094124077) (lf 4094124077)) (node (lf 12987084341976450695200) (lf 8560199052099731406856) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326211) (lf 990895278289027108) (lf 3326211) (lf 3326211)))) (node (node (node (lf 40134926016521) (lf 3342663) (lf 7453376411968333201450) (lf 40134926016521)) (node (lf 88859811120685952419553314) (lf 8043735271623384268840) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7315628107) (lf 120959097602096) (lf 7315628107) (lf 7315628107)) (node (lf 1126030764498567338) (lf 1098979473544347660) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 11745222791) (lf 3219847) (lf 846777896961278002) (lf 11745222791)) (node (lf 59927477723179) (lf 954863182198259764) (lf 59927477723179) (lf 59927477723179)) (node (lf 1089988771796639890) (lf 1098993770618060882) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16712130743) (lf 846758097833033748) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 8265069165716397735952) (lf 8560280145480326545468) (lf 1237015)) (node (lf 11363716799950764670996) (lf 123159932829786) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1810525) (lf 8117315064743311228936) (lf 1810525) (lf 1810525)) (node (lf 139104664395965) (lf 936839987327189028) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121508719730837) (lf 981870486713958428) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100906021037) (lf 909808494965243924) (lf 139100906021037) (lf 139100906021037)) (node (lf 106994141370981130044981282) (lf 9003056017858387312648) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326229) (lf 945870276460675108) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335443) (lf 3260709) (lf 990883183661023270) (lf 1335443)) (node (lf 1564833) (lf 9298140883638609985564) (lf 1564833) (lf 1564833)) (node (lf 15369674885) (lf 108858027065380) (lf 15369674885) (lf 15369674885)) (node (lf 2007269) (lf 101164465291276) (lf 2007269) (lf 2007269))) (node (node (lf 9597722763) (lf 3424599) (lf 945853783786012720) (lf 9597722763)) (node (lf 26940786663433) (lf 981879282806980652) (lf 26940786663433) (lf 26940786663433)) (node (lf 131405532717199) (lf 1004423675799896124) (lf 131405532717199) (lf 131405532717199)) (node (lf 7718199347) (lf 8560226075896518934540) (lf 7718199347) (lf 7718199347))) (node (node (lf 114908697059465) (lf 11678277678) (lf 8560280139982768406578) (lf 114908697059465)) (node (lf 25841409253391) (lf 16643981364) (lf 25841409253391) (lf 25841409253391)) (node (lf 1745045) (lf 6124949611188743929864) (lf 1745045) (lf 1745045)) (node (lf 141303956283625) (lf 909828289731313684) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1269787) (lf 783720896249823256) (lf 9003056051943247773766) (lf 1269787)) (node (lf 136351858475176) (lf 891817738707189768) (lf 136351858475176) (lf 136351858475176)) (node (lf 105181121531399715726983196) (lf 74774038839304) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2105535) (lf 111055640854564) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1006706695) (lf 3178801) (lf 9002920926362240368678) (lf 1006706695)) (node (lf 6509830173) (lf 9297933724652820332584) (lf 6509830173) (lf 6509830173)) (node (lf 118211393151111) (lf 860285396503117862) (lf 118211393151111) (lf 118211393151111)) (node (lf 15503777959) (lf 765688905688498188) (lf 15503777959) (lf 15503777959))) (node (node (lf 80999653353768227677749252) (lf 3162467) (lf 990895278289027120) (lf 80999653353768227677749252)) (node (lf 1044936279962468488) (lf 7896134299634698403884) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 53331750363153) (lf 945866978798223434) (lf 53331750363153) (lf 53331750363153)) (node (lf 66528305913909) (lf 101165002162196) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5570256915) (lf 85771570872336) (lf 990906279579582544) (lf 5570256915)) (node (lf 3288670225) (lf 14227767368) (lf 3288670225) (lf 3288670225)) (node (lf 15101255893) (lf 666607514862911496) (lf 15101255893) (lf 15101255893)) (node (lf 8255135803) (lf 7674737328758622568468) (lf 8255135803) (lf 8255135803))) (node (node (lf 8043618171440365453450) (lf 13825064984) (lf 8117513262709334491216) (lf 8043618171440365453450)) (node (lf 138001394393259) (lf 666609717040283660) (lf 138001394393259) (lf 138001394393259)) (node (lf 1826911) (lf 7674692286165279014920) (lf 1826911) (lf 1826911)) (node (lf 1056865) (lf 1098976173398310948) (lf 1056865) (lf 1056865)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 936842186350526506) (lf 13355901063)) (node (lf 1400995) (lf 100066832859176) (lf 1400995) (lf 1400995)) (node (lf 6107521035) (lf 990896932791222314) (lf 6107521035) (lf 6107521035)) (node (lf 1117020816129425576) (lf 1098955282677366796) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5301739535) (lf 3482023) (lf 1044949469739221040) (lf 5301739535)) (node (lf 8633913991695816810658) (lf 138550008840236) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 102157552558725185994768402) (lf 1004423677142073424) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135041812513980628) (lf 9002758786880050085908) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 46732801155093) (lf 94567664025616) (lf 7674755365147364638780) (lf 46732801155093)) (node (lf 33538661834789) (lf 8265105231896812109908) (lf 33538661834789) (lf 33538661834789)) (node (lf 121510733439179) (lf 846751500763168776) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329235005) (lf 945837292856688660) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 86322065875085) (lf 9297915703657241051164) (lf 9003056064037875679324) (lf 86322065875085)) (node (lf 68723570860085) (lf 1044957718492545036) (lf 68723570860085) (lf 68723570860085)) (node (lf 17248821469) (lf 8117504215927661133832) (lf 17248821469) (lf 17248821469)) (node (lf 3178761) (lf 909835981346619428) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79791760605869319544422404) (lf 3375437) (lf 7748542331546732412970) (lf 79791760605869319544422404)) (node (lf 96218610196615) (lf 117659019165736) (lf 96218610196615) (lf 96218610196615)) (node (lf 6241787917) (lf 12818677808) (lf 6241787917) (lf 6241787917)) (node (lf 13429788191944845590572) (lf 846753703007846412) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1187857) (lf 3441021) (lf 8117414167024857743410) (lf 1187857)) (node (lf 59926672416805) (lf 1135009369000722484) (lf 59926672416805) (lf 59926672416805)) (node (lf 64327672045651) (lf 1044957723861254236) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781943) (lf 945837291111579668) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838675991) (lf 119856431841296) (lf 9003056046445689634876) (lf 5838675991)) (node (lf 1396180759362191382) (lf 138553498501216) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 6241869909) (lf 765686706665242632) (lf 6241869909) (lf 6241869909)) (node (lf 1153060609606779068) (lf 1098969576328445988) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 8117414157133615939732) (lf 7822239228152575868956) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 138551150198956) (lf 945837291984273428) (lf 138551150198956) (lf 138551150198956)) (node (lf 1876131) (lf 666609713886167052) (lf 1876131) (lf 1876131)) (node (lf 3473689) (lf 1098992666072973348) (lf 3473689) (lf 3473689)))))))
set_option maxRecDepth 524288 in
private def p40191 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x493a98ec05724a549a620c9268a4fb172c93e531b8072109298cc61d242948262d59208909300ec424432f881a0cba254c5cf09510b7612f82dc85c3097c17042df84be0b7a2b6c5cb0ad9128e2e784a28943173c25044a78b9e129a1c9c40b07250e5e20583968733102c1cc43d188120f421e5c40907950f2620483c885270974149428f84ba0a3a14ac25d05290b8e12f82e286ab09841aa435984c20d62146c25d051914f62e6853c8723102c1c8439588160e521aec26106b90d5e130835686b709841ad42e584be0b922bac5cb0ae915c62e585708adf172c2b745738b9615ca2f5c5c90bd54b2612f92c8840b098410252438816490a98bc0392431485e01d9216a54704ec1a492a302cd4c56098805905214c4e0cb9311916a1ff647787fca61f0cb407b80ef010d20464088216a61b1634970483191de20c2451c8bb114521464778850a617016411a5309836207ea983c51b01214c163fa88e4a60718f431a8732a6031ec41958234a5ff018431f8448a5fb03dc0798020a5f717043df85d6a5f33c0485f81cb1cb14bde3df858f02ba4ba494592f5847a0f640d081d6a5e706ec978c0eb04692036436880ca5c3092c97052ef8e8e0f2a2edc5c10bb54bb601a8426a5d722d4476c8ef11d94ba62e0823f0b1e175a693cd2725d2073c0e88d1aa5d335340e58d30a5cf18d432d4d279a8a349c0e68dc0a5cb1e643d08778a5c71ac40a984f6a5c317043df85d724f210521e6c409079920ee42f883aa5bf4b6496d52dd8f361dfa96dc05505254b6631e86390f614b5e16683ca8693096c1a4430d86060c3470d52d58e8e0f32468c8d10fc722bc3f152d38c661112968c0dd06414b3e2fb827b0fb223221e7c409079d4b362048747079d4b2e0d88200a59319d405682e2a58f16c426752c58f6a1aec3b252c3849a032c0974333881a0cca960c32f257f1a3c345860a8597096404a82caa57b102435186a707a14aee12c809d05954ae609e802f06e2140c91d92b7a46e05923fac8af0fe94ad639483a6a5671ddc28c86da8fef217c3fb4deda56614142808deca567379c2818df2a56318043018752a55f17ec2fe8752a40b18fc90252ad82c2075a955c0ef025d4aa63dc8412a4c718540149262a54f185c3348259012a493c16492a590662062951c1330fe14a1694387c10f611cb612892848e371c6c39687b0a54302741644847859e0b44236413391ea211a096c133043a04b294fc0f102554a760a984faa537016c07d8448a5330e0490252978042482c1a88394a52b02942345293836606bc23452918b9a062c01081ad04694a3e430883d920e20f2946c21f046204aa945c8b3251323f440352878e861d04305528581de04c206ccfa1203a0a6c6cb40d581aa004406c429184ba0a42941c0a508d5481612e9204a503084408a44a58b9e03ec252527f814a11b293ec74909da15c293dc5c1049649dc2ec927990d222e645d88b8a4ef092c20b5275806e051401052738e7e06ac1d852718b9610243a887b0a4df00ec212526d8da61df2102c6b102a60d62101c20304320812935c61304d549a6316804d0875499e134926580fa206c3f0c8f70fc1498e12a926186da0c24136525f838216ea92ec1f901ad496e3a28778a4b3227448387f8a4af17ec2365255855209a2929c5f9088923562fb88d511ea22fa928c75b0a0a1b22927c255005a0c2c136524d80a60144007924924970ef411a48d791d2235a924c1ed0242033a923c36d248b1d7436447d38fa6238c36452438e0206341ca52418022109291fc123011148f6281813d02cd48ee30c837104d948e60b39237903e1fce46e87f2a46b1c4c38f87b0a46705fc3739231833648be387922d900222ec478522b8a420242914c21d04360ccc3d48396a44f05f4374837f0e1e05d6427890711d505be3a28570812305d4009816e811f0244007808ea44b1c6439587b0a44705140b652218cea02b4235521f8c161a4c35187b0828b05140a18234a43b187480644a58d221292198c40d06611e0e2e7869109511e063c087970f0521f602f8020905f173c25247d98fb220ba43ac8af10e921be47a887c8f971f2c4374005800a00043148278906723d441948938fa6224a466c62708711f3e3e788cc90e31f3c43848498a3e108a413c82711ee212290dc8f7104d485e30f9216a433187421252178a4e109a196c40d065920d641388f71069485628f8426a4271874716482591ea209241bc8e9106d48460a4850f02e5483e45b87ed91be1fb2906c24d018e07f20c5c18703160082905c189030a0082904c745036615c2903c0dd0672045a902c0610525480e108873b07661d9c42b890711f11b86041808500411b6e37085fd0db538fe7238e3f06164192723c2ff05fa0ba472352019c363ea417c8f80a3ff40447d583051c6147f618582ff1cbd47ee10d8223040147e60d781b308d947de10e8225040147d61c083a084d3095413451ef84ba180c1a78294a1fb43f48f751f3828e008287ed0fd06c60db47d650fd9f9e0d7c87e51f19f320db485b51ef9f8243dc1b3912a92ef25dc8f6cb4b097a25d24bbc4b9097612b44bb51eb8f3e1e748f4c05900ba08d2214c0390851479e8f391e9004a00a46fd51e9a3ce34e40168d1aa3cf009c015802f1a390bde17b830306123e028f2c24b0825) (ReplayFast.packedGroup 6 0x33a080c1a10476040c0e98101020e1f743fe81948207202440287fd0fb6040c0ca542d808609eaa15c7a30ae14ffe34893fea85301d40cd54278ce60b8aa12c4c90bd5508e1078194a843056c11c81d6a83f1ce43b3541d83362004429541b86ce3682a0cc0330111505e0c28390a82b0cb416b920aa82749440445411869a4bf2a07c48d281b221445b540b835a05a40fe5409868a49caa03c345076150160a38354a5434c7c9508764a80721544825401a5fa0cca9ffc0fb06654e0625f9380a7fb129496492c0a7f700640b65383a706220a9fcc1b70469204e021862910254fde01b80ce900f165440353f5859e0cc29f8c27d065e0cb43d493f0a7e709f419993f184560e5a0d2c1a507614fbe16692c181f64b029f6c7d510714dc63dc9371082d4fae0a28170a7d300cc9288020a7cf089409853e5806a108a9f1c7fd10ca105a9f0c675105d4c8699081d4a7bf06cc2d28200a65f092c99753dd828e05c29edc5fb0c0e1b729abc2e105ba19d49ab53c985a64f229ecc74305c54f5e45488b2a7ab10540ec93d3901621a29e8d0e106123e829a4c7c326914f3e3d19358a79b22c42ed51e58f7e47929e5c28927930d3401053c7835a06bc37053c5818e4a429e1c06503354f060d681af00414efe0be819aa77b0e341ac53bb83624b329dcc1ad02d207fa9dbc5db262206729dac7990f421dfa9d9c7c32765143e0a4850f02e14ece3a3877ea7631be43d853af88b24eb6343848c8d571aac3d853ab8ca24ea63e7881aa74f1a6c40b539383624e4a9d2d39902294e8e02b8088a7431f2440c826ca73f09f4197539d83420f640ec539b87da1ee420a53998fda219c20b53978b2a1edc2ec5395859a1e5c3cd83cf044a4d629c9c2cd26b24e463d183cea71f068439d83b2a5bf4b7c2ed538d8c3e109a9c5c24b0f7e176a9c4c7b9270f10543b3938591c6218a9c1c89f0a594e06124807526ff176c988819aa6fb00e4211537b865a0ccc34582e2a6f3076494488b30ba94dde04280c902594dd6944886308254dce2099371a602066a9b7d20b072d4db6074848ea6d71d442ba53698192030c01053678aea15cc27385bca6cb10b49b1c6ef030614b29b0c5fd06b14d763a5935ca6bf03b4098535d836a0d4c1e8535b81de4d661668330a6af06f42b94903a5122042406c80d12054d563df92df0bb14d4e1728314a6a303bc961534f80aa0a42940d28103b14d3631a8290a6734ce420a534b82fe066a9a4c24f0b6217aa9a3c63309414d160d98572a68718fc2235341844a04aa99fc1a30b121ce42ae45d38b22174a99ed335267721a445c85daa6731fbc434533781de0cc299ac7bf08294cce36b8778a6634a2c0ec532f8f7e1054996d2790bb14cae30e92e6a653186c32f5327814a035a992c1d925161762991c7450ae54c8694487faa603200443452f3a4a2022a96fc8bd10d6479296bc0350119134e269855aa5831a4419852b98a7e111a190c68706414a9e30e8420a543238c459529785463e9a936c86911724bea935c83b1029494602880530469204e3ea8812918f085c4634087802e021a926c7b72493165498f52479a72140c6b6523b82a61ac41ad5229816204b2903c40d260147ce20592969223005c926490f881a4b02486c25d25bd175e3dd85d69217185492849098c32491a483c26123e523f62e592f2861b0c2418648fb881a4b5a47bc255257123d618592a691df19ac95048e9843e48a2466c4191199237e017923a9177095493548af80624922455c7c124d9099612a826485930964164446188361182436c247240d17662e085d8886b106421a443b883210ea13dc25704f509de12b827684f3095c13c426b84aa09aa133c25504cd09b612a826c8697096c1a544e1883a138221bc419086d10e620c8438887b106421e44dd883a1372272c41d09c9137e20e84de8abb170c2ae448d8b8e1232407c86d101d21ae436886a90ab21b442a480390da200a10bc8bb042d202e45d880a910f22ec443485f917622aa3f7c8bb0fdd200645d8800801b217c006484590be2112411c85f10451f9642f87e48fab22bc3ea47e7915e1f9a44ac8af11291f5e46f87d6910b237c442487991be21e244dc8ef11352136477884c913f23bc44f48e391fa23ea454c8fd1151226647e889890b323f442c48c3920e230a3edc9070fb5229e48388a6913b241c44e4881920e220242bc90710ad213e483884e91bb237447148ad91d222b2444c8e91111210e4748842908323dc420481791ea205a3e4c8f50f91223647a888c8f2b24343ca490592221e52464c9090f29231e4878794918b242c3ca48c3920a1e522fbc8c50bed230646185f6917f23042fb4817917e17da40ac8c90bed204e46385f6842f205410b480f902e085a3eec813042d1f6e4078216809f1f6c02747d78fba013a006c7d700191f563ea800c8fa31f4400647cd8f9a00323e4c7c90019201e11f85c10bb222cc47e88070342075c47d873b0eca22c4483885706d20ec2930c2550c2a49822adc5c30ab514ae2e2852a8a5b1714296448b8b8e122a247c5c7091d138e20e84e2a63f17042eb45d38b82174a2eac5c10ba94bee12592faa5df1024977416f8b9605ba96ec7a325b94b6e12e92daa5ab102496a52998c7e4a6293bc7bf24ed4aee33592baa53b1ac494e524f8c2e)) (q (ReplayFast.packedGroup 6 0x19a417a8cf704d21a7ca3d4b9f84b2189c20c8b9b173e0d9c45d88190f96205c466866b0cd2121c2358cca973f2e6c12c8c930a3e145c3348bed191a205c1b888e112152e6e34d86990a16322a5cbcbb717662e7c5d78b8f172e2e6c33484190c4e095417a869b06ce205c40c826697b74ea43274bd18cd2205a5e6c013084d2f2e300846a88772e545e88421087610925d4c13d0d3213825d1c89310e52e2630993ab11752e161d892ba887713f4a7684090816103400780110026008c01d803500720a3414a82970c02180c310863505ca0d745c2843b195e316c5f88c1d190e184c179813b06ca09a441087f502ce073428b8ca88877102420682e5087630145fd8b8917ca2fa4309844f008a0bcc134881910421f2c3f1843900fa121c07f84c888771024205835d081a0b9427e843b171e2e5c5cd82f302760d9413288210fea059c0e68517175110ee204840b06ba103417294ef08da2e8c23c8097178e10ec227851719f510ee12a804508321024205835d18421f2c3e4843b027a04ec29484fb19152f1e28b8c2a9787206441087c90fea02d40b34b85881210341728bdb177a2f345e58b8517862f1c2278365008a11ac45d848710321f2c46654a189c6322644a882098431f7c40c807d0176528413483650c2632425e8d4f308412e8e5fa8ca318ba2e8c6108c89083209641798095008a0d9409d94f529412f1e5ed8bbd179a2f2c5e88b8517862f1c20c825b06ca04ec022809d117653d63ea8820a9e712ac11887af29da129c3cf821f084a00d401c928d12ee53c628b85eaa9df1e9c113850b0a2e15c2a76c40b081a53ae31f8061052953a630080170529539e04494e5802e0342a71c03b0a4a108aa70c52f088d537e18980d6886b189c21a54dd8abe49faa6dc10900f9536629794d780ae111aa6ac61f0841534e2ee8548a99b187ca6654d1903e237436245238a461082a67c5dd0b6d53362918428a9971a6c017826d103204cc09d8349103e237428188f70d921b1c3da9226a963102420594af82a61ac41ae54ad8c3a52d298cc61d085131562ee855098a700ec98c4c5191ae19fa626c409081a2f9a624c33915c13116353835698230f6457f4b95972a3042620c5dd0b7930fe00e8170972b52c461f8b9518820d9c6228c54972b31045ca840b0e620e82623c61b0db931162058c438e520e8261ecae1067225a24f8c9f107b627f25cad4ad172a0af25f3c0a305b92e565ca84fd006a1094a568c41187a314430994b1187e0a5c205861f18aa314c34d82ff04ce207c46e86c70e0a0e825cacbe727ca2e525f3cc4108160e846288613296230fca568297005222ec40c881f0f962374210870517ce3124628861f18aa314c623869b0d8a31143ad85490bba31325f3c4090d3e108430f8c5518a61b1c362875d0a0613fc3aa8c4317ce52bc6264c458a5214bc62294c9889e189c022843a988f314462384511609531e30f92eca98b00bc0b2923704d5530e29794c18c66111aa5fc69f02821382a5ec14902e152ee30f851d25d952c6a5682970812102c1ab8205280a1a9c6248be718aa140c1b8802f0c3209ac40f88dd29621c141d08c40a97309b436394b791ba207aa5ac035084952ce34d86c6a963102420583570d2a1a9c3638c54a95f07dc20054ad88160e7462054ab8816103402a828ca9530f6c0c186ef068a0df4954884f10c113ce301844509e5529e12f825d065d13ce279853c8d571abc35554a59e42450c1b88fc6a947177426353f580424bf49fa54a1805e0992a4fc61f2635527636786d7257d526e198833305a20a043055499a5d61c429d6c0e92759525e373817f0a59503e12480df281e176a3c4c0df1142227444288b1091e1e24a42487d846a053443e5495837a1d442b852a18f6e4a82a49c24500ea12fc9db549181d603b4010548f8342523639d83b0a9170fdc96654898dfe0e62a43c7bf290947ae3cd91eb0665521612484bf0bb5520e377818306fd52060bf86e70a5551fe7ed8dc5054a430aa3ec859119151ee4118814a8f343c46fa82a5201936d66da94791f960a94859547985560aa47cc4db59b2236d41538d5ca8ef176ca37885590aa22f293ac0a304be49d2a3ac0a301ad5196a328ad6a66312cc506457d847e068c2be9331263d51ce42b938ea8e32aa4a37c17d0dd20dfaa36d46d06160c147d3546d9cb60bfc716546ba8d6393417f8e1ea8d70c2c1828f98a8d339d417e8fcca8cf403487882fd1d65519633e8b7e95ab192c91349e793ce2b542be89ec93cf15ec2ca89e6a8c7063429e54618dce1c2aa2fc17d289d05360a8814d04695176273854e943f16442c98579143d516e33e89d0a8b30c14804545782ee066aa2ac4a90989285e2c885930b16285aa29c01128a3005c046544f8f764dfe122937ea89b003c00b80d6a897090ca24c3e72551511e20481b1046951160d883cea88726145a784b516b54ef603a93bea3df47bc9de53e185c21a249f054418d2203ec253533583d60512163c2c707ae1cfc0d59335076650fe42c8862a7770fe49dd543d84964cd2a1dc4af16b550e60d892d4a86f4b54a1ac6a70db950ce2d8824f2595160e0d185832559198633085f90cc54a0611d87ef10164a02a18d20f0229211e34892c101f60ccc423827f0502111c254542f81ee0a2419941038062) (q (ReplayFast.packedGroup 6 0x3a142ee8e830aaa3a1a4b2c897111a208c47088bb0d921b1c7178e270eb61c1462a8e2a816704f42fe860d0bf2008c009800f016638c469b82a912ca39a434f836504d6206440d888d0f9e138429484470a9a3a34382915d8c4e113c3284965827a38c41548e771d6e2fb413588210fea25940b2509588a2193a4b2cb0106b22934227845100ea0e6c7468ea312ca154471ec4c308892fb6154836b06b20d6c740837907020edc71e8e490c52010c17a827b2a2209a2059c13d0bfa18342fc80230026107405990111bf209541549155212a449c5f6836b06b20d6c8c0837907020edc82a90970c52010c04a827b0f9b486c3e64beda02209546fc8bed04d54256154813d0046003c34f836504d62064410881b111a1fd43e784e102ce14a40e684470a9247848d085dd195e4742059c5fd0bf618340118013002202cc6b6907b249e206444690951b52540c2a9846d08f6376a84ac13d1ada493c41087f502ce07346f981cb1b8e0c2c0e08a9d06b611ec24080b907ee376c6f289650b7a130c235507b86160d941b58da91b8e414c1ad8d7d07520edc14e95211b19414e1ac83811b7102ce240813d0bfa17ec30685f9002202cc7ff847b09063fd4805846d08d6545c2ee8553090e3fa4313844f008a10e4439889309be40d62948548816704f401180130022003c20e825506160aa41348819104222343f18bed06ca0dac0598043008a40d4223852909be154c236847b20a540d689891091dda40d2829d13b222240fc776c38106b102ce44688250f96008c0098011001e10743e48095012e3bb41ac835b06f202cc2279053088e14a427084df0be6154c13d846d207e0e0489d5053a0f60edc8ae40b3816601f2776c011001e4444236846b0aa6121c26f8529088e4424644c44f11992fb641087f502ca2c040368bc280d717f42fd860d0046004c20e8eed027a01ac8f1900f1d6a37dc1858bed249e3224a944bed84aa008c009836506d6546c892917f22a60e041ad9053076e0a6c021909517da09a2a94c13d0046004492788210fea059c0e691df2a5214a426f855308da54ae23d91baaa5315242ee93ed8902473a035c5fb0c1a17e401180130022003c035900d1bea3acc12a837127da547e44b87f7104648f405e88dea7db1a6409e80230022003c27084e30a52154c223846d233a46e402280972a3d01ae34c813d0bfa17ec30685f927da484c699837100d6547ca9484e30aa611b422f8e94aa530dc4a93c255112e223441188e111be19f4364406b827a011474484470a52138444b87f710460594035826aaa3f0dc412a8699027a10743e4800d11c2225ca8f53ed827a1074a928d692a4e0da41b78fbb1fb23f2c1ac835b07020ea41db8f7b1f22095c021866905f202549f682caaa4f549434c813d2a4e138444b888d0fee238491e86c9121607043aa90070b7a17742408ffaaa4f549429484811ff6120ca699006aa4b1a6409e825506160dc446f95239032207c44688dd2a3f138436385292a3b1c142a64eed9ece3da47668d4f1c221a6476d924f103e237436486c72a3e1d6c38285291ec2151c2ee84811ead3b6e185836706da547478a8f371e4e0d6c1c083a9076e3b6c776829b2a4319a413492a50595547e34c924f1032207c44688dd09ba1b242a987550eb612047b08f570bba16d2a8ec36706b23c5295bd2b7249d546e1b283592249546605580ad079d518e3809462aa2f17ec2fc8491088a005c235543387f250caa82c14106be0d2ca82826c905309e41a08843105105ce01b81732a2b007406b5513aa0a09aaa88d21b1035543e3de84132a1b53ec385550b91d61c3aa84c01d01a5541e30c869b04d60d24a82c13310314ace39492b2a7ab08f49ea550382821a7c27155018e521b6aa7fc7310cb153f63de870b082e53ee43588f291b3237446c40998f7a105a023c2570132011c00654f98aaa138aa7bc1c1247953ce4128278a9db005c06954e78062539aa74c013003a0342a65c40907fe032c20053ab856e102c922c73107493116204840b1889342600e835499f7140c34c924499ef00c409193a299e3181c1ab4ccb904622ea659c30b04d132be2288c90992701146494ca38c4e328a654c07d11a2193a651c44b0c9d324e2448438858f0cd41634c918c4e193a646c61b0a3a109a645c13d247a1b242c484e2990f181c1724c678e4a1962632c7d310e5318e335926b2575317e05a87c898b7253c19c8a8e98b31024205840d18730b7ca7482dc94530ce45144c3582821f22618c17f28c230ae9168196984314a42a64c1d88160e7260bc40b0741304e30386d897db0254a7a4be9801e00640b84bb3976611aa5f2c679102d2f6e1ab83550c06006414a4bc781460b925d9c48708712e7e2ee84ce9737189c2278bda972f19d405682e4972b3224270443b80520d9c45d428f972a53b421d860d0c3a187c206840b0bf20a3c14b829500aa10242fd801705ca17f400c835d172e00f40078423173e2e6c659851729de32a4236847719452e7e6188d0f1a12318c648850b0a3e0bd41b38cf1299630125cdc409081a0b945cf8c1318ce3164632851f0a2e00a45cd836717d2317c45d8bafa96e242a5cfc627083209645cf8c39186a305c5cd851f0cd2205c5f28bc711c20da44854b9f84b2113c313841900522e7c64a8d150a16) (ReplayFast.packedGroup 6 0x381a2fbc92305522f045de8445088e14a429a85f71c1211b42b28491093a08d470585e108a2194c5a0c7050aa117de243888d10de1a6433384731c1602cc2a9846100161392059c5dd0b6a01ae3aa867e801b17f42fd860d0bf2008c0098011001e1074035800d016617dc7098dfb1c2a095434c86471032207c3e5888d11ba24247028b411c12199c40b86271c0e111c294896509ba38042a985551c1e239423985dd1c152d06236846b0aa6121c26e8c410a52111c703492385fe37fa323c2a90bfa1834930843b04d2381470082f510e237f22fbc5fd0bf618342fc841d0bee3dac767869904aa0aa43238f43089e011449187df103201f405d82689247189c3e588171882116c243846b1e9d191e1548699088e14a44b28f17111e248c40c8f4f111a191c236496585521a640a08b950875248e15482550d3210744478819111a137422e88170c52248676e835907023ca2447c269060e0bcc79c8eef10e30edc1ad45f78bfa17ec30685f9090217dc4478ed11d8e21c4761951708f63b12438c699083a189c227892308f6120c7628ecb08da11ac2a98487188221cc43888dd112622fc26e86790a521b0c5a087050b46151a447c48105520c2c13488190f96223c7ad847b1ea211ac248848718823d12447c2a9061609a440d87cf111e11eca67869905520c2c134881f11ba242440c888d09023cbc79e8f47088e14a426e855309063d2c2ee88e58b6a16dc1fc835a911f1a64154830b04d2206444687cb090211b42358553090e138c26e80090a52111c6448f3f0a9217742418f409077041c77c45f78bf618342fb881910760aa4659483b89023b1c75e847b1d8a11b423584910aa6121c76195030c4e113c022888f10e210e22fbc5fb0bf2107444685f71da23af434c825b0282540c27085530a5211b42238ec51d86025c02287c88bef22342fd85f71e32540c23d855308da3d422fbc30b0c1a0aa4134881b0f9e12042fd85f706ce3c4441d94cf1e1920eea8b847b1e1d17de34c830b055209a440f88dd111a120436486c70eaa1d6c38285f71e223c4c2ee85470b6a14a4323c55309b917de44681412a06138423d85530a5211b47a58f470bba151a059c5fd0bf610746a88d391aa6346c34c8047249e206440f8833111a23744848d4501663504a81855308da11ec6a440b386b60ea41db8b011a79011e12a85fd0c1a0d9c1b68d411a8a350c1ac835b07020ea41db8d3b1a7a18a4334926b160100362fe85fb0c1a17e401180130022003c09e80b30d3200340238d6b1a3a33ec6af85f7112e22343fb883b11c2191c1b48d5b06b60ea41db8b011aad191e6b58699247a1b2448581c10eaa359c2de85dd090235922fbc4e30aa611b423d8d62808f1a6409e841d04aa0dc40238d350c8e138427185290aa6111c2368d291a56189c33385550bee34c446e87f30d9248f433dc75524bd191e1b88255112e224c446882311c222ec46f86c90d8e191c33d85f6808f0dc412a951f2a4a0dc412a8699027a107427084e30a52154c223846d1b9e376431385551be211d422e8de30bee17743f994f70b6d003634c813d0bfa17ec30685f912ca00347418699027a17ec30685f9083a011c2408c2104b60da447287f5112a48f40e081cd1242011405a87d4984312042fd8fb51842223c438847b1f6611ac24884871f623106313844f008a10e2610c4e30aa611b423d8fb291cb239434c86c70e0a30843f8888d259d308647286990d8e1c1c38280470d921d544858cfb090204f420e923d02ca07040e481911842224c7ef8fb918823ed27efc84b04b60d243da8fdf0c5219e42fb4fdf86fe3db642788610825011e34c813d083a30dc7de83691eda0d241a58fdf11ca1b2436387b50e761c1438392cf112e1fdc91e8165039607240e181cd03221d9c47f890110a2085c901804706fd3f7e34c813d0fea21d444a923d09c2138c0e685290aa640242a4844708da17747f38ff31ffa324e313844f19253db634c884b0266225447087d98d8e1c14967400d8c1a17e490d800d052e0a8c3ec8fcd285a3df23ecc699027a17f42fd860d0bf233ec9b0835b05461f647b64cfb86de33ec0e588e50fea48f27b6cf6d1072225427084e30a52154c223846d1fbd3db67b683811b691f66227804508f61f64236846b0aa6121c2718ba311991f667e283811ee900362fc860d24361a6409e85fd0bf600341b7835906b61f6444b88d309c2138c2948553088e11b47ef94cf8c4e113c3274fdf9fce11ec7ef47d987520de441d87d922fe3db41c08fcd1f822c041db8f849edb0ea47be8b011ee60edc7b64b018cd20be4165492189c2138c2948553088e3f84a678fe2801b04f420e892111ca239c3fa800c9243183434c813d083a1b1c38292cf112e1fdc006d23d02ca2c040368921016a0032967c699027a308661084e0a4371a6409e8e8386e24b3a4b2c699027a10744b28e8324364b3e154952304d5486e20e86991d064b3c90d82970546387c70b942d87020a4a967c699027a225c2708529088e388c2278b00a4371f6470f835906f20e0470b917f8c5250b2741c37106de0d641ad8e2f1c42387c1bc8381076e385c70c82570c520a8c0218669259d25964b2836906e238724b2c96505560aa470d49658d3204f4580844f08a2259427084e30a52154c223854908da)))) (q (q (ReplayFast.packedGroup 6 0x207c27188df0aa615541798dd91b16020633a846c80d7183c6518047a75209a2020c039006a00ec01180130022003c26885f90c1a17ec2fe861f083e187400680410a02140c02380691bf237b49238d3720f60c2c9278819104220743e587e711ae02042fa85f309aa12046f285dd08f6376c2358491090e374421e80070c8e070403585bc8103493c40d87cf1032223409e80811bca11cc6ed846d08d6154c2728529088e3744a208ca3052e0a741488d7c8103493c40c888d027a177423d8ddb08da154c81a84e480d3003c0088013004601042808503008e04f42fd860d0bf201a475b8e311d620aa404082691032208440d87cb111a1f8c3e780bf1d1a111c29480b309ae13942a9846d1d3211cc75185dd0b6a16dc2abc3fb0631135e281860d0a023ac4154826910361f3c2f990951d4617742b340b389a2140c30685011d6238c415485fb010209a440c87cb10421f8c40d87cf017e3a342fc844510de17f405985f50be6135c34f8e69212a3a8c2ab8bed1ced155e24385fb2a2e3a64230809d1c920b8c1e183c10aea2a7a059ceb10552020413488190f9620843f1881b0f9e02fc74684470a52207446b888d027a13942a9846d1d32199c23980b31d4502fe65785571d45020609e82e705ea0c247248e8105c60ea41db80bf1cd101a600780110026008c02085010a06011c0349011201617ec23d8ff508d6121c040854785563eaa040c0812a2e17747f4844f008a310443b87e50bc201f2040c4811ffd01ee2ee84c480d3003c0088013004601042808503008e17ec30685f9055201ec03491bd08d6121c2b28269103220843e587e30fce31048d0849123a21144084808100fa001c2a34565827a008c00882e7060e0bcc8c0909705c60ea41db9127017f1a7c1b29513069501a6281806905fa43d2034c0970a0614048f082a904aa04f4011800f083a09a440c882110de22343e487e30fce01148d08445088e14a4299854700d2020408390f480d3121c02291a1012e345468c845100d2474405f85dd092e07042db85bd0aa6194c2fa84608a8f057422ec067017d01ee00780110026008c02085010a06011c154860d061609a440c8821103a1f2c44687e30fce210c46b85030a0217ec30685f90a8e11ac2438c410aca11740af816100f6001c05f445d8aca17ec235846d08ba04b44b4445d8aca172c3069517092a124c65b919b0bba133c094824d0a921564294845c8acb041c2b29517219d151e2fb854708f646da2fbc12d0aca11ec8d4845112e91596083810921c5151e2ab8547020e11ec86c45478bba11ec8c48445088e125c294853308f6334486c8cd506820c6c22e81c1017e025484382e505c20fd418c445d8b7a16dc3aa8653087717d433f4047a3be478c75a80472a5617746878d130bf60044236846b0ac6124c2a8855922a61cbc3d840479d6a4fb48f140418bfa17ec30680411ece3da47668d4f1c223b6c27f830b249e3d8440c88210fce11ec7a6846d08d6158c2a98e1109fe3d8423d8f4d111a1a642408f57180a30242ee84cf092603fc2a485590a521172020c41d0082354469c8d531a361a6427f80471a9a493c40d87cf0a8e11ec21d8d488a8f0a9c69f443b8c1a12046a595170bba351c3138566808317f42fd860d0bf217dc020843b0a8e3b447a882a9061611ac134848710321f2c6208f45092212047ad45478bf618342fc85471d8a11ac38484ff1d961b142b2470985563aea362c48711961f2c6208ec30922120476345658c1a120476395170bba3b0c5a0915c8a8f0aa418582691032208440e881b0fc6235c3e785470aca12047a3456589fe3d2c3e585dd0aae3cf42228447093214d42b246538aa61d1422ec4e50f62002c22e45659e9613442b286530cfe1d542da85bd036615d22b2cf4b0aca19fc329c5f10acf2d04326456597ea2fe43aa875d0b6a16f4797856703e208d22abc44f008a310403e848701fe528a2a3c2a9061609a441087e7103222343e584ff0d3211b423585530b96121c6208557000e0024021848109ca0a3c29484471e823cfc2b184930bba151c2b285bd0382191e05f85e181fe133a2b2c7c10f621c7478e455785520c2c13488190f96121c620855310421f8c44684ff0d32155c2728529088e3d04a698f3f08a2536a2abc2a9061609a440c87cb090e31042e588210fce13fc00584810aae3d045f88f3f0ac6124c2ee883b08ba1ec42acc5510dea15222abc2a9061609a441087e70902172c2238491093a126c5fd8f550aca158c29a8533046a1ec42f0845d020e3bf222ec0bf038216f43e0855088773dac7678f4f0d320aa421d846d08d620644108553090e1f2c44687e318823d0c22384910a523d6427284510212002403e4041883a025c23d8f6b1d9e1a6412a843b1032223402085571e2e05043e480451e86111c294845d09c9155e7b58ecf0876206441282a9124245fc26cc37906b1010621d881f11ba20843f3881910de04cc27f8f6304aa1a646058097083a205c31286230c4e18a47a18445090e11842a984d90ab2155c23a87c91eb2010401f85dd0b6a16dc3aa81c10c8e3c5c4728f3906da0c1c36280bf048e1ef4463464786ce0d24362870928060dfa21dc2a9111e10ec78b45f78bf618342fc8e131bf63854154864709fe206440e881b1c1e235c3e785f71736) (q (ReplayFast.packedGroup 6 0xec009801109a2139426a804f01662e4c5c780e50e12357428b8d6703920d541ad813f1ac611ac13984910926518c355872f0bca153a139c47f1ac907266b384d1292a11b423c8d6281cb00d401d8d39027a1a6427e8023002204fc6b1846d0aa6138c44b87f701c904fe01a865281cb48f40e688368167013c26a869909ca13f401182550c3209cc0728371083e04fc1a181c901660bcc46f88191042207c419888d0fea2374271923d0d921b1c0e181cd0f6a1ce43b3890111f2217c42b8b850ab907261b8869909fa00d40118011249e1b1440c81cd111a138c2a9846d0a2e11ec6ea40b3804609cc26a861909ca13f4072841f06e2095434c841d0166237c47b88191042207c44687f511ba138c270923d0d921b1c2e1817f0392070c0e687b50e721b9c3b388ff1202227c42f852d0aba025c3ea8049042d02ce09f802304e6135430c84e509fa039420f8371009e00e401a803b00220b9c05982cb0fea48f43ca82e3076e145c69342cb8c32208444a85651b8904fe011827309aa13940728035002204fc18582cb01670c2c05942cb8a2e37c209fc0230c3213f420f837104aa1a6401a88df11ee2064410881f104a04cc44687f511ba138c270923d0d921b1c2e1817f0392070c0e687390f6a1b9c09f834b069248cc0cd87f9109e215c44e87db1186520c9c7852d063e18ac14e8181809a09e209fc5171b4d039613984d50c32013c34c84e509fa00d401d802300220394384813f05fa34fa072c035007603946a1413f830209b2072c011007600d4027813f04e6135430c869909ca13f40118013001e0394134818190322234271855308da35242aa818081cb0a5c165942d01c90b2e3018359070203960728d3a84e700ec01a813d09ca354401a803b0a2e120c6a6413f85ce0c1c1798d450aca34f2027c4d509ca00d401d813f009e04f46a484790303145c6a640e5853234fa027c4e509aa04fc30386650d3213f401a803b0046004c007841d009e34e46a482550c32025c0c0881901ca1c241b6835b06b235146a183a9076e0e0469e8d3b05e60b2c1348c63107209cc3ea41818c02199420e888d102e1f242708529086617da072d24f1aa1013e27284d5027e00d407284d509ca013c1b4825b0cca1a6427e8023083a186420f8181249e1b1495b8819103e0724099888d102e23741a5834909c61384364873f0306170c3ac819b0dda51cc3fc418189aa1864272804f06d2096c332869909fa008c20e86e511be23dc40c8821103e223440b87f511ba138491e86c90d8e06040e487b50c4e48ca027c7d70d0a18641b88035009e198c30086650d3213f40208023083a225c473881509c21b1c38281810c4e10cc5e1826b052e197c6fa4181801e18042948447027e00d46e4847903011f5e3428035009e198c41188df0dcb0bf401a8d9e8d0b00d409f80e48cc709546b5404f827e00d4027825501cb194c6b1404f8c2a199434c841d009e039440b404f809e008c30a8cfb0c0e00d4009881904ea355c6ad88711abd194e23c883684eb0c2c46f40e5804604fc300869909fa00d4007841d111a1384294844701ca1f242198d611b920dc432981818a2e3732072c0971ac60dc405a86c4809f008c30a8cfb0cca1a6427e841d04b20be4072804f102d039617c82591032237c072404f812a096441982cb009e0b2209fc035027e35ac072c0351075013e20e888d0f92138c270818101ca09d4219927310b2013a09fc84b0686003c0098023007600d402084fd0cc619d43328699083a095430c87d7112a04f409f8819103e2e2c6a88d3d1066205c46e830b121223d416586c90d8e1a1439d87b50dca232442c83b0909700d401d884b0fae050409e8d408faf13f430c800f0026008c01d80350082198c34c8675112a207c46e86c70d921ed412a8665083a206440b888d0c02138c27085c30a521ce422388c109061bb43cac5171b0d1bb63768255012a23d43e486850302039413a84330fae1e52460cd8b1b9e025421987c8912b493c136888f85e6362a425c0351ad620ee24188378a2e359a331c6630e131c241b383691a711c266a083711ab5198e33a86070c021a6420e835b06b20ea420486631a7235ac6ab813d04b202545808d5d10720e0444a87d51aaa13840268529088e3582331c6750ce219b4300866504aa0dc430c8b8d1aa234f46a1830b16020e0441988371a76206446082690c520a5c4478d4e89ab139427e8041006a00ec0118013001e354c6b68bbb176e04f46fc830b0c2e107c6e387091032493c13484d506ca0a5c6fb8da90cc636e2384c035004600ec6a9813d1ada139427e8df90c2e107c6e3883b1bb6004c0088833111a212c1b28da9118e11b42a984e30d2a1c22463c6070cea0d6c6c683a91601212e01a80230076354c09e8d6d09ca13f46fc884b0d8920ee01a84e508f220ea447c71b0cbd212e0e6883b8a2e37ca331c65d0cc6180c317835b07761c6a384c35b07520edc5808d8c883f0c1c20f46c5a472493a329c5030d3204f40e68555247a138c323c88d0fe117de2238d468bc322544254567974613722b2c3b705c51396020842089af1d142b644d58c2609b41348365052e0a746d48db91afa0e0482986030525107e1b581cb247209b205fc2e10c020a42059c37104aa140c34c813d039a48f43f887f3111a) (ReplayFast.packedGroup 6 0x28c9e580d301ae0af408d86e1024206c4a23814b079953de30f94f6aa0b028c069539b8bfa17ec2fc87a327360e041ac8019036a0a5419383ce82e707d40b954f995460f5455754f79fb61e8c3cd877b20222b7ca04875f1596145c80454db802e02229e5c7a300724f2c9cb548f8432089409453f98bfa17ec3d187ad272e028c17080d701a60ca40d88125079a511c1c193ed82960d629cbc3cf288a06e406b4a97954a0f6c54b4f7fa7da4fe415082ab1efe0c0c1778f73273a3e1a7bfc5fb291e187c3d187ad0f361dec56f93af0eba3dfc6b693972735523e7b98ba31abd4fe63d1879b29b651ca9f6d3f91fb60a841558f7d273a3e4c17593eca7f31e8c3cd948f29b64fe2604c043179a302403e53f9a7f23f6aa47c7a30f36523ca6dc61f0ef552de09194ab8062034aa4dc7a309265464235548f947e3f6aa3ec24d03f551ce51e867d1519519e2499282947f28fc1f38a2aa81f015c22254098d822a8aa01c69b02760d2a9fcc3eb07c62c829fbc77b27eb4ef456f4301a7ea0c0c1808e2ea7eb38841828fdaa63b125c98e539d8bf617e49ce53ed8bf617e46b58055269e50b4193939b1f7a3e4c1d58aaea7bf09340944d1b8276346a9e5c32718094ef61f38aa2a76f041c4af53af95be0f6c557539d864e0a4400b82e0a7371e8c1e583cd064e02a41705397870224329c9c32705bd4e3e2fe85f9070250b400c835ca70f1a7ca8246c5805a1b12631c41b18c54d86a5393f4a6874afca4d5341848a4eda998c26127953d061238f4080d700b40354c898a023222361c6150d8542563079094a64f0d9ca83441f805a107a072c60f01c91e2625a8788a60b12dca0751ef80ba47ba97fd46d28cd4bae12093bc900f0f7c403490da95624326ecc14f1bb1313e3098c4e996700b46594d198a02346213ac25504e94b6e3078ca2a3d703dc8f552d181d24eba92ac3f52725175e2e085d69e870be492a418983123d0a5e1c029178545fe151917ea59f0f84a4752b7847a4e6a952c24f27bd4a7611f939691df096447748df84aa237a904c5cb24114a3e10c8225025d49ee3138629206149b61ff926b880e06c41e8526180724c9a92fd3171aba36446da82c305fe28f2480c5031201495604a86690591491e2af846c88bb106c04b845d0f912446051830f00a20154488923fa6f60b7291cc03302e1486e31786310f61480e374837c8acb0fd41668564a313028c04f8330a0f706cc2b8422f845a08bc10d822324a237a601a80889b9737a4228844b1b9537a68ca844d1bd113ce00c818709e5414e336846ea06b18dc2224fe580b608d27efc4b9097626027a1c283072d3d0619c840f251e4b4279fc17103f93cf67fd844d1fc93b6e09d8d129d1b18a413c4e839f6a3ff47ff8ff91d8e0da43ad8b209c9339241b28371223139267ad83671e21381e703836706ca3d12703cf0d06e244226fecdfd224a0dc478a4dfd86ce0d947b44ded851e0a6c14c8b989bb308a41138dcd8d560d6a6e3c5cf01e208d26c6c243032d24ce11e8247048624ca6c3c675015a16ac2364d7d9eaa3fe41b891ca9ab71a243054d478f7e49ea6a0c0a305c534f63cd87a30ef134ee2e593f89a7308fc0eb4d37847a4e72694c7bb28c1349e45e886b24ed240601783711201346e34d83489a3304f4a7c4d15911a1382689c02f247209aa687c031247d01ae185806a9a1b2274475457d8f7615f267fc25511be4a944774cfb859a522a670c875104132261b78c88919f1474467439f87020e7a66ac1f327ed334632586c69993140c3634cb7950e12cc5394ba3806a2e8a644c1cf0ebe2402627c2a904d53086a5b826a981b0ac496d4c09904a1f7a602c0a305c1300e3f2887697f30e041ab4bf58c260a9c3274bed8d8e1996332864c97a309643078bd097bf065c5c2d3010825217e5c28bdf0a2e217a5efcbed17be120c6014bdf97be2e12361c75b0d852fc635f8b6c97db2e146068bdf8a3e217a414c31d10512eee016861305fa0a9c1344b85970a2eec28d88ce924312244904bcd8c52010c15182789787184c92a4bc18c2609a25dec24b0f7e49b420b4bbb97f211ec6064bb78a2e16da5c2cb850a3e233a5d1c2b1172701540464b8d989e4bfc6564b85980611e45fc4b41828e0d6a491c5cb0b9e4a522dac8cf0a3a16d2490c04d0c5a10e2480c6990f2a48f22dac5b5120233822dac5b517be120468645b58b96173c94a8cc908e233fc28b85b4920317242e784c491ff119c47cc5fb29691f4644987d091eb17242e685170a91239627e88cf8b9217342a447a58e66153a3ced2eb0e1d16d63d2879d0b92172c2da85b703f21dea464c5fd1799231e2e685cf0ca513d600984f49183145c21048958a164bb2438c51d10bf172c2e7846908ce0044073c5fb084d038e07180e70f91212e476870e907717342e5929c90730edc1fe483787320e823fbc03b0faf147c0b84795a60a1b223b3d31b02511cfe1fd877e8ddb1cfca3e94088dcb4e143b246858886110400785f90849199646e88ce8cc70dc4135465f8e0a153a329c057088518ae373817f0f7a105c43287fd113e23b40cd85f78a5a113c38745658ea206f41e744d58f721ce49c3431f8b221c2c975931e8597097415d427380c24d0a0e4d331141104fe2f3812709990396155864e816708649a0404f806a))) (q (ReplayFast.packedGroup 6 0x4e74ab195a5ab4a555c1778f91089e3e22ad5cf9305da38baad4c2ef1f21569e069954f81e6553aad2cd6b05de355a70cc30505de3862ad1c7091ad956867fe8f8d060a0c9c6028e269edb1ef41218f6c9f1b3ff41778f8cab3f54d4aa3958d0c3a5662acec33d095a25e2acdc2431095566634882bd04fe0c9c81a955705de3e447c684511aad565ea9f8b66ab2b54fc58d5593a4f2272aa99c7a30f3654ca5f8c6bb17e1556e112955b0659564602f8535088d50561dc835aa82350441159414a8231ebc3d687a9046a50441cc558f867a25a2ac6c33d12e9562e19a8af0ab130cd45705571960a2c6c4da9581161149a61229268aa6b0cf419a8960a4d31ba40be87bb2a6921d643a9268a5bf4b7c5435547867a0cec4a555358bb622d494dc7fd10a223b4a9a4c09804e3022934c6910f5e1eb4224929b002e49a2a9ad203032e0da438554578d22131243ac6910f5e1eb429a9035002e03dc43a530f898654e27a0c4c501ae04b260dc0ef0d22235612684c502611c1e0af86bf06ed1a5e12884c486473dfc7a08ab92a6a4c3c03283d30f5255c456e8323056a26ac1bac7bd0486104c43287fd2a8d0c8e98795352ae22b7403282bb00aa26ac13787bd123224741e9860d0bf21a043d4824308263f3460d8fcb10ca218432287fd109a214441e819b28e2084c54982950646515c33483751f9e1c1c46187570d2e235433f55718f361ea432b9570aa6b28f4987833715261a44a9a958886eb0d0c1e986b506ea2a8aac4cadd147a2ae433095778c963f2aa9ac3d32a6a2b0c55c9521135656047e18ad7085a55daa9ac3d30f361ea43998aa32a6a26aa987d30f2b0b1874161530f947a2ae44d580791ab93d067bf8f412b0a4c3aac3c7b50d761c2aac2c3d32b0a2b74158806513561ef43d1879b0f52090c20988650ffa21340cd819d02ee05f4554839915460d0c0af815b06ea2b2c4f586b50d762b7c2d98778ab0b01941cd8aa9135605f4121803503361ff443291e515ae560e2a28422a61f3dfc7a08a3d067e0cdc4af930f1525560612184b325bd55fe02a805307314c3e07787a9073a00d45d1808d261e005c029937b076e0e62abac7bb2a4709142ed4f419efe0f4caba8aa31e82190c30d865715ba26ac3de87a30f36090c209886510d223b445c87112a821aec56b8adf263e15dc3bc4f419efe55d415e95231e8155eeab08dc69e8309bc1e985fb0bf21e8c34089ab074247d413e869315263d044af80f12af604b40988c0504320934abec3d107f955ee25584c32aa954d635a86d10daa2b7c565944b02be21944268376aa4726ac121839b057a09bc1e985fb0bf21a04a91869315260a547a0805900c2257ca9a9579825a04c4251824d24c1548e55c8705057a0a5c306831b0d2209fc19390352aae55e407f952306821d5442288d311b619fc2f886690c9a3e42abccac31572257c03a84b51ac2359421684cd2aef150c5675575874e1cc47bf83d3147a26ac1ce8243066e2a4c3488ac3157201e46b482a11aaa0a2481a8d61089610b456792df0a862b5aab9c4af2aa555c630f8732aadf0edc6a040cf83c6033aab6c2b7293555ae0be937ea4d3017c43ad37b24960cb241ac83504f120b6416887524d155a634884c8aabf02343d787ad002e4944aaf94b6aacf0e1c149554d8bba1de2a91c5fd080e548caa655658a2e4df2ab1c49700c21112ab0c0a103c6035aaafc3bd26f555760078422aaaf4034aab8d6aa9b70044a6d4f6d9eda51ba51bc50b28c528ce5198a37146154e612885fb0bf21cb4a9c555b877a02a49bd5559877a0b8a51bc42d146d555e2278fe69097104c4258864aaab554c56b55418f461e6caa0555384864b7aaa8c14b0469553e051832caa9b0934a95554ba626176aaa4c42d0a59551e0cd817702fa0e5c554547184de09f4a385545832e550e10781d2a8af515c1ca55418d7e1aec565953315bd54fe12592deaa6b12aca9a553d87f2035aa95d52b2a7708ac0945539826254de0788692a4f34bec93c91e4aa6b130c56b92df8f7e4b7a468c8d100f954ce2d68778aa631a442655523864e1e8c3d6879b0f520ffc20381b103da548c903552f9d42041c6f15523a7da0f4290ec45923693dfe7bf952324391e763ce85daaa5b09f41cb49e582be2792a91c61f2a4554ae2fd85f90f5e523c0948dc701de1a4aa92c7290aa1548e3d1879b0ef6548c1818adf0eba5492a94c6e90e1d549630e900eaa4718747ec552180ae4b4aa8fc69100f5546e25b8ac2aa3306c41e65513879a052c370521d9efe4872a5bc0ef0659526e39886609eff526c7bf94b706063f02a88c67d164152de30f94b6a7eb1b449fa550787ce2b7aa7bc339152552de3cd86430f461ea43bd873315be2b74a5b875d1f9d52de55186bb2255526e7bf8fcca72f0c9c3494ab187ce0f545584f7f8c8617ec7bf94f7272e0c0c17783011f0e028c1708691064e488415e8fd3296e11cc7ea540981de093409853978c3e4e5a9f0c3e513d54e5ea8386430bf61e8c3cd877b15be50243ae93e129363fd423d8e3100724e5c9e580a3296e0af29f0c7a31ffe11cc2408ff51c62546401c928327c24e5aa83c61f0f461e6c3bd8adf275e50267ee875b28123f5c28b8acaa7c31a4424f93e0a9ef53dc7bf86430bf61e8c3d68fdb06020bac01c8f931a82) (q (ReplayFast.packedGroup 6 0x2a4c3488ac3040e52641e9819f2b9d081e14c95cc833f03bc2fc87af0f5a093406080c703c60fe411a8289040d05ce1918a3d054a0a6498e85fb0f461eb43cd95d1066e2a4c3488ac3033e23c44f5840725062a8c69b87770b4616b45698acb02e611640b08f511dae35241b3890d07023c3a69bc7a30f364ad43bc419faba20c8c51e82a70f461e6c0cf877b0efe2a8c30d86d70b622b2c0b989eb02c20f9479b419fa63a28f419b8a9301de57441288323053202c43d787a30f5a2b7c90389eb047a0fb4954886510d22144405859d1a6e0764557820f033e0f3411a834307060dec5545207947a0cdc549869115864c7407795d104a20c8c1528299054e17ec2fc80c1018e0a2494193f90b4a0794569920708b2491481e53f9818e09443cd85eb024651fc9fc93aea8ff51fc6de84771b8157461918a3d054e4c74ae88ad7066e092c3df8a930d222b0ca4c83d311e2573e20989eb10d222e4ae787a30f3615dc2c787790dae2b2aa4cc7a30f361dec3bf86b50da215dc56e94990bad57461918a3d05324c7456b95cd866e2a4c3488ac30f7e092c56f95cd13d60fb42ca841310d222e4ae7c4af0bb1573619b8a930d222b0c07787bf04962b7c3d6824d0182031c1448aa9095e16442ec88b5117a2144435948323ca2b3c9d7818b288d081e741937a83b7076c10381dcab8f00bc13455418aee1dfa478c0ef049a0304063839d05131ebc3d6920b288e08d49bd81ad05120082104c6b52a81067638888f1100206660ce82090331570e10781d6947349cc51c55ab85f60bfc17e8e7ea40f1e8c3d6879b0f52559c903556fab560dc41b290972ade449aad5cf6b1dde0d9c6a083b71e2d4a764289202a517165494e928b03b94c76aa38a3d067e257a403c7b7100d3dfe22280f70659306e7a080610d2240d243ad4db10ea1332488cb0912d212dc58d48758d220b82191c32310ea56ac7bf8c1b12224c74041861d2b855716294854eab8738642fd85f90f361ea415d832727261a4c14a83b701e20e54921821b025e130c30f87a4a63b0c8cad58c1b12223864a9a83270c3a0aea955c5fb0bf24aac98e55afab8a55f2ad6c5510a9e142429e413f827e0222ad5c61d12220c8c60d85fb2b5a3014ad555ad85760c9cad5cfcd1f0b0bbc7c25579836a1b82488cc1b06462444abc559982fa4dca488cf7f0646306c43a80310f5e1eb47e682ef1f0a244404655378f7a4dca43acc1b064621d4ac29536aabf39dc1829154aa6f54dcaa3952b04a2557aabcd46b1f99557ea2b9556aa6f04b4aa3953505720c9c70c48759836561443a4e8380ba0a4a43ac61d1efe0c8c60d95b12aae1a44aa385f91aba3f2cad68451089e3f1c7e1812510e9386670c95aa9837306cab68e82a63b54dc0974e8386463dfc60d955f05623a0cad792ff2b32020c14b83d30bf618342fc95c709564c74abc95c32b961a4c26195bcab97013408f81270c520ac414b806507a618343d787ad06361a44aad8e8d046a20940bb9457119619349f287bd0a7e57269b989c5938a10b44df537384864dcaae3cc1b2abe56642fc808306463a0c97f95690c1a0a5c15895af2b86112cabc84450d224a3c3d795911b8e0944ae2c4b92b15570e314957d0c9e0cd434888cb206a2094abc95a9809a3a32abdc51708453fa61b48eb89d073dfc60d95990246046c090955f010a020c1588065064617ec2fc87af1d061a4cabe8c051f1a56a422595c52b2255ea741c5fb0bf21ebc3d686912ab652dc43a82351a82028c93a817703160edc1e9879b2a7a3a0c92e85ea9d0717ec2a785490e5255c428b92831a7a3a0c7d8844b201a11cc7f84fb19fd23b0c1b48fb0aa7b0f4c4de824303361ff443292a92a7a2d42acccc1b2abe3dfc19195c32b3157167c482ef1fcd570e1588035011254d409fc7af0f5a1a44aad813f24a1033e05080ceab33306caaf8f7f2b320c8aae0c0a501a556fe19e8984ab330ac42fc9598a827536c01880cf28255666a9a958d0d22566497f95690896503cabc5599aab6504ea6d87af0f5a00c44579412aaf3388c1828fe6aabf0c8cacc8c1b2af2047c0938f7f2aae00d45d1955eab5f3df41828e16ab3355e47bf8c1b0646555c077869107a6566409080311726557aaccd55701de04bc11b8251067656baabcc08f183555a67fe83051c4d306e30e956906463dfc60d957907a617ec2fc95990d264c3c25595bdaa7e562aadbc44f1c4556662fc82bd2af2558c25583d30d220c9cad295992b4354fc5a55599967617ec3d182510bba54ac94195b70c3e2d1c69e845916a219f47f9557d866a2b9aabcc5fb057a568409685f90f4656643498c0501e204c410c824d2af2018414a83812af95666a9c86912b3256ee59d84af169556e60de83d0ab6f15ccadac0392ac14cce3d1879b150e47943df824b10d222e42ec85770b16164453d9333151956ce33e8b50983755a41918c1b1efd56a6ad4900c9837306caabc33b066a290a7a0c0610521306e2fc86912b5a306c19d8f409aab35541508d689e8312ac1e98a6b2a7e2a1c12885dd10ea555c95a8d3d28e5306e34895ad296e54e40968c1b014600e47a055af996e4b7aad6d5af2b5a56c619d8a6aab5f17eca9c95a12b3f0cec65bccb714d5559e02e9566aad355a4191522f8dd248bc9755569ab3e55a4a9a55ad8bf2) (ReplayFast.packedGroup 6 0x17fc0b98103108a26ac09f87bd04860ac407f8297064617ec30685f90f522a8c104819d0d26503c18d94b70682353c4208acf1036571c618419d84a202142ff85f90f5e1eb43d480f109864aac47786e12416463c1cc413f8bfe05cc0818845135601943d1879b0f52090c8148add033a12ac8378251255604fc15d83750c360f4c9fb413f9356019493d827d28e204fc554527b8236021404185ff0bf617e43d787ad0f5249ec349506f957212e456b50298f3617fc0b98845135601943d486570e661b543688aa315962b7c0af944b260206620cec5ff020605cc42289ab00ca03fc14b83230c1a1ef44788ad720520c6c1a088411036099c1348209005e06640ce87f90c86213ca3882baa05317fc0818323108a01940b989ab11e22b5c1288085010617ec2fc87af0f5a1ea43498a9301e2130c9558c0520de0c74814927b852a23bc370920b072a463e0a7823491df03c447748f18f7a23c4aa9508baaf617aa6e4c6e902fa48c26a7c2b10bfe518c0c6839902a648ec16b86e091df02840528dc72b22128a422c5ff020603fc0b98297064617ec30685f91b92422c93d87050cae0e6c15e89ab25d62aa40be933315ae094498795392a561a4ca33956306360c9c1a08d4f107e211441988d3231e23ba999c7bf26e549ee6e48ab90bfe0c8c0b98add266649ec56b53339b9217fc08181730bf617e498786930c3a1c2415e527b8972092ca9f927b0c860af4975c3d3273653e293dc7bb0bb622d4476871106da2a8a845c5ff020617ec2fc8173052e03fc191860d005209a440e884306820c6c349930f15ae2ae425c953f211654ac12689eb07ca2a8a845c5fb0bf217fc0b98297020603fc191860d005209a440e884306820c6c349930f15ae2ae425c953f0c3a0af41e985fb0f461e6c30f93cb0ef64eba822d45d0aa137262ff958502e536061f2927891df36044778dc8a06318b421e4d898a2e21242858f61027a474a6c2c517232d353e6c48dd711de20cc40c8269005e21246a74ca380522f0c227804524c922de0cd922d0e15220e46588250301040e08186912a6a1a44117d4f712bd04fe0be941c82070c8c0b981030bf617e4349822f05fe391c17e95ab064e187471d85fb0bf21a4c18d82970c1a4bfc15e940f1d1656a441288cb19463a8401a813e8fd706341cb422f8c3a132411742779a4239042278e44845f0c8c0b981031106257c55c8ac3096a037c2fd85f90d260c6c14b860d116e503c6c287eb1966206441988252116257c55c84b524f61a043d489ab04ee10b45678035045e14f47a1c50b084509de25a80df206209dc24747eb80ca0a5c7428e9f1c6a56a412388250222187c40c87eb13563a8c46f87fd033136162fc85fb0d260c6c14b860d064e0ac47368cb3103220cc7a1906e916f0c6c0b982970646183415e8327116e32cc08388191b0a20cc7a1488392be2ae456184b50bf617e4349831b052e1324822427784ee220c3fe92eaa31f189c32650458bf24734750952f1776503c40c9191104a56a48228ba32281422e2fd85f90d26503c18d918f1e86422c19381812085497ea798818a48b00640444de39bc647342279190a4673acc69a844f1d15067e228819ea43b25a425a8b08a2df362c1938d7a98a31e8c3cd887b87f21dfa43acc511039040e1918173243a21eca9a82fb05fe0ba408186910f5a0ac443a923312ed21ee17482ff2a6a1a4426495350d225634ace887a90eb17ec15887ad282648cc8b7887520e921ee846832710f5483e12485db241e04420c0c62d0301040e01885fd0f461ea4a09808929b60064028827f0312040c9bd81b106b20f32919c0310112536c028805302064dec1279446a43b257c19c8a9312be2ae405888b78d222b0c4d584b501be091c340807502221fac3f487ed0ffa220445b848f085a2b3c0cc948715ae14fc69bcaa302be2b2a43dc61d05791c2613e83a088ab053ca0a417382e64c7419187a308aa0bec17f8e4705fa56acaab939d06521a44aad8e3b24420a6474b8a7308b22a0c2b995570d2256c434b87090b424f9222ac173263a0c8c51e8337054e0a94549869101de2b0c55c8d3715ae094409789ab095a177422a87bd0f722b7456f86d11a79115612184551596151429f8add24662b3a22ac24308aa21ec4358803082606641e9815702ba481e10189ea8d2f04a434b812c9daf15149f248a99152218a69bcac3157226ac25987bf2b0223c69a0836b15451ddeaab8a3c8e1329cc54395811339067e30e909282e705cc19d931d0e1205ccaab869106460ba417f82fb0bf61e8c76b8a732506067c4ee88f1024629ac3bb955b0bba15cc9038a8291e334dca9c419f8f4623c40cf81e303f22a342b98a830b0a4532903c58724391dde2fc826f273a558c3bb861d20f2113c8494ed784a2555c07786910bf61ebc3d187ad20ea3504539928322ca116454181bd0ae615d41e682350b4214c4971470982e60cec38447779b164e746bd4709864605ccaab869105f629cc54384af26650a260ad8194840f1c246a983651b5105ce1918a3d054a0a6498e8173040e0cdc54982890eee34de018945101ad1dde30e8db485131a4456180ef04a2030406382890eee12b455c47778f461eb43cd877724be048c48690288eef45040918db6840f0c8c51e82a7263a2b5c19b824b0f7e))))) (q (q (q (ReplayFast.packedGroup 6 0xeb60ad83e517bd0dfe13e82bc86971ba40be8243116a22c445e87fd10a223b4461886b032e066c1bf837d2a52104c0af815900860eb474688270695302660495289a6f0984358860a90f309f447447ff83ca035a2adcd37040d114e0818ab9263a577434889ab158628f495f80790486156ca088543159e05fc0cd87ff10f210b42568452a82326acaee92bf0ab628f412180790d222b0c56e9259159e14fc21046a5806202322adca3d00f21a4456187a915ae12cc3df937f02ee05f40bf8aa9159e504429e86a50ab557860818420a8231a2c34786910f52306c22294b70732005c1a782e2a6270914514941111694ba6122815d26264ba2a85c6e7113a542a274d46309d24afaaefc64b1479577612f825d296d576e4f289a1134e05844c447118d4a1b72386c7110f0e1c32846c6e70e1d3e368468f8cabb31e6c3d1954c8ba71edc2e955d78d721d92aeac0fd0469255e4ab84b312a9574e45a88b311da238c38595d18f1a4b12ae7c3f90ef5573605382e0ab97088c29e508d85fe42324a6c24502fa25329c1c0e903064e0a8afc45922bd56b60bf9372ab531b0458f508da11a0ba47fe55a3849a035aacec73b075d56161f592a8ab0323b447193caaadf0facaa953cb8d764f2a9c1c42d0dde4e0aa4cc59702be1b04a4c8196aaa321441be554f8d760c7a9a7c54f269e15424d2c9a51345552e1f392789af30a9c14c8d78aa7b1edc9bf553980ca4dfa4d2c4ad1349546ea8d84b9095a2b02a97c13d1a2554ae285853caa372adc2578ab2a5431ea4ab1829500ba14f2821d51b20850c7e3da8591048a4a843c6831ea69f139ca3150439ff60a648215315a69e4c52a8dc2a705423dda7bdc2ab053e0a947bd4e47a8961b040af859710ca226e44d8506833b1ed435c819c9c33391c70c54f387a6219420954998a0e22643fd548787a654fa996c7bf04861644996944aa8ff05740ed547180ea49624cfc339133d51764ab84af12b930ae615870a8ed3056c1f787b50d7619f42ce81db101a1da2945c15b251528a63dd85da929b4c4c2ea49439452250c19d83371299250e5148941066a250a514c33f067a28a2a28c18d07314a2e1f8928aa83f37f4477844f040d4deeaa7937aa82b507ca0a89faa83f056c0ae8b0ea82b057c50949e5a82a27944f0541582b6057454e541395524fd4a2f8adca82305f43fe88ed03360aaca944c099812552a9fcc0650579296e0bf8a5aa7ef09f415d53f5aa36257a703c7bb151534de15582a51a6d27fe508926913fd37f66fe8d379c0e34dc8074fb59c923ffc76383691f69300e601807c840f081cad153cb8ec61e343854fbb80ae128a69bc36906e23eea416c82d0301156e55c824315ae1efc259958106ea4d040bb820f02fa05fc5548acf28c6156c2a08d368ab7134456b85db1162229c45a88ed07a62ae43d1879b0f522b742a895ad0c961c44273877d0f3a2b4c56f878d0ebe156a9c1d383091d4e7619e893ca73706d4aa883cca66705f41ba4b23aaa60dd4a2f83d702ee399c591824d288d4c3e1268dc6a4b305fc7d8925903354bae0af8aa2a55716541f692789e7f00740d78f3e9f6305fc7d84de19bc20aac1538d64a4f705f49014de19ff60a946f0525d8f461e6c1e983e90efa16c449f523387c654fa8b7c7bb1c7540a69808d8c9f6310b4373852c9ccf26dc5968a0107d2554a71dc24528ed381e6fe8ecc91df381c7d848d18b4615ca441c2bd04fa0e84161477787ca54fa202d2a9270a507a117d535045d0c8e3bb9557066e2a4a0cfc335135d05ceaad8234827f12cca9f41038bfe040c20280ef0d220c6c8148323027e0bf417482ff02e60a5c30685f9033e0adc158940f296e23444778e3b1d663a2c4418c9091df021403285ff0bf61ebc3d187ad0242028c6a086e1036a08d40bb814b2a7a0f32468c5f9080a1a442ff832302e6040c09f82fb05fe0ba417e9029033e503c15882b711a238ec7598e7f1d16112cae58ea091a30ac4a5b8691010a020c07785ff0bf61ebc3d187ad0242028c6a092750dc206d411a941102960f341d095832ae21ca4ab7419f8d2203fc14b860d0c3a0af4137827f064e45bc81a9093033e00a483c8845808a234464844058bfe05cc8149233020617ec2fc8693064604fc17e82e905fe0becabe84051cfe391c16f83b71cce187c75b83672b11101615b8085010603c42ff85fb0bf21ebc3d1879b02460484602884520ea424c22590790c3e55ec47784472b221de437092911b8e06d420252338bfe0c8c09f82fd05d20bfc08181730bf617e430e82bd2afa067c602812d2ac648ca0cfc5f91b16424c227819f20f2558c84650298bfe0c8c09f82e905fe05cc814927b0f3617fc0818323027e0ba417f82fb02e617ec2fc87af0d26562c078958504a2130c2f58085025e3014477925d20e940a62ff8323027e0ba417f8173205249ee30e82bb064e41c2814c5ff02060c8c09f81732b0a55f417e82e905fe39d42fd84b91089353e0a2818e908b048c602908c833b165c3b4413f8bfe040c0b9884500ca02144d5813f048606741cd8aa3155205f46a7819b0ffa2194a248adf2af634f26a7c6d127ea2b7c5c2c7b926e50dd63df937e833b2ae409f8add06ea12e40ce48f18486056c1f28b8503310dd62ff884500ca26ac09f8add064623c40cecad70742) (ReplayFast.packedGroup 6 0x4afc19d82430f7a2a1ca38864501c653ca2c1c52d00da1a4403895bf0b061c1cac6833d04861ef44bc95e1293a14fc92e897d08263ec43b1c8a310d11c1e19e89808a5b1a3c348807102061e8c41587072bba14b45ad8b81257e2d3c210853f16e6110433e84ad085a46442ee91990b3a161451284ed16f514b6081807110561c1c12180ef0d2257842968b5d16a214fc5ba925900ca4c6c34b452d8a7e0fac12192a910c6238c43288ed113e1ef43b18c090dce05fc296870f089e4dca604c3eb04864aa443188e310ca23b43de867d27962c4a3b1c8ed0cfa4f2c582470790561a4403895bf067a1ef41218979130e56141f5886510c6227c42688ed11c625d47d8897d0a7e25ec35c95e70f1a1d8c17f87072b1d2c8e0bf86e7185520ae036807116fa2dfc3da83eb0486104c432886311c6519447687b527962c6a071c89f0d222d645be868b0d1e1ea45a58fb116e2038c596891b16350d2e17f82fd1c2501b6036869100e226f44df84b3246626d2036c69100e201b4a1d9233163d01b6038810328d20d2c14b882b00da12e434884af167501b6aee80ef0d220c6c3d6868100da1a5495f406d81fe30242e8806c90570d2c08184530ba21a2c34786910f525042324c17f2a6d0d2e348807106961744acf434b848a3dda036c06d1cce4fd4591406d848a28a445a88ed0f761704374926928be38eca94870b00da3a34324882b2ade0d2c3e94c0998122c9a7bbc0712b62040c22985d10d220e9c7bb92df2ae2098cabb54718d9e1542a34c5d10d2201c44bb92332b1d30261228a29116a23b43dd817d28ee3024a2f536d85de3e1a94dd46b28d113b62d484ec9eef01c418182fb1f99246e0be86e9253513a62c784e88b070cf4489435187ca160a104c17f06e901c60388a930412040c4d595e115723ddc1a8891b0d1a1a2430586cd154612e43df82430bb622f4435944b2a7e51c456f4f7786a22b0c1218ab90d021efc9b68541159d35d66ba82a51eed552e31b9562a6db12cc216936d0bb55036317865ca6db50349b64957897e255a0bac1752a5154e67da8207089a23baa7bc23d07ca104aa1bc25d05714a762c6954a841326ac56e929d2a72574c3cd853f0b5e093c2f58071159e2ae455194f70f7a257c2618ac3041250daae9d29d2a7201c408194f712be1e6c56587a315464b1456f85b126921de426186dd2a9f180c3038692a58b090c3de94490b2e0f9c47488630f1a238c9625539a53a553ca9c55c382b60f94245554f93d61ef4aa78aa28bef05fc37382430f7a0fb4954937310ca227c47685f6aa9f0eb40bf880c891708e4245841295372a6c22c8a9eaa7327ac56587bd0b322a8ca86c24307ca0eb4209820f10d2202c95654f982ba090c1f6859b2552122e43288690ffa202c2455437a8c234347d8480d8a7e2b3a0ebc1d7101a4b1294ec9ab15ba2b5c9e69437253951c61e98644a86f040c3d1879b123650dc2d988030efe0f4cab98159158550de565858b24f20f4ca7c877b036250daa09c4f124114f364f58aa326cb0f94988c59324f14a7656b8adf1546356e1f3954e9a534a743ee491d845604c248cc22b025d23a6a2586bb2a19116e3da823f08b5230e45e888590d6512a41fc3db2a7d209e988931e90071e8c3cd85b30d9e1de23cec03702d91bbe12e8261072519163d1879b0ef5116e1f8845a89d308e498f88b511661ff4944848bab86065a22dc5950d76574c98f44538c5e19620c1c02924ca2f0a0acc68d1ab501c6081831b08a60a5c48d92bf09d203fc1a0883f1082209403881590a822b3c4d58ab903060d462a28ad68307090c3488ac30f7e12cc2ed88b5113e23a49b28aa882b3246c95f86950d222b0c3408add02b22b5c55c95e315be1ed429f8acf135610b4256891d12323ec4a8588a10c92191444288bf08b6122a0acc9ab15ba056456782450d222b0c2578d2882b3091456e87bb0d222b0c345868f06361ea43ce40e38cb2230a038c453052e0c6c27480ff068220fc081891b257e1a44561868f0d021ea49e68827159e504c22089ab15962ae4216825101de247448c817f04860d4455486ef0306228445288851006066c6c6806500e2056409880e30956123a1a8cacb04fa0e6ca9c839315460d440af92391e39504e2a48827959603bc34887a9104e26ac554817d0a8626ac5618ad70f7e4ba44f584af26fe4fd603288d4a79b15344d58add08a6040c345868f0d221ea432c88c315524fd412193cca7eb1ef456e53cd8dd205f45658c2b15451e7655c8659118612cc554947728be1ba45e6879c89d3040caf089ab09d22b5c9e6854515b94f362748ad712be1a44561853f159e2ae43c4c24128e113a64af82410d222b0c34093f509d21504567817f1572037c2168789091e14b44408787279913a634893f512be090456e84e9159e34a60bf8a29116a23b43fe8aa32aa6065c1b78d2889d31a4456193f512be037c340824115ba28a44588881091e10ac48d84e9157201d4a0955e993d60fb456f55e78f6a1ae438544ed89da41ea916d22d1b195796461854cabc75274a99418383065522a85d50b1f610eb612183ac9857057c35f8c2aaa7309f41cd82b891d303bc34587a904fa0e6ca5b839711d20e4c0bb834f1a8254e409454118a9e230e13e837f031a503c1cc8d3728c5209e13e839b0fd5)) (q (ReplayFast.packedGroup 6 0x4fe41b84e72ae2139c03688371f62272422b93c7137a273c4da89cb137254ecaa78c2b137e513c09f83e713a126e67d887a304561bb49cd83d307aa0c5c61889b888af139c036883713923ec404280650f462894934873f278e115c978824d02ee53cc11587af0f5a47ec0fd85af27d5115e58f8b4f15e62d6c5c084ad289621a444393ad25a2115c5bd85a50ae52896273806d106e27241268b392a762892a27c7a30f360fec3bf877b0b661b7259cc4e700da20dc7d880650f4605dc111822b0dda12acabc944f16364e6c1e983d5062e30c459c557986ea2df2ab8d269185652d239fc7a30f3616c439f553b849a3ec43d793c71b8d4bc69348251144b021418a8319144a4bc2a89c2d3015d53ce1e99536a5e31ebc3d693e72ade4bc24e4c9c9106e49a461594b509cd4bee0dc957898630b4ca894a259f621ea418a866f05a60edc5128c30a4d3094407884c3025d289615883a11403482c1cc49c980da20dc7d884e700ca1ea451289c9140249a44e5898f0b26564a934c7bd0f461e6c934956310ca1ff40cc94152b4a554c93c857716ea1de43678159039223c4ab84a018f5201b42738837144a27243d1879b07a61dec3bf8a01136a0f944c74a018aee1ef4500953b163528062bb806525f622d43fe81990a3250524e4c9c9140253cc4e54a0180ca54dc0bb817d14020c5418c8401076e566aad2cb1b11e22882acdc39505620e62ab7c0a927cd2896273806516fa273c5128b1f0f7e23c29cdc4ab273654fc4e5539b80ca1ebc3d68127046a05dca9b4c3198621a4c31c82ba906f139c03680c3010655bc9cd82232aee20dc3d48395033a0aea41bc4e700da030c9cd957704461ea41588836aaef09840a786e0a73701b427380c30242046c091939b061e55bc06580850f5e1e8c3d6879b046a566cabb85eb074206341c1854d07a216b4200557789ce021403680c32ade1ebc08d87ad024208d4abb959b85960aec90593f4aaef1ebc273811b0f5a048411a95738a9e06341d0539b86264e6c12f86e0aadf52b427355638f7a104a9cdc7af0f461eb4189939b27cd54eeae18a20a9e7263c95589d086f705f41bd54778c6e1122950d43b07020af27ded011165f3b3c1b48fbc965b4f2495093e694032cbc50092ab165951c6353835893932724604546981e2128a78bc3671e2d212e3de884aa8771e8c18783cd27cd039631380e4a82700a493354118f7a566a9fac05d033928762c9857914394f9e33782e4a79747d415e53c38c36114a992c61d08a54c4612680cb02514a8600e835a888318dc220508b843654ea615c5f91855362e00d8017001e0a0c905806289cf01b43cd84e704a2362c9bb908a9b17139c261806d1b1617ec337931b062949a611e8243131d139e03687a90a9e154493480c326221a24078932525422474251853d09ce11b2950d32526221a342a8854f0a16518c1d092a105714c96988868d00da49a406180c90aa2153c24b9591087e14bc2969317057a0b0c12e819d00420e0428f8154a62349a46c592df8bf64c6a934c5510a9e01b43d4812d062a19bc6c580f1092e04a410d952aa4bb0b4c2004b2582fe05f459251f3831247ca502c3d507ca0f9c502491d8436247292cc31506320fd4172524b82fe0eb27d8c25f0629362e3498c311b153dde3de8b4e9ccf0f94a7b81dda7a6077271dc62f1b1718e415e4c318f5e1e8c3d6879b2436114c615c5fb0d25302659083ed13f52dd636b8d3c83a708f41f294f727a6074a513ca2713f60f6457e4a2787ca0f5450149c987ca0f9c513419d8f5e1e8c3d6879b033926de336846a923f03c426249198142027c11a41738f5e1eb4193832902e524563d787ad01c6573492543b9829e0ee41aa405b80b611123ffc0a10ffd200e33782e08ed3569417482ff212641e42278d8a8e0f04a40778322833f02a411a419da5b20a52036c07100da06740cf45d786b60e622c1c60909f114b610c93e6833b01c419a858300da01c408187af0f461eb43cd87a915e6247c38389ef033a1ef4121852d2b164d242d884c30efe34f45748ae707a6104c432889f1f622bb429f86dd0c06181c90f452d923e1e8c3cd852d15d6200c2d981590efe2ba41e995728a5b090c126858b0bae49e445a83d70ffa2b949dd81b10cde14b20cec06d0e0e27bc579858300e21e6c57a867d049a090c1f5958510ca21a4431889f1172238c0ce8aeb0ed2562c2d7853f15ce17ac57684c31f622ba23b4c7b50b224c7a383c06d15e601c43b48af50e0e08e43de83e92622562ca9995890d6a14fc0ad8c3115d920ae03292288e0f01b457980710e0e2baa3b4c06d15e601c405e876915c11bb610d89188d03164493c458380e201b4a9a41d78e7216240d181d68a5b1ebc3d682e1014603ac11a812902ee4f0a276c5932649038e33782de80db01c408187a30f361a04348806d01c624544e789bf13964afc2e3833b0f7a267427695e3138620ac4db86e90a5a263c2d88c510efe15344dc83d3282626d437689c88a5b1ef41f4823d08262194476870b0d7e26d2276c9bd122a4afc34889bf0d1e1e8c4e884210a7e2714220867d095a46442ee91990b3a16144c784ed1391038e29685832bba038caf195e09057114c345868f0d221ea4af247078f7a0fa40ae85990915038e2c195dd0a5a01b4038810316fa) (q (ReplayFast.packedGroup 6 0x47be0a591ee858f092c1634e3f9c3238fa9cbc66f272d4e4e3e195d291a31d1446846f98cde4e4a279c6f909e5313e0148c4e9967185c65947eb8e021faa7a0c63f1e81519e3369466a8730fe4a1c406989fa01a222ec02508b9588e01881232c4558a65a585771779306e31c8c1aac4f125c81a5625853a405ab11d34901ad57ce12885eaa403004c00c808c9c7f4804af98e3f05e63972b10c62f2c3f187432e561d806a55eab0dc12306310ab6156883110c958663368466a12740348498eb2ac17410cb05401b802a006c046561780ae40d2b0aca6b066e2b9a5acc4b9095a2d62b09d0eb08964322b08c19b26034c04207560f8b0e164c5b15593ab262822b06c33715d5582e7d090df053a40726e5cdcb2382462c2278ddcabf70944261929ea09703bc0944f7babf63dec154829b209535be19b8af09aab35546b756098a16109a9cbc639272d581e309844f008a4992af9d20105ea38fa828cd9f05523ea2690cd2105f20c2c6ab4d7b9af64144806829b1be935eeaf98d6b053a35eaaf9c2a92be5581631b84970d25580e077812aac0301e40cd55ffaa7e28eaafec64b16d518ae121862aabf735dc6b3829d1bdd57e6716829b1c71347e68f829d1a6557de71682a31c2d3dee80382a31ef135e68008ecb0a06402a6aacf7b1af23552afacff105463dd2af9cf7d05464032af8c61921e957be30991e2abdb18e414855d18c52545614e8b88a52f0a6cae84d9d8d361b226b7d2971b3a35bc6ac5297aa2a4a5c7b7551585520a6c810502f802654526b7c2a9053a35ba7b9c6990d9135ce7b98dc31abe0a746b94f73a05e3f641518f72a05f0a6c154902e9aff367c6ac82f51afd57ae87082f520bd4de62c9823f26f1579653183d913b9578e29e8548abc3247429681311b8e016a495c92b126312e449855dd8d1249fca3455d38b5a17aa690cd2105ea3472849c2f32125223e69a888f1ad557460219264aaf30c9c401526580524994135426184c255e2adfc61704d555a6ab482ff1d420bf4ab450599f420c2c72a42f785ee4162831cfa720c60bd487850659c3201c282dcf9d05ea416a17bc2f720ca0bc47d45059a0b2430c17a8f9aab2712b4506552b8aa254ac2a74c318f7a30c420b4a03ab2627ac1eb8a029317090c11e898aab4b04ec99343b590ae0ed299dd33b24ed202644f8808a67b092c3df933cab270fa41ec8aaeaae30b3c061831489d71544275854eaa870b340d883f5079d550616683f7062554363d181b508ae0f4244dc89b289153ee336849308cd1eb63d787ad0cde0b94ab780a70469480e901943b841e0ec29b2c5a70ef113b612484ec98931aec618944a89db02e42764c31a9f61c3244dd4fb2b0d1dfe2ce95c28e7f013413d413f8e7e01b461885570efe04fc4e78b39113650ec6244d5b80ea06624bfc45f29e9226e09f89cf0efe2ce44c092a11ab631223bfc06d18621cfc09f897f07f61dfc4c0824f286616c4100956f06211dfe618897f027e273c03683fb0f3625a459c87bd0f461dfc12285770b664c7c4bd88b50d7e057c44d497f827e01b4618896916721ef44e789870d764d944c0897f07a60fd44b8944b11d21cec43186e711c625f43b2853f0b2e25ea4bfc13f18622ce44e7873f26ca26044b489870d761ef4952897f28960f9c474873910c61b9c471897d0eca14fc2c0897aa6cb25a4ad289ce986304fc4e78b3926ca31243de833913de23c40838c30a4931ed49245365827e273c59c87bd12d224fc9b2950d12f54d9609f8b39139e1ef44b4924b12fa4d9429f8980aa1b1664a864ae395c625b20ebc3f103ad399e0ad8e66aa774a24431944aa88b0b0c1c382bc83bb08e40ad83f10b3a0774a254d81aa9e30ac36e4a258d761ed4123944929f65182489d5d12b0d1cfe489813f00da28944c0873f027e273c6c089131302312459c943ba5421ed4a9d88e90a7e1b9c5bd4d81827e244c4c089cf12d22ce43de898711d24b143738d8112f54f261b58f5a9c770af471d930a944b04fc4e78b39144a31240588c318f7a30c29c0c0a3062523ae4759586a5430ce457a51f386722baa512c13f167202c44b489cf0f7a28926c0c53f12f928964998a24945309245144b2d8b1e3602489d571027e273c48980b12701244e9928913059604fc4e7957100da1ea4aa180cd018a25a4ad283fb254206248f9920b072a2cb418952a1a64a0b0c15d80550339244e09f89cf2ae202c49c0806d2b2604fc4e79571264a0e843d189692b4a0fec3cd891307aa550493c491387f6031406687af0f461eb43cd891312e206c4a22943b25424f243bf81ef24a156966ad8986ab2755c409f89cf01624e04aa14c31867230c44f75543827e02c4ab889cf048a1eec4b48a25944a24fc434815b075a0f944059542aaf3115c010530b8f5e1eb49fa930b052955c609f8b38aa8b051c3ce553b86722bac9628af4a9e753a43ce54e58b461de2a27c6e9109540c60269030a73700c40445381a3f626e2978c2190bd54b462dd85ea95c70ce4571520f8472056caa251fb8f7601d425f93810426483a618c15b075a083c0e94b7b986225f24c0cb7b130130c619c8aec96f70ce45784b39930a0ce45794a2592d253dc49f49cf927a0ce44d749c9801e53924dcc33915cd20de100851b03f5139e042957a88af1ebc3d6814b231d) (ReplayFast.packedGroup 6 0x8845d685cb0b9e012447f8cc2809308845d680490c3252ec683404997b208845d688c7195a217c47294bb1a0e5a54b4b802d04d2207c46e88210fea20644468833012e106412a85c90b7e173cac083710faa107ca6281670d9252e4026804b0092327c11c81c30fb6204410b88b110b2214c924946f264e323c967883b257633bc63084e1076e10c459a42218442330c119c5cb0b9e119c23485fb248108861108d070c322f6411982a518f108ce04b841b171a00b4b4b825504d220643e4958110bd08860328bd90466172411085cf025221c46618475098e337a5c6c5cd0b9e010c0228b8c984318646108f72ad2f340c17f8c78ab0304f409d95808b6b16d41538c78ad2b1a6c34c9581991e20ec67748358f724aa4432958110c517be09e85030d32138a2f6d6950bde17b441a82c8ad2b09a492f88190be220cc164515d8c260aa45e193a922b9497e92f8268a40726744ee815b14a923ae1a286e90e7623ac427885724054f767a080fb2cc54b2e0d9824f0b4a07fa36ad43903624b2c0ff803727b91b3636a86cd0c1559fe206868f0f614c1e12680cb040106ee0dd9306acfb00c4b3f4435886a59f2b49c51d0aa15a4630d8658a70b1d949c29562ad1f4e1420a568d802a17fc212568b8982182c23185728f27192c3c944358a3a10d2b44c4010b7a5252b43c1bd0ea20f32b3ed4d508694dae2fe8420a60f06dc010529f849a4a7a5ebc2250ae92ec60de936a8e93208cadf44c18e921d34305443597ae130421a9307176213045eb847f19f92f5e5eb847d08fe4c5c5f054dd8c3213fc3af836d1ee52f5e5d8931717ae12046805307a6362f723c9c0790f2548c607884a699a300ec2134ccb815611b23c9c793041a08543c59230996303c496144c197621302650c03527451306260843508fa1204212803917ad320601c80a501a131f6b428c2c898310d4b3e8bb11a0213046408c7d112e208c9378c0b2d0a30da640c4fd0a0a109c01d8c0a98fb10d4b3e968319ea142c213803908fe2f825d8c4351181222607f80888983109498d94b508422e1c0278ba0886b59f42fc861d086a13046858c370896114465a8bb529b200d402b8cf527ca13f428f96831816023444b802f06e20a5c66544c1898218742fe888919e6010423e957b19f92226285842327ca004c5d884f7089a14bc65844c188a2112c2fc8c7d09822224285848117a92e862858ba69113108c9f2800f174253845d344c18c1a01042118889098131f6306803926fa130463e8889aaf6222263ed37d0a1600e4abd847d19d9222627e86992d06225c446882311c211f4444851f180122260178cd0898355ec23e8c2c886b59f426084350b8a17045a18b4b0a7e4df221ac435186e12045e244358bfa222463e8423002600ec01a8041177e2e1c5ea837109ee313c40c87cb086a14bc5e74c7d97c211f428b8bd6911322242408c809117127402d44c18c3a13045ee861d0902342a260c61d1866342c2fd967d0982070423e847319fa331ca6e81f503f233cc6038ca10eba2402260c0390c3a30cc685967d0b8e170463e82ff2d0e034407f84c11116208c46f8c0708fa4c1c67e5687814a11cc66348898b8e17045dd810b111155160f99544ad0b0dc462756838b86171434c84dc99a30dc466888ba8c8f191c91e56818242371a983c1f5260d59fe0528020acfb345c240847d17c65594682567b813e029441744358b8e171421a56798a824a9ab3bc4fd084559d62e185c5027a137a444c4c1111220721a4c69f069159ce00c828306a959c6012807ca4cf00a406b80d105ce03fc933566f8f96232c64853558eba185433f4d2984964d5209bc139026e04ec694566d81c62e5c417566b8d961b440ac566988161bdc3d84081815a0202b31c0612cc5599e37a8732aa13004ca8451e9a3d20a52b32c84903f9399671583671cc926c64a280751325258e4d8807312c5598e31f8444926f01e403b893695772af454c86bb1575509e1df94268d471a8c19756618d560d5aa5cc619297156a635c95a8acbf0c3c06a46ada1da435423d8e588d531ab435487b0acbb0dc4689565b81e60cc2351c0f305c51a8635186a10f61596615992e6acaf1d1c1e843afa87e0eba190c0e906411bce37986f10c15595620b821310ca1ff4a145399899e4ff208bc2472732045aa14c2412851594e3a28fe98f821de270ecdfb06d238727c1cfe91f05594629c805f088d593e5218339129547ce8f9897aac9b18ec3d8564ba4361962b24d6450cc126e64dc8974888309cc19986910881591ea53802125fa0154199502b853240aa90ed21d1609251e4a38a6ea46f091c20a4163805e09ac91b8162a673091c99c810eac8b0ae431a8658ac870cf45655641ab1a2ae2b1fc985067a2b7257dcafb153a0f545564afb87c60f5c57d563dac7a2a641f38abcac7b0f8c1f58b06ac4b180c02d4947928e2922045c08b00a2015c2534a67a16658947cc494794ce29b45128946ac7700ec21146e587ce1ee4372944aac7319c4233543b90ca2184428885728760df2b1bc5b30f0158d65e38312a677092c99d54f58c661972132d4f504c958ce159949aac630a94659562f808a183c1558627089e32a2b16c62f18cd58ae0e681d11ded574e7d38fa108963e725bfcb7716fe16245104d6f9ade2a1a480c6191201)))) (q (q (ReplayFast.packedGroup 6 0x57e62d780d0abef131426795d581e212a2ac0c7b9022d54ee1f6953b284151ee5d885b88ecb1ce43dc8764845308a43d853a18dee0e4a7dbc255005a025c9d04c9f84aa185c333947b04d927c67db89f08e7f18b439f4a679a9e299a2acc5490ab214f2647cc9f191d240e0be89032841545eafb82a92bf1544e8058365224539967328eb0a9eb428487783671f4930be05c8c2ea947088c10d81fea94303ec3c1543fa87e49caa28d37d2c7607f29eecf6322420da48f04c11a40a4ffa502d3dd066127c64f88a0518214f8e13993ff0ca50ebe39d83aea7af3f7c5354ebd9e723f6c1b8918086c70d8c1b68c8e86c74f5c76883631d794f5e1b0836f1f7d4f569558a12a6131aa427c4a6187ea4c2231dc63b0e02535a4eac1b92a25201e4ea880714c14ec653083df14dd283e2bc85930b16283a9b3c3f707ea0ef49b385b8a753340c1ce4f0d8ce60efc1724e39a8a611aa70bce1705323c3270bce39054e385a9c1c5910b1629f29c0c61d29e94dae02b92d6a65312cc58d52bba5760c8a993c9192ba94aee98e806d12a948e64a7833f145543de87b8968a45b0cfc4c3498fa82a263c0b089b4a21f443c4ce518fa782093411a812f0182482a88ad3ff136e4452609c5fb1825447653984b7150d446e49f833913dd4456910832ea21f0cfc49e510b8d961b443055105963612f44b451039f8e0bfc8a0510184a204ba87bc33f14a941a6545833f130940ae4bd833f14f53f2e9ff92209f6f0fb44f84f3b85c20b7478ac67307993c462b183cc800f0bbc00342c997ea4ea45dd4007863a19a4746800705913c3e78782a7053240f2787cff105423dd2786c2a11c593c2e19b833f12c1369607880eb08d5353e6a78f7105423f2a6a7c2a72055341e8c480d693234e0418c495581de0cca272c4e508450c361e9830d05f60c02186c30d1f520c1c72e494192aa26444a080791269264603b807513212556518895500e6268a681c70128a1330e85383651e0d328e16a874f07a1159e2b394c88097009402545638ce2158c2364bcb8922598a362c081258211a2292c6030bfa196215ac055056a0232006c4830d8a0034292963a801b120c00686c51e2a368c7894525a4de149430e911e8d8b003423d84830d8a328c42485171e251b163078483001a1b14240844f10923c447898ebd06160aa45c7966f01fe310424394a28d8b0034240847b09061b145e58069222a538c7884bcb9e1a538c88346c5a21a538c7874069aa2e1244212800f00222f2c222400d890611ec240800d00d2004436284250a2e330c88a46c5801a145c00684830d8a147489146c5890601a423d910d015a41a420c800d0d8a353c30e8fb9223e09d4313881917a21a6468346c58906003427e80451f721b146834069801a142c7858069001a120c68140699b4a01a4022800d09fa120c28e851722461b147dc4069801a120c0348517220d01a603485fb084a003c241847b001a180422284910a2e4432785c00d0902120c28b91149b4b01a42fd800d0906145c6a7d4b51b4d01a60068517090601a40068d078a16446a034c00d09fa134409e8d070a3a01a2683c5170019340e28b911a99874434a8b91068d8b04f420e802b04aa0dc413a86c518be2062034c47b090644347dc9123223611b434c82750aa65282006c00d0083004c211400da6d6330c0328157090211ec24180b100d2340c6d18d0708425354211800d222601048854d0380d24dac661815708f6120c05880651a9e341c321842129aa108c006911a80d34dac661806502ae11ec24180b11a0e340c88d8d4f0c8601a2681ccc302ae120423d80b11b463694210861f008244642819112808317eca8b842300220104235911d220a121c2278d029b4b019488580698842535403484229a0f13dc2978d071a9e32b48878da38c3a23026a7d2a7223d341e683844f220e32b48814d078c1e13dc2948d07195a353c7dc4d078c1e3ecc68391029a9f441c683c2a92cde5322681c60f1f6e4414154966f188133be3e58c4099bf121c6204cc388f6120c6514cad8abe13e2651c42127ca108c2fd8da71b46004402092471b49327e1b3836d06e23c2a647cc8f06ca0dac8804c8f9e760d7c78c4c7984fa0cca630c1c3021d30be0d083e103b12f6616e80f52cd92eb62fd86070dbd2e3e1548ca2971b07fca6681fa93e328144f84b81868a43da467c8cf0d4117362e693b0966b1aac1ae46fb8df6182a105c18d0e02490c1cc827d074d046612681fe8227044c105811895ab05f440749cb939612bc4df4899851e2e3c14f8c148a0f4c7c2838899116524ee3dc81a30b124f52491c57908b217649eb855c87631e341d844ed897a13b247fc3691f5523ae2fc86030dbd0f7e1ef88ea833f0b74053819e91cb0a6c6c848c78f6a09c61388ad490e30e9c1cb434984864f8a0a0c1410691217e0a0932690b3195432b860a8b07353c11a415182a2160c9e0483b95ba19f45c0465b8c0217ec32d48118bf2111a3eac6010bf619623e6c40b030a463c2e5c6f7072916fe3de817f245a423213cc7cd04f116d6314864e898f1c949944431828a48e220fc243048e24ea110c68727050256b158dff039e393a026c259012a1f22024c049185d012e083962e809301244918cc30b92173c6818473098a337a024c221175a0124a5685b48093) (q (ReplayFast.packedGroup 6 0xc2c72042ad855a105ab78c4c10ae55baeb0d831508020efcb7556ef9d960da47dc56ed86d60db478356eb8f621de42048400add3387c7e481cd1d7d5b9e7118fe705f23e22b72c12f251e0554a48415183660542b71d4ad025949ae0c28154897f12fc80b43cba4d60f2ab70c39b27e1349e6939574adbf093496c4fafa7ca37ba5ebcc8f1f5e3b02045d23101151d365358a87129612cc9188a7288c7118c3a68bd7095113a60af87bf07ca13a20dcc2d703724e4419856c1ad820a941538df6adbb0edc91d529380ba016411a46b1844a4a4c8fc8689094d054e0a986b11dd95b6e01581cd24795b6628593e49a370da468d4a05983628147a0487d806621f2b6bcf4129d60e6c92156d5943e2ef2b69c0a904690a2611e8288ad9356cc55c56c19f5643cc1548da0acff11ac23486710ae159a6092927483bf0c9c9f3405f8242046c0ef82348093012402f52f380924bcab30c0492d911a8602486a08c6f012431b564b80925b02390c0490e41575e0249660a64f0124993530980924c228c7c049231d160e0248582a7d701249f55225809248920cfc049033d2cd60248b34aa2b0124b3f4431809210c23e6c0490f9937360248dcca88f0124b25491980922462354c0490d5147a602491e8a7d30124b34521b8092486a355c0490d554cd60249334a5b30124a235275809249d20a6c04902994a1602493e8a4a30124928523580924b62486c04912191c6e024871aa4470124942521f809248d247ac049243d21f60249222828b01240a247b180921ec211ac04904691bae3da95d68a5708f41f296a506a1077e02481df2445136e024805f0889070e02492c92d7a19d4056825f007249fc930950524423694a4a81bd049a21f4a2041398272070c0b3423389b61bac2954049846623d402454eda4f22a829fdc81b0f9e32425c4c02917112f4634c8bd0a4a70e6c2a74ce786f2339a6cec51709c9339e38283a2999f00741714cbd939e057c8f94bdf801e4fea54fc319062a0b54200416d806605b250ac6350cb927fe01694b891032a7c550857b154921fe30c83671b39173e4ff8a148b9300bca8a455d84862f7a119c2330b92173c262855c8f1f003ca76455d8aba11f423b8cbc8abb333c2388ce6891b108c210800f24a512160d18459090a21fc44088a7091a1e3c2ae411184820442a27c5911a8d4fe61218f6d289e05f4137864327f254da78bc5a32be52cbe59783711e2d5b4670983711c5d5b3e0088086ad9b140ca669180a5e700c49795421848a056c2ca942328415b2e3dc859d0172399a6e4c2430f7a3722b64c031273600840908918ad8f142c95356c58b22161458a5013a0263dbc17a90229e130dc47844bdf82fe2f7ab61d09d21c60d9c7d0541b9c36392c1b38e5e985f3564a0d8d8e847708ec2ce8c2eab0f1b9cac34fe59e0e3bcc1b38eba8dbf186c36f405f80be3f92940c0b925015b069f481fcad7f4f040fe56bd815a19d41704fdd83620fe408c4faf9fba0da47d756bb81f20082b5cc213033510163dc867d07d6101294ac4a52cc5145694185fb08524a543a680a50072498406992930b52046428a907aad6f04f427156ad8e8a1deab2dd283176159363d4879b0e65099612a82648223037c0bf8075113a0442814c15f02fe40a4207562d87f6080ab0cc03b0a1d1a8631a825d0c361c7c91a86a10ce6182a31bc6372c990ec6432886110a2215c1d851ffac5a47fa362d2210d8a5864b2d4e1d9c3a38c2832c327062a4192b16c2fd05fe3ada47fc8ff1f2d584601792f98d364be279ecf3d1ad1583e0b78400a6cb090cb084229844e08a2989c7bb2625492e23e96ac86c70f4c1b1493b87da24ea472c29911c937b63a293649a43186cb1649158f7a492a0b9c173122922666f68898883f1474a6a424b8496107a5fec0a31a4110d621a8bfc99bb10d466e4c27886a309a5e9c43517a5339621a8ce4997710d465d4cd9886a3362675c43519d54bf6b4692fcabbb57749184e678486399a48ac66f122923a63dc88e883070aa40c1528b84724a2a631c25918c5581e2cc960ea6170aa4b0352498472492231cc63926150d4611e8350ad6b1ef4a9455eb84be50c6af58fa0a74303c4417533b897a4cea5c0c3d5170117661cd93a08493037412484bd286217623dbc7b70bb50eae84e83ab20bd5ace8e48ff905ea4222b58d65707f95abe0d084ecad5b11dc2418e8eaa2f037c08b4d1faa2e347c68e56ab8a8a0e9aa12c79b28495aa639882b8ad4f17fc213536da6da3f6ab52d28910c6103a3bec7450ef95a8e120807303290ec61d8837cad4303c4205818d0e02566c6e39577014204bab4fc7bf067e045aaa4c24f0b5e07f244ec42d1102227424787912a915a767e594b6ad371a444db56998a5e09cab4bc3cd07925a563398c049a1b423468694968e431c5439087b090530bbc414566fa3aa3a9423d91aaac9f471434f9118a5f30d9ca5c4095812a4be2785cf0b2c9d275e53c89d7255629f2b36c933081d58ae126883690ab2154a41533b8b16351a80bc7bf267534861879426917f239480b488f9a42223a1cbc6f7072d1cde3db931e8e6b1cdc39a88be8e171ba43854c658c2231944664ef1849a032c8254eb99d723b8c1b38ef0a0af415c7cc82f5216955461f391e48fd303bc63c41118fd2044242dd55110b5) (ReplayFast.packedGroup 6 0xaf47ec906505ce01b4b46868b064e1e8c13f828101de0ad4974812528ae4e741ff84070796031c0608260a73b442caec52e981de04c43969409046e4ba27ecc2c3057a09f4077840d056a0b9c7ec93df080e0ff41d0936d8e8e3e1a1a5c34b1bf60c1476747238e2e1c8c3d8529597fa4a527b6cf6d164d0cf6173963f067a4e7294ac40d1f0d456e00e818e92db3e441768e2c867b0ad41e9833d12d941d6b46840d05c6062c7f3c3bd04693f6615e827d0586103415a93371fa32ff41d08f878e3a1cbc3d847538d5e1d4a788d2430a9d370e11192fb033d02be3709491015d36ee19a89ee8f2b1e540b34d5f9abe370c6dd8dbe9abf357c8ad844d22d9357e6af8dbb889611446dd4d5f889e455a320c641250d1e76a47947c86a7028cb4b82dc860709bc1478235241647a2180c7c10ef50bae2f39250856b0b9c180936d05de0c0417582e701de0ad4ad142fb85264f049058234856b0c0415a82eb01de4db405182fb081a0b9c1a98303262e048c6af81252d1a3f642278fd100721e72181c35306020ad417580ef26da028c17d840d2d1a0b9c1818f112c663f32788c1231ad60494806844f00723f9c3cec0d704e601849e2435386024c5c18082b5024a048c17580ef01fe4db405182fb081a5a3417383531abe3f6c7ec82ab14d609fc93a9715004e58bc7e88273278a122601c80d686a70c0415a812505d64db417395b106a6122420680ef04fe49d413e832701465a3406b93c1278a08d40ff8273158212a478892c886a70c0417595b104fe0d4c244c0c72cd10d4e9b6830105d6103415a812501de49d4051968d05ce035c03d93c102310ad6180936d01460b9c1a98031056a034a1e6c0192c8d0ad617582b527fe0d4c3ce830126da028c17d82e701de4dec19981030d1e585c83a865d2b620f34b868fd8879b0bec17382b505d603bc19981030d1e0c049b680a326f60d4c83a93ff0f460f34b0b879d06065c4c7f384891fe50ad6180835300aa4e6c1808353024200c47c382b506a601549b682eb064a0c04018879d01460bec206968d05ce56341818fd908964a547e8558d80aa00c4206900d08963f9c94ad3e32cc64a4493084a49f0f0d4c7c382fb2b620ac47e04f8785f60c0cad882b11f990d4e3ce929506a60bec17396412a8e0af415c958d0606357c2268fd10c3a3e1aac6c2fb1ad6113430e8f871fcd1e7617d8fd506063ff21a9c2eb252a0c0417380ef0a5a50241998353020601b43ce97152b1a5aa4a06558d9aaa0af4901529586024c5c94a82fb2e0a563294ac2eb06020bec17394092e2e5c64b8e83031abe3f542268fd124c24a52b8ec6351ad63ff4226861d1fce00e421386592e371504139571985f656c415996691f815c5e9b682eb064a04c411b94090e5a0bec9749705ae220c0cb828fd8ae2335ac7fe845120194ba613795b1169659a44de8a0904fa1efc59384131eda05f44328b4f25d2214459f94830a822d0ab84c2251a6f08740ff41ef8f421e5c39941e583de079411a43cd8cea11bcb8885690cea4b24b888d3707994db617d970926d94cc6077840d018e06c4a1c92d926624a4c0c58ac0ae2b0bec76783031d810d4eb46937b06661e8c08183cd06a64afab89c33b14e55c4605186752592596c23756fba31252aa180c2fb06015b362278844acd30fa450450758f465a34018812101064bec13083cc85f75bec17f82fb05fa39fc17582e720ea5c4407795a38666040c98d5075ae220bfc17d82e920ea0bac192917d0c260a9c17e8e7f01461034b4682e72d9a00e4ad1812501ae070498d937d293e17ec27e8d4103624a4cb3480211e723af409a8d12ab4700e4ad18130ad9b0c9c192917d0c260a9c051840d2d1a00c402a9647024204d493a814d1e7245d406b81c127822e340ff8ebd2d9a344ab88c2ff05f60ba483a82fd1cfe0b9c177565d831e08d24b6cf6d12d944ae09e965c9e3744ac1b88f1a8de7103419386350de54ca699491708de719643799222ab5714fc26754ff8072034a7c3c63329fd0bbe01c950485d756ac173830105de0bac18196fd1f250bbead5830105ce3f6c17796fd1f0d5c3e9288088ae1b112c7e8570b852a47a40d8944cae130bac1818f92ae0f009c64457059faa11446af57038bf20a52b7dc2fd05fe0becb7d55abab560bfc17482fb05ce5bf483a570186e23082b7fc38129d532a6021862919515bf696f8c04adf74c5c73f56f980625412661d23505291d863ad8761218923fe66188fe9f7701447dd545da8ba38bc3078e2ca8bb184c30b8eb2a60b09340d881fc85b70d3416d8020a3fb3eac8fe90f48d0f1a1c98244b7896e5172b7bcf9f1f4a11e470d56f5a1da435c23c8e5ca0b355a482c90e0a8b338aca2c8fa4ade702ac11a4d15837615c2183cfa11caa0c1c85e47f19a2a1fc2abbc0a92aed2b060a5818e896712cc3a64ab38ec21d7c8e84957862a0ef418c44b792ae12dc559495792ae12d45604cc386e2330a82dd05b219941867d2906105ea43b2a35d29b28d512de25b8ab6adcf45140e68e6e8cc718640178662a8d751ac85a56d1a92a2e5aa18c14b04693e36b10833295d33e34a1844b39ade0cdcb0a84b315d13d267a483711fd94ca61b88f30a5f35b4475b50798d560d62745cb0526522c22720c02d25f10bceb738e411d160bcc83c4e4185ea))) (q (ReplayFast.packedGroup 6 0x484b1187c327262464af9854d0a6e0f2a7e8c1c32a693f0e45792509d073a0c7d6c2e703860bb416582bb05d209bc147811b024200c46e18c0501463eb27c2c235029641e2741c2ed0236048c0418031056a0b9ca6583a1080e5a348c74335838656ba182c7512b710bfe15a83d3066a0c12174c2ff20e20ba47e642ff85fe3e126abc1ed1f85316601880cf25e530e648c80d697bf005c8ad4b7f846a0e2e1c587b083af056c0eb4a1f877e0b7a4c7c21f046204a23b4d415131e270a37eca1f16fd15f60248446860b2bc44f78aef0afa2bca146d29305190bb6182840b038654d43b4812d2afa555c15a82e7057a0b0c1cd8381071256240368bdf05da30e437e83fd0e8e1ec43e187731fa2154261cc2e700da0ad41ff83bf0f62179462c4bdf8386555c15e95350ed204b425582b507a6598c93495bc860b070ca9a87692afa555c15a82e7057a0b0c13794eb051e0bb41828d5718721d1c1db958907421f0491a8295002e2f7c4018723283d355e0e195350ed20b9caab82bd2afa53ac176830527b9243612681fc8ed33a0c0e1957d2a6a555c15a82e72b1200e4ab082bd0586355c1c08285288a09bc14782b505ce0d3c48687692cae578412683fc921b00e417382c3073601b415e838103860ad4b5e8bfd180a4e8448685fb2cc61dcc2138fd18a3e507a6abc1c305ce355a7d6c60106053a0e0e1957d2a6a555c15a82e7057a0b0c137828f1d06511414283812b120ffc20381b1049a07cc1a795e1293e54e2741c2e7038655f4aab82bd1aaf53acb7e87689a3b17ec2124c5980da1f1c3d8496da46a47a2486c26f051e0e241cd806d0f611f5e28b85ba8dfb422c9ef824d07f208c40cf43cb8ede1f5a17ecc59043a0bf21a7c125023a08d2182cc59291e4f7c12682fdab9a18048f441c383860bf4182968d056a0b9c98e9337296e1e6c3d18103121a4afc1a78ba31fa1058e309816285fb0c140e182e72b624c741e594b685db1bf417e82ed12da34742278d5687970c14a2b434f87fe0d3c1e543cd802e0f325d8cfcf1f5a0da475f4783818e0bea36cc5bd0b7214245d8433b8bf24c6a182c2e703864c740778305049a0cec9ef840d056a1b64aad925125ad1b660e1833b05ce4c74077830527be015496b433b85ce070c98e8305049a103415a81e3018e0cec928808c86770b9c0e1931d060a031c077833b0666040c212433b8db20b9c0e1931d060a031c051968d049a103407782b503c608d49058bfd252644bc3e080a305ce070c98e8305018e5a34126840d01de0ad40f182350316482c0f9929315820cec1ce8db528e63f3494a8f288db30b9c0e1931d060a028c063968d049a103407782b503c608d40c5920b03e64aec90292931d062b042fc86010c060b8c1fc86d90676507cad8430583860b9c98e80ef056a4f8ca84830526d64a143c187c128a6509c93a832727d2243293ad68d27fe0ccc262868f0d164e723c1c30505ce070ca84806d24ea50bc96b4305aa124f8c0e182e7263a03bcb46840d056a422ca8a87c12abe1a5c9ff92050f0602b49648675284e0edc897923506760e745ef910b0609557e3e0840d0dee0ff41db83bf07320c9c3d8551585ce070c98e80ef2a1204a412882b524ea0ff41d383b71e2154261739431814612229f1c2e727bb101c15a536d8bca1ec2942c2e7263a03bc88094412b3e55a293ac3a5253545be3e093e89fa31a3c7e8433b86762952897d2350525440e1c487b09f1305149424d1d9c460bb47c446fd84ee0ba44b695b71a3912162c38484879b003c1e645cd8b9a1bf430550fb8c0e0b8a57bcb1f15ee45bc5865075877e3e1a7e8d68d00da1a2c735d10b2c9939863a7860a8dff39d473584771ce10c16aaf86ff06d243ec1828e60981b053427b47d78eea1ec237fce03060a3ca237dc6ff0df515ceb7c832e869706ec2b941c3981a4a6c6068e190fae0d2c0e182b505ce536ca13968d081a1c743948f8702061a2c95f82e3076e225435947178f825a3438b9515221530361a581c3181a0aec13f939a9f875424069818f12313db633887b0981b0b9c0e1834b00620ac4ad347d78fae4a6c0e182e700da0d2c158833301ee37a23ebc2e700da0d2c0e196fa8697070c20682b505ce0af4161827d181a38648328f6d2b1e1cbc3948f8723fe0efca1395d7002200743eb834b165e0dc41828e1c9edb0af413e826f03860cf2606c2bd04fa0b0c0e1840d056a0b9cb209457064e3f42130c58b1299070e13081c31eda4a6a0e1c26101060214077968d081a0ad41738123024230349b6927501461b84a188f6d057651d40fc94b527ca527c0e185fb0a8a12946a093311f862d648814fc385ce2c145a58b512d9216449ee4f6d85ce0ac44aa81032969303613081210246020c042806501de5a3420682b507a60b9c0368955266e4624137828104fa30347b6907503c607e49e2823503864f8c2a78177094a17ac3d995c9225e0bfc7e1507585ce01b48c49337024203bc15a840707fa588c16c90750a9d50c6abb9430a6db5a3415a82e7296e4cdc140827d181a1e8c08192bf2c9a1a9c365926ca52b0d9487d4f6d856a0f4c4de8f6d169d098615e826128ae0c9c16180ef081a0ad41738883252a4f7c203936d07f94a561939294a8af4b04b318768a5d313ac0aa4fd9a21634f428b842884c3) (q (ReplayFast.packedGroup 6 0x17ec236801d0bfa13e2769c26f2469240e11c890284f3095c13c492388363eda257c4af12451b561fc86d480e301b40384b6986e23b4c7814a2396d2165c5115669942e2da45084f2b86d60db4795566181fa08d2b11c06d1d763c141858dfe83af08e40eb55d9aafe4f8aa81d5d907ce0fb44fc45e1ad1a4da20a0d5030bc20502377c3950dde482ab0fc31912ae1002afac3152bc20b9246cc8d90cfd57c61e083129b5f36bc1528fc6abc30c541db8318abb3288c1f28b1c89d713ac9b455c98d7623a43c686e4a70b1ed49c244eb8a9e13aca31536f8dde4dbaaded317058556e61fb82e49b573f0485482a51b5556de0a78234ab17562c14755b189721dda0dac1b5069d56be31382c89053010c3148828a26b11ec89a4b698b3216745b455a788f63fbaad1c54108454f4e1aa84f306ad276e544899b14f253e44ed41dba7a6076aacfd2fb2b19563e3c096ad0b6d554eaa98dc0ab1b02a41724d779aee366c80f829b1f492c1e4f983ed160d554e8bb8fd722ba4562a90c2a5200d4d7e7868314a5a74b4ca90935e9ee3049c08f82348b9b17343d84d7184de0a3c02a852d2525268eaa98aa491ff055c47f4989935226244d1483584860f9c41a445788ae0d52472c1cf1a2522fe45f8f991aba0a7c7b848bf917e23941528d70ab1731ac14c8c1887770eec1ab4469815611a2ac4c00f25261ffcab087809da70a74769515b8182031c0104d77a2b635dc14c8d6695b30eec6e64ab7818e4f02548c4072dbe0ffa463cad913522a9c56d8ab7118e2a425cac699027a2e52abec3ed2a7d37460be8b849347268c6e884b91a51311e4678c46aaa70fb44f04dd18b2226b25cacb9511bd2af62258dd0931326b41f6898893db0f9c1f289ec88231ef42084ab580721ffa2bdcab7157a2ad42bd9552aaef5ac420355698a9e1c04a95555f9cee120c8a75559a92a4b8c1825235851e48d2aabd0171541554e5de8ab6958b2b143158abe993f106c64f5305a60a0ffaaa3c6cd29a954d6154829b207940a61219028aa2b18446545509889e3592095c2510255197e294865ea99706ec2b754579fae37041549176a81b0f8c1f589fc93b315e42c989d8a7d3030406393e294eb164453a53e38816482c0108235029e0e629eecbdf0469332e0dd8ccaa78b36cc8a582a91f9129c653890eaa73b4944b2e53039502161c4ed4a758b3a276a538cd9b089e43224cac99514ea192453852f3881208d295dc4731d294a6e1c1818e9c8b0bd41858e44a52b52ec39948458c262112942c51d0db521160148844a33b482c1d24ca9854632a26fad5f51ac5211615488449ac311446b04de3889611346b44dcf9bc637d48ce84511b9d37d6225844d1be9485618490e085bf19cc16f509f8ce61ec2838d01714d1417e8548f99061242d27c2c40907823e1282bc61f08493e4671682f91f213f9e99e8a8896ff01b45e48c7f061630521ded6ad0b790e2e1c5840b143e0ef45bf438b88160b7c0cf8673071538665299553132535fe0368d7e98b30e941744b33874e51aa457c3eb07ae2cca37dcef706e243122e4cf9b2032430486290b91dee18a422583710b910bc60368fa105e2417a183c06d060d0cf6036830d1f36393c18590c285d301b482b42d98c32344a15ac6172be1070e610887f213d033e0908fe6810f00c404380ce820702a4aac406d80da040caa340cf915e3162036c1c300da1cc494d921505ce0ad40e1806d0206103406782b920e20ba2036c2b505ce0cf470c921500da070c37d82b3066603cc115968d0faa0b6417146fba5360cf615a921505ce01b40e1833d05660cbc199822b0faa3504b4682d98c3a0e8416c83b70df60e6293ac6350ae7187432c433d85ce01b490a8103067a15cc15c433d820609bc13e833ca42b040ca9a42ff8e020e82176c2ff0571040e90a80ef05da070c17381030666490631a961ea42b0bb4aab515b854a0a7c7bc4103820650327f3c11b028a1b82730cae115f22c241108b129b77186c3b6944690070f443a58e608807029425442ff8c6a47a2176c1c3295a3f9c17381c305fe03bc206968d056a4f7c17686970d22100a176cfe705fe0b9c0e1806d05da255217fc1c3295a0ad41738fe71c32287c0e1898f05fe195c912924110050bfea4782e71c325af415a8a1f038601b43ea95cd27be04a434b8dbb04a212a405e854f0a5e15d417f507197fa028cabc92249fcf4c5c0e14fd1864e0ae2201c6570e321954911922508063f0e3a5874f10b13eb669e92228cef1e8433b42ed85664a6a0e1c2ed0386555a592cfe7033d033e01880cf29b63f0c9cd45378062536c0694335964a4dca176c537066a15149f282ec866b070cac4958b066a48ca741d3030e661bdc14a4dc381824f1229bc2e7038608bc6e1853728d5370e7418251056a070c173853705da386450f825f010a01b41d0840b1b863eb408f85e516fd3eb61288e1903860ad417386ed2202067cae683b70bf648547d64e838a9e0bb417385371c32097c0e183a11d06102c0c68127023e370c11a4fad84a2386412f82ed03860b9c37691012dca57342fd8894943f19cc50f4e83866a55a229bc5371f5a3f4233bc6770df514de60b968d05da3f440418e8305ce0ad403685370a9e0bb47e8811b0246048401880b103860e848c7818d05fe34ecb3045378246) (ReplayFast.packedGroup 6 0x234352874d24a122be25c8a868e9b006c352920114c24c6c2fe871d073a2914abf41c98036023c0918121011a15ec3528057295a03fc0188b930392299ca5d964d0e99072600d808f0246048404681c90af71f14ab285ea8393006c3528057295a023c091803117260724ae9956529764df427e850b0af63bf487190e12c16437486d85c9805e1d6cb80457b80361a9402b96a908fa584a0e4c01b0d4a52b4046808f02424944a5d871d0af6032c98d85fd14d6006c047803117261a94900839d0246582c02b957f03920d6c0de95dc8af70234a5d801b0d4a015ca56808f02424944029811b024600c45c9857b24c2128c53581c92c1515ee3828ab503c64b640d9949f0b921e04457857a8fff1ffca5293328fff2d6425c94411add12ce47f942a811b023c330801b0242048c0188b932402514c03287ff0196231c9be83a71a9e02349c995650a7e17ac3cd96472685023600d80311726023c33086a500a6015c09180ff2402514c03295692a561ea4045964709660232463c01b0cc200c45c9949f074e299cb928a548e9b1d3485647ff811e006c09086a524a2014c02b811b024600c45c9945314c219843ff80d72ac24b640d9937b247e57749be949f05ee1e04463853f1572269451990c6934b26942568ac4918f55a4a8d9017118e28f2522c35b08aa57c22bac1bb0ae9266e3b6921a932b0c8c0388954932707b40f182348cef102c0a59416878b1ea433b43a39c2e3aea1c8c0210297052cadb408dac16297a00dc3c5011a023c96b80532402514c01a8b930746298418a899b27ca52d42fc85fb0bfa409400d83910a8a17942ee853f0e06264c5ba89552dc9264e046803517260e8c9b594ad011e266ca5a85fd0036299c03284c325ae2984b0d83d30c3e4f942a29201024e14fc4ca8053204a0e4452d8a4f14b2264c477842d14fd264e58f942b148a37244c94a59960a29649d88a6c94b7587c200840924a1266e9f294bb011a023c96b83a314c2586c1e98053006a2e4c9b594ad0956019428b947114ce266c2a083972c9a25546b7899d0f7e296a4cdd52b2ad24b944cd54718036433e2fe94b48037023496b83a314c2014c90094530036023c01a8b93074e433c1ce5333948a294c99989929f2b06cca384f839f063e5219bc33714a91b36b8b86cca8e316a448652f3862a5c7c18c4fb39d8a3fd41b48fb28747514c1d183c5a4021fda1d1c08d09560e8ca56803517260f1453394bb1dae5c94923d01714a52c0e80b8b02878b0e8c9f285170a8a1c74397839d011a4b5c02983a3296a187c2fe9201003600d45c9808f024e047c205957f219e49441ad845520864b641e281bd0ef60254b6a89e8995b491c3038caca19f049c08f840b0dee57647b8845506b60f0418b4f9d9df23e7486743a3a7ca52ec1d146a7a8e21a9c0a7c14f02964bcc1ab43a38cc25bd41d19725285642cab7ac08d25ae014c9b5808f0a2e55a4a5a84c30bf611acb7a57259f323bd41b890b6a8572c7c58293a98c962952899cf6d08d938e61b58e38a08738fc1db833c9c730d9484d47338f821cca104cf991dea0d9484c408d84124dac01a94b5084655ec285808d011e514c2fd80511c7250ac2364fe5aa9e233a7b6c66d1ed937461738dd096d301c499b83229397108cabd846d0a1615c20e4ce8b139607247f2815b16d23aea7ddc15b03313e761b88f9c9f573e7c1b88efa9c2f0dbc7d54209a95a5c4c0328e17006a52ec0468b93011e4804212805114c2410c3fb85fd220240947da91332752082270bd713006a02345c9808f00a23eec8808e17196d298603883cd0645293e1268a60904f06641228826866f0cdc5704209949e294c1048992ae47184c0234a33ac1628ca7f2cfe51f4d194e32994d70d1a4e82b90c87f21315c7e16684008df71bec7cd416d829205b2787c6d12445385e8218f0f08ea385a481c1a312055c7625184a12882087411587aca04b57841ad4b69853a2da481257199dfa0dc487157178ce619bc3914fe59e060dc487948ff91fe3f92b8ac48108e63a4aa15d28f28555bd635696f5090611dc729542ba856129ab89d7152e2e5c4c72e5717890211cc72957159caa434423d90e0ae2711d486b55ad895a29ca9a1d4a7133a4d0c545534fa69e0e9288ad1152b5930466089440ae1b158c3d8570597b238fa899ce6d228211ec8994c878782321c1ae56fda5824b24a504a5f94be2a2a32ec6010bf61972b7dd44124415836b068a7aadf3514c90096472c295b9617284090f620f1c7b856df836256322e4c5c921795ac677e850521c55aa6878844b219957ae26284a92b5b0204b438b9694bf297c543945f13393746b5e8e3e94bb1f1c938499baa7e29745448dd1133507260e48a2094b74dfcab58a5aaa2f180c27d511da23a252a95fd2bf0665529ea0083ed15ea0cdc546540193ba0cdc4f753438f7a56b453f4c638d36318a8ffc7b92a2d47f67818fa706ca428a16dc25f05b541868ff91fca0b701b48304b8980da416a25ac2a9171110162c28404822312d4088506380da418a4f6c3e313d92116227884485fb0c9417e4139805604e2385c7bd0e15493603695eaa46b529ca0042f780da0bda487d68d26851abeb46890e868301b41a043bb8d5e0eea11fc23f2499118e3448462837303cc0dc4f178f863c5a7dbc55f0a22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c342cb8b1c8b17162c2c88b10a2bb351479b82a91d8120a609e85011a251f8e50e8a2080ff3cd47eb836521fd00263f1800900fd0a868c68ddf1ff245748e3429f853e20a2003c2a1000d2d665ac95baacfb2724b3e4c878152321ab85c47d2e294afeb4692be95b31e5c56c4ab187c62ac28a0c675228113be2d484ee949f032c52742fd844a0bf2194c66f06515bae09196ea9fb3180c7ec4783849a1e0a17dc25d05f54fa612693e88de70974379533181824cc2a10c4092e1502be04280ae97db18445f643f187e250829b3c3bf26cd463e205918e9b771dcc6dd430384ba0c0a02fc03700bd2b663d18ad8ae774c2c6e05739a02e2b5a4f0d3c10401165655289e10b2a2a82b9bc16b02d20082b9ac1430a7927a62c389e8ad0f572cb4396fca5cf405c4d44b35a02e2a9a4f2cb350f6109864d08a9d15422a544f282608efb1f0c2d1877c9c4301b45514329865257324ddce2113762c32795cad7097a257a75fc9a11a4e2a825bec27d0fd50eae1d590bc94b7405c5be479994b63cac7e7836f1d7d17363cc85cc94cb2994b3451439b6a4b9c45f471fa2861c7c7e35733899625dca524e879d0e3ab4715915d1a6154d685490b706de3bd2999c14b06a937d601a8df5266654d40275731a4de10842d78202ac4b1284251879b2c495cbe227918cae5b3cd47eb837122f527de2bc859313ed5cae41784a30d1a111ab94ce591f4a27fc87757279202436aa89d5131ec951eea3d8400ae3f0e6c15e832703395ac6b5890dcae3b11540fe570d9bfa3ed422882069e0725f42588b549df334fc781844f1df1569601395a4a45b48b4015802f1c4d48b6763802d1c1547b67ef91eca11348b45464cffa34a3fe484491cb19fe3d52b80d0e51e02140c87756f5adea43aa6cccda11b3613fc6cc535da6ba10028c5cddd1fee462c8ae91c0adf309fc9b056f59b363e948ae90c8adcb151426756d583d6078492856d38f625b062f287c6ad771eb42545245802649124bcc4ad097625e213cc09704f122de06180ce8dd31ba40be88b6ad5310241aa5613859e584aa68c69b06ce53441334431886207eab3ed68d29d259f2b0bd36b2c2e4ffc09f41b5881206d2b30c2bd074d4b5e3e195f2a5434b0434b5045888253aa60ec54f208a4b5a357cc1d0521110e950898688834b0435740f7888203dc07d84429eff150c1d046af8d5e598c2fc8f7eac4b08742f55455853e0a646b24fcb972e5c726b6c11d28a934de25386b11a6d29be85e90e306da3e82534cfcb172d151e6aa83810ab5115eb60900f0a8e35b2195cbdb2bae0cac22b480794de201c534561fa3d20af22adc55b11fd584e97e832cac170aac1538d66ac0f094482556038bbe5c32af8d3ff12aa1322aecca6b067e25d2ae5d2c101025282adbc2bd073653aa1c8c26f051e097c192827f059e0e42ac5c3870529286e06280cd0041283e1c08bda86c30d8471c8f968d4b283c50d86a4929b26d44a68af8aaff0e241d054eda5260e1cb3046afa582598c3579625065951de39787c6a8e30a541cd8290a8a7089410e81faa82f09bc14753c9857a0e6c8f453b19bc23e8486f82a91b2d4dee7d290eb0552366a7f3ca751fcd4d0e9a187b081eb03d4b5d5303804a30824ecc9d926054d3680b8b1a987f004461f53439da61a4a999cdd3053640e292fc62924bd4ca61ab81c8a5e31e5c97852d7ab9615ba585c01928591d8e3b1949694cb16642cb89de937715e458546a5941e1a924b9c9bb14ca01cc4b94a1b8afe166450d5201ad8a2c728f8c1b30add38862c5857f162917363d087a90f5617320a7c14f06b11ffe7eb8ec1039a38823a6c74d0ffe3ffc1b78ec6a28302b41e182e48ce319c49415129811616f259ac6730786333c59a499b813e12a226dc49909b5131e4cd84c6a22b029cb694b25ab9a2c9278dc76d0e4128fe78d8a3e9aaf035406980171aad28ee80b8a3aa13f4314861875b217d417e7b6927e85f301b417c4fc1a75e2204a764403813e100a17ccf051dc20be46ff4b07815a44524d2c9a5160d3e0e626909f1a813c6e1f583e314ad3ae68a78f2506e23f22739c74707f913be277907a928b4cf451d4687963e292c5208a53128a1eec343460b8d9e1b5c3054e6d9232034270bcdb906e2350a6e4c3050b71353e007844699a318746684c97a28244fc2418e6c90eb21d41344c1d8032299a5ebcd23009e366255ac0bb15692e061289602945b28b45158b81145d2e4e31984a8956b2ad46924ac5a0860ff255ace730552387a536c7b10c6e1c0a533c017037e4a4a530cd9f1ab20c2c691435d82960d7238fc36d22511c4e949934c8dbf1c7c3899223119e1b7a291c61f0a45297e07795cc94b73c6c7e04a5982960d6a522c06d20bd15a68f890a8893f3db42358569093e08d2519c4170f7a2df2508ceb91f060d941b8906a934b0f9c1f28a0a918f16445a847ff86da4f223a6d3291fa9190669e86408d4b581c5084469837611a22bdc47523690d8e30c91e283930d8c5eb408d8d2251da045c1f103ce08d200dc01b0d4a015c0478123006202343d7808b081a15ecb0a81c92b1656b464b457b811a31ac0e4cc1d011b006c3528053011e00c402f801b011e048c090808d0af61a9402b94ad00a600c45c9806503921d341cb8a67293e59343ff96f88e9b072400d808f0242) (ReplayFast.packedGroup 6 0x1cbc1cd830f098a4b0406180c9019604941fb89e50032299c6f6842293cb0a540ce8cc30c025d146b644eb84ba0e8414184ea92cb0ff4a2684070e8e330a427cdfd1a8e318a130c0cb08020c3c2dc8dc9037a47bc1a7422984520cf415e8319291e0984128904b2526213c1cd85452e05213e8fa81c915450986114833d057a0c64a47947d09561aac1cd870509561c74397884f208a552c13989e50a820724130494d95a2162456d484f8956213c3c089a30f02554c4fe953f28ca3af2427c5172aa91aae15e91f503922c7c7108ebe8bc740248f091d51be22594890422987a6422c15e826f095608a41a191f507020eec2f186ab01de412c9ef8a91046e09441fe8fe920860edc2bb93372e96419459a837b109e218420746ab84520af41c083bb23ea523c35582510f8a25b2355c2bd045247d41c081530776178cadb908b291e1aac397896d043a2a4428b8fe88d571c74af145e3857a47d418a85e32bc21004b398bf90f825c7c3554229a91e0af4114894d1a4e03bc9ef83fd2aee0efc1938f869a4f25341cd8229291e0af4adb8d2704a204a417e95770bba2432693d1e71a4e23fc84584ab2aae38fc6e88a1f05fa2a443e08cc3002e55e4991494d84520f4c8f3908b057a0e841bf8389129a094426196631a4e5aa45518e3f143e05cc9b64d2781fe01b452e8e20929b12ac14296a9163e2c6c69389b4850b01b42db422984520a142a28229050a178c4a6831501de0b3420087c11bda15045868696929b0e6c18a948f2b6e25325bbce61160929761038dfd11de2e3cb178fbc929b1c1417384ab129928766948b1a929b13f41e980ff0a2e142c88380812b42507c4fb8e8722ae11ec0068b1b129a46dcb088fee850b0c5415e83a106fe0e2483a82bd07420e2411485e30956503415e828505060dfc18a948f027e12ac52e9323088e14a427e83d30a2e142c8839595040e37f47a487e38fc628745bb4f49ae7e544c732847b1e923ecc4b2910c94bb2e5c04083f714b941d612884c302524e5c8ac936c8453178c18a82bd04524d4c83a9607059a1004aae87c100d2139407b86f50f620f2cb4c87450d4a59baaaec4c52b961d147c35353aaba5c7a83ac2292b6e0e6ca4782bd20ea09449499702a0eb0c5483a8b97264757542624229862a422c15e83a106fe0e2411493970cde5814261952a84530af41d0838906fe178c18a822907ee0efcb694229862a0f4ca4784ab08022e5c1e59323045209443e1812922b21ec2114c6a50452383c7a5847b1ec5178e18a908b291e0af412693df121a0fec7788a4f01d645643d693530c0247a49e483890bc61ec24f4c59313d15d5e0368aa307ca5d4abaac5170f015d4e03689eaaea3009ca8a4c0d8a6230323b0c75f0ec243d2ba7d0ed0eba43baba6c06d13555d2e69489a88c831de49728640ae8f01b456555558bba0ef22dbd55513550ef61de85b6845349e4114561f80da3884a8d874cab9b01b4710951b1f694d4e5279352a8ab14b4b0f535f876e4cca6bad4551ae93c56ae68f15033d18de31b8446a2b303ac9af4a219d16313203fc07f22b108a6510959702c22c6a055c49301565d2c114573b8e8e0c027c8c72f0e3a12a47c380ab2e8d296e52d8f909b7f1d346df5703a54e1084b8182bca8575c94a1555fd94f657f459f42ed85da0b0ab59d68d05ee52441a9834d17cd4bbe1f28a9c989b471c6ef918d26163fe21e3cc4d0e3a1cbc7c383c71f052cbe597912720220d947b55199a332268a970c25d00c200828acd15922ee5cec7eb5199a5de280a8b6d2e114a5455e6f8900923324c2c8ee4cffad6633fa6dfcfd522da36fc98591569ce71de47398780ae9715ac23657499462507c51557478ad644caba2c74508d95d0e99e8ac88b2b268c550859525c10f0605483c121f629622e6c5cd0a795d060408314961b03dcae549eda72e1ec24d1c9ed1345278e1f183e513c527f658689fc8bc7178c3e3540d91fe4d324d1d40d1345583e9978a86abbf2ae4aef8adcab7f1bf486e511f900e292248fc91f0259441ea4a960ea1ff3914447844f05e5424e8a58db3089e44b26f7d60b1bdd403ea0085931add3ee66a3900d0c2a403a6a3c6130c22183c8084b1d856a3ea43078fa693fb27f42c98b1c98c7318c87f49f99a8e2c6a4f4c9e915a127de4fb89f89b4f28242ce8b5098c7369c8498627171e3ee47c7900b18c63fba87fd00723be0d9c88f5093a20e3f8c1b3919a915f22bc5354a5ba02e296a678d5e119e257d248fc91f0251296e52d864b16953e4680b8a869c8b424c7c88e4521250d8e13595bf06c5321e11a814b190d2c568bd8fd71e6a584487f49f993f2161c58a4b778b0e2ddab9fd0091ec60d9489042d585aa0c4ab9ed32f14a553ce0f994f2ae6b1e349c2571596fe067a087c213021d517e56b8add1356517c554559ba5c613dc0c2959a86bf0d7c7794c7980e231e411756c584fa4ffaa06c3e928195aa68fa88fea6530ffc99455bb9c4e3a8c1b88e0a9c733bdc71c8f9aa0f35aa483c4c5b80da316aa5ed67f0add4f765de8aa092cf2ef44b35201aa7e2a826e4cdc90801369e6b38df306ce369a58ccb19240136be6d790aca57b4af42004defaa4237ba58cd6c50af22c62511c2e52b1a029c9ee4a17acd2285c5114b0d8b2216744fc417182e252f4b9a458b8b16)) (q (ReplayFast.packedGroup 6 0x130c098407f895a2b0a00cc07f025a01fc00c81732692031c065824d052e0af4296891d281204c412e8dc7292204d416a81190aee0b6419d93c885b3587c29682bd2d520e848fa8e8b14ba0d4c17893dc85ab4d240e081f907f2283cae688ff1d16438cb588efd05b23e82114c811084905ce00c824d00fe50240b9833b28a905ce0b9807f003209340989409123a14b415e80cb018e0e04b5981c914ba3c541e48a9682e701fc00c824d28120af40658173073608a498d4173803207e406382bd04ba01fc1268131292214b4a04891d0196371c1d083ff23ea0e2493582d50f8e57340b996a9060a2c6482d8aa285ab17acb0487970bf62c94936419dad2a0c0200cc07f00320d641cd832b05aa40bca26891d0a5a0af407f803901ae30e40518251259a0d540e49199078653ac0ce923107790f0e01c86451a0d0d6619582d5003201fc1ac43bd9d1636fa1acc2bd0a5a47d41d092d514062972195c32b06b2006416a83fd0e8e3e1c15e87c104ba0e6c81789651dda1a2c2fe8fd886b30cac00c82d507fa1d1c03f852d2cae028c15e95791f0d0cae15e807f0a5a0b541d08381286255da16ac2d5003201fc19587c106b21e0428b83bc86b31f041cd852d057a094439688db12da18043a3963486570af412e891d0a5a4ddc1d091f5050609f496a936924d64ba427592d685ab0af412e8019061e0fdc16a91f517f2283c30385fd1fb24cda16ac019061e0af403f937705aa0e6c38e832b26365594822842316ea150499b923116b23ed45bb432b8a5a094496b872d0c720f2a16ac2bd04ba01fc48e852d00324ddc1d0828307124da493592e9057a09f448e852d04a24b5c6e383cb1856582200cc2d500320f4403f944d205e0cac1cd872f06b20d5483c874b0a5a5c7c1e7432ba7960f4216ac3d100fe006415e91f50e5e1d44b7f838117b60cac38e815306260b541e193432bba525428b85bc8ea30c4c15e827f07025c7c16695d6865714b412885450e5a17ac19585bb0ea225b200cc40707a20af41c083bb02a601fc29691f50e5e3e1c76988db00321004061830f06364b04345969b2cb651ec37e8b5919fd0066b7f819d00323bb4aa795dd220e145cb4444eb89d617ecb1a43d180fe0f444278a11134629761bc81c9052e388484d8d931dee4314ad28f9a94235a3415e852d05064da4935850b26f9213e42783d1039200e406b80a305ee2a8a427c3d100fe0af49bb82e707421cbcab295f3039227f4382842309fa150458a82732a06269425c82a087a301fc07f8a11080e1004173852d061e0ea465182bd060a0f4493f825d05061e5c3d193a126d249acb4c850b0b7657cc37e884f14412846203807f05ce14b418780c3057a0e8438284010e5e1c741d4830507a244cc3d18a11274253ac52e82510a8a4b4252ec0ff1b921bf44278e8b0541236e128872d28a91bae375878d2bcd05ce50f81730f61235646a8451157923568cf844d1bed1b666f291cf089e464a355ca09168e24ec5a8457d80724c6c9be95610bf214fc2be4685889e3a1233fd0df1f42365c98590c68bc701b455c44eb8a22109a244c4ab2e711216246853f0d090f061c183c088d3340c0c683c1878208d21e3cebf163d0e464f58599159508a62fc95b523d103a6803844f1fc501fe114807f01d209862a2937c836f0cec14a40e981d208a409282bd04ba0e84a228283069e246455b848881d301fc11480e90192560a0dac30f26b903a611480c901960b9c15e807f098602c412e83a1288a0a0c1a7936908d206dc15e84c32cc60e841bf84ab0bba06d45708b0913f62c5c0748484836b0af48fa80ff040e5aa452e8029004e3ecc76584771d9d01fe03f8229057a06d41cd82610c7e5644822954b078e0d3a130c1b50e5e1c741cd807f04c208a4092811d057a0e4426284eb25825bf4348867e89d7030406381250bc613ac17b931b2af617e42fe811928424ca40d98fc089d755e427545e3824a178a1c8c1b50e5e0e6c03f82610452049408e82bd098a0e4496096fd064e19fe7c29686872351340ce92611ad906d603f8261057a12ac8fa86ab039201b49a6407f8452032413082bd036a0e6c38e872f00fe568c139407f8626030c06480cb024a0af407f84c50cfe5284ae5832707220b34b5687b1039227c42b189fd00fd19fe382831301960b9c092811d01fe19fc275946727ea18e4ab786d9190e06f40e489f722ae554c590875d23be37cc8cd8845201513ae08e84eb0f6119fe08e8645060213aeaf591411ad906d6130831304520af412e83a1288a0dfc141834f26d206d496f958c84c308a4092811d057a097413084eb00c209cc6e18535007230e2275c2610452047415e84eb07361c74397867f14223e1c46d869111aa101a508c7a313cb2ff499b48db9f0e547c7f4467f824a047433f83ff152250849fa86011ada49c493f467f824a259406085e3ab122792275c3a1288a55a2130c3d30452049408e82bd09560b9c06580c901860c3c26292c104c24114aa5827325c256dcb7f9445071214a40a68d3b036a10042a88755079613f498d860d2b2a28443f18dfd040e178ca8986690cfe236c4118bc32ddd0986114830f098a4b0406582e707a6049415e84ab01fe13ac533840104c20ea49be931b0a1617e430685fb0bfa52549e4927f08aa1bf46318a1c94cf) (q (ReplayFast.packedGroup 6 0xa74420405f80d6409c72d91250c523efc14e80cf2232017c884844b1082042c72d9125019e446402f910908963efc64a802f005a3c6473481210236429c00d81450bc6020c2f0410b9cb64494067810b2231017e72d9125019e446402f8035021736a4228810a80bf3efc03590271cb6449414e8613019e446464a888908a236a4853806d224e18ecae38cb31e3239a43fb814300bd18ee06791191cb6449444484511b524dac7df806b0576449c85390270c520a743098819103620cc41287cf000e11cc326906b22221c1412f80ad074218ec500488980d6409c72d91250c523efc14e88491e3200bc420d0a7068301b4b918bf482173efc07f806b204e396c8928da9008639840c140cfa14e01ac8138fbf00da0a648938617019e2064ae388491e31033e0859111019e3efc0359027053220940c080692211042e0678fbf00d6409c14c8ebf1cd24c5c01c91250216206440e882510863a345e68341007a22246d4410ba24e11dc8918fbf0c2e01ac813829900da571ca718f18819f449c727806b204e0c74835831b019e4444583830f2d79033e893803908ee236a035d1271f7e396c89290a700da033c8848b9b1b5200d402a888900d5033e0678f152221033e030806b01fe429c034911902160434734939b1b5101ae8938e8b1b52015400d806b001a343c734406b9cb6449485391271d1636a47df82a700da097464a91191e1e44440679109089601ac74385e312ea39a445b8f18819f3a2c6d482b11cb6449485380551f7e0a9c309806d04ba325431f8447248653ac822831b015a0d04420881b1776099cae38e6921fa3c6418780cf19a93c3e23991269d17396c8928f0f1d1644448938f1588f611dc734956522453c3e64a80651e1e396c16183bd12e93c3e7df8e5b224a429c0368b8f22122f0c40e8843054e3d04776c31b0681396e98b8e5a9d7f11ec8934e8b889e1144884806922312e6e30982a917362f0a743c61327f6571a730c06d214d396e8938e4f801a39a2703cca1221137de02b85410ca6022226dc1ed09b6264a6eccc41090e13226e4c06d147936fe4ca894293a70fb41f389d28df748eca3193d287471becb7683a29a9f44cc00e9308996312ac525cb59196247b22abca4b0aae187c28e8d4e9b4b0dac6894a4b87f60c641fd963726f91a1e3438a5108b2292a6c9c1030aa1362e36588589a6f34dc9414d4f819a109a43dd2a70b660fec3c0861b24de527cb164875928236422d8c61710e915f63a3887a835f5c74101410390924d242f387c30b62040c261857d040607f4a19962d035e107c69e87791bb2509c9608bd11a4f38fc5514bd1845e23fa4cdc421084617e46a7457d82064d2426187c30b62362c20f937d00720fec69e92e50ef214fc6f680d30f1e1e9c114905f1335040e42493490bce1f0c2d88d8b07f60fe420f8d3d0ef21e9c3a187410206364c9be931b262e00e40f1857d099215142ff834f1a4e0474060833114b2482c5e882ed190e0ba4ba44d938b624d2442485e703fa1324a4794b50bfe2ef26c5c8490b62080ca4f8780820721249a485e70b620fec6a081029aeb0e846c583a69a4f179c01881232e1d333e3bc8ccf0e861d0442c4103820607f2683cc0d046933fe15d801a999f07bc3bc4cc3805a00a46914ca3a84e0ca43d84c87852e006c6da4c638e5250d2615c3bd282e0af25e8c123077a46741a74bbda78e006a585c5fd0bf22c2c7764b77883a2f4259ac781284e3fa2592c691094a020419840d99aea0362269c1a309a52c56137828f04ba3c3a56dc86908252b4613793fe8f2b1a6c09d8794957b05fca144ab784861b9ca7e4a9782fe58024c4c24100ea1ef4b2a8116904f01b4032898905e21efc55182d5104d2a465de8b4a94cf4a341de4a5d8106006a508c01b0259282e00d8130940f381c54349ed9c7e410c667835492db0d541ab801d21f506d60da840692cb0c5492e89908b2b01c42039535067a165246dd57b22450e163d883852bad213e016826886d30da4a0140fd80a203f2408c35914151f1e2a283a48f77428c6c782a91f2d1eb670d8d230552396a3a8cbbd150d067e845812901de067a3a5c38913d913ae9ff8691220505c60b8854889131eec56e43d184a24e4a1e7c2e105ba19cca8c43c58ce60b821e1c5ad0f010ef6424801886b316742c28a0686a70f141cc432b8eba3082182c51f01210b56ba9815b2e99006600c873105a90b66319952a85ab0b5409684ab05b21e7418c830506560cf418c84888657388417887772ea50c1600c82d905aa0c64096908b291e1e7412882350faa3694182832b0bba1e02195c9a31c9e430c23d90ba860b0c64710974d2ea65d5c0ad8ebd1c0a11ec79742f180da2b5a16cc2f105b2006416a83050e620e84845861d0cb218ccab44305a91e04b412887c3060a0ff43a3954c860b16c40fe42f185b20fdc00c82d5025a422c159831514d20bc4262873127fe0c5429287d507420b9400b801d204a340c1cc94c10f525752178c31507ee422c12896070f8604a43d680eb22b20b9438d85fb288d0b6616a812d2116523c16c8a91080e08740fe85dd123d0b6600c82d521160c5416c824d27be3bc452780eb22b20b943d6871b0fa90b6600c82d521160acc20095e105b20e84a44857285b31cc400c42d5a62e00620b9c25101e2) (ReplayFast.packedGroup 6 0x56c733863f1a5202c4432886909561ff4405812d1a720194a1143f1a78e523a19ac9b9066a2d2c5a887b9137a01b455c8591160a4cb4a2584ab196221944348a090ffa202c733882b07e10cd619a87158a8a4a9a19ac7150e5226e4b0a8715160a2d444de83e707361ee4615854300ca0cd238ac06d13722ae4b0a968d0a861f1412882c30576020c042826f1d060a3c2a28715175a23ac14a87cd24d20c6418a8fe5268623d41df959b255e10042d28bcc8f9b4da408d87cc89e313c42a44737848a1cda152cd330f5a0a9471646d991aa1b6262acf3d18aa378c6b04c55aa123f82607cd79181e3b442809004981f13fc2828ec894af0e841bf83a693bf0ef41ce417582ea49ea4a6ca5b2165209e03689eb129a209a4e9c9d314ae0f944ef4bf5ac8a0b0a5e6c25f292a2e5ca654bb3a3da405a3f0c0ef121d0a260be82888c7f47945a5428984860f9498082888c4300a40178d4a8ad71ef43df8b4c892b0c64adc83148547355415e8a3082134ffc31f9440803312541518109009652b498b861d0842145c7b28c0f1e0e00647ad812d1fbd006626784c5291e422c98793ff201e006415c449585460424025861d084a0054008800f262e385421094ad1aa6303c31a86590a2e1cac2a087191eca53047a2844d1eb6133c262948f092a44cc5e64495a4fa5a2a084c04b295a354c76884950c3a1084212800f021201147a28633088e150432c4495809652b46a9861d052e0a6c50a8ede8213012ca568d53262e38540848ed123ce01f43f0881b19663daa084c0ff0212133c7ad42a3809618742128011001e3b4498b8e15084252b46a982a31ed6125414b8cb310321f2c29f8545298219643ea847b1e8a18847a8804517651256025861d0842151433042a39ed6012c30e8425001e10841518f450c664ae2151ced10096187421280130022003c98b8e15084252b46a98c0f089a3d6c29f85e50bce1514a2386610cb21f5414b8635196611ec76f88191ea22094236856b08d61cfc24a83792cb9012e607804b1aa60a8c70a8f6b17ea048c98d84cf0bf655942f38f652736539c92891f908ee3d425facf5b054638547b5956508fa3d92151cf6b18ba012cb0e8d5280973c1c0258e1517ea04347ad80ff1ed23dac01c806d26fa13242678ed117363d141518069092e3d4423b89b91eca4624afc4bf59ed2012c70a82ab00ca303c5fa8c55089e0a8c7a24c5594d60ef4ade42a39ed611441518f5b17963d44ab28c5497eb25d4228844f05463d6c7a282732b564df2025cf691ed6012c7a2848108f62fd47ad4c5d89063d9261ac49109892fd60348f5097270a5c00d42a39da20a8c5c98bf5186a385401c80691ea23dacabd8c5588ee3d9261acb9317ea0a8c7b5806908f63d425facb9b1e892f3623c8f50854700a47ad84511dbe0a8c31483411e0d2e4e0368f068d0b34b43428e9e960f11ec8d34affa736539c028805303c927a64f489ea956353d48728e5921de366c9818fa4954b1484a928091020654024f3c7a320f6414a4a6c9e7129923ee12d8c3491b7114c5c986588ec3427c3b0974e83eb07d43c048b7828e1fda444c6e711d11cf6a56873d1ee1217e03694591cb20c2c876473da82e33fa1a3c51f27c9069639e8347034921069cd865380aa33fa31dc50918a917860778a0a87af2ac42f08aa507ae2bfa2f0c75507d64eba21dc0392b8110e60538ca2862315e42c28a888593029c19483c50e350a6607b944084f7128419484a283d30ef41d3416d877a0b0a0a8c25d02960e34b79802082174f3c47d40cf8d323322057cf8b18ba02bc80a906d02a2360c014810b019e58cc841844f20ee107c31f80612d32421c1de942d052641fc833837910bd054683680af17464052067d06d015e4054b1980af202a033c83b80610c7e01948368c5d088a03c40a883bd2582417430f95b7027e01b43b393a11572049418a4151815e40540a880cfa0da02bc80a80ff008a58cc067908282a3281483b414580da0a94a09410b854a4172057c0af0215050e30d8c668217107c0a19086819f033c0c140fd80723232057c0af2976421a057d05d01fa0514a5690830c52054472180af0215054683e94ad21062eec16488190896223483b88490ca63ba4294852f20fe140c5d44145a95a420c3098629053a0194091801b210a38fc18a8e431966206440d89ab104a1f3c32694bb210e03f41e993f92a6e05ec13d4143a0ba0a6403686190d6a31746c1802920da09a41de8819103620943e7814320ba0c546e44143a62e420c314917f19ce193207ec0fd1c86048c83e908508fa042eab2908081fb4174036803520e61ad40588311210a1d7456f957b0f0102be842875b1f16186403680af10923ba41b888df103e207446e88d708761b22057c03518ba13f428284ff1dd241fc976814902da006c2ff96d503e605440578088819f01b482e406b8d3204f43f988dd1ee6059436387b51a19017e0138371000b0aa461040019f7e01ac81380cf2232396c892829d0c5200046d4802908a22102000c05f1cb6449406791190002112c70340019f7e042c0168e69005e3c64000802300be5a3403590271cb64494314829d0c26033c88c8c950c9e232c3e58825000a0c6c9d19109124210e48888487014a320407e86b103d23e22085c06b204e396c89286291f7e)))) (q (q (ReplayFast.packedGroup 6 0x4a9c147826f27ca0af2035c28f182a01ac14e8c2b18f501ae0358c832976038407e870518d60a3c137966081fb190c0358c8301fa1c34479886b02660f4c208413396fe2f240358c831092087c1138b8d06322362070c84917d63054635806b19063114634836501c21c9c58f40e1851e31ec3148c150c2621245f5806b190631146348365005e22ec40d87cf0c9901ae60a884917d600bc147861906e201ac63d8629053a22ec40f88dd01c231d4a588c690d3604cc363850518ee559463f8b7f193e17cc638413390922fac099850518ee1c140708c75051e30540358c7b053a0dc401788bb10361f3c635826f08160e9415e862d0c7631bc63f92db18e504ce382884917d60a3c60a806b18f60a741b8802f1176206409980e118ea52c46348d1b06d204ec40f88dd0c3231ac205887f1a2653141f093f9074903861478c1500d631ec14e884917d60dc401788bb10421fd440c888d0d32140c61096b7247a1d542a9858903821f5c63b406b982a21245f583710c3200bc14786431856198c40c881f104a223446e80e118d252c463a8699027a140c61080cf09c253143da806b02ea1cfa070cc1510922fac6158663103e237441087f5103222340998825051e31ac9d58b990086190c1b88619005e2e0c09d869b1a36106463a8503184223ecb5b94bf247a033ca6287b5035201ac11c8ad501c2060220cc28f18d64eac5cc8043182a21245f58c2b0cc6206430e83710c3200bc204840d0a164c642138bc916fe003c49194c318e231bc5cb8419009a315a615d4ad113123664f588d917d51c460e889ea894703d425145138a261c420e8cc2b1e72384c0e88f6290271ca494245198a32318a04ec41b013a204a62ec17301a130ae61581cf03963aba615ce7f039a45e2583c69b25452b5656a88f32a512b6611e8098946746a48e8847b1d4523660e58c6c8ebf1d7c7b1455f8abe53ec6a746158c2a236436449278c423b1c0138d648cf70e6c1dd8f8685d700d40918c8123f2022417584ce8c5b22542fc94d888670a94240848304ee18b4219867b00d2471c8e08fb7084119ee8cb85f3232918b6240848304ee1394219c43300d23612219c517238d0a967168277054a3a7c23e8ead08663a9c2f9cfb70a22109c0088013195910ce219841f1d6910ce2f98e11005e0a9474f847d1d5a185c13b837113c2140c2a980811c8a237c410881f08661fd446e923d0cf63dca2f9c2a51d3e11f4a718eac886f185c44b888d1046238456c826c854b0a9421b4003800609b2152c27700d23a2431693e51a66011420f84e50846108475a8ea70022004c2fd85fd1f6e0dc423584f71d5a121c29485f3054a198a2f9c819103e1f2c46e843d0be6242a316d46d0a3a3ad446f84330a163a9a219c81f11ba0dc434c890b0a2e3ab213bc45f25fe18b423d845f124e10cc519866704ee10de4248e1084ef145c2ee88c127ca148cabd84e500f617ec2fe8d331d6a00440098ea7090e13e427b88df0aa614a429788191d1252843e5886f008a118421b809d04ee0b941709367063100260178663298a0024410499181a2264406a4ad98cfa3dca22fd565086728cc30b82550c5a11ec23b866708363ab401c8ad926fa212427e850b0a3a36247b091d323be00bc46f89e10d32206422f8817111a1f24270803d0a5210cc114919695b301b48754a338c5a11dc803862d08f6559490988c08c5b44dc4248f4d15b23a5424191b31466469c6628ff1061636748d6851127ca375c2ee88c10a4601ecabd85490bf246ec243800f0a5214bc46f91872942206402287cb099e10f41de862d052240f256ccad910923d3256ccff126fa00e4a4f91bb2af6142c8d991ad0eb627842c38900946712ac493937d08fa145c8d949e186e2185434c85032a4e17ba4dcd45b1355249e49384812575249e5838e9e88b7093422d45e18bc24c5247dc41d11f510e6118843890570f149ab47378f8620aa2c6c58d0e6d23d61cd801a914f1e9c56c4805a7920b0a24fc7a9093d1e0e12e87828f9b102ca7646dfa4ee28ca35ec61b0dbd18fe14b9142898f1dcc26344d3849a370a22dc25d26610ddeb4689e086c31864a684351a6365cc219ac25f2b3d060e1e9836082f712c459d41798e8e16cc1fc88aa828b442c7f440b58da63fa2012cb05004a2d4419a8b4f00da2ae41f380b51696116ca9f8cb1141102d60128b51066a2d3c05a81450b2e2cfa0a2c9bd004a2d44a25886511da0cd45a786bb1eee14fca308b42816b57244de402586a226e4b0a806d1572155c50489bd066a2d3c7bb829701fe134c59f818306ee219443487fd109a22e44058b0502b60f942ae83ad11e21af4907817b02f201940a280b1004a59c41b9812d0fbe096c255938b169614fc05a89270f910dde0368ab90aae282419a8f7706ed060e0368ab90aae282419a8f77030621941bbd4f71609060e4dc806d1572155c50489bd066a2d3c7bb80ff109a23b43868b0502b60f941d688f106ee05ec0c144d380da2ae42ab859914110d460368ab90aae282419a8f77137a570c58243358c7e2d2c2a294d5066a18fc5a581031412151459f85990f8226f4582882b168e068c1a887cd100a1e1445384d311ab150c5a1482b8e8a53923e6c24307ca4dd4956463f866a01b455c85571412164c4dc89bd160a1efc2e8824307ca) (q (ReplayFast.packedGroup 6 0x1a8c95f4515a906214c451880126c6113c9a5444984864efa023c0470c9910ee0359224869300441a444198c26497a208c3f5081b0b3418940e18d224e5c0708fd08817170c481440987420f860358f8687931b4436587e0859f1b4cbaa40c9859e5a34370904b1fa2032419443c581de5a349f8827d0cee0b3c4aa86e11fa10da613e93f1059e4dba1a4c01d2c250ca6b7c923485fb1e8c345814485eb056c1f283ad11e254fc1078065095648a40e94095867a025490342dd8aee36846cc85052c3234fa16dcb972d750b6614b801b1aa909eea2096bd04f50b261648f37262e38141648f370c3a0b644608f3485b3120c79c42c99d820b2479c864305b635148ae82d91e620b747028cb308f6206479787cb00d2376479642dd85b23cc416e8f351d820b6c6a280290c86457479c82f5178220643e5931b0bf611dc79780692506337c79642f59d820b2417a8f3885b33ce416c82dd9e720b7479895650902381216ecf3905ba3cbcab2847b1c090bd617382f505de3b9a16ec2db1a8a3b041648f3900d23cb45cd82e7061610ec70242db806a3ce4abd8f3505b6120c70242db80d63ce416d94b5006a55ec79a84771e5e17ec17542db806a3ce4798957b05b311f479a42c985ba0b2410f8f3685933ce416d82dd05ce03fc79c82c91c0a120479880691e5a3b04b0d8b8f1a890b2616e82e701fe0b6403481231e5a0b246a242d99e723cc423e82d885bb3bdc17e8d4505ba3b0217ec06d1e72006c04282fd1e621204239847d20de38147978f3527ca16bc93042fd9e72048c70284832af63cd216ec0ff00ca0b740358f391e6204b448e852d08e63cbc930930f0a290b760148f3905ba3cb4b178f37262e368c70284831e690b7679c806905b73cbc23d84771c0a0b66ab28f3485932e3c760429b80e2590499b8024851f278c54c83e913e5043e03a88010fde043ca1441db8382056c0ed966c84631a6428187d8845b277405b8a3c82170b341e482250215089e03580391cd9087e98b831883531c9c9e14149ab5a29aa03ed0df0c4e431a02dc06b05ce046c07780eb02920ca452f83c500b601f40d482b905921f520d4c0ef05ce05241948a5f01d60f1402d807d04560bf415981a90b961f520d4c0ef05ce052452f80eb05fa0b74076803905b501f603581a880b70b9c0a480ef2d7a01b408e805b045a3e8202dc2e70292297c2fd860101de03ac16e825f023603c408e822b044a01f4214805b0072373ca48851f0a160c240aa83b71abd01f6036818101de046c17381492d7a047403e8d9f1b2e11cc6ca41818c2e184c878407d80d60b9c0a48a5f0c0201b408d80ef023a03ac10e8225043e08c403e80432046178411382c3100a47d479d407d823a01b40a4821f0462438401480eb01de046c07682e7017e03fc03e81810fbd08c607782e701d60b74036811b023a03fc1848231217a0edc113909d203a4a5c1b296c31dfa07cc9154231861200a41738a5f0c0201b407780eb043a089407f8ca9108a08c479d90b920321784b7f82c2846303bc17396bd00da089c239901a844f01ac52f860101de03ac1e280f1043a08942f082fd058605b44028226843f01ac07580ef023603b41738149017e297c30083c505ba01b4078811d043a43c418490c1076e087c02280432196408422485e105fa490cb6b816d044f1d2c3b98c12817f0a5c05f8d54843f428c07f926523fa0d9c0f980910a4e43ca0c0c7cb05ce052452f860101de5af403680f10072060486b8c9300b643320c0c2e701de5af403680eb061211f423980d721aa07e485d4149823603bc07f8d7f0302087c83181491e822e2442281810292047410e85e10c022ba403680f101d63ea4239846b1f3d052608d8d7f023a2ba410f906308a2060417b806d01fe355411382570c5208c47d48f810c1e425433489172d1a32a44658039102e52440138ebb2a8a05247cb869f1f4508c6021862901fe00a4309807d0fbe1f9441288d322fe19441bc870518b1087e0358181023635fc08e8ae900da03c407780eb043a089407f8713044e010c9698b89089a087c1168029053601f43ef87cb1242417417a90d6845b3ea42398f9e844f01b4809421f80d619c423589b70353489432d4181a62e01ac08d949f02d905d603a894882670d246c6409d8cd6027207ec61900130dc4004406b851e09bc07e806b05720386a5682ba80d701ac09980e108165b941d0406b8302089c09981750246038428b851f121a14743cf87a70ef253bc03587af0f561514b758826830305d4099822d044e305c39e417581fa0a3c1378231043e0af430e8766826708c410f80e102ea04cc097884901fa0a5c3d794ef03022d64417967b24ae4c6a0c0c0e10a16147428b84fd184a338c66d8ce917f6172466b41758f3e087ca78413380d610343d780fd0f3e273c2058ae302fa0384147826f0f4e08c44c085170a3a04cc15e806519421de4253844312ee54f2099c0fd051e09bc11687ab0c3a52b415c873105b2196207ec0fd00d6103478540fd80362264206828f04de01ac6df802501c213f42048231043e102c5059311131e1d9c53184ab280202c4424803901864c5c2fd861f03420b94a6f83d30a2e142c9bc8d6f09861f1c24290931932326c60c8b9d17de32742ce805e81c301ac20680e11e16006c9be898e81c3) (ReplayFast.packedGroup 6 0x173e0278ba689bf142c5ea44618a163362005cd171876173c01486170d1e2f8c98b8d110552002c40c864d04d1002e67593171a22171c2e185c50f9621bc4468c41197201a4669937d0cce118427e84770016341426f851119f11a3e3478d11254e314c27e80190d4a206444696750a1633e2352c5cf2c623212347c30b0b9e33ac2e38bc310321f2c620847b197201a466945cf9772173c5f184832c3a34122e7c5cf19a6559423b8d048b9f33ac09180310b9e5702326c06d1909173e67593171a2201a465c82e718762e6c5dc931b0bf60baa2e6d33d28c913d6a888aa2855f006c12682ae89e7374c6f5847b1a5d116e1aa88c906ad10c624084731d210fc627a842285b713946e542c1848e4e92131d4a105b50776b06902b0636010208bd6b9022d0516575804183ba098c020801b07e25a34160869102e64ffc960845b16ce03bc00d931108620b44137935909e615dc35287450b9a173c3e08ed30289173e3df8af705ea173a2e6d16f0aa113ce5138d2888b703bc34893592582006c98884ab14221294608830f01021d148b783a7144e36aa160c04100360b02218c9c113661ddc4c642c181de4df434b41dd84c603bc020801b26220b04b0380b11386284c5b681dd161d0b0613180ef0082006c98896691386284c5b68b67161e55f43dc8e6709560b021f8c04114f5098e020826314f50b060588a10855f04b402d813084c75d1c1318b67167e12e480b426395960104ba389c3167e090c16088650ffa098c54b8b6084c75d1c4e18243058221944188b3f00f2150cafe82af04c62c3a160c40f2b0a0fa45b681031425010657582c100810f2626993de8583531c1e482c10502050c16142c192aa348416043c9aa4a0944064d37d209502f6a5693f680830104575968d019202f41e4937d2e8e0fc49ff8b5920b25d0a1f8c12d174651ac56543c9817a03bc070d37d220102f61e480e1017a4f941de40bdae8e177485883f1142602f49be8e4c87e327ac2c3859d158e1cdc56643c9819212acacb42fd820615220d4c24d278e048c21840e181de03849ef83bd2b790386042842281930f4c07080c905f9038657d80e107a606e40d482fd85fa0f8c1f58b1085fb2b341f38a9c836b052c01041a9849a03bc22d943927be052c37040e181c20fa497740e193d60f8c4fa40c98c8a2552020caeb01de5a34020824d1de2032c1f892c3006e021448682352ae201ee0c594d280834f9457580c904fe09f4140804101de5a340708657121e181c03d96072116523c18c81a908024d6416688030d2240d410285cd0a9106a607786f3254101ee0d480ef0cae243c3788607056609fc1409369036a1bcc33b82fd258213cc03d872d0a9106d604881b50f322c3a0d4c0ef0cae243c13f83c90c9a06a49b481b5062506a6a4792bd063103860208aeb02da0f24a8082c28193010457593e512aa0af4070839b0352277a020d68d15d61544064804081c303bc4aa80e10659032612880ef078a09f44aa83490f521a3c064837f2d220ef2064c083010a4f8a020c3a100824df418a404184a2010406447e587a650423d7c7e10fc900de3d78033006e04a25f7cb0f17e22daa5f5d4ad077a19825e4cc41008a300a5e0d14d1cea11e489c4ad5ae022b5477f84ff00310d8e45d836297630a042934641ad1a0af46508640973b01546f447b18a161ec25ccc975130a24f4315897c97132ec45c48019171b0d940004b8986ce3c225c1cd911f3242dc0148619184209ac857881f040a2374b904b7f9b2242cc22790aa95ff1ec429e4ae3936e509a3ddc7950f750eee1c083ba95ab5c04280850521d12a6661e80251bfa29b6477844b1f690b7616e8d9a94b3220c52c90f72056443c0af801894b3220c87b90690d7e40aa2afc15b1f7608e4990406b80d6157a175c06b05d5277e03589de8cf701ac33d435d80d60d72511c06b261d0546035815082db01ac0b641e980d607a24f9c06b15fd278e03596d489b701ac26d49b780d64452043c06b010d0ef603583bc870b01ac1c2463780d618da1e0c06b078111a6035846889d701ac275419f80d6067a4cfc06b1f21264e035935e931f01ac606492380d63eb2176c06b05d91b3603586cc924301ac999491980d6355a48bc06b1445240e0358e6c886301ac21846af80d61aba47ec06b2c0523ee035912891e701ac78d48d980d6311a263c06b098d079603581e4893f01ac24f48d380d629b235ec06b0d79233e0358a58914701ac899414b80d6052a045c06b0115134e03584d2913301acb8b487d80d6264a429c06b1ed921160358f70904f01ac9ce43cb80d60f2a402c06b1b7520060358c388f0701ac3c1434f80d60d3a3f2c06b225d1c8e0358722851b01ac14647e180d64a4a17dc06b05f51f7e035887c809301ac02447d980d6592a390c06b0e411f5e03595d68f8f01ac99347b180d64c222c1c06b0b051ebe03593ea8f5701acb4047a780d637323cfc06b288d1d9e03589188e9701ac467472780d647a238dc06b1b8d1c4e0358d3a8e1b01ac90d46c780d64cd20a6c06b02991aa603588fc8d4701ac92846a180d61c6a33bc06b244519c603592908cd701ac90f466980d61ec211ac06b046919460358d068c9b01ac19386a08c7713dc035954f0d51172e35f80188b9301b403a899e85cb01ac88a82e48a4f))) (q (ReplayFast.packedGroup 6 0x31c09180cb09560934081812f0c06181c2fe86091a82248c90593370c7e248417683231712491a097c07b0f020fe400f811901da13f402d811d019612ac12681030eaa07044678b89025e42dc84c8f991dea1864017879481db03b402d801f0182031c08e807b0f0221f4b53818b05f904be036878107a64802076c01f018e4e3203dc05b003e16cc063968d0182047403d81e4803f0934081801f0b664f9448f401f825e0fe41e9855700b60934081820127be523c0cf80ef01da03ac0fe801f2e6e485c71f8cd1007612ac972816d0e0e251416c8f4102e1007e100824d291e07f400f87f684035a3402d811f0036020c042812f049a5afc0fac6c70fed04be126968d025e16cc9f288490f3904be8fb8201177a4f7a02dc24d00b604bc0758a11025a021494786a303ea2434b1d968d2e6d07d62d98422823307cc0fa405b8232032c02d92df14bd016e063921900b50a8e32b87190ced016e08c80ed0b86016c19d844480b7046408d80c70b82032cb469491049a527c9be931b02d217e402d816d0bc22da455182a32e32574a08cc5c7023203041268a0b02621704065968d0dc2052c4248103293e2ba47da8aa08b8f03041268a0b0262032cb4686e1029650e447c8d4082330934505813101060304063968d0ce24f1c42481030b8e04642d985488b8f1704a4345c3849a03c450581312d1a170a2e0c24d0206167c2e080f1141604c449585c38b8a078c0fc808301e20304063824d0dc219c40a6972b02de170a2e2c08301e20304063824d2d1a21249e3867102325cac2d585c3a4fe577430094d68b83040c5ac459f825e03c45ac4567ad863e845a097188a23453c7e4836721f1137e6c986da89b72e244b393dd156a45b2231ce212e9a13a417844618d3210dc270443da36e46ac5d48f4a886b078c26d42eb8246210210ac103012108362d281b3049e07f2005c41f0b8e170c005820d042a21245df82eb254e4f945e28bdd170e5a1440c87cb111a31045e784230842003c2fc84470bde14bc5ea42eb841a085426f820d042a21245df800b17c2170c4f08bc4842b10d410a931700161714ab2937d0a160bac21e846119e633d46768c2908ee5a1465f886f103111860059683112e208c231846118fa33f2231c00b186e5a14685446180161a6410a85c30b8a118423b8c331846159c0348c1e887b0bac10a937d0a16559442493170016170c2e28c0b180e2ffc600869908ee159c5fb806917e50bae10a937d0a165594424800b0b8617041758b8b18162ffc60081232d061d6c23b889108c62fda175c21526fa10f409182eb26fa142cab2800b0b8617046148c37185a5a0c3ad84771122308c231c8ad190207042cf42eb842a048c9be850b2aca002c2318cf505d633b2231c371005e191c0e094e685d708549be850b263617ec005847708c20bac65f44618b86278221ec00b0b862e845da89e1172110d627e937c84bb00e42888422842b3394005820d17a600e410a84350846170c61389e108c1085628f84e52c323362106c20d19ca08542418cdc842b0834672821519b211ec2f98cba842b120c6ce8cdc841b083446486a500160854b0c825d0906300212ec00b0d4a2324106821509a21bcc32883710a161bc210ac4d10b8e15dca7185f30a2219445fb92a708424f942118275198e17f45d28013103213dc3e58c410a5e1a3a106c8c90b9e1a94005820d197e5a0c44b882309063304a718bf704ea308a106c8c90b9e1a940058069042a08343c58463098a119412e85c50b822dc212ec78b04ba5a0c44b88230906145c28f8c2d04ea300212ec541194e200c625825d24ea33ca12ec803189609742e385c50c4e532421e8ba7007a00d45d181bb1bd2062c39e44638a7e118a3c5c5c5254e4f942728cf310622e9a231c7370d4a02c42e385c508c648845ab867d062a2afa231c0690162171423184c30f1625f42e280b914311e2e2d291f9049e5992106c5c30b8a2dbc034820d0f26120c3c547938a7e13923c5c5dd19d9085643b88731046224cb4184830ca233b413a94e317fd0836a3185c30b822d8c5a28b2b090615045bc89c70f260854106887710e6208c4498cb32d0630a210ac5171955083610682150f161714401922728de5324a0e48c988f61a92401c5c70b8a40c2378c5c7185a200c92745cf89fa1bcc00586a50b8e21242e786f1185a300413a880388f6206466087cb00d24a9c9f28cab19fa31045d546f189a2212446092a70be655ecb0e85fd002613dc29788c910061bc2464c47b0ca1200e2e3827508f620646638ca519de2e922e7c6a500161bcc27e88490b8a200c2818ced18524a9c13a957b2c3a33cc23d88190b9e32fc437c7cb00d220c6a648ca6900713945ff46f389061a92378c47b17ed1a9600586a509fa1bc468085051092302a378cc370016171c46094e3254e55ecb0e84e50bfa302c6858013176a33d427b96850a5e20646778cb48d4b17142e086a5196a01a466684791a02177428b8b5f09ca14bc67a46a58d4a342c00585c70de234044248c0b186e00ac0e683710c8e33d428593e5176a31046708c4e8de317042ee85172c3a2cf42278bb48d4b314c30e8c0b118200ac68081cd18a6302c00596c7186e33d41b886478c8e5a0a347cca50be632aa328cc23185a17cc614464d86162f0a2b0c5610ca1) (q (ReplayFast.packedGroup 6 0x259a079c7810aee191402c88490062007c081831305ee0e84076939f045d017663c83a080b31cc43e080fb00620e6c00f871d0aae016407981690b66116c097805d00e20f2a097c7c101f600c41cd801f0e3a016407981690b66116c424812e82d31f04b4681690c8103ce2ab80310f8203ec1cd88490bfa0d5c07980711a7a04be47f812e81e700c41cd87c101f617f41ab805d0bf601642ab871d10920a5c00f810307c21d141e580f3056206740cf81710661067e47f87c10eaa35049648b3523ce00743d88ad515625bdc1b1881f11ba070c72f847921b106760368e21030a12ac9fe84b6830b133c7da4171844a0874115829303f901762ab88490f020724710812e80b3155c01887c101f60e6c424801f020608bc0ce83e10fae06143a282df17a217e402c963702e1016602c82bd1bd2014c028910510fa38fcaab4059852a017402c887d1a4d067601886451a7a07c40f3961d1c75061600f8557006208bc3e080fb0736212408183e10fae0b7c5e891052aae4c6c71f41718aae212408182f7137603b20b4c281124504be00f81030aee44144fc40f39a7a0cbc19980f3166903ee3a395ce810f014ca0c40318aae00c408c808701f607ac0fb8d3d025e38fc1ce83a722de1f045718387040104be01880fb03ee34f4043801b0232155c00f812f09fa05a41ce83a722de1c144538941263a36846ac8d8f1c82348a097c557003e4c7409780fb07a6006c2ab801f020605c451a8ac912b250f44308857035a30bc03989a682e300c400d80fb03ee155c16e801f128104be2ab801f129e48e40b88a9c81f700c408c8557003e040c19e9637025e1e042ab803102320cf400f8103263a3cac9638a6e810f00c408c8557003e040c043833d0f0215dc07d412f929e2a8491c933b153903ee98e856927b9021e01881190aae007c0fb931d216a42c42418e4c806304bc0188087262e51aa043d49b006304bc03680870f8203ec83184b3025e021c3e080fb20c601b4a15801f006204bc043879b0f820fe407d806d030a418c0818a0f05b24f5c52d4185865e0e7c831806d285503ee018819d03c607b42ab83f9025e021c036801f02061d540e08be71a8247ac3008607033e48ec467832501f60b6488e8184833f23fc05181ed034a00e40cf41a585b229520cfc32505f50676043812f0f822cca0c2c4cd00b5021e0c280870036479c124819f033a0de4097806d0062155c69e877920c2588c10082090349061600d8249033e021c0ce812f00da00c41fc83d30aae007c081857703e20a0cb8a80e3045606141c587a709b50a0e03693d720b25cf4265820927fd09260438e3f025d0696097806d00620fe41e981030eaa07045298a47287a218442b8249034a2c1c282916c833f021c097803107f2155c16c819f0df238fa0cfc19d05b2067c1c48c8681170c940458778833f155c01883f9025e067404382d9033e01b4104801f0eaa07041e586691c7e2c7442f90612c461d0c17185052d9e479c3dd419f871e1e9c3348e3f003a4f62043c103003e04bc036803103f206742ab83f9033e0824141828d0ef201b4104808685271d9ca7f408797fa01b40438d7f126e2c0a146c01f02064412141c12f00da0674081803107f207e40cf820914a906960008ef31f2e428430c85050cc6344c40f81a50fa509261fc8a4707a60d0c91d927324122942104c8ff07025c920cfc2d91a7a1de43a28bfd065e2a0c5438a63058e290a0cec19d0f4604bc01883d30aae007c0818d3d0aee07c40fc81e70f5e0b649eb82d900da5cf403688ff1c7e19bc4f6419d825e01b401883f90aae040c3eb819d0e8a1d0c0cf82d904020cbc47f8a53148e29441638a4084031e8450f84390665067e097819f073a51aa0cfc55700620fe4097806d11fe007c08181ed03c6350414692c11222132c574419d8206007c01883f9025e01b43eb87790cd215dc0f881e7033a18f43f08292833b0f4c16c93d711fe5cf2097c557025e007c98e412f825e23fc081801f0aae00c41e983f9068648ec9048201033a04bc123840f10c2215c0cf97250e620e745c98546840325744a9895b287e50f20d6c3f9155a0f4c1a1923b24e64824563419f947228ba0cec12f074e5c92097c03107a6155c00f8103129e2a84a1e8869117204ba0b8c10326762a82097c103154212f49c540bf82062a842bb84bd265d00c6018833d0f0215dc2ab801f02064c740764031806219142ab801f231253fa018c7810aee155c00f8103128604bc058878f074605c417b9505014630140ce80310cb602fc52a41719286253c5508a8f0f7e0922097c1030aae1e042bb801f12860cf4076c3a327b901ee08184ce80b73e8477e972721c5007e076812f0a4203b409786cf0da601ec02d801f023a0304063824d1fba233c0b883a1074e067c11a887d035a5a349da915b050628020cfc0ed025e1b4c0b883a70742007c03d805b0246528c402944482e3016c00f811d049a03b409786cf00f63f7446786d70da6032c09184ab020618fc0b8819f29460f4caff8e1900da08220cfc0ed025e1b4c36b805b003e048c065863f023a093436788cf00f621f49da8a45072a28b20b8c12317e904be03d805b003e047406080c70f0221f4097812313be482c2ff931a825f007c02d811d00f61e0443e81e307f2046469e92e50182) (ReplayFast.packedGroup 6 0x1652160c61d264a52b4b1083bd118234f498b8c53291e2434a1b8705052a056495386fd0d2a217cb9284fd2e510ad698b94ad123e0a5638a93248527124c262428d8b222a02143d6f50746162a0c2c9c900a60612141d68d1436063c129890284971e8437a863684930144254421792ca101c04a42098802578420342018cd2130445141f980da0c64101871083ef1d6c2d841f1a36e30d48e541a5834a23da0f5d16b22e245a47ea81ad805e06b20f2cf0521ce009c0f241e79c5e384c75b91e7035a3aa20f2c57715aa3c1487a81ad1f5107867f981ad1e9d070e7068e291d56198c40f88dd06e2395c754875b121617d403685b0835b198c41087f5103222341b88c210bde162491e41a58cc6207c46e88210fea206444683710c3204f434c8c2109c248f42fb80ce833f5714270419dabea1aca0c2c05110f905c6a3183a082d301b45304137987a0b34710412fa3ea598205ac54f016a152208cc5e704a500ce0e68efc8063004479f401f8066155c018801f2d1a040c95a812f07f24c7409b8119095613344a6966b11e5046695a931d003636d48568119223a0ba49fe8bd8826f00c401984c7025f00cc2ab801f263a00c401992b50036155c00f8a4510e904666da8a3c821f1bd433b4101a14a3ea41b28f048017002c09b40f380160402076c00b1189038e00587dc819b002c10b408780161f6a02dc00b101d01660058904806700cc02c801f02062eca019c03100661b4c0818059003e092c36f8869010e016c35a80ed0162038c0668977099a53f405f86e3011642f2076c33d28d6153c17f808a81c700c401986d30206016400f824b0dbe21a4043805b0aae1ad405880cd186253f432186e301160bdc52280a30a1a153c1d094632d8a10fc1e7939b279503365a68983021e2732045c7730eda19a2043c059006200cc369801f0206092c2ab86df10d222e4795938b15ad01662ab801f2c82040c0368f2b006200cc369963f0f7a3884117808b00b61ad4178953f27160f4c1ea88b5276a23b4385895f155e26ac554949323f606c49f98157016204bc0fe40339b260164066808b00b6155c018801f2d1a1f0436886cb0afa021c3b68743250e080c5d8822f01c60e6c3eb80331545038eb4687431b161b4494382bb05860a1c9cd40878062016c390405980b200449c6803080b3016c2ab8031003e038c71f82f70ee61db402c86692956021a071c0e300b6155c01882e30e861c849ed40e38116016c2ab803128724eec1fc857d0daa410c05187c127b60b840978a44819b03345528030819b00c402d801f17d25a34a0c82c3057218d435e9690817f01b49e8408b80b600c43b5872100b600c43b885b30e96187c36e408785860af4391957e80b7007c08180870996022c02d8557006218bc95380712d1a182c33697128117016c018861b0f461e6c04586d30f3d022e018805b0c3610a2043c0312d1a016c30d966b08a5016e018801f2d1a016c34686890c16040ca92805c80b7016c00f805d85762e74161405b80ba31442ab8031003e5a34045949d01c6016c03881031c7e12dc264808681175354018405d8a4600c202dc031299a1e8c018801f25ba078c0f6805b0d161c5c02e888280b74b740f681e3003e022c15e805b0c71022e00f92dd03c607b402ec6a32735016e15e94450ece1f3202cc66b11b100ce71c818306be3aea018c5570062538c019801f00ba08bc02c97248067007c02e822f00b2040c88284cf215900c602c80312d1a040c3c0807b07f2022c019923b1e2100ce02c8033003e0174117972502061d540e09105099e016a045c05d2d1a00c43c083f900b201ec0458bdb06ae149415d408b8066016400f805d0062040c1179725052e070488284cf01f500ce0198119003e01741178103099625dc043d0e121ba120c72a40338f02022c01981eb03c2007cb468087248a03d2043c0870469022e01880590116004490c82c281171e04972805d00b200c401d81eb03c2022c17689070ddd022e0f581e113c60624176405d80b2155c00f810300ba0f4c1fc9399099a25dc14290ac80f71f04667405d8f0201ec04584a50aae01742d58059003e040c4bb871f1c42434485e8fa1242a2a6a045c5ab1b0e4b04362407b803e4b1a02ec01f02060174a9883cb0ede1dd42d58103098a4b049ff95cb161a14ec045405d87f20fec9fe801f020625dc0fc81f707f60f4c02c973320b2388405f4059803e040c424805d07f60fe4076807b27fa01643ba876f12ee03cc7108071070a3ed202cc0ed00ba0fe41fd807b27fa033402c88490062007c0818d3d025e07f4112955b066209f44c98977030a3884079412f843a1c2419940f380ba0fe41fd83d3019a21240188297003e1d540e0905900b63e8491d971901f602fe05f894e81db007c02e83fb045e0fe406680591092040c03d80ed20b23e84b8c83c681db3cacb82897680f7007c03d405d803e0334424810306320cf4a29805900620174101857701d90336079809f019a0fec00f94fe81f723fc7d0909d1dfa5ac415a8eda81e7033402c81032ae621f2066c0592d1a1e0407980a301f607941d0838324160e1ca1c80cd247d03ee06d878101e615dcb1b80b100b22124018801f02060bbc43d80cd01f604bc0e491f513e60af2097cc3d25fa491452c40fb87462c7c88287bd0582))))) (q (q (q (ReplayFast.packedGroup 6 0x377c0348dd487171a6427e830b13fe1c1423d85170a3e142c3268819111a5714191438386ee35f41b880691e950dde7fc80691fdd0c8e21e84e100d204f47aa4267a3ce34c47078eb11c5604f402f869906e219f421b812b84ce52e2086c12b23da0ddc08683230a2e147c27e841f070614a4240847d071338ac7078eb1027a00bc1b88460870f0934b5f438386ee12ac1c2812c857f0ef415f412b86ee0c8c255853f090a0e0c078812b070b52d42fc94d687070c8c29f8273064a328415e83230a2e14fc242837709560a64785847d090239621bbc10d06460c9428b851f0956107c01c931b0bf2564423e83770a7e121413994d704520a6415e817301f2272478581c110fa3e948778f010ec224021bbc323064a11f498d85f90bfe17ec01c85170a3e142c20f838308e60dda1c1d1ed0956006c457852d1aee4dec9e280611e82481460d80c7253249ac9b04377a3da2d64ac8816d00ae535c19887ab19961504348813f21a90d7e3cd882e86635644255805729ae503c29f91ed0f56332c9d0410d86460c9428b850b0956107c198833b021a11f4800410d86be11f48e98de7054e11440868a6b02da25d21afc47d21c90cee98d85f92b2217fc2fd80390a2e142c20f80570036535ca07853f0a82328408d87ab02425a8426981bb19962c949d094eb1a7a585c37e90e486630c8c28b850b06bd0c9630e863324321964007854129810c8e20f937d0842108c272848d2c764a9c9f291e70bf2183400780112b22111c299852f064a0cec198832306bf120423e8ea486771204714432386760c8c2408eab1c1a5a1440e881b11ae1f3c32785f106be01b472b435f8b624d5421887551cf2126c24e88fd11f50cee2408ea686630cc415482a717ad0cc62158432864b139495393e50846003c21085f9088e14bc9be842b08661144191c4811a5d0bfe27e850b0a3e0bec22891dd23b2478c0d68f6685fb107c8e891c905fa13f4285851f238606b47ac42fd8842108c27285f9001e53848e142fb9bd635446fc81ad1be10bde01c899085eb26fc258893c85df51047e541e583ca367a171cfdb035a45d216fc2c90eba1d7a16bc61d264a4d1c32c428b9f8610ea0a8c1a1019a21741d94047854e184c0234093812652ec12e4093ac3a1ad414593e50a160b8ca5a85fd0c1a13f4a56803504ba039467f8c8700aa0224093811f01260bb416f837117120b5c0a8814e85db45340d68fcc85bf321c176914b1f9239c4858802f027a2eec21b881f11ba0b7a176c1ad05d7120c70f42e39cde451c241914485bf344cb738699019e099e32f84e0812700d4a568cff00aa022408f8127190e006c9f2850b296a17fc2fd860d0bf213f4145825d01ca3b5c71e84c3012604d400e814b08d62f045c482d71a261bfc0e69134812733fc02a96bf0112321ca35806501ca1b840498267062a0c6405689b707a60b5c0bb8371043e2c7a133c0e513d65ba412a802f06e2099c40c881f111a2374b73841d035a04f434c8f73229a44b43e484e10eaa10bcb6442d79f92387c23c8fc485174c5c175425d851636e48aa825d295a0bacaaf428b9f9e09741459153229e4c5c73b848322a90a2e12e914f05ae44c41458bc3171e206407f87cb1bb10b5e034913b08ee4552145c06d216d097612e961d1b7109768aa8da322a63f3cab285172af6230473b84e5002617f4326914909ee2064294852f0f96532489840e585ae0394291801881cb0b5c6d18f2905ae0a2c7908f2705be380c12e80e485bf0b5c23d8f1f0be6367479142d785ae380c79284831e510b5e1458f21262e3c9c9be949f0032142c072428b89560a2a072c6b50c863ca407282eb1a850396791801901ca3c7403482d681cb113c313804501ca1f2c5bb88cd1dca121c91082d7aaca3c7c23b8f2481cb113c46580e51de90a2e7948f2108fa120479295651c05031e036968d263a26545b48323003609bc192831b2e9a0a2c16f82f1018e2abc16b89eb14064bdca9f81450956150414c951a85af01b400f940915be12ac41f40c7848a01b416b82e313d6007ca04824d27be031c96c8adf0956482c0c587b71552215456742e38f7e0bb216fc28b263a006c2a2825126fa1c1a145d31d00da0b7c178801b06460a2c255940913d62b743de974d05ea2a8a145d31d05be0bc4036974d05c62b743de82ef0cc20a2a177c06d049a27ac176c2f51c410b8e16f82f100da28f4554931315b90a2e1d3931d064601c400d8707231226545b48325285e5d34145878300da27ac98e82df05e2321c50382f514550b7e036931d00362da412881730cc2577c383922108be0e9c8a842dd88be51e2163ce171ab90b0671f887d05ed0ad62d982b5276a062215ac24d27725a348ad820302d60dda14ac0730472219443487fd0fde033463096a2843f54dc4da419d927e261c4ba893d0bee25f2001c36d0c321a64a6e855511c2239c44688230006138a01bc091049a00da0accd21052a0a4cb1082c100e20b1c10f861d0f5252b41de88c11a7a0ad410e931718a6523c48694370f4610044ea82dd0d120564b63819c85bb1874a5688c11a7a4c5c629948f121a0b0403882c70c5e2a7c34942c78c3a52b4b1088c1262e314c14a82c685831874a569621077a23043179317291e50dcb78829505821312163cd3d291e24341de8fd1062a) (q (ReplayFast.packedGroup 6 0x4df4210842309ca58ec95391e70bf2003c223852f000e02bc001833d01da39e474d8ea71a5e1d7403482a90b62199c74840edac764df419e84e50006001c135831908f603b40348ddd025a4edc86d40ed86320cf486984f3020e038e063816d129d02be086800126fa139424684210bf2108c00784470a5e14ccac8801101c63a6c23d91a31116126c13388fd015d038e086800126fa139424684210bf2108c00784470a5e14ccac88499092e099c067c5dd015f0f2c47d4007a38a3aac034847b2361000e7148ff700d211ec7f64001821a107c28b800100063ffc805806908ee3fd2001c10d0a2e000400383770cce147c765850b00061a6427e8fa500da02bc7eb836f0eba1852057c51700023e940868ff9071612646b38325200e07c498d85f92b2200e420f843501360864ab08227061e03fc0b68f8f140a0a7c7bc40078a16145c0f8800100064c6c2fc95910bf61834192851f021a107c3ad80af00d2222c93f9283124e3b1c003887d191232047d0852d02e605b46f0816f2a7e2a22057c001021a02bc23b8fea815f07c401c931b0bf256440678001064a107c1c584350932026c23b82192ac2358c7f88f9f044e0c3c07f816d015e281414f8f74819f142c28b81f10002000c98d860d0a3e11dc6b18ec52e0e3f4a003c9271d8e32247ea4003821a40047fb806908ee3fb2000c1f1263617e4ac88039064a145c28f850b09fa043420f81d900d20e2c24c8003086a026c10c9561044e0c3c07f816d140a000400391d31bce4394847829f208d001e23b845f1ba641fc869829f2071000600181f100720c9498d85f9083e043427e850b0a3e145cac881d90716126404d9561061e10d410c822702da281416c82e700d2183400080cf0032571c40c8833104a11dc8dd90d9210e001c81f40cf8002000c0f88039064a4c6c2fc841f021a13f4285851f0a2e56440ec838b0932026cab0830f086a0864113816d140a0b6417380690bfa1d6c02f84771e9a35240148bc3184220641b38833104a115476a8ee3000e3bca000c41f021a13f4285851f0a2e0c940f8931b0bf256440ec800300720e2c24c809b2ac20c3c21a8219044e05b450280ff0bfa1834000805f1ec235347808eeb053e3b6204dd591086a00fa02fc371005e04f434c80390432558411382e70986237ca5c88190e0a22340cf400180d200646f991b723be199c000805f2a25000609e8255189e2064067869f0002017e22a803f869e046411a4003883e043427e850b0a3e145c19281f1263617e4ac881d900d20954306842b01360e3c0018c8f007e017c00c8df3236e477c000813d189e199c34f80cf1031026e28b841f021a13f4285851f064a07c498d85f92b220764034860d013608e48a2409b80d24c6c306842b0136017c8a7409b8f3200fe034931b0c1a026c34c875b0d92239c23b845f1046313c6a48dbd005e3222001c41f021a13f4285851f0a2e0c940f8931b0bf256440ec838b092e01a43068039071e00fc04d80e305920c24a6e800311ce3524411926281c700bc64481ad052e4a646b9409b80d24c6c3068019027a11dc8dd8ddb22ce0aa41b588e4807f10741a1825509fa10ac02f80191be646dc8ef917b027a00bc33382a906120daca628d1304da064c0c881c1038a206441280cf0d3a00fc04380e3116221442ea837d22fe413c030827325320e04b7f853f077a2a9ca749360807f00fc04d8264819f223420e881709c218a42948273209d017e20e82550d320e541648dc122c6515c8bb813d2d0a199c02f8819103e205c3ac8757111a2374311862509c203b444f972d298a525c067439586122424473882324c6237c6a6438f89fa08e48e98f5d23ae379c8d59173055200bc33383090eba16c211cc23908ee46c211cc23908ee374a11cc23908ee46b211cc26b189e207446b823884d70dc41b68f3284730aa4014875b04d6207c46e86c90bea0e3c23b916083b307647a991c51bba46fc8e083710eb65a14154881f103a237446b890b10fe17d4889823903d60e3e1849354847346fc98d85fd08aa0e3c23b91a283b3188498d85fb0c1a02c421581d9047200648e78de5027a0aa41cf826b1a2620640e7888d22e20e54b278d192d6e46a42a9927e872b4c6c2fe8394873f4c6c2fe874d1c920e5622a838f08ee46a21c7d31b0bf617e41c74239885602c498d860d03b218842fe85fb0bf21d6c11c8d4b1eae0aa4610874d1c92115423b8f47071f222c93f887d220d08e69d881ac83b318848e38d7d1bbe472c7aa82a904d6017c34c813d1a26206440f875d298a08e444688dd0bde138406781a3292e20240ec438b890a13120f8c5170a1604340f8826784ce11dc2418e9100d23a6a133cea5237e11ec03491aa83e3107c21583250866351c28f91e70a2e13f4086841d04ce07c429f82731ef60e2c23d837704aa32cc40c882110461fd41c78629072a01a46be8ddf23963d5491e8043027a317a1cac255083a3d2c6ea91b700be1a6433c8814871f4104034903a871710748f38e9d1a62383c7588e2b1c6e01a4b42813d04aa2784021897f1d25099e215843308ee120c1c5838f04ce38940348e2684cf099c0d6438f9d4601a474c438b9c1601a470442679a3e0aa4b318d2d092234aa0f8c41f08560c94219851f0a2e13f4086826708f607c41bb83830716) (ReplayFast.packedGroup 6 0x7fc6ba93c080174df4b55931b0bfa4df4285956510925a3401c9057262e0004005809d2cbe3204a7480d101aa272405094cb099e47b49d880e3291629ac1ad80eda83e2952071c0af14d6377cb9791c6813b4c6c2fe85fb0c1a4df427e81c1003e133c8f693b1013a02bc6be8060815f0c441468a84813b0f4ca4a91f1014a11aca208e191e16159a005d31b0bf618349be850b09fa5594424803920ae4c5c00082f703821e0426791ed012e249c9d8800a813709dc8ee400b8e9a002c0f5806106222acc5424097a0f647c43d18d3680c33fe47aa952f237d017ea26929b1001010e07f95dd1441002e7ac874d00323b1c164832b1ea5001e9c18a890b2e29e2002cf2905da4552001c0030b0e2042001c359169100060718097263617e4ac885ff0bf64df4ab28039083e000402b838519420484a07811b09a6150438d8801000e06ec1738331000634f437e4001800a038c0868001083e002c0219479054e4142021c41f0002043404b80e3000a002cab282fd23da05b4457400ba01a35acb888ffd1f5247b4155816d14d50016071800b012e4c6c2fc95910bfe18349be84fd2aca00e40868849015e000420f806919ee0e2c24c80f9000a026c10c9561044e0b9c187816d140a018434c8043201a3b3c6b58ff31f263df409e802704b20272021c41f0002043404b8849015e33dc01c931b0bf25644ab2937d09fa18342ff800b01c601a407c80050716126404d956105ce0c3c10c822702da28140308d7b05f6017c0148f671e0a3bbc0218edc80c335ec6fc901123c643d484b90550052010a002c00523c200648c081cf01ed0016076800501fa018476781cf201103f66a881cf1be10186076836d000a1a643c0802900c20d8c610881905be0fcc446813d025501866bd82a900c24774a6586fc81f3070421a80f7000a03b67ed917d1b8a0aa40764005800a0db41b78ece800b03e47b38ecf1aa20b7c014800481f303e480497071ad503e609e802f1a2632248ee82a91be103de6fc901123c600648c082a9027a3692071c097263617e4ac885fb26fa14fc242844701f2038c26185e713921e3c96c8435062603dc5e340eda2f20b8c16440e3890a025c98d85f926fa14fc22380f9002e0e14ac885fb2aca00e44248c5d10fa093c96585eb24fe0d7a005c097263618342fc937d09fa559401c810d109202bc000841f23b6400c7af91d906e200bc071853f04e60e1422390491af637ac01e80170cc62064412917f01da470c17f80fd24ca57449338193020a07040058d1281db025c057800126fa038c29f8273209204348ec83851bd6400c20f91db10923d7c6bd8663103220948bf8379090a4c6c2fc844701f21514ac885fd2aca01a424b85e50986179c46989c9086a58dc8f892d9255d038e057841f0002025c801810d23b255948ea80e301da01a467b8deb21ce05b415480c7019629d44ec84d7151903b600080af012e038c20f9003021a47649be91c3067637ac15488af077a451a04bc0af00020134abd8517001e004421084e5091a17e42238533012e3aa42ee91c308ea46bc24d88fc81c747b426791c2812f107c00080af021a013428b961d2af6004427284210bf621247af91db23b237ac8019685103a210c1548ea921ce041c04b8eed05c2125492c85bc812f3aa46f590e7020e01b48ed900306e20c54071404380860c7420c404d815e0004026809701d9043619292a681db3aa423f91c300d211e48d74097809a02bc000841f09ca13f428f832501da09cc1c28d7b23ce079c09a8ecf1ad640447be869904ae010c086813d083a025c3e88d18826b139428f84fd0002107c02680ed070a02bc19282731af6079c8f382fb09ca0c9428f84fd0002107c23f847905fa01a40ec40ed89ca0c9428f84fd009a02bc000841f01da04d40cf8eb31a6a0aa40f3419f883e000402684e509fa147c192852901da04d48f3819f038a11e40ecd1b9237a0aa40f041c5883e000402684e509fa147c29480ed064a04d40cf806908fe473415482fc833f35446fc8371027a1a643f896da826b38bc23c810d9fe601a423f8ffc81db139429f8529064a147c27e804d0002107ca5a803500ae006c65085ff052e0e1c08680ed1c5e3b3c015847f08f23ff403481e0821b3adc23f847923a201a48de40ed852e06b434c8f671c2600b40768819111a138426e81350aa6155401081e1015a0be418a89e881db2eec782404d815e000420f8eaf201247848ea84e50d3213f428f83251ec647741b8813d009a14a427088971046313c3318b931be1013609e841d201200b412a8273070a41347bd8df10086198c40c888d009a1f242f79091012e154c04091b4815f14bc285899a8007000420f91e120124f941a3862d070a13f47b191d50a522e52000c41f021a0004a5a93e5068e587401a80570c5a0e1465085f90bf617fc27e84450a5214d429f85410006001c1c380af00d2532c3f1838908f60ddc8db8383087a3d2c0178436815f00041a3961d27ca328402b94b50bfe107c086862d070a17ec2fc84450a6a14fc2a08007000614a400d829709fa48b40578ff923963a746be847b0d3210dc19140af8906389c75181ad1c15001e078801b00ae00d467b87ab09a6332c0dd84a5274234f409f95be800700049f2862d2c3a04341338cf706750006086841f0002))) (q (ReplayFast.packedGroup 6 0x3aba01cc4ad16aa2d6c4df85f716b9007686d90e31f4206b477e400b8016587498d85ff27ca142c01c80010bf6007403080630036020ca65812328d217f498b805f012e027458489fb162e11642c391a4813b000401c931700164f94285931b0bfa17fc00e806300be025c091961d0bf60184a34806516b2098429f83d1163e2c4c4da8c090c91025e005961d263617fc9f2850b007200042fd801d00c2018c00d80832996048ca34834720ae4c5c7da88ef1bfa2d64ac9844b04c20f445a38b51137a075c5a74063803a539c005405f8036048408d8083029e052ca3186e126d21d9c02f838d19fd0186b3e927f0036048c04f8083037500760e0800b263617fc2fd93e50a1613f4b0e83470072415c98b8001003a006c09181210236030414b93c70dc2027c0a5927f00c203ec03180f680c3002c01c9057068e0074090811b263617fc060801b0dc2052c03080cb00da2e2455140618002002c00e81232c3a4f94285931b0bfe006c9e3809f2bba048408d80c10dc2052c01c82970196007c0e0860d09fa0d1c82b809716b23ed407d806100da220204bc00b003a046c98d85ff0036048c01c8083231e09841d0406388fa11c486b401d80164c6c2fd860d27ca142c27e961d068e00e482b800129b614dc00e8de9248a014402981850626025c12792cb0d464b6493f96df04c65094b23401d811e002e424800b262e018c161809d04c2007c6da801d0072415c000937d0a7e251c4ce894b16fe01d416390f6813b002c98b8db505864df428f920301c9018eab2801d001600e482b9317000221249be931b2b7a36d428585fb00c602743d087a303de47b426794a5183a320469b83d31c3102762b6907b1901018e00093170072415c005801d109256f46da937d0a16018c05791ed099e44fa031c039003e4b9469e8c8101a21ccc8c484d708065ccc343401d80164c5c000801d2aca56f46da8063019602744ec909314d50276000931700160074ade8db50072415cab2937d0a16018c06588af292a027454389f12a7d0276972816f0e66088ca954063915e031c5bf9070803b007400593171b6a00e482b816d000221249be956509fa142c0029473019627745468a6b0b3a424a002c005228d007601c90570f86007498d937d2aca2dd41e189e50ef1007601c90570e6e1f0c00f800b262e36d40b68251003a212498d937d2aca04742fc85fd09fa0f0c3bc8bfd0e8e1abc1748a3d25ca1d54061936f119e2e2419b8b82803b09449c9937c8017002c00e82610072415c0f4401daaca0072021c0c71475007600e800b0072415c02187451fd207a2021c01d0072415c00583bd262e000404e80a10956212498d937d023a13142fc85fd0bfe142ca4a80a3044606ec031938f018a27f452a80430526267c9a740c58ab6507c40340a3a92a0474092803909560ef41a7856f2ace029416c920b06ba03b488f40a1813a007401c905700160ef498b80b100022474296809f0a1648440508a1726f6582ca908fae814303fc53280a1196e35f462640a194ca510438d823713b6275c3df931f11664a244ce89dd0ea2529ca3f409f8ae215bc3d180a5246259fa04ec01d0072415c00583bd262e032c06081b3018e027448e82af1446546ca5e93b121ba142c003409d801600e482b80cb077a031c00e81b303824c5c424931b26fa0d3c2fc84fd0a16559c16c947303ca03da00ec03920ae002c1de801d04c20e9a01fc0c1241621f200ec03920ae002c1de80ff262e000400e84ab10924c6cab285fb24fe35b469e803f008602747d290c91e0243bc8758d9b06e24c2a04ec0b1018e032c4ce8a8714aa27749458a8c80874decb0582dc807f02bc58c82d91616156a00ec03920ae002c1de93170002007400f830513be2edc01f89f70a8e276200ec0010016577401c9057077a027465b801d0196031ca3990e0803b000400595dd0072415c1de931b262e17e4021809d196e16e4182801c813b4c5c5ac93b0808702bc37e82d9049a178201fd5dd077a010c00e8547196d00766be804280174df428f850b09fa00e400e80d305ce034400f80e3262e002c15e9565007e5a3482b8001263617e430685fb0bfa025c0f181ed061e0fd43f08bf9004249ac2a787270e0a4b0426791ed297a3ed458c82a0812f007c14b81c1099e47b404b874d1632018200ec0e3262e002c15e9565007e00e482b8001002e0074051809f013a086c06280f901aa246400f80fd109202842a582c10e0a0a1a07ec01700e246240db40f980720a0a050d565014a0284285856f0a3e13f406280e3262e002c01f82970072415c06a89190382007c1d18b1901ef3c0487790eb1f4a4394308912a818b4c5c00580e30142027c04e821b014a007415e9565007e00e482b839b06fe0e04129854b0fee007c062887d0a165a5c0e4856f07ae316c58c90be81c700049be850b0a8205c201fc03904c255ec01f409d8ece51145ef403f801600e482b93170002027407194e901a22724050809f29e64df427e850b0a7e03dc01f9445031d03de14b8a57025e2a6447f8b051b96315436c8ef9035a29c207ad1f3167230f465e85ca81c702749be931700160af40f681e30fc207ccb4680390a164c6c2fc80e3288a0dfc1c0887d02aa03d43e340e383da078c15e88830e4d027617b824f2d1a00e400088492e12) (q (ReplayFast.packedGroup 6 0x6c042801f0f821ca4abd8e72806f4f9401b801b010a03ac3e185ad20ae39ca075c03704a203ac08f87df0246006c04289a3080e0b2419e89eb01f2074408784f481f300dc0758123080e0cf44f58251023e1f7c4d182c90986006c04289ab02b603f408640eb806e0f442a2840701d61684005833d13d626ac5518adf15ba075c56940eb806e0f44203800b067a04144f540378016007c075910101f200dc2ee80c281f3007c2d78849018503ae00f82510036020c042822501d6047c9f285af106e03e43ec825f01f5043e0ad89b9084a187c75e410d82ae49a427a81d122ca430c03695db0b422a6a07ec5a101f9041612885eb15be2a8c4d587b30efd03f668e846681f709442f5890d0f2e241c93640f98b5e502a07bc41f0e6d033636d95a9003102f60099218816718d40a1403380663952046cb7d162609f44da824302fe02f44fd808d12d202cc55193ff27e22c2416282cd01be2bf451381a102a203343c28ada816726d45be8b1300da02cc58f862b160902ce05e89fb011a25a405b89b516fa2c4c37b80b327e503b6a0a80c581220b22059c69116120444582408d817a27ec5be8b1304fa1fa49f880b32d8a1ea40388aa3161206241c983e9011a20e485c842d160902f613e968d018a03bc3f487a92a5a06249f480bd211503164da8b7d162625a40628aa31c422c140bf8075097e4d9458d83eb02062c82068c01f164103164da824316fa2c4c2ab80b327e22c844b482cd15fa0f6c95488650ffa2af458240b390f20f12050d2b10e19005630e84210142151405080b30c3a10940089317099e13140ac80f1002a4e0432e8a152baa11b40628f8d083e49bc21084cf1f2a038c212801124de12ac06889d32c1e031cafa80d397122952068c4ab01a2034a071c7c11bd9034e4e98fe681a357c480740c58c3a02cc00a8a15296a22fa00ac0a10caa133c0ac84c50c3a109400a8011001e031422395d50e561c6410040c5acf20282061d3050405028605080b38c3a109400893170e621964b2c862f2be2107c5f584cf0166027418a8f0d0bca1e7a04ec7310c3a196431796592be2107c5f5822f262e18749378421084a027439886590c0618bc30096592be2107c5f584cf0166004417080c31c7e23fc55140c388aa552420340b38e62187498b809d0cb218bcb2c95f1083e2fac267926f06320d444d1822f21860e8c27a40af8632031c04a40a3926e26c204ec61d084a0054007809d0c66589ca60810f0cb1027620f861d084a00442109317015e028c32c96590c0202cc301809c816757c424a409d815e187421084250022005405186590c622facb2c80b3099e1f0c334874700260f0c45383d30b5a1804236801f0eaa52d49379317284e149c71f89eb018a132446d80db045614fc1a984fb013a178c55182070b92256c49a89510b0e102a04ec2970c3a108427e94b524de4c5c04e80c3039a2ac2062c61d0842109400880af01461982061cf051df611ec6ff40b38e6e133a051c7c10d42028c6f6874308d902be30e842102b254cc26740a38a8a57da050c61d296a592204fc37104b9027604e851d254d027672f92a7052e314c28585171bfe395c72c81ad1c35025e00d8e511c36397414b82b11c6652ec72f961d1cb2025c725941b0d3602741a38dfe813b2ebc33140979c3622dc6ff86631032209439f83791c36198c40f88dd06e200bc72e8505121606b42fa8e5703ee410ca57406389020a92030c01727ca4a9c000841f08460b6c21086d9002617f427b84f91fbe150c39b805f00c21ae425d898480c312ec4bd405f8976261a01cce711cde39dc0d68e1e802f000c01c91ec800700e45ac800124621ea4005805f0016142c28b800100722d64a3492310f521e6c3d180610d1a1a24a2080030a3e1474b2680630166299c2b888af08da005c1488d7b08fa3dea031c00b006a52d400d87790bfe4a3c0418387042e272a030d4ad243202cc00885711145017e376952a8073000c28b800b000214fc2a2805f00c257cc1e887b30f3648c4ac980ff00722cec5a789bd1686369c4d2898b082e2adc0bf86e726e65044245886100ca009ca8a883d17020c84573406180be151429f80030a2e002c000893300c2510404b82e700c62e645738b4f137a2d0c5048f77082e03740bf80b910ca21a414a8133113e23b40669497211a071c7438e2a812f000403085450a7e000c005827b1c7e2ae4031c4bb173101862a2853f000625e40bd8b9880bf147c00580012a921ac4b8980038a2e147c28e800b0002000c02f95490d624a3cb859625243a0184238847f1d2d0186b85857b25f1017e001806d149641ba001c0032432004400596e30c86145c28f850b0a3a00048f6853f0a8a1f5402f846d05ae5c2ca2182f51e0607e437387e480bf525402f40038a2e142c28e800b0002000ca4a80610a7e151402fc0630e6e017ca20926905de0c54117405f80be488418a829a80c715bc978856c80c3142c28b949500da002c000906f16b20bbc18a4003800601b4005800120de2d648f6974128d1000e28b851f0a3a002c000853f0a8a000c3e183d12726087469e8779094e58e4ac982f52e16487497c815b08fe3d8a001c00b000612ec02f9269033a261202fc0392b25000e0058001004a000cae586c52e16017c23a91b3230a56bc7f7405f8016) (ReplayFast.packedGroup 6 0x1c44aa8281266e5a3401f80c905660ef444188992215032602080c700e22554140968d01920a8c01f80c90c3a5922064c03f020902fe3e0827304962c54b3340418082031c03887e9074200fc0208071018e255413f80ef2d1a02fc12895bd209502fe036854f079202fc4f54041ae9a01042a28041018e01c44aa8281266e5a34064810f0d9a0ef2087c10f002a031c06482c2821f03240638071266e5a3409681050e560a2c38c8f82820b0b0c06340c9821e01c44aa8041020a05f499b806d2e3609ec5ac80c8821f01c44aa8ba3021b212404940c980ca0dd456b4041807e0c6c02080c9018e01c44aa827f01de5a3408683c90a910436036846313d5032612893e5019104160368071018e1fa455440fd8f725a3c3b240fb80da2b7a04ac1a1280d01f6255801680b7002c19e805b2c3a006c03e94ad006a0c6467f8055006e022203ec297296a187c30693e50562212418c84fd0592080c04a89eb0a1607e43ff802f00fa39ec0e181ad1d0101f6ae3881b0f9e00bc241917b205a45cc0d285b480b75874a56917d001645dc2418e7c80af2c7c4da8649162500a602b8248803b016c00e807d21c600a406cc2c30e4a186cb24402980fa438c39480290167187c289407d80fa3bf47d08371000202ccb63802880b700a4b63800100fa016c7d080b32e323bf427e8104816700746cb90df1f42313c40d87cf0c264ec4a6790c680b7016c77e807d8076143c014405b803a365c07d90ad00b61cc4014850b26324cac09680d902ea25ca02dc01d1b2e03ec0c981910052134486f8fa1016603f43f990c700fa113c0868c4f0cfe12d440c87cb29923104a4080df114222943f6805b02720452086c0290a16055c082971881fb03f484e80290a5e437c8568fa10166184c1b288dd0a16153438287292966438a07ec10d005103ee014801d1b2e009c05987f31f42055c07d971902ca04ec84e80fd0a1600a2086c52f0a164b8a07eca4d040a03641c08dae81f70074014850d01f6186c9d8899681f700a428680b30fe600746cb802701fa059409d909d18c636bc52640b3903e00a400e8d971f4202cc871850d0c3e03f462790df0e4a1982059cfa1103e00743318033a76203640598dae805300cc014851d21c500a6019801d00523e84856851f1dfa03ec33140299f42186400e8d970052207c46e88210fea206444690db0d321ad401984fd0a3e145c77e971919164372019d0db003a365c01990e30d323e84014861910923bf4b8c813d0a06043440c8821103e22343fa88dd2d6e059c7b98553038216243aa85bb21b904364248efd1f4200cc871801d0cc642b407dc29727620364059c731265500ce85680b321b600746cb8aa51dfa009c09e850121ba187c95392b30852146486f90bd1caa00cc183909d03063e849d88bc304b6058c309881910424e1c3f383a9075611748689221172e0004a2040b3803a03ec06c80b3276103ee07d92171df903ee07d81058c3e03f67d08365215a318c84e40fba15a436c07d92a721bd03ee7d0861f0c2654bc2148032803b00d4b3b80351e8642b45c983471dfa3e84a5d90e30cc6207c46e8819111a5c64ab690df0c26436c00e82310a2e4372019ce5502ae00cc0e590dd256642f2075c6330cb102ee05c80bb13d5035eaed809101c902fe56b92ab15bd00fe00d8085007e029625580d6807f00dc036803f215a048ca354037803652b401f82cb006e41bc05f80eb01fa388499e83d3014a007c27a80fb21c1029601b803f014a02fc83780eb01fa01949c588b50ffa112454a8e21267a1bdca5689a30f824a5207ec0650f7e23c4a9f89eb07ce03e600f8ade81d726849c588bd10d60414aa889ac817f00dc56b40a5806e2b5c01b906f003600fc03284890aa226ac12293410bb622f4435945f0b6e2a8c1e983e70dbe0b5415a8ade807f00dc01f906f01d62b5c052803f091200dc837968d00362a8c1d080bf01060214032937f268205dc0ab815b13d6007c126918f278e046ca4881fb07fe0d3497440bf806e029401f906f00362a8cb468ad701d6122405f40ebae9a4b9a05fc06526fe4d040bb815b108a4f1c4f5403f814a0e8400d8085007e02fc07e80d7802e108a05fc0a5174600dc091811f024e02fa01fc0a5174600dc126803f0246047c05fc0d71c7d00fe036801b010a03ac5ac9059017e493408d803f217903ae126801b2d42153a06bc4690a9d029600d808501d603e403680a501ae438407e801f2b65035e05280f900da03ac47a803700ca2d644de8b2702fa4d9400d83d32c7a0a3c2e2830c814b03e403680eb174600dc08680a5003e0934a3290e10016167a052c01b010a03f45ac893127fe029471f8dd104f637dc21140a581ae40bc05280010945043607c80eb006e0434036801f097202fc2e690e0821b006c04284b901fb4164a3a8ae881f303ac47a803720de2a8c07e82f101f2041600f877713d503f601b906f00ca438407e801f13d60414553828913510416837877681fb41bc80b946481f30194178974d0f7e548cab588bd110a2aaa075c0eb006e049c08f8123095623d439480f900da0cf418690611c7e17344c98fa9269a0d9c85240f98036048c08f8127006e03ac39480f909565a3407d83d30b6d03ee9e3811f024658ac0d440f98fbe268c20382c9067a2a8c16a83a281d7)))) (q (q (ReplayFast.packedGroup 6 0x425c9f284790a1605c48de40f9ac3a478206bc627029643d205dc6172bdd012603f80bb159e26ac02481c101ae2a8c0b2902881af2b2c07c854501ae2b7207cc19d15ad01264d580d715ba02ec567817f00fe012456f87b901f22b5c2a28acb25d604ca024c9eb00fe040c56b81890092405a07cc5910311035e05d8acf135601fc3158ab8817702ec4d540c982fa5ad4385844928de5d446c640bb8176032456b8aa3023603e2064c53f0176040c56f8acb277a032405d810315be1ee403f8243082a218c471886511da150c3758adc819302ec081859715bd02ee0648add0a8202ecaf4840701d9032605d8adf13d601fc95b886911724924a7c81ad15ad02ee55180bb279a2b5a05dc53f01763dfc06b40bba7c203b40c6870101222b2c3e189eb02b601fc1fe87470a5619a456985a3037a2344a4a80c912be035405d83911c1d032612886a9029d01fe038819d15ae01fc55189ab01922b3c38081a502ca06a43e186690e8e0ff429f80ec819326ac1218aa301922b74373891511360642064c19d15ae031c03f89ab07362a8c08a8adf0a8a040c06b407f833a2b5c0d48103019201fc4d58aa302ca0b3c076407f874201fa064c19d15ae06a408183fd0e8e01fc06483a0835306a455141ad8a7e2b2a0d4cadf022a26aa03fc9ab034a2aa455c80d7033a2b5c4f5880d033a2b5c11e854515ba17dc56f81a900820f4454984c300fd06a63de895f045e48bc3c4851515a22b0a03fcac300fe08820d2c9ab003e2b7c08a8aa2833b06240ce859313d5067600f859115bd064607c89ea83132a8c93c950724f2007c0b240078312007c0c485770322001c0ce81b3049e51420cfc4bb131106760c8819d14fa15fc542419d8b2e161453b4191951a067454681910a8a2a2c4a58a550a7e289453f4191951a06440cec591150d06460c8819d0b2e29ea0cec1910aee062453e857f150a06cc126945083232a340c48545151615dc2c28191133a2a0c29f81b3032629ac0aa8865113e29fc324844f292d06462a28a8b032226646248a5083231514545853f133a064453f419387a64c1c51f41918dce090c2df884b031f055c1e992ca831306242ce89dc83132a340c48a8713ba161c07b8a828313164c4ee418591524cfa0c1c4c5144616f20bdc8450a62534a0bad05105560a9c6b54171ada202020b6c3e702d905be3138629206505b61ed8afc82cf47b400e416587ca0f8c4f5409587ba0252030c4ab00c1058e27f81ac82b312ec0bd40e38da6038a0aac2432ac505462a38db4829f1e6c24f414b854e0d020a1c29d083102ae42980aa80bf017c5a84131877a0e92024c14f02965a340a885d116b203c40a18577095606cc126816308ca012491887a309de055452e81308093050c2e88b59095615dc0a580f102c611940d98a23049a054402481590e8a482427796510c0a05520acc5d116b212ac2bb8143029603c40b18151049a06cc0248465118e24c4b9b8159241a08a20b1c82f0f464d120a8c14b028617445ac84ab029e06cc00f815124624e842328163126224bc2cb892482c70934024857702b215220aad15b02a9056651180f1030e134c0aa41518ba215dc0a1814b029e06cc3d1907b09e205420aac24d0fb24a7a0a8c24d16b203c44c78a22829f164c25c8a08829717448f64143897215e45a34139854a3aca09ac1a309d904ae4ce894b00ea29aa051c0a312c6292200bc015254e005c00e41259d363fdc8c5830b238504861ff801f07f9047630c861723a1030e30f8c62816b133c00e404b89d64f9a01bd0250c0e57d2011c41f0779000e42480232af6479c00193e48053194c6f44003a3ce52ec00185450096593401b91e70002030c26295d5005237a201bc5410a8a479ca5d8003009607bc05a850b004652d42ff80c30036133c09380832d7e345437e808110be0c5401b40c3802e48b2025d4ad23cd000e011957b23ce000ca6d80230112491439787290272012c09d80c30d46255c0df925b0801030e8f3800300963b5c129404ba3ce1ca40018135004632840448b93295a23d4382804b049e030c8f6922c8187000c12784ce8097007c8f3813900a6014435192d907720ffc17380c30096050c0168121024a04740958c0f1d963ee434c86270cca1b0a061c02f00560484092811d181e38c470e86990c4e2fb2001d1e70046006c04180032c3a049c0a5801f2d7e3ec4061414ba3ce1ca4001961d02723b5c08f81270e3a1cbc5c98135295a23d4382813b05ce0c544c9814b08025baca4a8293029e00bc015812b1c5611dc712414f8096053c01681439c26383c3ad8142829f1bf4765414ba3ce000c093811f0e52587409c88f50e5e04ec18a899305ce2e8c5c994ad0e0a1d543bc8d3d07ee19cc4aa8b97122e15043b4804b028600b40958ecb08ee3b120a1cdfb06c2380209dce73080d04e63c08203063204ba001d22d00064f948f34135adb2479a097c9a3080e016a095ce2f00563b3a092cec9005638a2090cecd005638b208ece2300563b0a08dc3e70d01045608a806d02362b5c83788c32ae9046e036811502362b3c29f92c51595046e4448115822a01b456e4115822a15147239746822b0bc403683e720de54fa088c8c32909043e4418024820b01b47958e2100da0a141f283e713d6007c07d40c980e20f82020c041018e) (q (ReplayFast.packedGroup 6 0x21843fe88b90fde215c55e948510da2d845b38aeb0a862dac48d89892a6e2ca4b21820f04160d0c208948d166d01663fe889f11da011604c934b008a0162065c0b112f62dac4e1819f167d0306058818912f502c659f80b116da05ac094818516ce150c0588b6d0f72270c1218129082e21943fe8b3f030a2d9c4308b6102fe4d2c09980650ed20304065931102e6036c09640c1938602c45b687b9167e2d84094817f02661da40ab818516ce090c0a2831b009210145b292cb041a16941ff80c1032104a60588b6d13862c3ca2588692e8e1ee40948b61031a1dfc509418d917205ac0588b6d0a862d9c65885d2825302c45b689c3161e512c43287fd10c20f9cba387b904862cfc0bf855d26961da4032824d019604b4094891f24d2036e25580db113a2d4a0b5c54d13862dac0588b6d028a05acba38b0f17de512c474883507ce0c7c434878d16ce221c372859d08fa11dc50993ad019649a45a9416b93862dac0b580b116da1ee4121841710ca1ff442888ed031a2ca4a94844928de1c2c321806504de1ad415f418d831a02c43f586db27ca07a20c6c18d167e02c45b6818516ce09443dc89c30486105c430883d02d60514137832116a6130c38d96a10a5905ae0588b6d0f72270c1218b3f028a0774047841700f221943fe88ed02d62dacafe827103360ab43878b2902ee09bc371887082d72cfc0588b6d03ba06145b3808f1386090c3dc841710ca1ff454b816a830b12e4a2740b1967e007c50989c3161e56c45b38185095612b496b8f1716a615dc5b2926902e6068c05880650abd061600f8a13161e56c45b383e501221da41648197138606640ee974707ee2cdc04a8b29073606120ccc3e50486103c00e8f0510ca21a42ee87fd10163c04241920e832f2c3c0c981030aae2d9c02484b92465064e048876901c906464159558822725ec19f81131426064c5b384bd289e06420c9c1930226284c4bd8073067e091c081937116d9064e0898a1312f601cc19f821303262d9c0818b6d03125602089c97b0172044a0c9c4bd2d3d064600f8b6c822725ec19f824702261fb4433840f07ca2c3a089c97b00e60cfc089818989762cfa0c2c1031426270c5b587bd01222c3c3b494f707ca24541d688f1059221945b0820f00ca1ff438081d3167e02c46ad897b028a07a4afd831b1b02022a0bcc0b903a502560d0823d07ca05f41a283b108261e143c3885b012905ae2a18b6080b31ee48469497156e1b9c3088c910c4e1adc46587cf0f96205c39a88cd0d0601620b2cffb239e47040b191c682bb4914441405b93e2016a0a7c1631d35052e6f7937a8293153c0008a3682873dec68f84791be903363aa80cc81d71874075412b8e861d0442c81ee80d712a4035853c82370fdc96a40d992e6036403c8077127103664a48075132d029e05380ad09510356731800d222d023e06c808f14f6267406a8a55289621943fe815f0256066206ac99d011e29ec546801f13ba057406c894b0122046c063822d01aa37fa08dca8d02860fdc0038a8d003e2774531808f0122267453d815d14aa03941d384e9150e050c1e980d91296046c079817f0a8629fa0a1ca8d003e27744ce808f14aa0f94076411b933a023c53d8a8d003e27740ae80d91296090453195e52d4a4bd2047c11b01b22a1c0478a8d27ae26749968a54811f046c543808f018e012400f89dd07d250f40a48868811f046c54387bf01b2252c04783d307f60fdc0a189dc811f046c54387bf0296023c06c894b11561d143a3801f1506579409a89dc8297046c543808f0da616cc4ee85a71506068c4ee80d912961efc27683d32e7657920a4c0d912964f5c003928082875abc531408f933a2a2c08d8a8701b2252c9eb8007145222d43fe8a6b011e04ac2678d5b1bbe16cc901411b800e046c06c812b0285046e2d785ad0235050e00d81428237046c4ee41438a8a0e9c6d9411b951a295406c894b2d96267206cc99d028629ec08d89dd0036052406c81730a7e2a2c5358a7314fe1ef4a858915275105265438007023627743df81491339046e00f811b14c626741218a8d0e760f6c0a78a8d000e052a0a7c11b14c65a340a18a7b029e0934065940b0036523c98881fd02d652420a7ca8d07b61cec3dc814314f6267412185770b5e16a45438a83035612bc53980f10296006c988414b818e51cc9c4411b828629ec08d8a8b01b205e4543814b0a36293c45780c7147e4cf20a5c1b10326052c06383f5260d052e54388af2679046e08d899d14aa0f9ca25886510c623b447180071225050e4ce8143150e0364545814b02062a349628a54829726740a18a8701b22a2c3de89dd000e0526ae18a548287267452a84e9253a277408dc01f1519036600d899d048605cc2a18a7f01b229ac4ce817f000e29cc0a4811b13ba05740cb87f90ff6227494480db0422075405886968237267400f8a8d2932295204cc2430ec6026207cc185256d03662a28a7a81af2b9419c897080ff52ec06c402f80da01fa016d4ad001602ec8f18eb7005a00bc8e880012342112c06b402f9d6e00bc01a801b052e55ec8f080f9109200649f281cd09fa142c8ed952f013e0ac46f4969d007e05c418a40f9a37a3adc01a957b08f24782017c00b22aa0d1c00c8eb701f215dc017805520aa00f4ab691e321ea41840a1831b063a) (ReplayFast.packedGroup 6 0x5504021c02d141100e600f8a09160a5904012803907365504016c9bd00862cc4016817d164d010e4b5809512dd00e601c8b052c820094b4682b9058609f46c5879917120fdc05e835480732c14b2080250072012caa0968d295a4fdc15d82811cd6010a025c01f14122c14b208025073655044de8b31012a2c9a01cc04b056e00e2025c01f14122c14072815b1379010e3e0910b016d00e602e9641004a550401283a102ba043c13e8de9296a014c1e685fd0f52175a016c15b07ba03ca011c00b00464f942858003296a187c30693e509fa52b401888492c3a00040198039005a3d648e18163239100e60018031109248b4173803304d2206412a8039237e471c6be91cb231a107461086990c4e2f9201cc0032496036c18a40339c4e3ff42418ff88047002c001812c800b1a449ad4003800a008c001841f006615440a481308067012c002871d0e5e000c20f83bd109200040058023098a03c400a84ab073a00e4abd88c10a2e00cc00780110bf6152410c821b049a01ac0c1958f0d2257b424a8399158a010a01cc0030046131407884870072247c00183bd073a008c26280f109560934057831514d60f4c70c941f070257841048a691a7a12a201cc003077a0e748f38023095603fc02180c70072491c838941f078209340578e73041100ceabd88c10a2e004c2fe85490066518a025c0050006107c1de839d1092002c01184c501e200549ef908b02a2016c18c83150096052c4fe965313ed012e38e872f2af6145c2de876f019e00441fb804a80b7008c00184ab018e555c4da8b0300f205a2019c56109f1001e0ba9478800b00546438023098a000400a841f000a5934aea884900060b0c00388c10a2e17cc2fe85490ab2518c9f680d2800f000c00a82c3000e008c2628001001621248f3848701fe00ca002c00b000621248f38023098a107c0008015090e03fc2a884fd0a16145c6438005006500e687f82f3111e2f247224033a29644b48498bc91b65008e0018023002a00cc161808e806700540118c86800b039401c84830009008e0018023074e1f14019800b0986000c2ee85430a8a1ca4398842109ca108c2fc85fb001e0044009947108d618ec0a180072cdd013610684008067002c1288003209500c614b8b930065000e01f800302460c52010c3b12895000e424801b010a108c00185dd0036021412f808302460e1c2a280310041011e7f7900908f638aa018c04d04be006c0428123007e0e84045805a8043006c04284250bf617e40268123023e049ca56812f05764bcc4b283350605000e12f801b0106021400180ad010219d4665957b023e097c00d8085010600840938713030e05345e685710f2e0242001c4c504be006c08f81270006088c97d800104c5000e04984c5009a097ca5d801b01060214091811f024e12aca56884500025284afb87a30aea0304018854f0e0a593401f8ba324a60b9c18c80030b062b041e980a90dfa1ab404d816f143a026c5978e65008e569a018c0c1108a013412f801b010a048c08f8127031603342a08031007e0c644ea8400819b006c04184c5000257dca5080c104be021404987a30aea01340918551027e033437e86ac819b097c00d8083010a048c093851f2d7d0306273801a8153131434494bb0036049ca56854f2c9a00fc92983f5122d024e12f94bb0036020c042811f024e52b40a686e1015226dc0608531104e153c929964d03de57dc1a580cc809b006c042842301ae024c5cb811f024e006c09194bb010a0194b0e8425009a34f43c085fb0bfa57dcaea83d305ca233c2a2853f02ee015c049811f024e007c3ef94bb00ca23fc4778025138a039c2168a0d122a2d6a073d53716e5024e08f8127003e1f7ca5d961d1a7a57c45d1809281af00fc12f801b0106021408f812725f6046c16981b4819b594429c9516818314240bd4091a976047ca5687a10f460ccc5d187a48117259497d920b1089016e200805a80ff13f4048822f187e00ec00580e724b101ee0af84fd1e1608bc0668443003e446c499807b167204fc07a86bf01ca0e8404580d7018201fa045c01f1266446c0af83dd0592022c3808b7b0f7a2c8a03fc9810f7a163c283407b9e1601ec394807e80f70334221801f223616640af8f0b2d1a3b2c00c8d3d00f61e041b3867b1e25033627e875502be1b0400c88eb019a5a345d69546828b165c372413b883609e2094c1651ead044e64896cd119612c467740ed9d0a464423d918281b75bec0b840cb820a0072027c04f1b6103061fb93b2816f1f5c5c440b1816202dc0478113138502de0608193018204a40248a13161e0fbc4e180ed0196036c3e280b112f602dc036839b03b615dc621813a81b704a4024806d16ce1efc0608a1307d202c44bd80db246d032e094804900da032a06dc8691172036a094c0c1142602c44bd89c302522dac0b58145161e5b2c5b64129938604a45b080c1142624545874129825205cc3aa80c117de1b6c0488769003105ce0948b6b0f7a270c058897b0182284c5b68b0f0ed20f9407683f7166e06840bc416b8182064a094c0c102522db40c9814593860304509839b161e02443b48b2907ca025416483f7166d04a63aa81290a862d9a094cb6d01824f5206dd485167d03064e18b0f01622cfc4bd8075003e2db43dc824701820f9ca25886510d2))) (q (ReplayFast.packedGroup 6 0x47148e58829039a016401c40c382da03445134029897601aa010c021005101fe010807e81830084065407b804201ea051c021014502fe0108978817b008408240bbad1a04aa05bc021045d01860108060816b008409b40b380420462057c02101b102b60109088815300846f440a58042328204dc02124890266010910480bf008402f409580424872049c02120d1024601090f681175a342604089804247ca043c0211879021601089ce81070084a6d4081804224f2039c021011101ae010896880cf00844c240658042261a02ec02112c1016e01084c880b3008442040438042539a001c003173d00ee02d8b51160a00ec0218059000a0f9c03990a880b7017401d404380b60164021819280b72d3c00f806480b3019c504800500b62d2c93b88691172010c05889bd0b1a0162033c00500b62d2c02180b10b1e2a4202dc9bd00b6019c1e9804301620014035407387a6010c0588005137a01ae582902911a9019e5a7805d00cb2d4402180b1160a4b144de405d8206282458280430162001429580f7168d016e02d8a09008626f402e872909bd017602d8a09160a01945a8800b00b9019600281032c521e0202ec243008602c400286c107ce4c345a58043016200149528103168e2d442c080fc80b72c141f2804301622c140b081c10189016600f8b50809700848f680b480870084021800502ce010c26740458006133a021c04516a216b40228b510f86012caf980428097000c021c9750a8a2d3c002804b1412011456c886511da227c3fe8861137a08f40218b4703463ddc27e853f168605fc55b891501324d2c119908d010e019c06f8c64808b012c5048043168e00142c48044809726f40218b4702062d4439c8545169e161458286bb0dc9011611e893b01f20fb423d84d4808700ec2a2803b00862d440818a09137a14fc5a18b4f122a2c12021c03b0a7e2d0c02180450a8a26f45a787b502fe0014025818f0265011602289bc80972d3c3da89bd048224a44968005246e1924432886b00e6016201dc043169612f407f803a808b090c3dc80050eaa269420a8869101622e4504804b00b602c4022823f1695016e2cd947e808b2824002804b12761d5435582430f72269420a886110ae21944768851113e1ff44358929125a13f429f85a1168615145a78649008a2454a40807309a20324a4a8141259e2cc2025ca090172010e0108974808314740614039883e389c75180310c3200e474d804318a6382cadd86630082206440f888d11ba08c201ccea32d8e00e2021cea300733a7c01c80311092382c3318819111a01041b88619103e23741188e9b0086016c297804a80b7198c40f88dd06e218649718e632a3a52ca025c6431092382c020804a8087190c01888491c16198c40c888d00820dc430c881f11ba08c474d82550a0a3a742f98e8f1d42106c333804300974f943424043ad3214bc71a92e30c524e9c73140418062145c285814f1d3900fe39480b28077001405a4039800a0072016c6190175009647f95390009008e678831505a63422010c003001628440108023025a021405240218016000c01f812c800b008400280250082002c18c40058042000c0128041007200145d1812d0e5a0c3c016403981de000c9ff832d00720c3c8804005800a2c12016d2c1007100164de8021004a010400193512d1a001420080ef005a0f44070402d80420094020800326a25a340028401005a00e434881092582510414c830f087e5b8c0968065007602fc9ff403b8ad623c201ccb590045001601180ef26b6001416694b716b2000c12891012a1a35c49b4402d80064d44504402192ea012c58296412bb20094123802100862cc41ea802d058a0b4401d827d07360e5c4de817700720ae45a88065170900ee593805b00762d4202dc34507aa0ebca24402d960a010c59883d5048e012caec8297004a0c6c96096e116762c9c06f8345005a282400f8b510e765124a54886510d250ec42888870f2226f41bd882d0962123a021c04b160a5904aec8025059a016cb70804280975904aec802512ea012c13e805d059a016c196832f07a608949c8405d804a5764025827d12ea2c145a7806b16a201746818a25168501765828b4f12ea091c0358b510d762cc41ea873b270a15dcab1886110ae590401295d9009609f41a496c5068648ec02e92732b3a28245a382c523e2279c197406b92ea2cc45828f77003e28244de81a102b6074c08388f080972c145a78b2700d62cc41ef804b16a101ae4ba8b052c82009402d804380860f9c5a8404399f60fdc3a38219044a042c9ca86a70ef500ee00f8042804300ec58289752c8257640128021028e4bf419487a900d6501402d925507ca2822035c39b06d10086aec8025004209f42ec402192ea0094b208b0500d6016c5988157048e576414b831b00da2c9c1a28021041e06840d38a09003e2d444de944910ca21843fe884d10a2215c0ca837306f65674033806f0bd901ae1e983d502162cc2010cb05164e25d402d8b31009626f45a8817d004101761a183d90342523442e880b0475016eb20802500b6282402e8b47037a33ec5828b512d9626f202ec05b1412068cb20805d07ee2c145a885892a7626f202ec025081a590202dc0252c824fbc59d83f52a8615940dc874f08de2d1c264815922bd012e00f9641004a) (q (ReplayFast.packedGroup 6 0x4415c800981220022009c0130016107c629861d295a526c3988315063203ac2b98525004a00543cf83bf0142013400e40258e621494075801300160c6418a949b083e314ca56800107ee0076022800f004a0bbc37d925306ad005600794772d82177c2f48025035e0822009c41f0026012c398809d002a0004629803f001e005c00e8aba802b012c83780c08027004430e94ad0096592415c88bf012228c400a801c8023012c024861d002649d4b8d8427002258cc629841f004e002c50a8635018e578401781df0875004e00a861d142a49d4b19804b18a6107c0138013009e031c024404f883e18d41db82ef005e4e5c21d402d805a09a2021c3e715e9010603f8088806701dc03c80808063003c6fe81f5060900a60148812805f02ec339808b0ea500a60009692804f2e2400740138f32003e035803b004e2c7c4da80750026003c0198056801f26d40078001164200cc01786b9005100be0078001164201ac1238031005e00a2019c00f00022c8403583eb02da01249f78087033d00c6b9a950e805f003c00085971641004e01d8027163e26d40358075001e000459087b9048e025458480130f1200bc0438b13006227ec29f80b12b521ba457c820b08220d0c37d8afd02da110439d821f02aa0b1410783b510c100c64da800f00022c84a7c80298a7e02c2013c00f00022c843dc8031011e00ec03589b500ea009c4fd83ed005200ccacc8af880670e6c0464029801e0004590802713f60fb4035803b136a01d43dc8ae1010e037405c9338804f00ec0078029136a01ac03a800116421ee401389b5007601ac03a8031011e013c043802f001e000459087b90736104457c816d2b3100c6035800f00020cfc590803b0f7201dc01480271369004e035800f00022c848ff8b08801f026458d804b0092405ca9f83d3018602d4007400180261774000400f80160c5a000c041008600c4019854d0062004c3e184210846000407b806100b617e400795cb2b1500ce021841f0a8609cc7f487430e6e34f4009800b00b600245868033016d010e01882150026016c9ff800900f60222020c0310206064a01cc64b011d00c620f803100b20022018c5ad00261f0c01885450a7e21240058039074e031407280a3013e01041758fcc8073000400587790e8634f46f6884700670c5405384948063016c009c013272608742d6854509fa1f0c081875500fa14740058001006200cc39b95330ef239cc01c811d094e0b9cb1c884f192e28cc0768819103e0e8441288dd06f21cfc43f80d5070240dc23c9040802700ec021842108464a9c00085fd00260b6c07b84f880875874041810300861f0c2f5821d00c62e8c20f8e730f021de469e831506663c32031c7c30bd6087404181030086107c39b92e51a7a228c41780b3192d0186a6a842300024b9469e801315fd017e024804b80da0022013c243082e21943fe8116803b018400e4009800e002401380090096002c02f860f00060004b0e8e1b0f5a00747288d231986018408940278902009a02fc04b0012018c013404b9b4600260048015003a120423e800b1cb10026005841f0096396423e801d08ee394c0348e5128ba04e470d8065015e025c69187ad089e21246ff805b017a1414004848700de4c2a025c4831f4a43ac20f8065015e012c4248f008097120c240801d04ea206441287cb0d5a01a4864804b00b617942f384871882366c5d18b9301524f94a5a805f0e7e1a8c29f85450bf217f41bc8703015502f61b88016815f008405f40659cbe120c877405f9c66120c80f405580aa02bc024806d000e02f402480c900aa012403680072d92017c032898913a1032600586bb20c102f62a2883a815f02f40254059807e015602a804b017a015600f87c30b5a39ca00bc01700aa00740058e5f000643bc241800680ab43cc01d8451089636840528f9c808f0154002802f00c23fe4005831501922e8c9f2850b00b6011c9ff817080ab359c002805500b23fe42268fe301d61cc47e440599ace001400a8055800203a2020c511116e3ae201fc0fb2e9a0454710402780b20072003c84900aa3ea400b8007030243c47828d9f004e010445d803f103600743e78caf00024332020cfa9216a3c141b88101008243d201fcf0500aa000c876800b1cba07347d48017000e060485a882921ce142c0578505007e43d2057c055000e3ea40c090b51b3e3c1476d80af214a054c15e4055a95a3ea40c0809b00360a5c78280a5015252ecb0e800b219a015487a90ed1cba408c1b886630a0a058c0e6881921ce3b6c4128895214a1cfc2fe84d880b31774025404f809e0314b6c8058819352b40104059ac3a0d1ca5d94ad27ca01f40188058818b0434027cdb700163494062847b1b5a120c6d985230be6013a062cd252af6120c6d940bf858636d4047406f80de31043a48876810b107c3c0961d083e1e0400f87c1010a145cac74085883e0f0c2a1841f0efa1c14210861d08464df400084e507e20c043c08645002217742b18125094202ca03dc08700f60212049c091012502ce05f803a815b02cc11a4091811e031406488f501961ca4048815108ae147c18281dd003e1b0405640cba9360312064c39d018b0314643808e818b4904062808e818f002c18a40c5803622fa02ccfc701ca5294094861300b244f40b1913e80b3) (ReplayFast.packedGroup 5 0x2f80070002000c00280090cc2006c0068024800f000c0028001003d000e01d8027001200043308033011e00e416c806700ee2e8c016400190920044005841f0042003c0098005007e003c18c80010026001405480a500a2000c53680308007026c001400180160002001d0cf20490006007802100260014000841f007d00060098003000e003ca5d8001165e120c02140018042026c04182b1006e000402d40138026009c00480288027003c47f83a3004e002c00980230579004e0078027052e0ac401980190c5200d401783a311fe002c18a96dd002604f400e802b002e020c04d8073006e00f4000813b24423eaa004c0090076011c007839b18861cc40058015007f212418c82bd00465c34a0f8b2f00862f2c23d8044802b002c02387311092003c1cd8c430562026c04180a501520c6418a805100a600fc000801506aa00c4477844b00b63ed201fc00b062a0c643988849006e010401888ef07c2112c337803f1f6a01244ab80ac808f0044010c0210585001e0038046806f0c6c01b404986364962022c0071f65010e0038e1c80830c6c7864001a7fe000201fc31b27cd00ce0038fa6805f001c75d402d800e3562013c0071f3100960038d68803b001c70d4019800e3dba00ac2cd0001004e0038fa2801b00cc04740079092003c005841f000e0074597801906ce00347004007802202bc003801100260e72003c00b0096001c18c8048800f212420f800b0096004400a82c3052e479c01688191066003c15e83810046048401283a9000e01c433d91f4800f001c05e8ee1160237fa011c3810776008c18a8327081100961db896c80270e04009401f8072024a00ac8492976003c00a8b2f003a00641b3801f0016380200fc00f06ce003200ec371171900560058035001e108ca5a80550bfa578404d835a80270b64047400180ba017c0098af500022bc43df800f002a2bac00e8557010a038c4f783d3026a2bba00ec01315ea00040128af0802b004c57a800115e2005459689ee802b004c00f8af48027017c4d7802f13de009c00a83f515ca003c39d944b10ca23b40098aeb0d820512009c00f0a8a004c5794015804e26bc00a854515e6003ca25886511da004eac38012802b26bc3aa8aeb003a2bcc35c8aeb001e1b6c0af8014803b2bac4d7803f001e057c360801c807f2bac4d78755001e010c0af80e5008242a2013caf1135e1ee4013805c805f26bc02e96cb001d009e0078111007500965798025135e1efcaba88bd003e21ac4f794f7001d009625e805c803b1ca400ac8490031004e29f8aec802352b4009861d2c92)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40191 : (runProg 6 (evenMask 217) (s40191,get4 s40191 0) p40191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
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
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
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
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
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
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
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
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h32 h38 h56 h76 h82 h88 h90 h96 h98 h100 h102 h108 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u34 := (R u98 Z1712 98)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s40191 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3437,(R Z7279 u82 82),(R u1 Z3 1)⟩,⟨Z721,(R (R Z5124 u56 56) u120 120),Z721,Z721⟩,⟨(R (R Z1549 u90 90) u96 96),Z6155,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2530 113),Z6888,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z167,Z3680,Z7464,Z167⟩,⟨Z950,Z5303,Z950,Z950⟩,⟨(R u38 Z1940 38),(R (R Z6395 u88 88) u118 118),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2806,Z6991,Z2806,Z2806⟩⟩,⟨⟨Z356,Z3878,Z7587,Z356⟩,⟨Z1090,(R (R Z5544 u90 90) u100 100),Z1090,Z1090⟩,⟨Z2143,(R Z6695 u118 118),Z2143,Z2143⟩,⟨(R u127 Z3063 127),(R Z7091 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4898 u56 56) u120 120),(R Z7732 u118 118),(R u15 Z530 15)⟩,⟨Z1369,(R (R Z5872 u56 56) u120 120),Z1369,Z1369⟩,⟨Z2354,Z6784,Z2354,Z2354⟩,⟨(R Z3228 u118 118),(R (R Z7188 u82 82) u88 88),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3495,(R Z7317 u88 88),(R (R u65 Z34 65) u97 97)⟩,⟨(R u79 Z746 79),(R (R Z5187 u56 56) u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R Z6202 u82 82),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨Z2594,(R Z6906 u82 82),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z225 65),Z3721,(R Z7497 u88 88),(R u65 Z225 65)⟩,⟨Z977,(R Z5336 u90 90),Z977,Z977⟩,⟨Z2024,Z6523,Z2024,Z2024⟩,⟨(R u113 Z2940 113),(R Z7020 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z390,(R Z4393 u90 90),(R Z7628 u118 118),Z390⟩,⟨(R Z1154 u31 31),(R (R (R Z5585 u56 56) u90 90) u120 120),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u108 Z2178 108),Z6716,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u108 Z3109 108),(R Z7111 u28 28),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4938 u76 76) u90 90),(R Z7796 u118 118),(R u15 Z621 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5995,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2375,(R Z6805 u88 88),Z2375,Z2375⟩,⟨(R u127 Z3253 127),(R (R Z7208 u82 82) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3546,Z7379,(R u1 Z90 1)⟩,⟨(R u15 Z763 15),(R Z5208 u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z6246 u28 28),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2645,Z6937,Z2645,Z2645⟩⟩,⟨⟨Z275,Z3767,(R Z7519 u88 88),Z275⟩,⟨(R Z1021 u88 88),Z5393,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2055 u56 56),Z6615,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2984,(R Z7042 u82 82),Z2984,Z2984⟩⟩,⟨⟨(R u1 Z426 1),Z4768,(R (R Z7671 u28 28) u118 118),(R u1 Z426 1)⟩,⟨(R Z1205 u56 56),(R Z5773 u100 100),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u108 Z2271 108),Z6735,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3151 127),Z7141,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z671,(R Z5038 u76 76),Z7820,Z671⟩,⟨Z1490,Z6032,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6835,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3291 127),(R (R Z7227 u28 28) u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R Z7407 u88 88),(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5248 u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1897,Z6336,Z1897,Z1897⟩,⟨(R (R Z2698 u100 100) u120 120),(R Z6959 u28 28),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨(R u15 Z314 15),Z3842,(R (R Z7550 u88 88) u118 118),(R u15 Z314 15)⟩,⟨Z1072,(R (R (R Z5428 u56 56) u90 90) u120 120),Z1072,Z1072⟩,⟨Z2107,Z6644,Z2107,Z2107⟩,⟨(R Z3017 u90 90),(R Z7068 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z478,(R (R Z4810 u56 56) u120 120),Z7706,Z478⟩,⟨Z1294,(R (R Z5840 u56 56) u120 120),Z1294,Z1294⟩,⟨Z2328,(R Z6755 u82 82),Z2328,Z2328⟩,⟨Z3197,Z7167,Z3197,Z3197⟩⟩,⟨⟨Z703,(R Z5074 u90 90),(R Z7851 u118 118),Z703⟩,⟨Z1510,(R Z6095 u118 118),Z1510,Z1510⟩,⟨(R u108 Z2493 108),Z6866,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3352,(R Z7258 u82 82),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3454,(R (R Z7288 u82 82) u118 118),(R u1 Z9 1)⟩,⟨(R u15 Z727 15),(R (R (R Z5154 u56 56) u100 100) u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6160,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2538 113),Z6893,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3691,Z7470,(R (R Z189 u76 76) u100 100)⟩,⟨Z960,Z5309,Z960,Z960⟩,⟨Z1978,Z6418,Z1978,Z1978⟩,⟨(R u127 Z2846 127),Z7006,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z366,Z3882,Z7604,Z366⟩,⟨Z1094,(R (R (R Z5563 u56 56) u90 90) u120 120),Z1094,Z1094⟩,⟨(R u108 Z2163 108),(R Z6702 u118 118),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3082,(R Z7095 u28 28),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z555 79),(R Z4905 u76 76),Z7775,(R u79 Z555 79)⟩,⟨Z1376,Z5958,Z1376,Z1376⟩,⟨Z2358,Z6790,Z2358,Z2358⟩,⟨(R u63 Z3234 63),(R Z7193 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3501,(R Z7336 u28 28),(R u1 Z38 1)⟩,⟨(R u79 Z750 79),Z5193,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z6211 u82 82),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u49 Z2598 49),(R Z6911 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3735,(R (R Z7501 u28 28) u88 88),(R u65 Z237 65)⟩,⟨Z986,(R (R Z5349 u56 56) u120 120),Z986,Z986⟩,⟨Z2029,Z6586,Z2029,Z2029⟩,⟨(R u113 Z2952 113),(R Z7025 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z400 u88 88),(R (R (R Z4577 u56 56) u100 100) u120 120),(R Z7636 u28 28),(R Z400 u88 88)⟩,⟨Z1171,(R (R Z5635 u56 56) u120 120),Z1171,Z1171⟩,⟨Z2189,Z6722,Z2189,Z2189⟩,⟨(R u108 Z3113 108),(R (R Z7116 u28 28) u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4948 u76 76),Z7802,(R u15 Z633 15)⟩,⟨Z1447,Z6014,Z1447,Z1447⟩,⟨Z2381,Z6817,Z2381,Z2381⟩,⟨(R u127 Z3257 127),(R (R (R Z7213 u82 82) u88 88) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3555,(R Z7386 u118 118),(R u1 Z101 1)⟩,⟨(R u15 Z767 15),(R (R Z5225 u90 90) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1817 u97 97),Z6270,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2661,Z6945,Z2661,Z2661⟩⟩,⟨⟨Z285,Z3774,(R Z7535 u88 88),Z285⟩,⟨Z1046,Z5399,Z1046,Z1046⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z6620,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨Z2990,(R Z7047 u82 82),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z441 65),Z4777,(R Z7677 u28 28),(R u65 Z441 65)⟩,⟨Z1259,(R Z5782 u100 100),Z1259,Z1259⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6740,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u127 Z3162 127),Z7146,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z682,(R (R (R Z5048 u56 56) u76 76) u120 120),(R Z7828 u118 118),Z682⟩,⟨Z1494,(R Z6046 u88 88),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6848,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3317,(R (R Z7234 u28 28) u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z148,Z3618,Z7419,Z148⟩,⟨Z887,(R Z5273 u100 100),Z887,Z887⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z6350 u88 88),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u49 Z2707 49),Z6970,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3854,(R Z7556 u88 88),(R u15 Z320 15)⟩,⟨Z1077,(R (R Z5485 u56 56) u120 120),Z1077,Z1077⟩,⟨Z2112,Z6650,Z2112,Z2112⟩,⟨(R u63 Z3025 63),Z7074,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z492,(R (R (R Z4823 u56 56) u90 90) u120 120),Z7712,Z492⟩,⟨Z1298,Z5849,Z1298,Z1298⟩,⟨Z2339,(R Z6761 u82 82),Z2339,Z2339⟩,⟨Z3203,Z7171,Z3203,Z3203⟩⟩,⟨⟨Z708,Z5084,Z708,Z708⟩,⟨(R u32 Z1514 32),Z6110,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u108 Z2499 108),Z6871,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3392,(R Z7264 u82 82),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3462,(R (R Z7292 u82 82) u118 118),(R u65 Z20 65)⟩,⟨(R u15 Z732 15),Z5174,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u32 (R (R Z1628 u28 28) u31 31) 32),(R Z6170 u82 82),(R u32 (R (R Z1628 u28 28) u31 31) 32),(R u32 (R (R Z1628 u28 28) u31 31) 32)⟩,⟨(R u49 Z2543 49),Z6898,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3701,(R Z7484 u118 118),(R (R Z193 u76 76) u100 100)⟩,⟨Z966,Z5323,Z966,Z966⟩,⟨Z2004,Z6438,Z2004,Z2004⟩,⟨(R u127 Z2852 127),Z7010,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z375,Z3886,Z7611,Z375⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z5571 u90 90),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u98 Z2167 98),Z6707,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R (R Z3097 u28 28) u44 44),Z7100,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨Z567,(R Z4921 u76 76),(R Z7780 u118 118),Z567⟩,⟨Z1388,(R Z5963 u82 82),Z1388,Z1388⟩,⟨(R u38 Z2362 38),(R (R Z6794 u28 28) u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3241 63),(R Z7199 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3510,Z7363,(R u65 Z62 65)⟩,⟨(R u79 Z754 79),(R Z5198 u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1783,(R Z6222 u82 82),Z1783,Z1783⟩,⟨(R u113 Z2622 113),(R Z6916 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z247,Z3758,(R (R Z7508 u28 28) u88 88),Z247⟩,⟨Z1004,Z5362,Z1004,Z1004⟩,⟨(R u38 Z2034 38),Z6591,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2958 113),Z7033,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4710 u56 56) u120 120),(R Z7659 u28 28),(R Z404 u88 88)⟩,⟨(R Z1179 u88 88),(R (R (R Z5669 u56 56) u100 100) u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2219 108),Z6727,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3117 108),Z7121,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4969 u76 76) u90 90) u100 100),Z7807,(R u79 Z647 79)⟩,⟨(R Z1470 u31 31),Z6019,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2390,(R Z6823 u28 28),Z2390,Z2390⟩,⟨(R u127 Z3263 127),(R Z7218 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3575,(R Z7395 u118 118),(R u65 Z115 65)⟩,⟨(R u79 Z793 79),(R Z5230 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1837,Z6282,Z1837,Z1837⟩,⟨Z2671,(R Z6950 u88 88),Z2671,Z2671⟩⟩,⟨⟨(R Z295 u102 102),Z3799,(R Z7539 u88 88),(R Z295 u102 102)⟩,⟨Z1053,Z5408,Z1053,Z1053⟩,⟨Z2083,Z6626,Z2083,Z2083⟩,⟨Z3002,(R Z7052 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z450 65),Z4786,(R (R Z7685 u28 28) u118 118),(R u65 Z450 65)⟩,⟨Z1277,(R (R (R Z5787 u56 56) u100 100) u120 120),Z1277,Z1277⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z6746 u118 118),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u127 Z3166 127),Z7151,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z691,(R (R (R Z5055 u56 56) u76 76) u120 120),(R Z7832 u118 118),Z691⟩,⟨Z1499,Z6070,Z1499,Z1499⟩,⟨Z2454,Z6855,Z2454,Z2454⟩,⟨Z3323,(R Z7239 u82 82),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z156,Z3644,(R (R Z7432 u28 28) u118 118),Z156⟩,⟨Z922,Z5286,Z922,Z922⟩,⟨(R u38 Z1926 38),(R Z6370 u88 88),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2743 113),(R Z6978 u28 28),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3863,(R (R Z7564 u88 88) u118 118),(R u79 Z335 79)⟩,⟨Z1081,(R (R Z5503 u56 56) u120 120),Z1081,Z1081⟩,⟨Z2121,Z6662,Z2121,Z2121⟩,⟨(R u127 Z3045 127),Z7081,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4846 u56 56) u120 120),Z7717,(R (R Z509 u76 76) u90 90)⟩,⟨Z1308,(R (R Z5857 u56 56) u120 120),Z1308,Z1308⟩,⟨Z2344,(R Z6767 u28 28),Z2344,Z2344⟩,⟨Z3215,(R (R Z7176 u28 28) u82 82),Z3215,Z3215⟩⟩,⟨⟨Z713,(R Z5103 u90 90),Z713,Z713⟩,⟨Z1519,Z6134,Z1519,Z1519⟩,⟨(R u49 Z2514 49),(R Z6879 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3412,(R Z7269 u82 82),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,(R Z7309 u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z742 79),(R (R Z5180 u56 56) u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6186 u28 28) u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2550 49),(R Z6902 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3708,(R (R Z7489 u28 28) u88 88),(R u1 Z206 1)⟩,⟨Z971,(R (R Z5330 u90 90) u100 100),Z971,Z971⟩,⟨Z2010,(R Z6470 u28 28),Z2010,Z2010⟩,⟨(R u49 Z2920 49),Z7015,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z379,(R (R Z4301 u56 56) u120 120),Z7617,Z379⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),(R Z5580 u90 90),(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨(R u108 Z2174 108),(R Z6712 u118 118),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u108 Z3105 108),Z7106,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4932 u76 76),(R Z7792 u118 118),(R (R Z589 u28 28) u44 44)⟩,⟨Z1393,(R Z5974 u88 88),Z1393,Z1393⟩,⟨(R u38 Z2366 38),(R Z6800 u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3249 127),(R (R (R Z7203 u28 28) u82 82) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3524,Z7371,(R u98 (R u65 Z68 65) 98)⟩,⟨(R u15 Z759 15),Z5203,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1788,(R Z6230 u82 82),Z1788,Z1788⟩,⟨(R u113 Z2633 113),Z6929,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3762,(R Z7513 u88 88),(R u38 Z262 38)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z5379 u56 56) u100 100) u120 120),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u38 Z2041 38),Z6599,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2977,(R Z7038 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z411 1),(R Z4744 u76 76),(R (R Z7665 u28 28) u118 118),(R u1 Z411 1)⟩,⟨(R u32 Z1190 32),(R (R Z5702 u56 56) u120 120),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2230,(R Z6731 u82 82),Z2230,Z2230⟩,⟨(R u63 Z3127 63),(R Z7126 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4999 u56 56) u76 76) u120 120),(R Z7815 u118 118),(R u79 Z658 79)⟩,⟨Z1479,Z6027,Z1479,Z1479⟩,⟨(R Z2398 u102 102),(R Z6828 u28 28),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7223 u82 82),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3591,(R Z7400 u88 88),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5237 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1873 38),Z6298,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z6955 u88 88),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨(R Z299 u102 102),Z3814,(R Z7545 u88 88),(R Z299 u102 102)⟩,⟨Z1064,Z5413,Z1064,Z1064⟩,⟨Z2090,Z6631,Z2090,Z2090⟩,⟨(R Z3013 u90 90),Z7064,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z463,Z4792,Z7701,Z463⟩,⟨(R Z1285 u90 90),(R (R Z5832 u56 56) u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2313,(R (R Z6750 u82 82) u88 88),Z2313,Z2313⟩,⟨Z3188,(R Z7156 u118 118),Z3188,Z3188⟩⟩,⟨⟨Z695,Z5068,(R Z7840 u118 118),Z695⟩,⟨(R u32 Z1503 32),Z6088,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2478,(R Z6861 u118 118),Z2478,Z2478⟩,⟨Z3328,(R Z7245 u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z161,Z3656,(R Z7459 u118 118),Z161⟩,⟨Z940,Z5294,Z940,Z940⟩,⟨(R u38 Z1933 38),(R Z6388 u88 88),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u38 Z2761 38),Z6986,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u79 Z344 79),Z3873,(R Z7574 u28 28),(R u79 Z344 79)⟩,⟨Z1086,(R (R (R Z5518 u56 56) u90 90) u120 120),Z1086,Z1086⟩,⟨(R Z2134 u97 97),Z6671,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u127 Z3056 127),(R Z7086 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4880 u56 56) u120 120),(R Z7728 u118 118),(R u15 Z513 15)⟩,⟨Z1341,Z5864,Z1341,Z1341⟩,⟨(R u38 Z2350 38),Z6776,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3224 u118 118),(R Z7184 u82 82),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z717,(R Z5111 u90 90),Z717,Z717⟩,⟨Z1536,Z6140,Z1536,Z1536⟩,⟨(R u113 Z2525 113),(R Z6883 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3432,(R Z7274 u82 82),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3439,(R (R Z7281 u82 82) u118 118),(R u1 Z5 1)⟩,⟨Z722,(R (R Z5135 u56 56) u120 120),Z722,Z722⟩,⟨(R Z1550 u96 96),Z6156,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2531 113),(R Z6889 u28 28),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z173,Z3683,Z7465,Z173⟩,⟨Z951,(R (R Z5304 u56 56) u120 120),Z951,Z951⟩,⟨(R u38 Z1944 38),(R Z6398 u88 88),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z2820 63),Z7001,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z359,Z3879,Z7597,Z359⟩,⟨Z1091,(R (R Z5547 u90 90) u100 100),Z1091,Z1091⟩,⟨Z2146,(R Z6696 u118 118),Z2146,Z2146⟩,⟨Z3068,(R Z7092 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z531 15),Z4899,Z7769,(R u15 Z531 15)⟩,⟨Z1370,(R Z5899 u88 88),Z1370,Z1370⟩,⟨Z2355,Z6785,Z2355,Z2355⟩,⟨(R Z3229 u118 118),(R Z7189 u82 82),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨Z35,Z3496,(R (R Z7318 u88 88) u118 118),Z35⟩,⟨(R u79 Z747 79),Z5189,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R Z6203 u82 82),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨(R u49 Z2595 49),(R Z6908 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3722,(R Z7498 u88 88),(R u65 Z226 65)⟩,⟨Z980,(R (R (R Z5337 u56 56) u90 90) u120 120),Z980,Z980⟩,⟨Z2025,Z6570,Z2025,Z2025⟩,⟨(R u113 Z2943 113),Z7021,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z392,(R Z4561 u100 100),Z7629,Z392⟩,⟨(R Z1155 u31 31),(R (R Z5595 u56 56) u120 120),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u98 Z2179 98),(R Z6717 u88 88),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3110,(R Z7112 u28 28),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4942 u76 76) u100 100),Z7797,(R u15 Z622 15)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5998,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2377,Z6810,Z2377,Z2377⟩,⟨(R u127 Z3254 127),(R (R Z7209 u82 82) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3547,Z7380,(R u1 Z91 1)⟩,⟨(R u32 (R u15 Z764 15) 32),(R (R Z5219 u56 56) u120 120),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R (R Z1813 u97 97) u100 100),Z6250,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2647,Z6938,Z2647,Z2647⟩⟩,⟨⟨Z276,Z3769,(R (R Z7520 u88 88) u118 118),Z276⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5394 u56 56) u120 120),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2065,Z6616,Z2065,Z2065⟩,⟨Z2986,(R Z7044 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z434 65),Z4769,(R Z7672 u28 28),(R u65 Z434 65)⟩,⟨Z1235,(R (R (R Z5776 u56 56) u100 100) u120 120),Z1235,Z1235⟩,⟨(R u108 Z2274 108),(R Z6736 u28 28),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3152 127),(R Z7143 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z676,(R (R (R Z5039 u56 56) u76 76) u120 120),(R Z7821 u118 118),Z676⟩,⟨Z1491,(R Z6034 u82 82),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6836,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3293 127),(R (R Z7229 u28 28) u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z139,Z3615,(R Z7408 u88 88),Z139⟩,⟨Z875,(R (R Z5255 u56 56) u120 120),Z875,Z875⟩,⟨Z1911,Z6338,Z1911,Z1911⟩,⟨(R (R Z2699 u100 100) u120 120),Z6964,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨(R u15 Z315 15),Z3847,(R Z7551 u88 88),(R u15 Z315 15)⟩,⟨Z1074,(R (R Z5440 u56 56) u120 120),Z1074,Z1074⟩,⟨Z2108,(R Z6646 u118 118),Z2108,Z2108⟩,⟨Z3018,Z7069,Z3018,Z3018⟩⟩,⟨⟨Z480,(R (R Z4816 u90 90) u100 100),Z7708,Z480⟩,⟨Z1295,Z5843,Z1295,Z1295⟩,⟨Z2329,(R Z6756 u82 82),Z2329,Z2329⟩,⟨Z3199,(R Z7168 u118 118),Z3199,Z3199⟩⟩,⟨⟨Z705,(R Z5078 u100 100),(R Z7852 u118 118),Z705⟩,⟨(R u32 Z1511 32),Z6099,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2494,(R Z6867 u118 118),Z2494,Z2494⟩,⟨Z3357,(R Z7261 u82 82),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3456,(R Z7289 u82 82),(R u1 Z12 1)⟩,⟨(R u15 Z728 15),(R Z5156 u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6163 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6894,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3696,Z7471,(R Z190 u100 100)⟩,⟨Z961,(R (R Z5310 u56 56) u120 120),Z961,Z961⟩,⟨Z1998,Z6426,Z1998,Z1998⟩,⟨(R u127 Z2847 127),(R Z7007 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z369,Z3883,Z7606,Z369⟩,⟨Z1095,(R Z5567 u90 90),Z1095,Z1095⟩,⟨(R u108 (R u98 Z2164 98) 108),(R Z6703 u118 118),(R u108 (R u98 Z2164 98) 108),(R u108 (R u98 Z2164 98) 108)⟩,⟨(R (R Z3094 u28 28) u44 44),Z7096,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4911 u76 76) u100 100),Z7776,(R u79 Z556 79)⟩,⟨Z1377,Z5959,Z1377,Z1377⟩,⟨(R u38 Z2359 38),(R Z6791 u118 118),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3235 63),(R Z7194 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3503,(R Z7340 u28 28),(R u1 Z40 1)⟩,⟨(R u79 Z751 79),(R Z5194 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1765,(R Z6218 u82 82),Z1765,Z1765⟩,⟨(R u49 Z2607 49),(R Z6913 u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3739,(R (R Z7503 u28 28) u88 88),(R u65 Z238 65)⟩,⟨Z989,Z5351,Z989,Z989⟩,⟨Z2030,Z6587,Z2030,Z2030⟩,⟨(R u113 Z2953 113),Z7026,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z401,(R (R (R Z4578 u56 56) u100 100) u120 120),(R Z7642 u28 28),Z401⟩,⟨Z1174,Z5643,Z1174,Z1174⟩,⟨(R Z2212 u44 44),Z6723,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3114 108),(R Z7117 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4949 u56 56) u76 76) u120 120),Z7804,(R u15 Z634 15)⟩,⟨Z1452,Z6015,Z1452,Z1452⟩,⟨Z2384,(R Z6818 u28 28),Z2384,Z2384⟩,⟨(R u127 Z3259 127),(R (R Z7214 u82 82) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3560,Z7392,(R u1 Z103 1)⟩,⟨(R u32 (R u15 Z768 15) 32),(R Z5227 u90 90),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1824,Z6271,Z1824,Z1824⟩,⟨Z2667,(R Z6946 u88 88),Z2667,Z2667⟩⟩,⟨⟨Z287,Z3793,(R Z7536 u88 88),Z287⟩,⟨Z1048,(R (R Z5400 u56 56) u120 120),Z1048,Z1048⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z6622 u118 118),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z2992,(R Z7049 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4781 u56 56) u120 120),(R Z7682 u28 28),(R u65 Z446 65)⟩,⟨Z1260,(R (R (R Z5783 u56 56) u100 100) u120 120),Z1260,Z1260⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6741,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u127 Z3163 127),Z7148,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z688,(R (R (R Z5051 u56 56) u76 76) u120 120),Z7829,Z688⟩,⟨Z1495,Z6050,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6850,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3318,(R (R Z7235 u28 28) u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z149,Z3619,Z7422,Z149⟩,⟨Z888,(R (R (R Z5274 u56 56) u100 100) u120 120),Z888,Z888⟩,⟨(R (R Z1920 u97 97) u102 102),(R (R Z6354 u28 28) u88 88),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u49 Z2719 49),(R Z6974 u28 28),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3858,(R Z7561 u88 88),(R u79 Z328 79)⟩,⟨Z1078,(R (R Z5491 u56 56) u120 120),Z1078,Z1078⟩,⟨Z2113,Z6651,Z2113,Z2113⟩,⟨(R u63 Z3030 63),Z7078,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z503,(R Z4828 u100 100),Z7714,Z503⟩,⟨Z1305,(R (R Z5850 u56 56) u120 120),Z1305,Z1305⟩,⟨Z2341,(R (R Z6762 u82 82) u118 118),Z2341,Z2341⟩,⟨Z3209,(R Z7172 u118 118),Z3209,Z3209⟩⟩,⟨⟨Z709,(R (R Z5085 u56 56) u120 120),Z709,Z709⟩,⟨(R u32 Z1515 32),(R Z6114 u88 88),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2504,(R Z6872 u118 118),Z2504,Z2504⟩,⟨Z3394,(R Z7265 u82 82),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3463,(R Z7293 u88 88),(R u65 Z21 65)⟩,⟨(R u15 Z735 15),(R (R Z5175 u56 56) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u32 (R (R Z1629 u28 28) u31 31) 32),(R Z6174 u82 82),(R u32 (R (R Z1629 u28 28) u31 31) 32),(R u32 (R (R Z1629 u28 28) u31 31) 32)⟩,⟨(R u49 Z2545 49),(R Z6899 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z194,Z3703,(R Z7486 u118 118),Z194⟩,⟨Z967,(R (R Z5324 u56 56) u120 120),Z967,Z967⟩,⟨Z2006,(R Z6442 u118 118),Z2006,Z2006⟩,⟨(R Z2855 u120 120),Z7012,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z376,(R (R Z4038 u56 56) u120 120),Z7612,Z376⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z5574 u56 56) u90 90) u120 120),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨(R u98 Z2170 98),Z6708,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3099,Z7103,Z3099,Z3099⟩⟩,⟨⟨Z576,(R (R Z4923 u76 76) u90 90),Z7781,Z576⟩,⟨Z1389,(R Z5964 u82 82),Z1389,Z1389⟩,⟨(R u38 Z2363 38),(R Z6795 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3242 63),(R (R Z7200 u82 82) u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3517,Z7366,(R u65 Z63 65)⟩,⟨(R u79 Z755 79),Z5200,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1785,(R Z6223 u82 82),Z1785,Z1785⟩,⟨(R u113 Z2623 113),(R Z6918 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u38 Z251 38),Z3759,(R (R Z7509 u28 28) u88 88),(R u38 Z251 38)⟩,⟨Z1005,(R Z5374 u100 100),Z1005,Z1005⟩,⟨Z2035,(R Z6594 u118 118),Z2035,Z2035⟩,⟨Z2961,(R Z7034 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R Z405 u88 88),(R Z4733 u76 76),(R Z7660 u28 28),(R Z405 u88 88)⟩,⟨(R Z1180 u88 88),(R Z5671 u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2223 108),Z6728,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3119,Z7122,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4972 u76 76) u90 90),Z7812,(R u79 Z648 79)⟩,⟨(R Z1471 u31 31),(R Z6022 u118 118),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2393,(R Z6825 u28 28),Z2393,Z2393⟩,⟨Z3264,(R Z7219 u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3578,Z7396,(R u65 Z116 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z5231 u90 90),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R (R Z1840 u34 34) u44 44),(R Z6286 u118 118),(R (R Z1840 u34 34) u44 44),(R (R Z1840 u34 34) u44 44)⟩,⟨(R Z2673 u56 56),(R Z6951 u88 88),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R Z296 u102 102),Z3800,(R Z7540 u88 88),(R Z296 u102 102)⟩,⟨Z1057,(R (R Z5409 u56 56) u120 120),Z1057,Z1057⟩,⟨Z2084,Z6627,Z2084,Z2084⟩,⟨Z3003,(R Z7054 u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u65 Z452 65),Z4787,(R Z7686 u28 28),(R u65 Z452 65)⟩,⟨Z1280,(R (R Z5820 u56 56) u120 120),Z1280,Z1280⟩,⟨Z2295,Z6747,Z2295,Z2295⟩,⟨Z3175,Z7152,Z3175,Z3175⟩⟩,⟨⟨Z692,(R Z5059 u90 90),Z7837,Z692⟩,⟨Z1500,Z6075,Z1500,Z1500⟩,⟨(R Z2475 u44 44),Z6857,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3324,(R Z7240 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z158,Z3647,Z7436,Z158⟩,⟨Z927,(R (R Z5289 u56 56) u120 120),Z927,Z927⟩,⟨(R u38 Z1927 38),(R Z6374 u88 88),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2744 113),(R Z6979 u28 28),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3864,(R Z7565 u88 88),(R u79 Z340 79)⟩,⟨Z1082,(R (R Z5506 u56 56) u120 120),Z1082,Z1082⟩,⟨Z2125,Z6663,Z2125,Z2125⟩,⟨(R u127 Z3049 127),(R Z7082 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4861 u100 100),Z7719,(R Z510 u90 90)⟩,⟨(R Z1309 u28 28),(R (R Z5860 u56 56) u120 120),(R Z1309 u28 28),(R Z1309 u28 28)⟩,⟨Z2345,Z6768,Z2345,Z2345⟩,⟨Z3216,(R Z7177 u82 82),Z3216,Z3216⟩⟩,⟨⟨Z714,(R (R Z5105 u90 90) u100 100),Z714,Z714⟩,⟨Z1520,Z6135,Z1520,Z1520⟩,⟨(R u49 Z2515 49),Z6880,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3417,(R (R Z7270 u82 82) u118 118),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,(R Z7312 u88 88),(R u65 Z26 65)⟩,⟨(R u79 Z743 79),Z5183,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6187 u28 28) u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2569 113),(R (R Z6903 u82 82) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3710,(R Z7490 u88 88),(R u1 Z207 1)⟩,⟨Z973,(R Z5332 u90 90),Z973,Z973⟩,⟨Z2015,(R Z6482 u28 28),Z2015,Z2015⟩,⟨(R u49 Z2921 49),Z7016,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z380,(R (R Z4302 u56 56) u120 120),Z7619,Z380⟩,⟨Z1129,(R (R (R Z5581 u56 56) u90 90) u120 120),Z1129,Z1129⟩,⟨(R u108 Z2175 108),Z6713,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3106,(R Z7107 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4933 u76 76),Z7793,(R (R Z590 u28 28) u44 44)⟩,⟨Z1429,Z5978,Z1429,Z1429⟩,⟨Z2367,(R Z6802 u88 88),Z2367,Z2367⟩,⟨(R u127 Z3250 127),(R (R Z7204 u82 82) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3525,Z7373,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u15 Z760 15),Z5204,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1789,(R Z6231 u82 82),Z1789,Z1789⟩,⟨(R u113 Z2634 113),(R Z6930 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3763,(R Z7514 u88 88),(R u38 Z263 38)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5380 u100 100),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u38 Z2043 38),Z6603,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2978,(R (R Z7039 u82 82) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z414 1),(R Z4747 u76 76),(R Z7666 u28 28),(R u1 Z414 1)⟩,⟨(R u32 Z1193 32),(R (R (R Z5765 u56 56) u100 100) u120 120),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2235,Z6732,Z2235,Z2235⟩,⟨(R u63 Z3128 63),Z7127,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5014 u76 76) u100 100),Z7816,(R u79 Z659 79)⟩,⟨Z1480,Z6028,Z1480,Z1480⟩,⟨(R Z2399 u102 102),Z6830,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3270 63),(R Z7224 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3593,(R Z7402 u88 88),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5241,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1874 38),Z6314,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R Z2695 u120 120),(R Z6956 u88 88),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z300,Z3817,(R Z7546 u88 88),Z300⟩,⟨Z1069,Z5414,Z1069,Z1069⟩,⟨Z2095,Z6638,Z2095,Z2095⟩,⟨(R Z3014 u90 90),Z7065,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z471,Z4794,Z7702,Z471⟩,⟨(R Z1286 u90 90),(R (R Z5835 u56 56) u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2318,(R Z6751 u82 82),Z2318,Z2318⟩,⟨Z3194,Z7157,Z3194,Z3194⟩⟩,⟨⟨Z696,Z5069,(R Z7842 u118 118),Z696⟩,⟨(R u32 Z1504 32),Z6090,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2479 u44 44),Z6862,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3342,(R (R Z7246 u82 82) u118 118),Z3342,Z3342⟩⟩⟩,⟨⟨⟨Z162,Z3660,Z7460,Z162⟩,⟨Z941,(R (R Z5295 u56 56) u120 120),Z941,Z941⟩,⟨(R u38 Z1934 38),(R Z6390 u88 88),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2762,Z6988,Z2762,Z2762⟩⟩,⟨⟨(R u79 Z346 79),Z3874,(R (R Z7576 u28 28) u118 118),(R u79 Z346 79)⟩,⟨Z1087,(R Z5525 u90 90),Z1087,Z1087⟩,⟨(R Z2135 u97 97),Z6690,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z3057 127),(R Z7087 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4886 u56 56) u120 120),Z7729,(R u15 Z517 15)⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R Z5866 u56 56) u120 120),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2351,(R Z6777 u118 118),Z2351,Z2351⟩,⟨(R Z3225 u118 118),(R Z7185 u82 82),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z718,(R (R (R Z5112 u56 56) u90 90) u120 120),Z718,Z718⟩,⟨Z1546,Z6142,Z1546,Z1546⟩,⟨(R u113 Z2526 113),(R Z6884 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3433,(R Z7275 u82 82),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3451,(R Z7282 u82 82),(R u1 Z6 1)⟩,⟨Z723,Z5137,Z723,Z723⟩,⟨(R Z1551 u90 90),Z6158,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2533 113),Z6890,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z179,Z3684,(R Z7466 u118 118),Z179⟩,⟨Z952,Z5306,Z952,Z952⟩,⟨(R u38 (R Z1946 u34 34) 38),(R Z6399 u88 88),(R u38 (R Z1946 u34 34) 38),(R u38 (R Z1946 u34 34) 38)⟩,⟨(R u63 Z2824 63),Z7002,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z360,Z3880,Z7599,Z360⟩,⟨Z1092,(R (R (R (R Z5548 u56 56) u90 90) u100 100) u120 120),Z1092,Z1092⟩,⟨Z2155,Z6699,Z2155,Z2155⟩,⟨Z3071,(R (R Z7093 u88 88) u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4901 u56 56) u120 120),Z7772,(R u79 Z550 79)⟩,⟨Z1371,Z5954,Z1371,Z1371⟩,⟨(R u38 Z2356 38),Z6786,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3232 63),(R (R Z7190 u28 28) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3498,(R Z7319 u88 88),(R u1 Z36 1)⟩,⟨(R u79 Z748 79),(R (R Z5190 u56 56) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R Z6206 u82 82),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨(R u49 Z2596 49),(R Z6909 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3724,(R (R Z7499 u88 88) u118 118),(R u65 Z227 65)⟩,⟨Z982,(R Z5339 u90 90),Z982,Z982⟩,⟨Z2027,Z6571,Z2027,Z2027⟩,⟨(R u113 Z2946 113),Z7023,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z394,(R Z4562 u100 100),Z7631,Z394⟩,⟨Z1167,(R Z5611 u100 100),Z1167,Z1167⟩,⟨(R u98 Z2180 98),(R Z6719 u28 28),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u108 Z3111 108),(R Z7114 u28 28),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4944 u76 76),Z7799,(R u15 Z630 15)⟩,⟨(R (R Z1445 u76 76) u96 96),Z5999,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2378,Z6812,Z2378,Z2378⟩,⟨(R u127 Z3255 127),(R (R Z7211 u82 82) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3551,(R Z7381 u118 118),(R u1 Z92 1)⟩,⟨(R u15 Z765 15),(R Z5222 u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6258,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2655,Z6943,Z2655,Z2655⟩⟩,⟨⟨Z281,Z3771,(R Z7521 u88 88),Z281⟩,⟨Z1023,Z5395,Z1023,Z1023⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),Z6618,(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨Z2987,(R Z7045 u82 82),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z437 65),(R Z4770 u90 90),(R Z7674 u28 28),(R u65 Z437 65)⟩,⟨Z1236,(R Z5779 u100 100),Z1236,Z1236⟩,⟨(R u108 Z2280 108),Z6737,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3153 127),Z7144,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z677,(R (R (R Z5044 u56 56) u76 76) u120 120),Z7822,Z677⟩,⟨Z1492,(R Z6035 u82 82),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6837 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3296 127),(R (R Z7230 u28 28) u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z141,Z3616,(R (R Z7409 u88 88) u118 118),Z141⟩,⟨Z885,(R Z5270 u100 100),Z885,Z885⟩,⟨Z1912,(R Z6342 u118 118),Z1912,Z1912⟩,⟨Z2700,Z6967,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z317 15),Z3848,(R Z7553 u88 88),(R u15 Z317 15)⟩,⟨Z1075,(R (R Z5451 u56 56) u120 120),Z1075,Z1075⟩,⟨Z2109,(R Z6647 u118 118),Z2109,Z2109⟩,⟨(R u63 Z3023 63),(R Z7070 u28 28),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z483,(R Z4819 u90 90),(R Z7710 u118 118),Z483⟩,⟨Z1296,(R (R Z5844 u56 56) u120 120),Z1296,Z1296⟩,⟨Z2330,(R Z6757 u82 82),Z2330,Z2330⟩,⟨Z3200,Z7169,Z3200,Z3200⟩⟩,⟨⟨Z706,Z5081,Z706,Z706⟩,⟨(R u32 Z1512 32),(R Z6102 u82 82),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u108 Z2497 108),Z6868,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3359,(R Z7262 u82 82),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3458,(R (R Z7290 u82 82) u118 118),(R u1 Z18 1)⟩,⟨(R u15 Z730 15),(R (R Z5169 u56 56) u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6164 u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2541,Z6895,Z2541,Z2541⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3697,(R Z7472 u118 118),(R (R Z191 u76 76) u100 100)⟩,⟨Z964,(R (R Z5311 u56 56) u120 120),Z964,Z964⟩,⟨Z2001,Z6434,Z2001,Z2001⟩,⟨(R u127 Z2849 127),Z7008,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z372,Z3884,Z7608,Z372⟩,⟨Z1096,(R Z5568 u90 90),Z1096,Z1096⟩,⟨(R u108 Z2165 108),(R Z6704 u118 118),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R (R Z3095 u28 28) u44 44),Z7098,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4914 u76 76),Z7778,(R u79 Z557 79)⟩,⟨Z1381,Z5960,Z1381,Z1381⟩,⟨Z2360,Z6792,Z2360,Z2360⟩,⟨(R u63 Z3237 63),(R Z7195 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3505,Z7349,(R u1 Z41 1)⟩,⟨(R u79 Z752 79),Z5195,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1770,(R Z6219 u82 82),Z1770,Z1770⟩,⟨(R u49 Z2610 49),(R Z6914 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3745,(R (R Z7505 u28 28) u88 88),(R u65 Z239 65)⟩,⟨(R Z995 u28 28),Z5356,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u38 Z2031 38),Z6588,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u113 Z2955 113),Z7031,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z402 u88 88),(R (R (R Z4579 u56 56) u100 100) u120 120),(R Z7656 u28 28),(R Z402 u88 88)⟩,⟨(R Z1176 u88 88),(R (R Z5647 u56 56) u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2214 u44 44),Z6724,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3115,Z7119,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z645 79),(R Z4951 u76 76),Z7805,(R u79 Z645 79)⟩,⟨Z1454,Z6016,Z1454,Z1454⟩,⟨Z2386,(R Z6821 u28 28),Z2386,Z2386⟩,⟨(R u127 Z3260 127),(R (R Z7215 u28 28) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3566,(R Z7393 u118 118),(R u1 Z104 1)⟩,⟨(R u79 Z786 79),(R Z5228 u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1825,Z6278,Z1825,Z1825⟩,⟨(R Z2669 u56 56),(R (R Z6947 u28 28) u88 88),(R Z2669 u56 56),(R Z2669 u56 56)⟩⟩,⟨⟨Z290,Z3794,(R (R Z7537 u88 88) u118 118),Z290⟩,⟨Z1051,Z5402,Z1051,Z1051⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z6623 u118 118),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z2994,(R Z7050 u82 82),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z447 65),Z4784,(R (R Z7683 u28 28) u118 118),(R u65 Z447 65)⟩,⟨Z1273,(R Z5784 u100 100),Z1273,Z1273⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6744,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u127 Z3164 127),Z7149,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z689,(R Z5052 u76 76),(R Z7830 u118 118),Z689⟩,⟨Z1496,Z6066,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6852,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3319,(R (R (R Z7236 u28 28) u82 82) u118 118),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z150,Z3620,(R Z7426 u28 28),Z150⟩,⟨Z889,(R Z5275 u100 100),Z889,Z889⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z6358 u88 88),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u113 Z2738 113),(R Z6975 u28 28),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3860,(R (R Z7562 u88 88) u118 118),(R u79 Z331 79)⟩,⟨Z1079,(R (R Z5496 u56 56) u120 120),Z1079,Z1079⟩,⟨Z2115,Z6659,Z2115,Z2115⟩,⟨(R u63 Z3035 63),Z7079,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4835 u56 56) u120 120),Z7715,(R (R Z506 u76 76) u90 90)⟩,⟨Z1306,(R (R Z5851 u56 56) u120 120),Z1306,Z1306⟩,⟨Z2342,(R Z6763 u82 82),Z2342,Z2342⟩,⟨Z3210,(R Z7173 u82 82),Z3210,Z3210⟩⟩,⟨⟨Z711,Z5087,Z711,Z711⟩,⟨(R u32 Z1516 32),Z6118,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2509 49),Z6873,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3395,(R Z7266 u82 82),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,Z7299,(R u65 Z22 65)⟩,⟨(R u15 Z737 15),Z5176,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R (R Z6178 u82 82) u88 88),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u49 Z2546 49),Z6900,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3704,Z7487,(R u1 Z200 1)⟩,⟨Z969,(R Z5327 u90 90),Z969,Z969⟩,⟨Z2007,Z6446,Z2007,Z2007⟩,⟨Z2912,Z7013,Z2912,Z2912⟩⟩,⟨⟨Z377,(R (R (R Z4110 u56 56) u76 76) u120 120),Z7614,Z377⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R Z5577 u90 90),(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨(R u98 Z2171 98),(R Z6710 u118 118),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u108 Z3100 108),Z7104,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z586 u28 28),(R Z4929 u76 76),Z7784,(R Z586 u28 28)⟩,⟨Z1390,Z5966,Z1390,Z1390⟩,⟨Z2364,(R Z6798 u88 88),Z2364,Z2364⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7201 u82 82),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3519,Z7369,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u79 Z757 79),Z5201,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1786,(R (R Z6226 u82 82) u118 118),Z1786,Z1786⟩,⟨(R u113 Z2624 113),Z6925,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3760,(R (R (R Z7510 u28 28) u88 88) u118 118),(R u38 Z256 38)⟩,⟨Z1006,(R Z5377 u100 100),Z1006,Z1006⟩,⟨Z2037,(R Z6595 u118 118),Z2037,Z2037⟩,⟨Z2965,Z7035,Z2965,Z2965⟩⟩,⟨⟨Z406,(R Z4735 u76 76),(R Z7663 u28 28),Z406⟩,⟨(R u32 Z1184 32),Z5683,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u108 Z2224 108),(R Z6729 u118 118),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3125 63),Z7124,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R (R Z4976 u56 56) u76 76) u90 90) u120 120),(R Z7813 u118 118),(R u79 Z656 79)⟩,⟨(R Z1473 u31 31),(R Z6023 u118 118),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R Z2395 u102 102),(R Z6826 u28 28),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3265 63),(R Z7220 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3579,(R Z7397 u118 118),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5232 u56 56) u90 90) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1844 u34 34) u44 44),Z6290,(R (R Z1844 u34 34) u44 44),(R (R Z1844 u34 34) u44 44)⟩,⟨Z2682,(R Z6952 u88 88),Z2682,Z2682⟩⟩,⟨⟨(R Z297 u102 102),Z3810,(R Z7542 u88 88),(R Z297 u102 102)⟩,⟨Z1058,Z5411,Z1058,Z1058⟩,⟨Z2086,Z6628,Z2086,Z2086⟩,⟨Z3005,Z7055,Z3005,Z3005⟩⟩,⟨⟨Z455,(R Z4789 u100 100),(R (R Z7687 u28 28) u118 118),Z455⟩,⟨(R Z1282 u90 90),(R (R Z5825 u56 56) u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2300,(R Z6748 u82 82),Z2300,Z2300⟩,⟨Z3177,Z7154,Z3177,Z3177⟩⟩,⟨⟨Z693,(R Z5063 u100 100),(R Z7838 u118 118),Z693⟩,⟨(R u32 Z1501 32),Z6079,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2476 u44 44),Z6859,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3325,(R Z7241 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z159,Z3649,(R Z7442 u118 118),Z159⟩,⟨Z936,Z5290,Z936,Z936⟩,⟨(R u38 Z1928 38),(R Z6378 u88 88),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2745 113),(R (R Z6980 u28 28) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3866,(R (R Z7566 u88 88) u118 118),(R u79 Z341 79)⟩,⟨Z1083,(R (R Z5507 u56 56) u120 120),Z1083,Z1083⟩,⟨(R Z2131 u97 97),(R Z6667 u118 118),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u127 Z3050 127),(R (R Z7083 u28 28) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R Z4865 u56 56) u100 100) u120 120),(R Z7721 u118 118),(R (R Z511 u76 76) u90 90)⟩,⟨(R Z1310 u28 28),(R (R Z5861 u56 56) u120 120),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2347,Z6772,Z2347,Z2347⟩,⟨Z3219,(R Z7180 u82 82),Z3219,Z3219⟩⟩,⟨⟨Z715,(R Z5108 u90 90),Z715,Z715⟩,⟨Z1534,Z6138,Z1534,Z1534⟩,⟨(R u49 Z2518 49),(R Z6881 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3418,(R Z7271 u82 82),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3491,(R Z7313 u88 88),(R u65 Z28 65)⟩,⟨(R u79 Z744 79),(R (R Z5184 u56 56) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6198 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 (R u98 Z2570 98) 113),(R Z6904 u82 82),(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3716,(R Z7494 u88 88),(R u1 Z213 1)⟩,⟨Z974,(R Z5333 u90 90),Z974,Z974⟩,⟨Z2016,(R Z6490 u28 28),Z2016,Z2016⟩,⟨(R u49 Z2926 49),Z7018,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z383,(R (R Z4303 u56 56) u120 120),Z7620,Z383⟩,⟨Z1130,(R Z5583 u90 90),Z1130,Z1130⟩,⟨(R u108 (R u98 Z2176 98) 108),(R Z6714 u82 82),(R u108 (R u98 Z2176 98) 108),(R u108 (R u98 Z2176 98) 108)⟩,⟨(R u108 Z3107 108),(R Z7109 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R (R (R Z4934 u56 56) u76 76) u120 120),(R Z7794 u118 118),(R (R Z591 u28 28) u44 44)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5982 u28 28),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u38 Z2368 38),(R Z6803 u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3251 127),(R (R Z7206 u82 82) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z88,Z3536,Z7374,Z88⟩,⟨(R u32 (R u15 Z761 15) 32),(R (R Z5205 u56 56) u120 120),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1791,(R Z6238 u88 88),Z1791,Z1791⟩,⟨(R u113 Z2635 113),Z6931,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3764,(R Z7515 u88 88),(R u38 Z267 38)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5381 u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u38 Z2045 38),Z6604,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2980,(R Z7040 u82 82),Z2980,Z2980⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4748 u56 56) u76 76) u120 120),(R Z7667 u28 28),(R u1 Z415 1)⟩,⟨(R u32 Z1196 32),(R Z5770 u100 100),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2241,Z6733,Z2241,Z2241⟩,⟨(R u63 Z3137 63),Z7137,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R (R Z5018 u56 56) u76 76) u100 100) u120 120),(R Z7817 u118 118),(R u79 Z660 79)⟩,⟨Z1481,Z6030,Z1481,Z1481⟩,⟨(R Z2400 u102 102),Z6831,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7225 u82 82) u118 118),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3595,(R Z7403 u88 88),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5243,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1879 38),Z6318,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R Z2696 u100 100) u120 120),(R (R Z6957 u88 88) u118 118),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨(R u15 Z308 15),Z3823,(R Z7548 u88 88),(R u15 Z308 15)⟩,⟨Z1070,(R (R Z5415 u56 56) u120 120),Z1070,Z1070⟩,⟨Z2104,Z6639,Z2104,Z2104⟩,⟨(R Z3015 u90 90),(R Z7066 u118 118),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z472,Z4795,Z7704,Z472⟩,⟨Z1287,(R (R Z5836 u56 56) u120 120),Z1287,Z1287⟩,⟨Z2319,(R (R Z6752 u28 28) u82 82),Z2319,Z2319⟩,⟨Z3195,Z7159,Z3195,Z3195⟩⟩,⟨⟨Z697,(R (R Z5070 u56 56) u120 120),(R Z7849 u118 118),Z697⟩,⟨Z1506,Z6091,Z1506,Z1506⟩,⟨(R u108 Z2491 108),Z6863,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3345,(R Z7247 u82 82),Z3345,Z3345⟩⟩⟩,⟨⟨⟨Z164,Z3661,Z7461,Z164⟩,⟨Z948,Z5297,Z948,Z948⟩,⟨(R u38 Z1938 38),(R Z6391 u88 88),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u38 Z2773 38),Z6989,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z349,Z3875,(R Z7577 u28 28),Z349⟩,⟨Z1088,(R (R (R Z5529 u56 56) u90 90) u120 120),Z1088,Z1088⟩,⟨Z2136,Z6691,Z2136,Z2136⟩,⟨(R u127 Z3061 127),(R Z7088 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4891 u56 56) u120 120),(R Z7730 u118 118),(R u15 Z518 15)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5869 u56 56) u120 120),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2352,Z6778,Z2352,Z2352⟩,⟨Z3226,(R (R Z7186 u82 82) u118 118),Z3226,Z3226⟩⟩,⟨⟨Z719,(R Z5114 u90 90),Z719,Z719⟩,⟨(R (R Z1547 u90 90) u96 96),Z6143,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2527 113),Z6886,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3434,(R (R Z7276 u82 82) u118 118),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3452,(R Z7287 u82 82),(R u1 Z8 1)⟩,⟨(R u15 Z726 15),(R Z5152 u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1552 u90 90) u96 96),Z6159,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2534 113),Z6892,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3686,Z7467,(R Z188 u76 76)⟩,⟨Z953,(R (R Z5307 u56 56) u120 120),Z953,Z953⟩,⟨Z1977,Z6414,Z1977,Z1977⟩,⟨(R u63 Z2826 63),Z7005,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z365,Z3881,Z7601,Z365⟩,⟨Z1093,(R (R Z5550 u90 90) u100 100),Z1093,Z1093⟩,⟨(R (R Z2162 u34 34) u44 44),Z6700,(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨Z3073,(R Z7094 u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4902 u56 56) u120 120),Z7773,(R u79 Z551 79)⟩,⟨Z1375,Z5955,Z1375,Z1375⟩,⟨(R u38 Z2357 38),Z6789,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3233 63),(R Z7191 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3500,Z7331,(R u1 Z37 1)⟩,⟨(R u79 Z749 79),(R (R Z5191 u56 56) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),(R Z6207 u82 82),(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨(R u49 Z2597 49),(R Z6910 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3733,(R Z7500 u88 88),(R u65 Z232 65)⟩,⟨Z983,Z5348,Z983,Z983⟩,⟨Z2028,Z6579,Z2028,Z2028⟩,⟨(R u113 Z2947 113),Z7024,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z397,(R Z4567 u100 100),(R Z7632 u118 118),Z397⟩,⟨Z1168,(R (R (R Z5614 u56 56) u100 100) u120 120),Z1168,Z1168⟩,⟨(R u98 Z2182 98),Z6720,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z3112,(R Z7115 u28 28),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z632 15),(R Z4945 u76 76),Z7800,(R u15 Z632 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6007,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2380,Z6814,Z2380,Z2380⟩,⟨(R u127 Z3256 127),(R (R Z7212 u82 82) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3553,Z7384,(R u1 Z100 1)⟩,⟨(R u32 (R u15 Z766 15) 32),(R Z5223 u90 90),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6266,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2656,(R Z6944 u118 118),Z2656,Z2656⟩⟩,⟨⟨Z284,Z3773,(R Z7532 u88 88),Z284⟩,⟨Z1025,Z5398,Z1025,Z1025⟩,⟨(R (R Z2078 u100 100) u102 102),Z6619,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2989,(R Z7046 u82 82),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z440 65),(R Z4774 u100 100),(R (R Z7676 u28 28) u118 118),(R u65 Z440 65)⟩,⟨Z1254,(R (R (R Z5780 u56 56) u100 100) u120 120),Z1254,Z1254⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6739,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3154 127),Z7145,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z678,(R Z5047 u76 76),Z7827,Z678⟩,⟨Z1493,Z6042,Z1493,Z1493⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6838,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R Z7231 u28 28) u82 82),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨Z146,Z3617,Z7415,Z146⟩,⟨Z886,(R Z5271 u100 100),Z886,Z886⟩,⟨(R (R Z1918 u97 97) u102 102),Z6346,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u49 Z2706 49),(R Z6969 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3849,(R (R Z7555 u88 88) u118 118),(R u15 Z318 15)⟩,⟨Z1076,(R (R (R Z5470 u56 56) u100 100) u120 120),Z1076,Z1076⟩,⟨Z2110,(R Z6648 u118 118),Z2110,Z2110⟩,⟨(R u63 Z3024 63),Z7071,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z484,(R Z4822 u90 90),Z7711,Z484⟩,⟨Z1297,(R (R Z5847 u56 56) u120 120),Z1297,Z1297⟩,⟨Z2331,(R Z6760 u82 82),Z2331,Z2331⟩,⟨Z3201,(R Z7170 u118 118),Z3201,Z3201⟩⟩,⟨⟨Z707,Z5083,Z707,Z707⟩,⟨(R u32 Z1513 32),Z6106,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u108 Z2498 108),Z6870,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3378,(R (R Z7263 u82 82) u118 118),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R Z7291 u82 82),(R u65 Z19 65)⟩,⟨(R u15 Z731 15),Z5173,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u32 (R (R Z1627 u28 28) u31 31) 32),Z6166,(R u32 (R (R Z1627 u28 28) u31 31) 32),(R u32 (R (R Z1627 u28 28) u31 31) 32)⟩,⟨(R u49 Z2542 49),Z6897,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3699,Z7475,(R (R Z192 u76 76) u100 100)⟩,⟨Z965,(R Z5313 u90 90),Z965,Z965⟩,⟨Z2002,Z6436,Z2002,Z2002⟩,⟨(R u127 Z2850 127),Z7009,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z374,Z3885,Z7609,Z374⟩,⟨Z1110,(R (R (R Z5569 u56 56) u90 90) u120 120),Z1110,Z1110⟩,⟨(R u108 Z2166 108),Z6706,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R Z3096 u28 28) u44 44),Z7099,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4918 u56 56) u76 76) u120 120),Z7779,(R Z562 u76 76)⟩,⟨Z1382,(R Z5962 u82 82),Z1382,Z1382⟩,⟨Z2361,(R Z6793 u88 88),Z2361,Z2361⟩,⟨(R u63 Z3238 63),(R Z7198 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3506,Z7350,(R u1 Z43 1)⟩,⟨(R u79 Z753 79),Z5196,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1774,(R Z6220 u82 82),Z1774,Z1774⟩,⟨(R u113 Z2621 113),(R (R Z6915 u82 82) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z244,Z3756,(R (R Z7506 u28 28) u88 88),Z244⟩,⟨(R Z996 u28 28),(R (R Z5360 u56 56) u120 120),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u38 Z2032 38),Z6590,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2956 113),(R Z7032 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4586 u100 100),(R (R Z7658 u28 28) u118 118),(R Z403 u88 88)⟩,⟨(R Z1177 u88 88),(R (R Z5651 u56 56) u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2217 108),Z6725,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3116 108),Z7120,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4963 u56 56) u76 76) u120 120),(R Z7806 u118 118),(R u79 Z646 79)⟩,⟨(R Z1469 u31 31),Z6018,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2387,(R Z6822 u28 28),Z2387,Z2387⟩,⟨(R u127 Z3261 127),(R Z7216 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z113,Z3572,Z7394,Z113⟩,⟨(R u79 Z788 79),(R Z5229 u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1828,Z6280,Z1828,Z1828⟩,⟨(R Z2670 u56 56),(R Z6948 u88 88),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z294,Z3797,(R Z7538 u88 88),Z294⟩,⟨Z1052,(R (R Z5405 u56 56) u120 120),Z1052,Z1052⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R Z6624 u118 118),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨Z2997,(R (R Z7051 u82 82) u118 118),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z449 65),(R Z4785 u90 90),(R Z7684 u28 28),(R u65 Z449 65)⟩,⟨Z1274,(R (R (R Z5786 u56 56) u100 100) u120 120),Z1274,Z1274⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6745,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u127 Z3165 127),(R Z7150 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z690,(R (R (R Z5054 u56 56) u76 76) u120 120),Z7831,Z690⟩,⟨Z1497,Z6067,Z1497,Z1497⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6854 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3320,(R (R Z7237 u28 28) u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z152,Z3642,(R Z7427 u28 28),Z152⟩,⟨Z917,(R Z5276 u100 100),Z917,Z917⟩,⟨(R Z1923 u97 97),(R Z6366 u88 88),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2739 113),(R Z6976 u28 28),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3861,(R Z7563 u88 88),(R u79 Z334 79)⟩,⟨Z1080,(R (R Z5500 u56 56) u120 120),Z1080,Z1080⟩,⟨Z2116,Z6660,Z2116,Z2116⟩,⟨(R u63 Z3037 63),(R Z7080 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4839 u100 100),(R Z7716 u118 118),(R (R Z508 u76 76) u90 90)⟩,⟨Z1307,(R (R Z5854 u56 56) u120 120),Z1307,Z1307⟩,⟨Z2343,(R Z6765 u88 88),Z2343,Z2343⟩,⟨Z3213,(R (R Z7174 u82 82) u88 88),Z3213,Z3213⟩⟩,⟨⟨Z712,(R (R Z5099 u56 56) u120 120),Z712,Z712⟩,⟨Z1517,(R Z6122 u28 28),Z1517,Z1517⟩,⟨(R u49 Z2510 49),Z6878,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3397,(R Z7268 u82 82),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3467,(R (R Z7308 u28 28) u88 88),(R u65 Z24 65)⟩,⟨(R (R u15 Z741 15) u31 31),Z5177,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u32 (R (R Z1631 u28 28) u31 31) 32),(R Z6182 u82 82),(R u32 (R (R Z1631 u28 28) u31 31) 32),(R u32 (R (R Z1631 u28 28) u31 31) 32)⟩,⟨(R u49 Z2548 49),(R Z6901 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3706,(R Z7488 u118 118),(R u1 Z201 1)⟩,⟨Z970,(R Z5328 u90 90),Z970,Z970⟩,⟨Z2009,(R Z6466 u28 28),Z2009,Z2009⟩,⟨(R u49 Z2917 49),(R Z7014 u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z378,(R (R Z4243 u56 56) u120 120),(R Z7616 u118 118),Z378⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R (R Z5578 u56 56) u90 90) u120 120),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u108 (R u98 Z2173 98) 108),(R Z6711 u118 118),(R u108 (R u98 Z2173 98) 108),(R u108 (R u98 Z2173 98) 108)⟩,⟨Z3101,(R Z7105 u118 118),Z3101,Z3101⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4930 u76 76),Z7791,(R (R Z588 u28 28) u44 44)⟩,⟨Z1392,Z5970,Z1392,Z1392⟩,⟨(R u38 Z2365 38),(R Z6799 u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3248 127),(R (R Z7202 u82 82) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3521,Z7370,(R u65 Z66 65)⟩,⟨Z758,Z5202,Z758,Z758⟩,⟨Z1787,(R (R Z6227 u82 82) u118 118),Z1787,Z1787⟩,⟨(R u113 Z2632 113),Z6928,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z261,Z3761,(R (R Z7511 u28 28) u88 88),Z261⟩,⟨Z1016,(R Z5378 u100 100),Z1016,Z1016⟩,⟨Z2039,Z6598,Z2039,Z2039⟩,⟨Z2966,(R Z7036 u118 118),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4737 u76 76) u90 90),(R Z7664 u28 28),(R u1 Z408 1)⟩,⟨(R u32 Z1187 32),(R (R Z5690 u56 56) u120 120),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u108 Z2225 108),Z6730,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3126 63),Z7125,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4988 u56 56) u76 76) u120 120),Z7814,(R u79 Z657 79)⟩,⟨Z1478,Z6026,Z1478,Z1478⟩,⟨(R Z2396 u102 102),(R (R Z6827 u28 28) u118 118),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3267 63),(R Z7221 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3589,(R (R Z7399 u28 28) u88 88),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5234 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1871,(R Z6294 u88 88),Z1871,Z1871⟩,⟨Z2688,(R Z6953 u88 88),Z2688,Z2688⟩⟩,⟨⟨(R Z298 u102 102),Z3813,(R (R Z7544 u88 88) u118 118),(R Z298 u102 102)⟩,⟨Z1063,(R (R Z5412 u56 56) u120 120),Z1063,Z1063⟩,⟨Z2089,Z6630,Z2089,Z2089⟩,⟨Z3008,Z7060,Z3008,Z3008⟩⟩,⟨⟨Z459,Z4791,Z7698,Z459⟩,⟨(R Z1283 u90 90),Z5827,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2312,(R Z6749 u82 82),Z2312,Z2312⟩,⟨Z3182,Z7155,Z3182,Z3182⟩⟩,⟨⟨Z694,Z5066,Z7839,Z694⟩,⟨(R u32 Z1502 32),Z6087,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2477 u44 44),Z6860,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3327,(R Z7244 u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z160,Z3651,Z7453,Z160⟩,⟨Z939,Z5293,Z939,Z939⟩,⟨(R u38 Z1932 38),(R Z6386 u88 88),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2750 u118 118),(R Z6981 u28 28),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z343 79),Z3868,(R Z7567 u28 28),(R u79 Z343 79)⟩,⟨Z1085,(R Z5514 u90 90),Z1085,Z1085⟩,⟨(R Z2133 u97 97),Z6670,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u127 Z3051 127),(R Z7084 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z512,Z4879,Z7727,Z512⟩,⟨(R Z1314 u28 28),(R (R Z5863 u56 56) u120 120),(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨Z2348,Z6775,Z2348,Z2348⟩,⟨Z3222,(R Z7181 u82 82),Z3222,Z3222⟩⟩,⟨⟨Z716,(R Z5110 u90 90),Z716,Z716⟩,⟨Z1535,Z6139,Z1535,Z1535⟩,⟨(R u49 Z2524 49),Z6882,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3420,(R Z7272 u82 82),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3493,(R Z7316 u88 88),(R u65 Z31 65)⟩,⟨(R u79 Z745 79),Z5186,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u98 Z1758 98),(R Z6199 u82 82),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u113 (R u98 Z2575 98) 113),(R (R Z6905 u28 28) u82 82),(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3719,(R Z7495 u88 88),(R u65 Z221 65)⟩,⟨Z976,(R Z5335 u90 90),Z976,Z976⟩,⟨Z2019,Z6520,Z2019,Z2019⟩,⟨(R u49 Z2932 49),Z7019,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z386,(R (R Z4358 u56 56) u120 120),Z7627,Z386⟩,⟨Z1141,(R (R (R Z5584 u56 56) u90 90) u120 120),Z1141,Z1141⟩,⟨(R u108 (R u98 Z2177 98) 108),Z6715,(R u108 (R u98 Z2177 98) 108),(R u108 (R u98 Z2177 98) 108)⟩,⟨Z3108,(R Z7110 u28 28),Z3108,Z3108⟩⟩,⟨⟨Z618,(R Z4937 u76 76),Z7795,Z618⟩,⟨(R (R Z1442 u90 90) u96 96),Z5994,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2371,(R (R Z6804 u88 88) u118 118),Z2371,Z2371⟩,⟨(R u127 Z3252 127),(R (R Z7207 u82 82) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3545,Z7376,(R u1 Z89 1)⟩,⟨(R u15 Z762 15),Z5207,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1809,Z6242,Z1809,Z1809⟩,⟨(R u113 Z2636 113),(R Z6932 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z268,Z3765,(R Z7518 u88 88),Z268⟩,⟨(R Z1020 u82 82),Z5391,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2048,Z6607,Z2048,Z2048⟩,⟨Z2981,(R (R Z7041 u28 28) u82 82),Z2981,Z2981⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4765 u56 56) u120 120),(R Z7669 u28 28),(R u1 Z424 1)⟩,⟨(R u32 Z1199 32),(R (R (R Z5771 u56 56) u100 100) u120 120),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u108 Z2269 108),(R Z6734 u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 Z3140 63),Z7138,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z669,(R (R (R Z5033 u56 56) u76 76) u120 120),Z7819,Z669⟩,⟨Z1482,Z6031,Z1482,Z1482⟩,⟨Z2401,Z6832,Z2401,Z2401⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7226 u82 82),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,(R Z7404 u88 88),(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5244 u56 56) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1880 38),Z6334,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R Z2697 u100 100),(R Z6958 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u15 Z309 15),Z3830,(R Z7549 u88 88),(R u15 Z309 15)⟩,⟨Z1071,(R (R Z5416 u56 56) u120 120),Z1071,Z1071⟩,⟨Z2105,Z6640,Z2105,Z2105⟩,⟨(R Z3016 u90 90),Z7067,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z475,(R (R Z4796 u56 56) u120 120),Z7705,Z475⟩,⟨Z1293,Z5839,Z1293,Z1293⟩,⟨Z2326,(R Z6753 u82 82),Z2326,Z2326⟩,⟨Z3196,(R Z7161 u118 118),Z3196,Z3196⟩⟩,⟨⟨Z702,Z5072,Z7850,Z702⟩,⟨Z1507,Z6092,Z1507,Z1507⟩,⟨(R u108 Z2492 108),Z6865,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3351,(R Z7257 u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z165,Z3671,Z7462,Z165⟩,⟨Z949,(R (R Z5300 u56 56) u120 120),Z949,Z949⟩,⟨(R u38 Z1939 38),(R (R Z6394 u88 88) u118 118),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R Z2775 u56 56),(R Z6990 u118 118),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z353,Z3876,Z7584,Z353⟩,⟨Z1089,(R Z5531 u90 90),Z1089,Z1089⟩,⟨Z2142,Z6692,Z2142,Z2142⟩,⟨(R u127 Z3062 127),(R Z7089 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4895 u56 56) u120 120),Z7731,(R u15 Z519 15)⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R Z5870 u56 56) u120 120),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u38 Z2353 38),(R Z6779 u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R Z3227 u118 118),(R Z7187 u82 82),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z720,Z5120,Z720,Z720⟩,⟨(R (R Z1548 u90 90) u96 96),Z6147,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2529 113),(R Z6887 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3436,(R Z7277 u82 82),Z3436,Z3436⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40191 ok40191)
