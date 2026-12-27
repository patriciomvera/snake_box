import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s28248 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539321) (lf 90117) (lf 90117)) (node (lf 16040452267) (lf 113263388508236) (lf 16040452267) (lf 16040452267)) (node (lf 7315496973) (lf 105015977803836) (lf 7315496973) (lf 7315496973)) (node (lf 7584194665) (lf 1098987168514752532) (lf 7584194665) (lf 7584194665))) (node (node (lf 9887580933094851559428) (lf 837748699420753936) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1098981675520925874) (lf 864793389479493690) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 64327403610181) (lf 74774038609928) (lf 64327403610181) (lf 64327403610181)) (node (lf 113643749955257345633878072) (lf 108858899480612) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1269787) (lf 85767544438812) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 860288693024784392) (lf 1548349) (lf 1548349)) (node (lf 53332555767885) (lf 945830695786921992) (lf 53332555767885) (lf 53332555767885)) (node (lf 2105567) (lf 7969840214434912895026) (lf 2105567) (lf 2105567))) (node (node (lf 12953329809) (lf 100062001020968) (lf 12953329809) (lf 12953329809)) (node (lf 125357547602052) (lf 122608700391460) (lf 125357547602052) (lf 125357547602052)) (node (lf 7047274567) (lf 120953527566348) (lf 7047274567) (lf 7047274567)) (node (lf 3506479) (lf 8560235109484052758588) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1597579) (lf 837759151358033948) (lf 1597579) (lf 1597579)) (node (lf 1466419) (lf 16643981396) (lf 1466419) (lf 1466419)) (node (lf 1071978770998050958) (lf 1004418178912763974) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315731) (lf 828753594659684388) (lf 16846315731) (lf 16846315731))) (node (node (lf 7600842263877932630150) (lf 9664462864) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135801968418967) (lf 927853679867445324) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164807) (lf 6272640657369000624136) (lf 135804116164807) (lf 135804116164807)) (node (lf 136904835801273) (lf 6936777503711955402790) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 18143888187405) (lf 6715425576528734748700) (lf 18143888187405) (lf 18143888187405)) (node (lf 139101174472891) (lf 105014500835340) (lf 139101174472891) (lf 139101174472891)) (node (lf 138553297830044) (lf 91262015537164) (lf 138553297830044) (lf 138553297830044)) (node (lf 8658034785) (lf 7969840217733447778360) (lf 8658034785) (lf 8658034785))) (node (node (lf 25841275035655) (lf 119852807913512) (lf 25841275035655) (lf 25841275035655)) (node (lf 729159) (lf 882810541465698342) (lf 729159) (lf 729159)) (node (lf 8121032805) (lf 134148203511828) (lf 8121032805) (lf 8121032805)) (node (lf 3375425) (lf 8117513256112264724548) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1105927) (lf 13691543628) (lf 1105927) (lf 1105927)) (node (lf 8929043885775664726162) (lf 9150422825756193669166) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510190609) (lf 1004423677678944344) (lf 6510190609) (lf 6510190609)) (node (lf 139104933028021) (lf 846774590507466788) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 945853788618670227) (lf 918813494458548240) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 66524816023593) (lf 8855401038958056620110) (lf 66524816023593) (lf 66524816023593)) (node (lf 66526963769429) (lf 6936777487219280986120) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846315707) (lf 8560136018197622521894) (lf 16846315707) (lf 16846315707))) (node (node (lf 270363) (lf 1134992876326518812) (lf 270363) (lf 270363)) (node (lf 516155) (lf 127558314950668) (lf 516155) (lf 516155)) (node (lf 942187) (lf 972878680487821324) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 9002902921859335503928) (lf 3285391) (lf 3285391))) (node (node (lf 8486322024707295297670) (lf 102266661453876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 1044957720505810986) (lf 1663051) (lf 1663051)) (node (lf 8255283307) (lf 891810587452260372) (lf 8255283307) (lf 8255283307)) (node (lf 3342675) (lf 972886378411655238) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9740061023700435124228) (lf 112155823800355) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 64325524332597) (lf 963869282075836468) (lf 64325524332597) (lf 64325524332597)) (node (lf 1089988771729391762) (lf 828737101985054728) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130743) (lf 1098979471933243428) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159239) (lf 1080943082922999824) (lf 12282159239) (lf 12282159239)) (node (lf 67623924949035) (lf 1135043453861691476) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003407855771) (lf 8117414143935113560072) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067245757) (lf 9002812842170206535722) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1826967) (lf 14362001448) (lf 1826967) (lf 1826967)) (node (lf 9445602264933595545760) (lf 118760074313748) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990819) (lf 990899676335603724) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 7305793462074738245692) (lf 3490077) (lf 3490077))) (node (node (lf 10994736881380117200906) (lf 136351656640566) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8634058124478159274122) (lf 860290895269298232) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 882808885621522452) (lf 1957999) (lf 1957999)) (node (lf 3342691) (lf 9003002018643323879512) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403384938639) (lf 131955086458956) (lf 131403384938639) (lf 131403384938639)) (node (lf 59929625468941) (lf 909834889686761540) (lf 59929625468941) (lf 59929625468941)) (node (lf 1990771) (lf 990907372917112852) (lf 1990771) (lf 1990771))) (node (node (lf 9887797112474236461060) (lf 79170474672144) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1499191) (lf 9298276008120105762874) (lf 1499191) (lf 1499191)) (node (lf 51132995510293) (lf 801715503818375176) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775456473) (lf 1098993765584617508) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6107389979) (lf 105563585773596) (lf 6107389979) (lf 6107389979)) (node (lf 33539064504349) (lf 1004410478170505224) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555702301) (lf 8560280116893024223240) (lf 53332555702301) (lf 53332555702301)) (node (lf 2056415) (lf 9002893911361545863218) (lf 2056415) (lf 2056415))) (node (node (lf 417827) (lf 918839882200645672) (lf 417827) (lf 417827)) (node (lf 56630687883271) (lf 118760074313764) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040927463) (lf 134148204101644) (lf 16040927463) (lf 16040927463)) (node (lf 3359031) (lf 9002983988851651575868) (lf 3359031) (lf 3359031)))) (node (node (node (lf 872488965) (lf 1335336) (lf 872488965) (lf 872488965)) (node (lf 32439284424723) (lf 138552827412566) (lf 32439284424723) (lf 32439284424723)) (node (lf 7583948877) (lf 122608834936902) (lf 7583948877) (lf 7583948877)) (node (lf 68727597867093) (lf 990883183660941348) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10805715081) (lf 7084360451406527102992) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651826838) (lf 1080976068271833164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 7748380183268449107976) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9187586568371679461560) (lf 7305739406784581795878) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 51131384569877) (lf 819740900531290140) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557138589) (lf 105015977410572) (lf 106115557138589) (lf 106115557138589)) (node (lf 778327) (lf 7248052236) (lf 778327) (lf 778327)) (node (lf 8657838145) (lf 9002857885863061717048) (lf 8657838145) (lf 8657838145))) (node (node (lf 30239724199943) (lf 1117010363385823272) (lf 30239724199943) (lf 30239724199943)) (node (lf 5973270537) (lf 945860936248999974) (lf 5973270537) (lf 5973270537)) (node (lf 8121032745) (lf 945847186716147732) (lf 8121032745) (lf 8121032745)) (node (lf 3522881) (lf 8560262135479863541828) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9597689991) (lf 14631067738) (lf 9597689991) (lf 9597689991)) (node (lf 33538930286643) (lf 819754093865517108) (lf 33538930286643) (lf 33538930286643)) (node (lf 925713) (lf 122610042896472) (lf 925713) (lf 925713)) (node (lf 9298276040563618513076) (lf 1044932977064558628) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10182981046450943836164) (lf 9150503874056812068880) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136901614297269) (lf 1117005965339394126) (lf 136901614297269) (lf 136901614297269)) (node (lf 16644776150) (lf 7453313342881852227592) (lf 16644776150) (lf 16644776150)) (node (lf 9298289549712696230074) (lf 7969876236634862157862) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 86441664369572614215221262) (lf 1080949679992864796) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564859) (lf 12818087956) (lf 1564859) (lf 1564859)) (node (lf 1892581) (lf 1098979471933243404) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 9002920936257845018680) (lf 3178765) (lf 3178765))) (node (node (lf 31338833174537) (lf 12080283700) (lf 31338833174537) (lf 31338833174537)) (node (lf 99740291233317385788735498) (lf 860290894866645042) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943819) (lf 97863783038996) (lf 16040943819) (lf 16040943819)) (node (lf 3391835) (lf 972888577434910794) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1138699) (lf 1080976073842098252) (lf 1138699) (lf 1138699)) (node (lf 33538661720085) (lf 1080962874132398132) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972369477) (lf 1044909887320064008) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577781943) (lf 1044938474622779428) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563860617) (lf 9150548910053085855760) (lf 14563860617) (lf 14563860617)) (node (lf 138001394393267) (lf 1117024657037197408) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956933029609626) (lf 7305793433487435923464) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224522429) (lf 8560118005998136262698) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1318945) (lf 16643981352) (lf 1318945) (lf 1318945)) (node (lf 680003) (lf 12818677780) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 972886377069330444) (lf 7047258149) (lf 7047258149)) (node (lf 3195173) (lf 8560172059089269456956) (lf 3195173) (lf 3195173))) (node (node (lf 837765199679471754) (lf 12482936890) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7315497035) (lf 1004411580903374904) (lf 7315497035) (lf 7315497035)) (node (lf 16175194347) (lf 972880879511109652) (lf 16175194347) (lf 16175194347)) (lf 3309933)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 16174669969) (lf 13825212494) (lf 16174669969) (lf 16174669969)) (node (lf 120960038027460) (lf 972885284470063172) (lf 120960038027460) (lf 120960038027460)) (node (lf 8255332403) (lf 1044953867785797652) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731956871) (lf 1134986279256391696) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855638) (lf 963875879145603136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106587207) (lf 891787497707962376) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956283609) (lf 127550597431332) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14698127515) (lf 119857237147676) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311925) (lf 1004421473286946824) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103053766861) (lf 1098953083654602760) (lf 139103053766861) (lf 139103053766861)) (node (lf 2023615) (lf 9002983983354093436978) (lf 2023615) (lf 2023615))) (node (node (lf 29139809902597) (lf 1116998268757737512) (lf 29139809902597) (lf 29139809902597)) (node (lf 963883583311200390) (lf 12818677796) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911047) (lf 101158828146708) (lf 16040911047) (lf 16040911047)) (node (lf 3522871) (lf 9003056046445689634876) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1409392645) (lf 11678277678) (lf 1409392645) (lf 1409392645)) (node (lf 92487031319405306755432466) (lf 16107044960) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 647185) (lf 1004423676739420234) (lf 647185) (lf 647185)) (node (lf 112434676557187077582258228) (lf 801734195516096548) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 5570207763) (lf 7896017190651223769104) (lf 5570207763) (lf 5570207763)) (node (lf 31339772813353) (lf 1135019264605683788) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777753) (lf 747672312182259720) (lf 1777753) (lf 1777753)) (node (lf 8389615707) (lf 8560118003799113007142) (lf 8389615707) (lf 8389615707))) (node (node (lf 121508719730843) (lf 918820092333621276) (lf 121508719730843) (lf 121508719730843)) (node (lf 864795044787683484) (lf 111063492804620) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1827023) (lf 1044926379994693644) (lf 1827023) (lf 1827023)) (node (lf 17249018097) (lf 8117450199120411656248) (lf 17249018097) (lf 17249018097))) (node (node (lf 88859811120685952419553314) (lf 98967723868206) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 565257) (lf 1044940128051331110) (lf 565257) (lf 565257)) (node (lf 1117024664621465828) (lf 801734195516096532) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3260741) (lf 990899677409542212) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208351879) (lf 16644595832) (lf 11208351879) (lf 11208351879)) (node (lf 33538661834789) (lf 7527136372163099492404) (lf 33538661834789) (lf 33538661834789)) (node (lf 63228026216531) (lf 122610311331932) (lf 63228026216531) (lf 63228026216531)) (node (lf 1135043461982748852) (lf 882806686598234148) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 5838659603) (lf 8043708236831480463376) (lf 5838659603) (lf 5838659603)) (node (lf 12953526453) (lf 117654187327572) (lf 12953526453) (lf 12953526453)) (node (lf 121510733439179) (lf 8560117987306438590472) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 7969939287029645459494) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1564833) (lf 11677319208) (lf 1564833) (lf 1564833)) (node (lf 11806492703664705601592) (lf 122607492284436) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876131) (lf 945859281344233484) (lf 1876131) (lf 1876131)) (node (lf 3293453) (lf 8117540271112959230008) (lf 3293453) (lf 3293453))) (node (node (lf 57728185999397) (lf 136351522422836) (lf 57728185999397) (lf 57728185999397)) (node (lf 120410282221707) (lf 1004411580500721714) (lf 120410282221707) (lf 120410282221707)) (node (lf 15772246187) (lf 891813885987192852) (lf 15772246187) (lf 15772246187)) (node (lf 3375457) (lf 8560262143176444936274) (lf 3375457) (lf 3375457)))) (node (node (node (lf 5033517067) (lf 7084252365015470014480) (lf 5033517067) (lf 5033517067)) (node (lf 93091568025198314593337380) (lf 9150449851752004452406) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327672045651) (lf 765686706262409224) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528440295481) (lf 909834881834975268) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14564139169) (lf 1116971880478933008) (lf 14564139169) (lf 14564139169)) (node (lf 102816351084699) (lf 122610311200831) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555817037) (lf 7969885227341442498568) (lf 53332555817037) (lf 53332555817037)) (node (lf 1153060609606779068) (lf 8560262121186212380714) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 4362346513) (lf 918833285130780712) (lf 4362346513) (lf 4362346513)) (node (lf 1728707) (lf 105014769303588) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 990902974870536204) (lf 7852564549) (lf 7852564549)) (node (lf 3326245) (lf 7969885255928744820796) (lf 3326245) (lf 3326245))) (node (node (lf 8633913991695749628042) (lf 112163071557696) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 42336231399437) (lf 1044957721445335096) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943823) (lf 1098981670956531732) (lf 16040943823) (lf 16040943823)) (lf 3277173)))) (node (node (node (node (lf 1335431) (lf 10939924496) (lf 1335431) (lf 1335431)) (node (lf 16107552912) (lf 14362001492) (lf 16107552912) (lf 16107552912)) (node (lf 131405532717255) (lf 107764958199876) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662547) (lf 1099005860212703252) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892706443) (lf 105562780467216) (lf 13892706443) (lf 13892706443)) (node (lf 101717107859607) (lf 9150548936441364922432) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415315) (lf 990866690986508296) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641107641) (lf 6936741474914936373286) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14698111115) (lf 138548935098396) (lf 14698111115) (lf 14698111115)) (node (lf 11658900734477227950108) (lf 1099000913752653832) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 138553297944780) (lf 107756703088652) (lf 138553297944780) (lf 138553297944780)) (node (lf 8658067577) (lf 7231970454783723536440) (lf 8658067577) (lf 8658067577))) (node (node (lf 88255274414891845003001860) (lf 1117004865827602472) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 581701) (lf 860280998456541222) (lf 581701) (lf 581701)) (node (lf 15503777959) (lf 115454224138260) (lf 15503777959) (lf 15503777959)) (node (lf 3440955) (lf 891820485607211076) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630683653) (lf 12215148598) (lf 4630683653) (lf 4630683653)) (node (lf 102816619585683) (lf 138555109113976) (lf 102816619585683) (lf 102816619585683)) (node (lf 794701) (lf 1004423677276291154) (lf 794701) (lf 794701)) (node (lf 139104933028083) (lf 891806189405683748) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161207443) (lf 7600923328666862616592) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136297) (lf 113256140800078) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510288983) (lf 7748398197666958622728) (lf 6510288983) (lf 6510288983)) (node (lf 16980599019) (lf 7305757421183091310630) (lf 16980599019) (lf 16980599019))) (node (node (lf 990895282853224602) (lf 8855364982673246896156) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1135011022429913244) (lf 122610042732556) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 876645) (lf 846777889042399244) (lf 876645) (lf 876645)) (node (lf 3187075) (lf 7969885253729721565240) (lf 3187075) (lf 3187075))) (node (node (lf 819750800901554310) (lf 112161863598126) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 860249) (lf 882810541734133802) (lf 860249) (lf 860249)) (node (lf 136355549880550) (lf 1098971775351734292) (lf 136355549880550) (lf 136355549880550)) (node (lf 3244363) (lf 1098986069003436100) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13356032135) (lf 1135009371618508858) (lf 13356032135) (lf 13356032135)) (node (lf 64324987412517) (lf 918833286473154612) (lf 64324987412517) (lf 64324987412517)) (node (lf 102158438020455122562727954) (lf 134153237332076) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986667575) (lf 972878680487821348) (lf 7986667575) (lf 7986667575))) (node (node (lf 1499287) (lf 9298086833846011674640) (lf 1499287) (lf 1499287)) (node (lf 1116998273120780468) (lf 1135026961187029076) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 121510733373595) (lf 7305757404690416893960) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658419772) (lf 9002983976757023670310) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1564827) (lf 12885426216) (lf 1564827) (lf 1564827)) (node (lf 12953559225) (lf 107764957872148) (lf 12953559225) (lf 12953559225)) (node (lf 1892515) (lf 1098981670956531724) (lf 1892515) (lf 1892515)) (node (lf 3277077) (lf 8560280143281303289912) (lf 3277077) (lf 3277077))) (node (node (lf 32438747488267) (lf 112162400469046) (lf 32438747488267) (lf 32438747488267)) (node (lf 8634058124478226456770) (lf 1044957721042681906) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13429734148749317144652) (lf 990893079265738772) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3514795) (lf 1044950569519480914) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13624369291) (lf 702640713149677584) (lf 13624369291) (lf 13624369291)) (node (lf 134702859460787) (lf 1116992771199762486) (lf 134702859460787) (lf 134702859460787)) (node (lf 64327135158293) (lf 909801896485748744) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445950943288) (lf 107759387836452) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 118759605141654) (lf 10469310492) (lf 118759605141654) (lf 118759605141654)) (node (lf 9224227824150620029098) (lf 122604673597448) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605909) (lf 7748542312855034740744) (lf 68725718605909) (lf 68725718605909)) (node (lf 115457138689183988937637950) (lf 8560118010396182773810) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10805813393) (lf 1080962874132037672) (lf 10805813393) (lf 10805813393)) (node (lf 97926681115943859833552900) (lf 122607894986788) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 990910671452045324) (lf 15638241477) (lf 15638241477)) (node (lf 3309867) (lf 909830486070214716) (lf 3309867) (lf 3309867))) (node (node (lf 11142328850567594852366) (lf 119859653066816) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7315497029) (lf 972882535489667132) (lf 7315497029) (lf 7315497029)) (node (lf 16040714415) (lf 1044942872669356052) (lf 16040714415) (lf 16040714415)) (lf 3375481))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (node (lf 11745419407) (lf 13690896460) (lf 11745419407) (lf 11745419407)) (node (lf 59929625468997) (lf 1098983325056270396) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194345) (lf 1044946171204288532) (lf 16175194345) (lf 16175194345))) (node (node (lf 9887797105876965343236) (lf 864770297587630096) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 134152768102578) (lf 9150449853951027707962) (lf 134152768102578) (lf 134152768102578)) (node (lf 48933972254741) (lf 1098953083653881864) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775554793) (lf 1098987168514752548) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3959660571) (lf 98966515908636) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026805) (lf 860290892048072712) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725987057749) (lf 9002956938666584981512) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105535) (lf 8117414167024857743410) (lf 2105535) (lf 2105535))) (node (node (lf 303139) (lf 1116992771199516712) (lf 303139) (lf 303139)) (node (lf 1026932878448541828) (lf 122608834625572) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274535) (lf 1098999263142838284) (lf 7047274535) (lf 7047274535)) (node (lf 3522863) (lf 9002956967253887303740) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1335443) (lf 864780749122306076) (lf 1335443) (lf 1335443)) (node (lf 32439284441139) (lf 16912449620) (lf 32439284441139) (lf 32439284441139)) (node (lf 1071978770998018190) (lf 1004421477447696454) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315699) (lf 846767993437601828) (lf 16846315699) (lf 16846315699))) (node (node (lf 1187857) (lf 131951059927056) (lf 1187857) (lf 1187857)) (node (lf 7010591510958326464662) (lf 8855365009061525962828) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 6789149491433807593480) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302812360920) (lf 9002812839971183280166) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 33537319477269) (lf 7084369465202851627036) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916399665309) (lf 105014769303564) (lf 103916399665309) (lf 103916399665309)) (node (lf 1826911) (lf 101158828146700) (lf 1826911) (lf 1826911)) (node (lf 8658034753) (lf 8117414170323392626744) (lf 8658034753) (lf 8658034753))) (node (node (lf 56628003282983) (lf 6443139112) (lf 56628003282983) (lf 56628003282983)) (node (lf 860231) (lf 1004410480183771174) (lf 860231) (lf 860231)) (node (lf 8121098345) (lf 828753594659684372) (lf 8121098345) (lf 8121098345)) (node (lf 3408193) (lf 8560235113882099269700) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617319431) (lf 13825761358) (lf 2617319431) (lf 2617319431)) (node (lf 8929061900174174208146) (lf 6863008549512073887796) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 7583932433) (lf 1044953873624399960) (lf 7583932433) (lf 7583932433)) (node (lf 136905641205941) (lf 882803388063301668) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 46731190509573) (lf 8043699229632225706000) (lf 46731190509573) (lf 46731190509573)) (node (lf 11511308769138242388008) (lf 9150548944137946316878) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 8120901717) (lf 9002812823478508863496) (lf 8120901717) (lf 8120901717)) (node (lf 16846250203) (lf 846767996659007526) (lf 16846250203) (lf 16846250203))) (node (node (lf 270359) (lf 8855401011470265925660) (lf 270359) (lf 270359)) (node (lf 516151) (lf 12818677772) (lf 516151) (lf 516151)) (node (lf 942147) (lf 990893079265738764) (lf 942147) (lf 942147)) (node (lf 3293443) (lf 7748542339243313807416) (lf 3293443) (lf 3293443))) (node (node (lf 31338833174565) (lf 105565196386356) (lf 31338833174565) (lf 31338833174565)) (node (lf 50033081278475) (lf 105014769844266) (lf 50033081278475) (lf 50033081278475)) (node (lf 7315742795) (lf 945853783786012692) (lf 7315742795) (lf 7315742795)) (node (lf 3408215) (lf 1044943972449714246) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9731907719) (lf 112161125466188) (lf 9731907719) (lf 9731907719)) (node (lf 31339638464533) (lf 98962489638964) (lf 31339638464533) (lf 31339638464533)) (node (lf 1089990970752647314) (lf 846751500762972168) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880279) (lf 891816085010481188) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642887) (lf 1116971880478834704) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 1080981565830070358) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003407790235) (lf 8560136001704948105224) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067049149) (lf 6936804527508742930474) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1564815) (lf 14630469672) (lf 1564815) (lf 1564815)) (node (lf 565315) (lf 122610042732564) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 1044942872669356044) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522845) (lf 7453367414664683094076) (lf 3522845) (lf 3522845))) (node (node (lf 102816082649227) (lf 138550679928886) (lf 102816082649227) (lf 102816082649227)) (node (lf 1679437) (lf 1004406083345154104) (lf 1679437) (lf 1679437)) (node (lf 7584210991) (lf 891816085010481172) (lf 7584210991) (lf 7584210991)) (node (lf 3211625) (lf 1044953868054364248) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 8781505959233624260750) (lf 136353133035596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121509793849541) (lf 1004413780731969604) (lf 121509793849541) (lf 121509793849541)) (node (lf 7852679251) (lf 1044950569250865172) (lf 7852679251) (lf 7852679251))) (node (node (lf 1171471) (lf 79171279978512) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 9150503900445091135552) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327672045589) (lf 828737101985251336) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775456441) (lf 1044953867785797668) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537361555) (lf 112160655638556) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860085) (lf 1004411577682149384) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725987057693) (lf 9003001974662858768392) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056383) (lf 9002902918560800620594) (lf 2056383) (lf 2056383))) (node (node (lf 1368227) (lf 927847081589604392) (lf 1368227) (lf 1368227)) (node (lf 127008023109831) (lf 122610042732580) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577798375) (lf 91262015537172) (lf 16577798375) (lf 16577798375)) (node (lf 3408183) (lf 8560280145480326545468) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409359877) (lf 548904) (lf 1409359877) (lf 1409359877)) (node (lf 63225878470707) (lf 14630518874) (lf 63225878470707) (lf 63225878470707)) (node (lf 5302231057) (lf 1099000917913403462) (lf 5302231057) (lf 5302231057)) (node (lf 68727597867061) (lf 1044926379994693668) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 87970662170760) (lf 7527082309176361648144) (lf 87970662170760) (lf 87970662170760)) (node (lf 9076653868811560468630) (lf 981896875395989580) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 7969741112153366380552) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854497302006923448) (lf 7453313359374526644262) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 51131384569869) (lf 864776896805077020) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472885) (lf 107764957872140) (lf 139101174472885) (lf 139101174472885)) (node (lf 778319) (lf 828753594659684364) (lf 778319) (lf 778319)) (node (lf 17249050873) (lf 7305793459875714990136) (lf 17249050873) (lf 17249050873))) (node (node (lf 56628540203047) (lf 131948912312360) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047012361) (lf 972882534013272102) (lf 7047012361) (lf 7047012361)) (node (lf 108807751488355205487820840) (lf 972868784883023892) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3547567) (lf 972885278900027460) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 1335392) (lf 10134560903) (lf 10134560903)) (node (lf 31339638579237) (lf 819754094670823476) (lf 31339638579237) (lf 31339638579237)) (node (lf 7584096273) (lf 1098997069152944216) (lf 7584096273) (lf 7584096273)) (node (lf 1135043461982863540) (lf 97863783039012) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10182981059645083369476) (lf 9298077826646756917264) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953526455) (lf 1135020364117311566) (lf 12953526455) (lf 12953526455)) (node (lf 1794139) (lf 7748461248061741924360) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 8560172046994641551398) (lf 2072701) (lf 2072701))) (node (node (lf 1319067) (lf 1116978477548699676) (lf 1319067) (lf 1319067)) (node (lf 1564855) (lf 14965571604) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 882808885621522444) (lf 1925349) (lf 1925349)) (node (lf 3195149) (lf 7969939296925250109496) (lf 3195149) (lf 3195149))) (node (node (lf 57728185999399) (lf 117659824472116) (lf 57728185999399) (lf 57728185999399)) (node (lf 120410416455883) (lf 1004406082942500914) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943787) (lf 1098976173398310932) (lf 16040943787) (lf 16040943787)) (node (lf 3440987) (lf 1044946171472969802) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2885787659) (lf 113260637192270) (lf 2885787659) (lf 2885787659)) (node (lf 64325524299813) (lf 1135006070466150452) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327403610195) (lf 1098953083653816328) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577650871) (lf 103361341259812) (lf 16577650871) (lf 16577650871))) (node (node (lf 14564139159) (lf 981863890047156240) (lf 14564139159) (lf 14564139159)) (node (lf 103916399583387) (lf 1135039055815114848) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956382669815962) (lf 7969876220142187741192) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664395965) (lf 8560136020396645777450) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2214830097) (lf 16912449576) (lf 2214830097) (lf 2214830097)) (node (lf 1614019) (lf 134153237331988) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 990900775847247884) (lf 7852630117) (lf 7852630117)) (node (lf 3227941) (lf 882808888305942588) (lf 3227941) (lf 3227941))) (node (node (lf 1053944579064422562) (lf 12483035194) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5167996941) (lf 972882535221231672) (lf 5167996941) (lf 5167996941)) (node (lf 16175194343) (lf 990895278289027092) (lf 16175194343) (lf 16175194343)) (lf 3342701)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 16174817425) (lf 131955220676686) (lf 16174817425) (lf 16174817425)) (node (lf 14765629636) (lf 1004421477313478724) (lf 14765629636) (lf 14765629636)) (node (lf 7718199347) (lf 1098997064119549972) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745239183) (lf 98965710602256) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407757334) (lf 105559559405632) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151126) (lf 909801896485879816) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956283577) (lf 1099005860212703268) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12550627475) (lf 10469769244) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311901) (lf 1004423672310235144) (lf 68723839311901) (lf 68723839311901)) (node (lf 121510733389981) (lf 2416082956) (lf 121510733389981) (lf 121510733389981)) (node (lf 1958111) (lf 9003001997752602951730) (lf 1958111) (lf 1958111))) (node (node (lf 10773132748219717271556) (lf 112155823800360) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1035941177349128326) (lf 14966161444) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911015) (lf 103358119837716) (lf 16040911015) (lf 16040911015)) (node (lf 3277113) (lf 1098981670956924988) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2483134469) (lf 11677491246) (lf 2483134469) (lf 2483134469)) (node (lf 102816619602099) (lf 16643981408) (lf 102816619602099) (lf 102816619602099)) (node (lf 7584096335) (lf 1044957722653294666) (lf 7584096335) (lf 7584096335)) (node (lf 112434528969722038816768052) (lf 828755793682972708) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5570453523) (lf 810727104206766096) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136309) (lf 9150666036628746534988) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287348821) (lf 9002758780282980319240) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389615675) (lf 828753598149492774) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719763613) (lf 8855355975473992138780) (lf 121508719763613) (lf 121508719763613)) (node (lf 1135012671898730676) (lf 115461539381260) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 6510321753) (lf 91266713174028) (lf 6510321753) (lf 6510321753)) (node (lf 17249018049) (lf 8560172056890246201400) (lf 17249018049) (lf 17249018049))) (node (node (lf 88859811084653856798556166) (lf 100067235512366) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047159877) (lf 1044957720237375526) (lf 7047159877) (lf 7047159877)) (node (lf 1117024664621465828) (lf 828755793682972692) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3293509) (lf 9003002007648207601732) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355835527) (lf 16912769148) (lf 13355835527) (lf 13355835527)) (node (lf 33538661834773) (lf 864790090139303988) (lf 33538661834773) (lf 33538661834773)) (node (lf 50033618214931) (lf 1099000919389798492) (lf 50033618214931) (lf 50033618214931)) (node (lf 2023543) (lf 891813885987192868) (lf 2023543) (lf 2023543))) (node (node (lf 5838921751) (lf 927820694518611984) (lf 5838921751) (lf 5838921751)) (node (lf 136902151184565) (lf 1135024762163740756) (lf 136902151184565) (lf 136902151184565)) (node (lf 138003542139091) (lf 828737105475076104) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366077) (lf 8560235097389424853030) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1826977) (lf 12080021544) (lf 1826977) (lf 1826977)) (node (lf 96718788228421268288241696) (lf 122607894986772) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925351) (lf 972880879511109644) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 8560262128882793775160) (lf 3326221) (lf 3326221))) (node (node (lf 57727112224777) (lf 138550545711156) (lf 57727112224777) (lf 57727112224777)) (node (lf 129206375243915) (lf 972882534818578482) (lf 129206375243915) (lf 129206375243915)) (node (lf 68727060930637) (lf 909828284765110292) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408225) (lf 9002984000946279481426) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11476787339) (lf 7526974222785304559632) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593337364) (lf 918834385179476022) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132995624981) (lf 801715503818244104) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528306077753) (lf 945863679390810148) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14564139145) (lf 1134986279256850448) (lf 14564139145) (lf 14564139145)) (node (lf 138001260109995) (lf 122604673400840) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057755) (lf 8560181037701221892104) (lf 68725987057755) (lf 68725987057755)) (node (lf 1139548161054572732) (lf 9003056036550084984874) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 6509830161) (lf 98961684070440) (lf 6509830161) (lf 6509830161)) (node (lf 1613893) (lf 122606955348004) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 1044946171204288524) (lf 7852564517) (lf 7852564517)) (node (lf 3162407) (lf 8560181066288524214332) (lf 3162407) (lf 3162407))) (node (node (lf 1433647) (lf 113262583201856) (lf 1433647) (lf 1433647)) (node (lf 59929625469003) (lf 1099000916973879352) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943791) (lf 945863679390810132) (lf 16040943791) (lf 16040943791)) (lf 3309941)))) (node (node (node (node (lf 1597575) (lf 927831143100301328) (lf 1597575) (lf 1597575)) (node (lf 131954281660560) (lf 14630469716) (lf 131954281660560) (lf 131954281660560)) (node (lf 113813078204559) (lf 122608700719172) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662515) (lf 134148204101652) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745222791) (lf 112159850332176) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669479) (lf 1080969471202164800) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748119) (lf 1044909887320260616) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303956185305) (lf 7231889380094826070054) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14698373275) (lf 6641611578635998052380) (lf 14698373275) (lf 14698373275)) (node (lf 11658900736126696718364) (lf 12817956876) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 121510666272924) (lf 118753161543692) (lf 121510666272924) (lf 121510666272924)) (node (lf 8658067569) (lf 7305757431078695960632) (lf 8658067569) (lf 8658067569))) (node (node (lf 10773348927598900822020) (lf 1135019264605519912) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5973270597) (lf 860285396503117862) (lf 5973270597) (lf 5973270597)) (node (lf 9076870068535266164902) (lf 118753161674772) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522875) (lf 8117477227315245695044) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630814725) (lf 12214362166) (lf 4630814725) (lf 4630814725)) (node (lf 133603213631667) (lf 6862999539014284247086) (lf 133603213631667) (lf 133603213631667)) (node (lf 925773) (lf 1044957723190165586) (lf 925773) (lf 925773)) (node (lf 136905641320629) (lf 1044928579017981988) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12013756563) (lf 864770298930003984) (lf 12013756563) (lf 12013756563)) (node (lf 35737953542185) (lf 1080977167783460942) (lf 35737953542185) (lf 35737953542185)) (node (lf 66526963769431) (lf 8560054936911655288840) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980599003) (lf 7748479278952925855782) (lf 16980599003) (lf 16980599003))) (node (node (lf 990895282853224602) (lf 981870486714220572) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1135012671898681500) (lf 120959097602060) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 942181) (lf 882806686598234124) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 8117459206319666413624) (lf 3219847) (lf 3219847))) (node (node (lf 1035927981531652258) (lf 11677630510) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 729097) (lf 1004410480452206634) (lf 729097) (lf 729097)) (node (lf 136355549880548) (lf 828760191729549332) (lf 136355549880548) (lf 136355549880548)) (node (lf 3293515) (lf 8560235114981610897478) (lf 3293515) (lf 3293515)))) (node (node (node (lf 7305658333200028598407) (lf 918839888039215168) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64324987412501) (lf 927840484922605620) (lf 64324987412501) (lf 64324987412501)) (node (lf 102158438020456222074355730) (lf 74768132964360) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130803) (lf 990893079265738788) (lf 16712130803) (lf 16712130803))) (node (node (lf 1761431) (lf 963849490866536464) (lf 1761431) (lf 1761431)) (node (lf 1531963) (lf 131948912312404) (lf 1531963) (lf 1531963)) (node (lf 138003542139035) (lf 7453331357280361742344) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672658288700) (lf 8560280133385698639910) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1826971) (lf 13690830888) (lf 1826971) (lf 1826971)) (node (lf 12953559201) (lf 122608700391444) (lf 12953559201) (lf 12953559201)) (node (lf 1990891) (lf 891820483057057804) (lf 1990891) (lf 1990891)) (node (lf 3293461) (lf 1044936275868319800) (lf 3293461) (lf 3293461))) (node (node (lf 58827831894059) (lf 113261912113206) (lf 58827831894059) (lf 58827831894059)) (node (lf 8043708269824413548682) (lf 1098976173398417458) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13429788193594314408012) (lf 1044936275599491092) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3539297) (lf 9003056058540317540434) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13624500363) (lf 9664004112) (lf 13624500363) (lf 13624500363)) (node (lf 134702859493557) (lf 1135007169977679926) (lf 134702859493557) (lf 134702859493557)) (node (lf 51133264076869) (lf 945830694041583624) (lf 51133264076869) (lf 51133264076869)) (node (lf 113643749955258445950812216) (lf 1098986069003108388) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 118759605059720) (lf 810733698323644444) (lf 118759605059720) (lf 118759605059720)) (node (lf 9224227824150620029082) (lf 860278797419986952) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398294557) (lf 9002920909869565952008) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105595) (lf 828760195219259442) (lf 2105595) (lf 2105595))) (node (node (lf 12953329821) (lf 864791188308672552) (lf 12953329821) (lf 12953329821)) (node (lf 125907840311429) (lf 105015977410596) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443547845) (lf 1044953867785797644) (lf 16443547845) (lf 16443547845)) (node (lf 3326251) (lf 9002920938456868274236) (lf 3326251) (lf 3326251))) (node (node (lf 11142328850567594819598) (lf 12885688384) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5167947789) (lf 1004421476776607804) (lf 5167947789) (lf 5167947789)) (node (lf 8855513644349823500462) (lf 1098986069003108372) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3424633))))) (node (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (node (lf 16040452263) (lf 119860458373196) (lf 16040452263) (lf 16040452263)) (node (lf 51132458639373) (lf 1099000917242314812) (lf 51132458639373) (lf 51132458639373)) (node (lf 17248952553) (lf 1098989367538040852) (lf 17248952553) (lf 17248952553))) (node (node (lf 9887797112474236461066) (lf 918813493921382416) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 134153036538034) (lf 1135009369000935482) (lf 134153036538034) (lf 134153036538034)) (node (lf 64327403610133) (lf 747672307484622856) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905775554777) (lf 972892974139195428) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 6107144219) (lf 100066027552796) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026781) (lf 1004406080123928584) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555767837) (lf 8560262102494514708488) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056439) (lf 8560136024794692288562) (lf 2056439) (lf 2056439))) (node (node (lf 319523) (lf 864793387331960872) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 122609103093796) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 127550597431308) (lf 7986798663) (lf 7986798663)) (node (lf 3162419) (lf 8117540273311982485564) (lf 3162419) (lf 3162419)))) (node (node (node (lf 7158066364012550996100) (lf 918823944650850332) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32439150206995) (lf 14362083414) (lf 32439150206995) (lf 32439150206995)) (node (lf 647245) (lf 1004423676470984774) (lf 647245) (lf 647245)) (node (lf 16309182643) (lf 882796790993436708) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140957193) (lf 136349106503696) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 9150512914241415659596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 6936723444023752441864) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854497302812360888) (lf 6936804525309719674918) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 33537050976269) (lf 7527091322972686172188) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021045) (lf 105015306240012) (lf 139100906021045) (lf 139100906021045)) (node (lf 794719) (lf 107756703219724) (lf 794719) (lf 794719)) (node (lf 8657969249) (lf 8560136028093227171896) (lf 8657969249) (lf 8657969249))) (node (node (lf 30239321546759) (lf 136347495596072) (lf 30239321546759) (lf 30239321546759)) (node (lf 581641) (lf 891817740720455718) (lf 581641) (lf 581641)) (node (lf 66528037642281) (lf 846767993437601812) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440961) (lf 9002956971651933814852) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764803079) (lf 1335380) (lf 4764803079) (lf 4764803079)) (node (lf 8929061901273685835922) (lf 7084369478396991160372) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 925793) (lf 1044957723592818776) (lf 925793) (lf 925793)) (node (lf 139104664461493) (lf 891810587452260388) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 46732801187861) (lf 918813495263854608) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288719541) (lf 981897974907617358) (lf 106115288719541) (lf 106115288719541)) (node (lf 8120967257) (lf 6936804508817045258248) (lf 8120967257) (lf 8120967257)) (node (lf 16846250171) (lf 9002857875967457067046) (lf 16846250171) (lf 16846250171))) (node (node (lf 221207) (lf 981870487116922908) (lf 221207) (lf 221207)) (node (lf 516143) (lf 14966161420) (lf 516143) (lf 516143)) (node (lf 942115) (lf 1044936275599491084) (lf 942115) (lf 942115)) (node (lf 3318163) (lf 7969903268128231079992) (lf 3318163) (lf 3318163))) (node (node (lf 22542605918217) (lf 112162266251316) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 1098983323848310826) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742763) (lf 972875381952888852) (lf 7315742763) (lf 7315742763)) (node (lf 3424599) (lf 9003056051943247773766) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9731907717) (lf 112161125564492) (lf 9731907717) (lf 9731907717)) (node (lf 64325255864357) (lf 1135006070466052148) (lf 64325255864357) (lf 64325255864357)) (node (lf 8929206034056095482002) (lf 945830694041518088) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 972880879511109668) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429905047) (lf 1134986279256752144) (lf 14429905047) (lf 14429905047)) (node (lf 103916399648939) (lf 9150666042126304673878) (lf 103916399648939) (lf 103916399648939)) (node (lf 8191345281055680184474) (lf 846751503984590856) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719069) (lf 7231952432688632627242) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1826959) (lf 786472) (lf 1826959) (lf 1826959)) (node (lf 581699) (lf 122610311200788) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 107759387836428) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 7748515319844572790844) (lf 3490079) (lf 3490079))) (node (node (lf 129205167055019) (lf 105565599039546) (lf 129205167055019) (lf 129205167055019)) (node (lf 5167996997) (lf 882810542673657912) (lf 5167996997) (lf 5167996997)) (node (lf 7449927727) (lf 909830483788398612) (lf 7449927727) (lf 7449927727)) (node (lf 3178861) (lf 9003056061838852423768) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 1138821) (lf 1138821)) (node (lf 12953444497) (lf 138552156323916) (lf 12953444497) (lf 12953444497)) (node (lf 13758972100) (lf 945863686705791044) (lf 13758972100) (lf 13758972100)) (node (lf 7852679219) (lf 1098993765584617492) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301985295) (lf 1080943082922639376) (lf 5301985295) (lf 5301985295)) (node (lf 30239992635415) (lf 927847082797678656) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135043605) (lf 846751500763168776) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775325369) (lf 1098997064119549988) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10537361547) (lf 10469670940) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860061) (lf 1004413776705437704) (lf 68723570860061) (lf 68723570860061)) (node (lf 51132995575837) (lf 1044909887589253128) (lf 51132995575837) (lf 51132995575837)) (node (lf 2023663) (lf 9002920932959310135346) (lf 2023663) (lf 2023663))) (node (node (lf 1400995) (lf 105558753935400) (lf 1400995) (lf 1400995)) (node (lf 118211393151111) (lf 122610311200804) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257863) (lf 93461307228180) (lf 15638257863) (lf 15638257863)) (node (lf 3424567) (lf 9003002003250161090620) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483101701) (lf 10939433000) (lf 2483101701) (lf 2483101701)) (node (lf 92484965266054652776169490) (lf 136354072559706) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 794703) (lf 972888583004946506) (lf 794703) (lf 794703)) (node (lf 66528305913909) (lf 91266713174052) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1204243) (lf 7600869285471334072336) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 8855419052257054507084) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 8117315064743311228936) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854496202495295672) (lf 7969822193439333613606) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 85837127663781805736280084) (lf 918820091528314908) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139101174472861) (lf 122608700391436) (lf 139101174472861) (lf 139101174472861)) (node (lf 1827035) (lf 846767993437601804) (lf 1827035) (lf 1827035)) (node (lf 17249050865) (lf 7748515317645549535288) (lf 17249050865) (lf 17249050865))) (node (node (lf 56628003266567) (lf 136347495694376) (lf 56628003266567) (lf 56628003266567)) (node (lf 729157) (lf 990896932522786854) (lf 729157) (lf 729157)) (node (lf 136905372803303) (lf 1044926379994693652) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178821) (lf 9002983993249698086980) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208302727) (lf 16107462768) (lf 11208302727) (lf 11208302727)) (node (lf 31339638579221) (lf 837768492375031860) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728595) (lf 1099000919121363032) (lf 1728595) (lf 1728595)) (node (lf 1117027414004498612) (lf 1098976173398310948) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 83418980840616371454885892) (lf 927820693713305616) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 136902151184567) (lf 9150666037728258162766) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357961242) (lf 7969822176946659196936) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084845) (lf 882796793678037030) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319063) (lf 1134992876326617116) (lf 1319063) (lf 1319063)) (node (lf 1564847) (lf 105014500835348) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 891816085010481164) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 8117513249515194957880) (lf 3244301) (lf 3244301))) (node (node (lf 57727112241161) (lf 12080382004) (lf 57727112241161) (lf 57727112241161)) (node (lf 129206509478091) (lf 882810542271004722) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846250187) (lf 846777889042399252) (lf 16846250187) (lf 16846250187)) (node (lf 3490139) (lf 9003056054142271029322) (lf 3490139) (lf 3490139)))) (node (node (node (lf 5033271307) (lf 113262784675918) (lf 5033271307) (lf 5033271307)) (node (lf 64325524299797) (lf 7527136373262611120182) (lf 64325524299797) (lf 64325524299797)) (node (lf 48933972369429) (lf 74769206771720) (lf 48933972369429) (lf 48933972369429)) (node (lf 9150697582724241866934) (lf 1098981670956531748) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12416458889) (lf 9298140877041540218896) (lf 12416458889) (lf 12416458889)) (node (lf 138001394393259) (lf 1135043453861691488) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810525) (lf 8560172030501967134728) (lf 1810525) (lf 1810525)) (node (lf 1153060609606975708) (lf 7969885246033140170794) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 4362346525) (lf 837768490630152232) (lf 4362346525) (lf 4362346525)) (node (lf 1630403) (lf 134155384815636) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 1044943972181000204) (lf 7315693637) (lf 7315693637)) (node (lf 3260709) (lf 9002893916859104002108) (lf 3260709) (lf 3260709))) (node (node (lf 1053937981793255562) (lf 136351925076026) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132458688581) (lf 1004421476508172344) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194319) (lf 1044938474622779412) (lf 16175194319) (lf 16175194319)) (lf 3285391)))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (node (lf 12886327440) (lf 136353267253326) (lf 12886327440) (lf 12886327440)) (node (lf 1695823) (lf 1004423676336767044) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 1098999263142838292) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892722831) (lf 100065222246416) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957927) (lf 1116998268757901376) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215052822) (lf 945830694041714696) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905641238745) (lf 134148204101668) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14698111123) (lf 131951865233436) (lf 14698111123) (lf 14698111123)) (node (lf 68723570810909) (lf 1044957718224109576) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103053766813) (lf 101158828015628) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958079) (lf 9003056040948131495986) (lf 1958079) (lf 1958079))) (node (node (lf 10773348927599102173218) (lf 112156629106728) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1035945575395639430) (lf 134153237332004) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 107756703219732) (lf 16577781959) (lf 16577781959)) (node (lf 3359035) (lf 7969885260326791331908) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 12080930868) (lf 4630618117) (lf 4630618117)) (node (lf 100617462112403) (lf 16912449632) (lf 100617462112403) (lf 100617462112403)) (node (lf 6510206993) (lf 122609103372362) (lf 6510206993) (lf 6510206993)) (node (lf 112434676543674628493180980) (lf 846770192460890148) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 82814444134824463330082835) (lf 8855247882485865283600) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737953558569) (lf 963883575726997582) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973401685) (lf 6789167505832317108232) (lf 5973401685) (lf 5973401685)) (node (lf 8255135803) (lf 9002839861568947552294) (lf 8255135803) (lf 8255135803))) (node (node (lf 103364831715482) (lf 7896134290838605381660) (lf 103364831715482) (lf 103364831715482)) (node (lf 9298023808194401697948) (lf 122609640030220) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6510321697) (lf 828755793682972684) (lf 6510321697) (lf 6510321697)) (node (lf 17248952513) (lf 882806689282687032) (lf 17248952513) (lf 17248952513))) (node (node (lf 88859811120682653817520134) (lf 102266258800686) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973254153) (lf 105014501408806) (lf 5973254153) (lf 5973254153)) (node (lf 131957033582820) (lf 846770192460890132) (lf 131957033582820) (lf 131957033582820)) (node (lf 3342661) (lf 1044942872938086468) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208417415) (lf 100066497658934) (lf 11208417415) (lf 11208417415)) (node (lf 64325524299827) (lf 864790090944610356) (lf 64325524299827) (lf 64325524299827)) (node (lf 63227757748243) (lf 127558314983528) (lf 63227757748243) (lf 63227757748243)) (node (lf 8121147479) (lf 909828284765110308) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237139) (lf 8855364976076177129488) (lf 1237139) (lf 1237139)) (node (lf 16711622837) (lf 119853210615892) (lf 16711622837) (lf 16711622837)) (node (lf 121510733439131) (lf 9002839845076273135624) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329235005) (lf 9002956955159259398182) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1269911) (lf 12214255656) (lf 1269911) (lf 1269911)) (node (lf 11806492703664705601568) (lf 105015977410580) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990887) (lf 1044938474622779404) (lf 1990887) (lf 1990887)) (node (lf 3424531) (lf 972878681830260792) (lf 3424531) (lf 3424531))) (node (node (lf 57728185999369) (lf 102266795671606) (lf 57728185999369) (lf 57728185999369)) (node (lf 129207314800843) (lf 1004421476105519154) (lf 129207314800843) (lf 129207314800843)) (node (lf 110016824881924623630630988) (lf 945857082320945172) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3440993) (lf 8560280157574954451026) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13624270987) (lf 702640712344371216) (lf 13624270987) (lf 13624270987)) (node (lf 103916265447603) (lf 9150503894947532996662) (lf 103916265447603) (lf 103916265447603)) (node (lf 64327135158341) (lf 828737101985120264) (lf 64327135158341) (lf 64327135158341)) (node (lf 70926621024313) (lf 972885277557686308) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 101165808402568) (lf 9150666003643397701648) (lf 101165808402568) (lf 101165808402568)) (node (lf 138001260109979) (lf 122604673466376) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555816989) (lf 891787500258377736) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609204125884) (lf 6936804531906789441586) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 6510092321) (lf 963869282075574312) (lf 6510092321) (lf 6510092321)) (node (lf 5704884293) (lf 122607492284452) (lf 5704884293) (lf 5704884293)) (node (lf 6778560549) (lf 111057922768908) (lf 6778560549) (lf 6778560549)) (node (lf 3424553) (lf 891816087560699964) (lf 3424553) (lf 3424553))) (node (node (lf 25841409253391) (lf 12885590080) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551710733) (lf 882810542942093372) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911055) (lf 972885277557686292) (lf 16040911055) (lf 16040911055)) (lf 3342709)))) (node (node (node (node (lf 1204363) (lf 89619862126608) (lf 1204363) (lf 1204363)) (node (lf 131954281660560) (lf 786516) (lf 131954281660560) (lf 131954281660560)) (node (lf 1071978770998051014) (lf 1098986074036666436) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880275) (lf 765703198936973348) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706439) (lf 113259361976336) (lf 13892706439) (lf 13892706439)) (node (lf 100617327796375) (lf 1135012667535917120) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415303) (lf 74774038741000) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956185273) (lf 8560054953404329705510) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8043618171440365453450) (lf 7084333436405832597532) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557187765) (lf 12818087948) (lf 106115557187765) (lf 106115557187765)) (node (lf 138553297944732) (lf 127550328307724) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067553) (lf 7453331383668640809016) (lf 8658067553) (lf 8658067553))) (node (node (lf 1368103) (lf 113256140750888) (lf 1368103) (lf 1368103)) (node (lf 7047012421) (lf 860288695038050342) (lf 7047012421) (lf 7047012421)) (node (lf 1908841) (lf 127550328438804) (lf 1908841) (lf 1908841)) (node (lf 3277117) (lf 909834884116725828) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13221568645) (lf 12483584058) (lf 13221568645) (lf 13221568645)) (node (lf 6863008549520194945170) (lf 7084360467899201519662) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 630801) (lf 1099000918718709842) (lf 630801) (lf 630801)) (node (lf 139104664576181) (lf 1098971775351734308) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161240211) (lf 864770299735310352) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023605) (lf 1117005965339295822) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120901719) (lf 9002776794681489833992) (lf 8120901719) (lf 8120901719)) (node (lf 16980598971) (lf 7969840207837843128358) (lf 16980598971) (lf 16980598971))) (node (node (lf 120958896808090) (lf 85768350105628) (lf 120958896808090) (lf 120958896808090)) (node (lf 1564735) (lf 122610311200780) (lf 1564735) (lf 1564735)) (node (lf 876647) (lf 891813885987192844) (lf 876647) (lf 876647)) (node (lf 3227907) (lf 8560181064089500958776) (lf 3227907) (lf 3227907))) (node (node (lf 1035923583015338118) (lf 11677728814) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 860169) (lf 972882534281707562) (lf 860169) (lf 860169)) (node (lf 1925227) (lf 846774590507466772) (lf 1925227) (lf 1925227)) (node (lf 3162451) (lf 8117540278809540624454) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1122313) (lf 1135012670153392192) (lf 1122313) (lf 1122313)) (node (lf 33538930286629) (lf 927840485727911988) (lf 33538930286629) (lf 33538930286629)) (node (lf 1089990970954113218) (lf 74769206706184) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130791) (lf 1044936275599491108) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159251) (lf 981863889644453904) (lf 12282159251) (lf 12282159251)) (node (lf 33539064487979) (lf 136347495694420) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407855819) (lf 7748479262460251439112) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672121417788) (lf 1044926380263669798) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1237135) (lf 13825065000) (lf 1237135) (lf 1237135)) (node (lf 17248559293) (lf 122608834625556) (lf 17248559293) (lf 17248559293)) (node (lf 1925283) (lf 909834881834975244) (lf 1925283) (lf 1925283)) (node (lf 3326229) (lf 9003056044246666379320) (lf 3326229) (lf 3326229))) (node (node (lf 10994736881380318601250) (lf 12214501430) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8634004080183119200394) (lf 1098976173398679602) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429788191944845590604) (lf 101162317971476) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3162467) (lf 8560280160873489334360) (lf 3162467) (lf 3162467)))) (node (node (node (lf 909820593553129611) (lf 810727101253877776) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 103366442524850) (lf 1116992771199860790) (lf 103366442524850) (lf 103366442524850)) (node (lf 64327672078421) (lf 990866690986377224) (lf 64327672078421) (lf 64327672078421)) (node (lf 113643491687329514818043960) (lf 972886377069330468) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 972878685320429704) (lf 864776894657396764) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 9224227824150619963546) (lf 1004393985495842824) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398229021) (lf 8117513223126915891208) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105591) (lf 9002839868166017318962) (lf 2105591) (lf 2105591))) (node (node (lf 1319057) (lf 918834384642424872) (lf 1319057) (lf 1319057)) (node (lf 125358017388738) (lf 122608163455012) (lf 125358017388738) (lf 125358017388738)) (node (lf 134155989721284) (lf 118754504278028) (lf 134155989721284) (lf 134155989721284)) (node (lf 3359023) (lf 7969939299124273365052) (lf 3359023) (lf 3359023))) (node (node (lf 11745452199) (lf 136352327729216) (lf 11745452199) (lf 11745452199)) (node (lf 7315628109) (lf 1044940129527726140) (lf 7315628109) (lf 7315628109)) (node (lf 1974385) (lf 972886377069330452) (lf 1974385) (lf 1974385)) (lf 3449251))))) (node (node (node (node (node (lf 155659) (lf 3375485) (lf 155659) (lf 155659)) (node (lf 131403384971407) (lf 13690994764) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551661581) (lf 1004411581708681284) (lf 59928551661581) (lf 59928551661581)) (node (lf 140753663541480) (lf 972892974139195412) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9887797112474035109892) (lf 927820693310341136) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 134153036562613) (lf 1135009369001033786) (lf 134153036562613) (lf 134153036562613)) (node (lf 64327672045637) (lf 765686706262540296) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775554745) (lf 1044950569250865188) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3959644179) (lf 102265050841116) (lf 3959644179) (lf 3959644179)) (node (lf 68723839311931) (lf 882810539452432392) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057741) (lf 972852293551194120) (lf 68725987057741) (lf 68725987057741)) (node (lf 2056431) (lf 9002857882564526833714) (lf 2056431) (lf 2056431))) (node (node (lf 352291) (lf 102261024309288) (lf 352291) (lf 352291)) (node (lf 5839052807) (lf 122609640030244) (lf 5839052807) (lf 5839052807)) (node (lf 6912794663) (lf 1099005860212703244) (lf 6912794663) (lf 6912794663)) (node (lf 3375413) (lf 8560262131081817030716) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1089541) (lf 1134996726765027356) (lf 1089541) (lf 1089541)) (node (lf 63225878454323) (lf 136353804124246) (lf 63225878454323) (lf 63225878454323)) (node (lf 6510207053) (lf 1044957722384859206) (lf 6510207053) (lf 6510207053)) (node (lf 2007157) (lf 972868784883023908) (lf 2007157) (lf 2007157))) (node (node (lf 9731956873) (lf 138548129792016) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651925142) (lf 112156629172300) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571270) (lf 7231871349203642138632) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812229816) (lf 7231952430489609371686) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 51129237020685) (lf 7600878299267658596380) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021021) (lf 105015708942348) (lf 139100906021021) (lf 139100906021021)) (node (lf 778331) (lf 127550328438796) (lf 778331) (lf 778331)) (node (lf 8657969217) (lf 846777892263657528) (lf 8657969217) (lf 8657969217))) (node (node (lf 56628540153895) (lf 117654187327528) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047159879) (lf 909832139229970470) (lf 7047159879) (lf 7047159879)) (node (lf 7584161833) (lf 882796790993436692) (lf 7584161833) (lf 7584161833)) (node (lf 3506497) (lf 8117540277710028996676) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4765048839) (lf 14362632278) (lf 4765048839) (lf 4765048839)) (node (lf 1482805) (lf 7527091336166825705524) (lf 1482805) (lf 1482805)) (node (lf 794641) (lf 118760074477656) (lf 794641) (lf 794641)) (node (lf 1135043461982863588) (lf 972875381952888868) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10182836931262867980292) (lf 8855355968876922372112) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12416639157) (lf 1080977167783559246) (lf 12416639157) (lf 12416639157)) (node (lf 16711885015) (lf 7231952413996934955016) (lf 16711885015) (lf 16711885015)) (node (lf 16846119099) (lf 7748515307749944885286) (lf 16846119099) (lf 16846119099))) (node (node (lf 778263) (lf 9298140883638609985564) (lf 778263) (lf 778263)) (node (lf 1581247) (lf 134153237331980) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 101162317971468) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211529) (lf 8560199078488010473528) (lf 3211529) (lf 3211529))) (node (node (lf 57727112241189) (lf 113261777895476) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291233316286277107722) (lf 1004403883919212594) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7181262891) (lf 1044932977064558612) (lf 7181262891) (lf 7181262891)) (node (lf 3490135) (lf 8560235117180634153034) (lf 3490135) (lf 3490135)))) (node (node (node (lf 79174032212100) (lf 112163273048140) (lf 79174032212100) (lf 79174032212100)) (node (lf 64325255864341) (lf 963869282746941492) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133264076883) (lf 990866690986311688) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577781975) (lf 990895278289027108) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416376969) (lf 963849491537641488) (lf 12416376969) (lf 12416376969)) (node (lf 103916399648923) (lf 1135026961187078234) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029675162) (lf 9002857859474782650376) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719037) (lf 7969822195638356869162) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8191210140627507527822) (lf 16107044904) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 614467) (lf 127558314950676) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 1098986069003108364) (lf 7315726437) (lf 7315726437)) (node (lf 3178789) (lf 7969876248729490063420) (lf 3178789) (lf 3178789))) (node (node (lf 129205167022219) (lf 112162668904506) (lf 129205167022219) (lf 129205167022219)) (node (lf 6241755211) (lf 1004410481391730744) (lf 6241755211) (lf 6241755211)) (node (lf 7449731119) (lf 945859281344233492) (lf 7449731119) (lf 7449731119)) (node (lf 3244397) (lf 1099005860212736104) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 16174817455) (lf 13825114190) (lf 16174817455) (lf 16174817455)) (node (lf 14765629642) (lf 1004418178778546244) (lf 14765629642) (lf 14765629642)) (node (lf 7986896947) (lf 990910671452045332) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731956875) (lf 1116971880478474256) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855654) (lf 8855365002464456196160) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 882780298319003656) (lf 1761367) (lf 1761367)) (node (lf 141303956283625) (lf 1044956066809085988) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12550643867) (lf 117658213859356) (lf 12550643867) (lf 12550643867)) (node (lf 35738221977629) (lf 1004418174752014344) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725718556701) (lf 9003056017858387312648) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023647) (lf 9002956961756329164850) (lf 2023647) (lf 2023647))) (node (node (lf 1466531) (lf 105559559241768) (lf 1466531) (lf 1466531)) (node (lf 1035945575865442498) (lf 127556167467044) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15638257831) (lf 97859890610196) (lf 15638257831) (lf 15638257831)) (node (lf 3506487) (lf 1044938474891575356) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630585349) (lf 10939531304) (lf 4630585349) (lf 4630585349)) (node (lf 92487031301390908245950482) (lf 138553095848026) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 925775) (lf 1004421477716131914) (lf 925775) (lf 925775)) (node (lf 68727329169461) (lf 1098969576328445988) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3422724115) (lf 810727103401459728) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558581) (lf 1080976068271931468) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798001593970114710) (lf 8560036922513145774088) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 8117396146029278461990) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280076) (lf 8043699236229295472668) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139100905971869) (lf 108864469516300) (lf 139100905971869) (lf 139100905971869)) (node (lf 1827031) (lf 882796790993436684) (lf 1827031) (lf 1827031)) (node (lf 17249050817) (lf 7969876246530466807864) (lf 17249050817) (lf 17249050817))) (node (node (lf 56628540137479) (lf 138546787385384) (lf 56628540137479) (lf 56628540137479)) (node (lf 860229) (lf 1004423674323501094) (lf 860229) (lf 860229)) (node (lf 136905372803301) (lf 1098969576328445972) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227973) (lf 8560280149878373056580) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355786375) (lf 16644333688) (lf 13355786375) (lf 13355786375)) (node (lf 64325255864371) (lf 837768493180338228) (lf 64325255864371) (lf 64325255864371)) (node (lf 50033618231379) (lf 1044957723861254236) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135041812513980596) (lf 846777889042399268) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1237015) (lf 7896134284241535614992) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 9298239990318203011150) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357895706) (lf 8117396129536604045320) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926889558125) (lf 9002893904764476096550) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1319055) (lf 9298275991627431346204) (lf 1319055) (lf 1319055)) (node (lf 11806208975238779568160) (lf 105014769303572) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876163) (lf 909830483788398604) (lf 1876163) (lf 1876163)) (node (lf 3260685) (lf 9002956965054864048184) (lf 3260685) (lf 3260685))) (node (node (lf 31338833158153) (lf 131953475846196) (lf 31338833158153) (lf 31338833158153)) (node (lf 113813212455051) (lf 1004410480989077554) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846250155) (lf 882806686598234132) (lf 16846250155) (lf 16846250155)) (node (lf 3318163) (lf 8117540285406610391122) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2885902347) (lf 85771570872336) (lf 2885902347) (lf 2885902347)) (node (lf 64324987297813) (lf 864791189650931766) (lf 64324987297813) (lf 64324987297813)) (node (lf 51132995625029) (lf 747672307484491784) (lf 51132995625029) (lf 51132995625029)) (node (lf 2039929) (lf 891820483057057828) (lf 2039929) (lf 2039929))) (node (node (lf 14563942537) (lf 1080943082923098128) (lf 14563942537) (lf 14563942537)) (node (lf 138001394393243) (lf 12818571276) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332555817045) (lf 7748524298456525225992) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153060609606975676) (lf 8560235099588448108586) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 6509830173) (lf 864790088797028392) (lf 6509830173) (lf 6509830173)) (node (lf 1663171) (lf 105014500835364) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 972888576092618764) (lf 7315693605) (lf 7315693605)) (node (lf 3309861) (lf 7453376421863937851452) (lf 3309861) (lf 3309861))) (node (node (lf 1053944578863022218) (lf 138550948364346) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928551710789) (lf 1044940129259290680) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194287) (lf 103361341259796) (lf 16175194287) (lf 16175194287)) (lf 3178869)))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 16107700398) (lf 138552290541646) (lf 16107700398) (lf 16107700398)) (node (lf 5302214727) (lf 1044957722250641476) (lf 5302214727) (lf 5302214727)) (node (lf 16846332147) (lf 127550597431316) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222795) (lf 102264245534736) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669491) (lf 1135012667535818816) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441748167) (lf 972852292208590856) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641238713) (lf 6789167522324991524902) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12550627467) (lf 136349911810076) (lf 12550627467) (lf 12550627467)) (node (lf 11658900736126696767540) (lf 122604674187272) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 139103053652125) (lf 103358119706636) (lf 139103053652125) (lf 139103053652125)) (node (lf 9445859000902036996286) (lf 1098976173398786098) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10773348921001831055364) (lf 1080976068271767592) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486466157489704943750) (lf 134155384815652) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781927) (lf 108856349065236) (lf 16577781927) (lf 16577781927)) (node (lf 3391803) (lf 8560181070686570725444) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483200005) (lf 12080144436) (lf 2483200005) (lf 2483200005)) (node (lf 133602945179827) (lf 136355548954736) (lf 133602945179827) (lf 133602945179827)) (node (lf 7583948817) (lf 972892981051457618) (lf 7583948817) (lf 7583948817)) (node (lf 112434676557187076642734132) (lf 882798990016725028) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12013723795) (lf 819734303461523472) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023607) (lf 981897974504915022) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526426882133) (lf 6936741458422261956616) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980599027) (lf 7231970444888118886438) (lf 16980599027) (lf 16980599027))) (node (node (lf 120957017759898) (lf 927827291588378652) (lf 120957017759898) (lf 120957017759898)) (node (lf 1135012671898730652) (lf 118760074313740) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 106390194929471084095537184) (lf 1098976173398310924) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3162371) (lf 9002893914660080746552) (lf 3162371) (lf 3162371))) (node (node (lf 127005875364007) (lf 105564793733166) (lf 127005875364007) (lf 127005875364007)) (node (lf 7046995977) (lf 1098983323579875366) (lf 7046995977) (lf 7046995977)) (node (lf 136355080093924) (lf 1044928579017981972) (lf 136355080093924) (lf 136355080093924)) (node (lf 3162443) (lf 9003056050843736145988) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355901063) (lf 864793393975787578) (lf 13355901063) (lf 13355901063)) (node (lf 29140480991253) (lf 918833285667848244) (lf 29140480991253) (lf 29140480991253)) (node (lf 102158438002440724053245970) (lf 1099005867393450088) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147447) (lf 945857082320945188) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237127) (lf 9150512881256066826256) (lf 1237127) (lf 1237127)) (node (lf 16711688377) (lf 1080983764853276756) (lf 16711688377) (lf 16711688377)) (node (lf 138003542139083) (lf 7231970428395444469768) (lf 138003542139083) (lf 138003542139083)) (node (lf 68726792364093) (lf 8560262118987189125158) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1269903) (lf 12482723880) (lf 1269903) (lf 1269903)) (node (lf 11806492703664705568800) (lf 122608163454996) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892547) (lf 103361341259788) (lf 1892547) (lf 1892547)) (node (lf 3178773) (lf 9002983986652628320312) (lf 3178773) (lf 3178773))) (node (node (lf 10920940896786378440712) (lf 105565330604086) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 120410416439435) (lf 1004423675128807474) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429788193594314408036) (lf 972878680487821332) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3490145) (lf 9003002015344788996178) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11476885643) (lf 8043483056850111528976) (lf 11476885643) (lf 11476885643)) (node (lf 134702591025331) (lf 927841585239539766) (lf 134702591025331) (lf 134702591025331)) (node (lf 46734814781461) (lf 846751500763037704) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955258445950943320) (lf 1044942872669356068) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 118757994446984) (lf 9298239956233342550032) (lf 118757994446984) (lf 118757994446984)) (node (lf 7010609527555859234970) (lf 105012487553032) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398294605) (lf 9002902895471056437256) (lf 51133398294605) (lf 51133398294605)) (node (lf 1056887) (lf 7969822200036403380274) (lf 1056887) (lf 1056887))) (node (node (lf 1319069) (lf 98962489376808) (lf 1319069) (lf 1319069)) (node (lf 6778626117) (lf 105015708942372) (lf 6778626117) (lf 6778626117)) (node (lf 16443580645) (lf 1044950569250865164) (lf 16443580645) (lf 16443580645)) (node (lf 3162411) (lf 8560199080687033729084) (lf 3162411) (lf 3162411))) (node (node (lf 61026049810471) (lf 117660629778496) (lf 61026049810471) (lf 61026049810471)) (node (lf 6241755205) (lf 1004411581171810364) (lf 6241755205) (lf 6241755205)) (node (lf 16040911023) (lf 990899676335603732) (lf 16040911023) (lf 16040911023)) (lf 3252619)))) (node (node (node (node (lf 1335435) (lf 10940022812) (lf 1335435) (lf 1335435)) (node (lf 16107700368) (lf 16107044948) (lf 16107700368) (lf 16107700368)) (node (lf 999912930287337614) (lf 1099000917779185732) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880243) (lf 801731996492808228) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892968591) (lf 9664364560) (lf 13892968591) (lf 13892968591)) (node (lf 135801968418983) (lf 9298276011418640646208) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441649815) (lf 1098953083654012936) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956054201) (lf 6789203551122010554406) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1286173) (lf 7527055294175667142684) (lf 1286173) (lf 1286173)) (node (lf 106115557187741) (lf 14965571596) (lf 106115557187741) (lf 106115557187741)) (node (lf 1135028616763637916) (lf 134148203380748) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8658067521) (lf 7748479288848530505784) (lf 8658067521) (lf 8658067521))) (node (node (lf 30239724216359) (lf 1080977167783411752) (lf 30239724216359) (lf 30239724216359)) (node (lf 4765294601) (lf 860290894061338662) (lf 4765294601) (lf 4765294601)) (node (lf 8121032807) (lf 7248052244) (lf 8121032807) (lf 8121032807)) (node (lf 3350935) (lf 7969939303522319876164) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13154451589) (lf 12886237248) (lf 13154451589) (lf 13154451589)) (node (lf 8929061901273753084066) (lf 810743596075876398) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 7584096333) (lf 990910678095855704) (lf 7584096333) (lf 7584096333)) (node (lf 139104933028069) (lf 828760191729549348) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161436819) (lf 7600977371862391160848) (lf 14161436819) (lf 14161436819)) (node (lf 66524279119913) (lf 963883576398102606) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510288981) (lf 6789203534629336137736) (lf 6510288981) (lf 6510288981)) (node (lf 16846315739) (lf 8117414160427787976742) (lf 16846315739) (lf 16846315739))) (node (node (lf 120958896832669) (lf 1116978477548601372) (lf 120958896832669) (lf 120958896832669)) (node (lf 532543) (lf 127556167467020) (lf 532543) (lf 532543)) (node (lf 942183) (lf 945857082320945164) (lf 942183) (lf 942183)) (node (lf 3252619) (lf 891813888537444408) (lf 3252619) (lf 3252619))) (node (node (lf 1035927981061849222) (lf 100067638165556) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7047159817) (lf 1004423674591936554) (lf 7047159817) (lf 7047159817)) (node (lf 7449976939) (lf 882803388063301652) (lf 7449976939) (lf 7449976939)) (node (lf 3277139) (lf 8560262136579375169606) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2751602697) (lf 927853686511222860) (lf 2751602697) (lf 2751602697)) (node (lf 33538930286613) (lf 8855364995867386429492) (lf 33538930286613) (lf 33538930286613)) (node (lf 981902380672499858) (lf 747672307484426248) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130775) (lf 101162317971492) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429642899) (lf 79171280338960) (lf 14429642899) (lf 14429642899)) (node (lf 32439015923739) (lf 138546787385428) (lf 32439015923739) (lf 32439015923739)) (node (lf 120410684874907) (lf 7969840191345168711688) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245789) (lf 9003056034351061729318) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1564823) (lf 688168) (lf 1564823) (lf 1564823)) (node (lf 17248559289) (lf 122609640030228) (lf 17248559289) (lf 17248559289)) (node (lf 1990851) (lf 972885277557686284) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 1098979471933669432) (lf 3391773) (lf 3391773))) (node (node (lf 10994736874783047434250) (lf 12214599734) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8634058123378647646346) (lf 1099000916571226162) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13429788193594314358860) (lf 1098979471933243412) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3309923) (lf 990910672525819992) (lf 3309923) (lf 3309923)))) (node (node (node (lf 42333143965709) (lf 819734300642836496) (lf 42333143965709) (lf 42333143965709)) (node (lf 1098981675520925874) (lf 864793388674187322) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 51133264076821) (lf 1044909887320129544) (lf 51133264076821) (lf 51133264076821)) (node (lf 113643749955258445145505848) (lf 1044943972181000228) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 118759605141640) (lf 918820090991149084) (lf 118759605141640) (lf 118759605141640)) (node (lf 9224227823600260169882) (lf 1004400582565707784) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605853) (lf 8560235080896750436360) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105583) (lf 7231970451485188653106) (lf 2105583) (lf 2105583))) (node (node (lf 1581217) (lf 100061195714600) (lf 1581217) (lf 1581217)) (node (lf 112163408068740) (lf 107764957872164) (lf 112163408068740) (lf 112163408068740)) (node (lf 1892455) (lf 1044956066809085964) (lf 1892455) (lf 1892455)) (node (lf 3440943) (lf 8117513251714218213436) (lf 3440943) (lf 3440943))) (node (node (lf 11745452175) (lf 138551351017536) (lf 11745452175) (lf 11745452175)) (node (lf 6241755149) (lf 1044957721713770556) (lf 6241755149) (lf 6241755149)) (node (lf 62129856946281) (lf 1044943972181000212) (lf 62129856946281) (lf 62129856946281)) (lf 3506553))))))
set_option maxRecDepth 524288 in
private def p28248 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd2435e82fca133043c09d50978ba201ec0f745f7a12635c22f9c5f70be6158a6b8c18700d607821f9c3f31f520eac7ca43f3876e0e7c7df43ed9ae20fb46b083ef1b010fb66b883f307da35921f9c3f31ae335d46b884031ab93e6e1ff83fb07d63e6a84ac5c5030e01ac83881e12127401c3a450918e0a1bec355508f8e361b6a846c0db0955422e1a486170c360bfa844c0352109421e0a5815501ed42162b68378a057101c2b685c506c6061c035803503c240ac1bc47b38f9e1eca841c0b1006e09bc23c901f21034064065507f8f9e1d6a83ec6050c061c5a83dc6eb0c951d763cf875ca0f3154c2aa86c8930716644c15077818a04b283ac4c10a6d41ce38f8352a0e301ac144506f8ade17140c3806b209e077c836d0070ecd41ae826872b0e2d41a61b685310a5e0e5a833c68b0d3a1c5a832c20b00ea027c1ee478590061e12831c17d20c30254055505fa0be073c0e48e24a0bf3a9c0e28e5081ff03fc2b9856f1f7103fe73c856b1cf503ee07d814d01fd417605f846485230d0c1485003867e400a0dec18b00b208140de505b852a260a82cc44b086622fa82bc7a10efb20443be505582a2058c055475f90161d7a828c0db01f9413635c86b70ac5412627a8a04a077062c0de49838316260a81ac5770d2e16ca818c105099d1086298809f084140a63d387d78fb21f5a801c17506ad3d1635a810905c520161a486c50fcf17a438b47bf8a5a0d2436387168eef189405f8240827f18542b1865d0c9904f609e814b027d1dce2b481988e8f05f40554745900a1d1a39cc7391e5d00860108f530af23cbc2bb8f550e8a3502356c6bd0e2d1aa635686fd0d511d0639686ec804300841de8ccc8e7f40fc3b5473987f23d522a2c1d31de9150e3b5873f0e9a0a221bfc6d108121772144c0290802065e0528082804340d47ab85510a9e15342a48beb032e005400e8069004214fc2a085450c1618347a58ef71cb23d541bf8f4500f63b9c6a0803320621d9c39c87730eee07843a082db1d5a09140e38289036a011c79c839509461284154437f832e3d5481a8f570042182c7a585430a8201a400e85650a9e153423184cb07d218041e390030bb100867aa8e59032e40d42ce857d06fe170c1f4802086ff40d47ab8f451a8200cc1bf8ead0e821ddc39c876720611d060cb8f4500f63b9c2e2818300d200542a8854903be07cc0de437f832e3504019807b1dce17142ce90350afa060c00a800d0aca153c2a48583038e3bd43b387390fba151c1b28f3907260f3c1bf4197a06a3d5c2b285510a9e152c81d8e59030641241d78f2f007a3d540128dd7006e41343f38ead0b06065c3b3876d0e721d043ee87f120a63d443df83670b86151a3f3d0351eae40ec2a8854f1cb241241d78f2f007a00948268dd7006e3d540c185650a9615243f39029037a3b9c0f985c503361d9c3b687390e821ddc3f881df20a601c47a887bf9e8a102c3df504d8c1618347a580bf1ded1f9e72c8dd7006e40d47ab9049030615940cc876d0e821fc43b5873f0fce0ebc7978f5520a20f8c829904d1ea1414e368848b0c6941462a783af1e5e00f41bf47bf8f7e0f7a827c1830066066a826c40b1e8a1804825c5c30bb141261378dd6a08f17142ec504582ee03e2821c2eb02cd41063d7903f8fee1f9a81ec5fd0431065e0c285651cb2071c0cb503b809e0e8c79c503984d640de3698634a05740ac3bb50358af60ebc79750298aa215240e39028a0371f942ec47bf8f7e122c23c8f5109a23d2a3dfc7bf0fe2406c31a86d11ea140ce3a087f10c6940c60c190308e8b39640198f5703061d14818d01f1bad1d1620383630ede1d143d990251bad40be33580e5054d40b61d78f52a057200c3d650299d5a07f40de40219eaa15e47a985650a9201a41b386010042176480183c48043008400a8415082e0e4c79c5027802a003403350258ae200e42468378a047188c3638242a04311e405880cca03f15cc137819aa03b19ac07284aaa037132c2688f4b06d2182c0588458a0331db43acc7ed0eb11ede3db88030e91405e341868f0e2d405609384090111404e35d84e68bbf1a2434d87168bb70dbc80942998b1e0a6402a81be8a73177c29c85daa027174403d83dc884317e421046f586d60dfa379c6f30df61bd2808c0d9058e03d2807c531084140362fe85b4a017200c3db500986d60e0a800c36b2001401e40187768fc7036c0b3473b8e761f8a802c36b0701400e3db88030fc940062bd83828f771d143dd4fff9a4a15e46934ffd90061dca7fdc0e101ba0092538c0d701aa00924c8c6bb0222139a4c1c059037d194629683cb08410d5619f83548c9719442a6864a92f725ec15e82af0576260a4bdc97b14e20ac44c8497b85660afc4bd48db91c6237c25d88da9ff33fe4233847b1e593fe6797846f1e953fde086811107bd3d8e2038f629feb0e741db83b319e13fce1dc8f689deb060c0cb424984923bd47fa8e6d04963c1a124cff304c2092412e8e4c9feb093c1328e409deb3bd47f9cff304aa09ac71f4ff39cc2094477e4ef59c9e3bd412c8f289fe311142178aa09fdf10e421e842511a53fb6028805502cd3fae234847b1c1100ae0158feb005200b46894feb805631b40198c5a805700ac018803718b93f7e7f58d7d080a3f7a7f5c407080635e27f4c17506a5) (q (ReplayFast.packedGroup 6 0x44e6085810d00490a760b3829d0415426e087909aa26f15ec32651358dfa1c143785133810e44c62ee912f8ea61faa896c6630e2d44ae30f871683f3179c0fc5129a1da1042885c3132215449e2bd90048fc714bc3f146dd86aa1b74892c7ed0f45448e3b887b4a243057407a511f8d8e13aa88ec65901a6125288dc0d9054d446608d84e8a22f053c0ae80f6a22b163c889c04d207544460ae80f8a21f17bc303510d8b1e40ea885c71f06a944262cc8394a20f04dc0878332a20b04dc881c1570155440608284ff21ff1ac426750fd8ade43ee827873f0bb943e61e58420a1ef046c36384e8a1eb1ca41aa50f3812a439a878c5770b6d43be39b87aca193012c03350c1820a1ac422784cca167179c0fd50a38b1e42c2844c5790b1a16da842c7d50f8a124a841c7ed0fa541d63bd8754a0e7104c206906587961472025c0490096059a829c0090e851f760a487dca07317b421150318bda181a80fc71d0a1614da80acc6d08f2327a7f4c0bf0c4a090a104c34d0411205e1a590a2902b062c859481386de4192408c4c12191203e76390c090171c8483a480980624052401c56b20a51ff62b9903886ff15ac1bf47db8a5a1f6a084c52702111fde20390888fcf1ae43f3438386de0e0a19fc33f20e51fc60c190828fb30d8c84247cf8a4e40c23e6c037203d1dce0c18772845b062411641938306064a1abc33f06ad07e61a281f883bb061c0ee41e1830e07820efc18703bd0f261b383c885270d0c14941b5830a06d20d8c185036106ce0c281b283f70d140fd43c586ce0f12147c343051d06660c18198832b060c0ca419b8306066a118c18904611eae19f8fe886a70cfc1a94351867e0d421a7c33f069d0de61b1837888af0da422b445b86d2116a267c527099d1ea63d587a88f371eac3cd47918f561e423c1c7ab0f0505263ec81488ec31f643b0479f8fb21f323b8c79f0ee11d4e3cf875280131f3c00447518f9e1d4205ac7fd01691f163fe87c48fdb202c40447c990161f223cbc80b0f2d1d9640887648f2b20443ca478990221e223f0c7ed0fe11e763f6879c8f271fb43c947b98fee1ee23a6c7f70e99151e40185468e6f200c39b47bd90061ef237cc8170df11f7e40986f88fbb205437c4765901e1be22a3c7dd0a8d1d563f085468e871f7c2a341498eca052205ac755016900263a180088e7b1cf400447378e6e0022876c41307bd0b8e1a082e2899b149c26644938a52124a24ac52909293fc621d8ff0878f0d9c1e3445986d2116229bc5250a6d3fae2418feaa1c30634870505982ea4162869c34921a50e061b58380a02714b480950a7868e429a858c18b21614236297908ca173063485c50a9869242a284ec2d1213943ae2bc8e78a0b7166482d50038e52400a82ec62520b940961b19024a09f15bc8275023831e408a7a2c3411e8943a62bc9004932314544c8420b869a082a0f4c18d03d107b60c681ec83d706340f5437d86d60df21f0c36f07c10f6e1b783da87b30dbc1ec441f8a62107a20ec5310839108e2988422854b0d2c15242a986960aa2155c34b055511761b8845c85ff0d2417f42f986920be217bc34905ed06fe0c581be8377062c0dd41c1831607020f7c18d03dd08f60c7823c8483063c120446586e2119222fc37108bd06e60c581b8872b0db41ca44af8a5e12ba256c52f095912ae29784aa85470d2c15142a786960a9a122c18f048908fe0c7823e8487063c12141f1831a07c21cbc36d072d0e4e1b68392871f0db41c7439186da0e421eec36f07b90f7e1b783de88c70dc423144a78a5e129a254c52f09510d861a38360a1cf17b432844eb8a5a13aa273c52d09cd139629684e489d314b42744ff786de3fda86ec36d21b9436616790d8a15f0dc48575097831a425a80ec52f20391dde0c78776a05f0d2c817429983160a62872c5770c9106f62cc81bc8eb71f3c3ad80ca8eeb1ff43ba50e38f1e1f1e3ec87c68f1b1ff43c64ecf821e04d26d4cda91d9d43860ff807303d9437e2cb858f0d49082638b820902cd437602c8599072d436e0c786bd0d6e091204dc09b012e009286cc34b0cc2036415350598a4a1ca429b4f9f887e4162763cec708d612142408df29d8f3b1c23c84751be93b1e703848d1f3d11861b884609b5343646d4848d1d8d436623c84751b4d435e28290baa1ab11e47d04fa3891a11e47d147db8232023c0b347638e42130428290c502de1f6c09687ab0ec542ee0ba90ba8213042435a844f0999434e35e82f8870300f41c050d18a5e1322867c58f0b6d43362f585e90ac5432e1a580d9054543260b785050a4a1c8483a8677218f1f543fdc7fd0ff54316292816f0a0a14da861c2050c06085a860cdfb1f5a11b47d250bf9c2a3ecc23b8fd69dab1bf438286ec88c3189423049ed93da245a767cdaf1daa11dc76750bd9be23e0c23b8f6c88c302fc23050bb8a4a1ca429b902906a942e61b785d10ac527b64fe830513d90bee1a482faa16f052c0aa80f48ef71e7c3bd438388160e0a85ac15302c203d2859d0ad216301340df50af8a5a14bc22e50ad8b2e164c38b422f831208ba855c17701e942a635e82fa8fcf1cb43f350a78e5e0d82852c37108c103f60be80fca147036415450a186da16341c9509f8316163c0dd509d868e05fc1958360a13305e4193851721310bf61a482fca137) (ReplayFast.packedGroup 6 0x150e0358542a37b2c8c5ce8b30a34b06ec2a481b9176f002c8024bb58c3242925d8c0b101952eb634a85b0975701ac0368bb9173a30225d4c73b0b552e9e0358b20974b08fc11e8555002e07025d0c349069630748d58bcc973f01ac0414b9d86920d345cdc5d100f607c224ac3e90bb10b0e24a82c296df002c8044b4d8e6e1d9c0cc4b2180121dba57dc59900b2070224ac34b069a427a161c2c316990f1e3b3876f0ed6402c3a8903f078a020c21b85d8863701b43b78751010d0b0e8de82c3176e12345d08bb5234a122c5d6831b0ede1d448e08bb10ed640fc5b785730c0217642008b20858746f48e18b6f006e1254123815f02a20b0c5d68489174215ec1c0831b0ede41fc0638129173e09ec07a42c3a37a470c5b7803705861254123831b0ece1dbc3c2907f018e2eac57d83c704f609dc34c8b9f17360c1418982310a7618248e2864695f72eac8de85490aee15ec5d88ba108ee2ea41db8afb073a2e945ccc4970b8f013c1ca43c797560c6c3b3900b237a12541a4834d23922e8423b8ba90c3246e413e86eb173a2ec41ce8ba5092e117485284cb09a2007400b8ba7072a154c0f88b9906ea01c42e383c6a3930c6c3b7875123912eae18d876f0ea246f45d58483174215ec8e4cb2107022bec1be840b174e2ed48e3c06d051146f68e18b6f006e1254123908106372dbc01b831b16de1254123819aa367047c8d951bb861a2792161c2c30e2a1c0c8d1c34d068e468a3c9c15f02a203d2161cb6f05860c6e2b78bb485872dbc5a68037092a091c1a3819b0ede1db43ce91bb176e1e4c8de82c3238a0c6c5cf832f121147165b78495048e00dc0cd876b207e47145cf8125164147163758bb5175a469428685dca37b41fc8e247938d9646f4161d1bb176e2dbc24a8247169a00dc0cd876d0f261dbc83f91c30586031a5cec577090611dc5d58ba90d2a186432342c3964215dc5a68b6f092a091c0928b9f04f62e748e38bab08da120c5d48ba10c32191c33782c3039e421457d51c78aee1a5432385550b6d46f61a389f4a3772dbc24a8247169a00dc0cd876f20fe470c8dd8bad091646f28ddcb6f092a091c5a6803703361dbc3d9875120fe46ec8128ba1238e47068e0840b16422ed45d3908500da0a2457d51c7969a47168de91c3816202bc5d491b9173546ee5b78495048e2d3401b819b0ede41fc1f191bb173602bc8de91c1891a2e848dfc57906f946f65b78037092a091c06551bb96de2d348dc87f1175146e61a4834b236f02fc3128244a36b00f480451b38d960cda8d2c5c5234a2e628d8c193235f466c04151ad8f061be28d5c61b047d46a68978086a34f01ac04351a586920d342de85c303e201ec5d351a185ba467e2e28d70a3371d343b551978a7a16aa80cc037019640640cc519582be05448d05193892e25d62c68394892b25d45cd91930929438e0cd86330fc21db24bacb6f232e12561a58495137d25be25880f6892b466c5b7896f092a2eac4ba8b4d233e438c2b485732329467e241848517422edc8ccc57b0701438e5a690e316de00dc8cd866f2332032c83f87f3233e2e6c8d28bb70c1a18ca8d2c96f23361c54381834d068e1a5c8d1c607042d467e1a4834b047e182430d8633176d438e1a4834b015a02bc11e8b9a92eb12545d583bb15f512564b782ad16de466c8cc84b10d4203cc2638bb115f6074c1d589750cb2034c8bd90e3092925be8cd815f0e060544388896f0d4a467c5d091a1a10a03d28cfc34723322e744b7919d176e12345a6519d92e60ad452950858af20e024b7d199068e2e745b7919b02be05445a680f501f212c434a84c7176207444b7897512e625dc32c80d3233a42148938ba0a10b122423b908520b1467601e83af1741466e8cc834b068e274416c8b9d056e0ae44b75199a3262e6c5b7919784ae2d328c9c3490696464a8cacbb10d2e2eda8c9c23f0c362d345db826f16dd46461a5834d231f01340dc518d86821acc3b2518ba2463bd2467d18b088e10b4467518b91ce10c455f512b8c4644aa8c4c037032519de32a84bd0ced1d5e39b87570195461e6bd81251c21461606d80f6827705e409d518382361b1c27350838e3a420a047c08f012200928c0c10d021645fe0328063004945f608186b305c545ee32c80d3052504be285812ea2f31e5c3ef51778ee21d528b4c44522d124e6222842d127145d67c58d55024e37b268dc1290256346a488c911145e13d448c491189e6142c488517381ca12ba8b8c10b026945be05e80b902cd45b616880f4a2d7043c1918134957b0d24087816691c72af421a88e2a2d310b456651678bf2027c211515781a6455a84dc327213543d60ba90f4a2334464478843115914466223842d11ad41de08790a88b77041427d907689d313a408d911905f916e62dc85490b75458e8b181150479458e3bb9163047d45962e781eea2c7188c273516185461994121515f84463d128aec0e50959456e06d84aca10714dc84186daa2b31e4437c51578cb20a42274c3d1023213a28a9c3cb22a5455608a8166a2a71bec37f915189d2055c80744cd820a13328a7c7530f6945360048778a2973e246f4848d1ecd452601e86f4a28f16541ca514581b203e28a1c54b0ab6193288cc1ed03d2174488c51418e5a1bc289fc5770c9944f61aa812f0ec21e9a89dc0db095d))) (q (q (ReplayFast.packedGroup 6 0x1dac3b4903f0e761d54300860e8eab071c637903b03e607f48378c708c1f1594200860e8e4f03c407581668c1f14e42ec8629232d125628c81110a410e1e2e18601092902ce013800f001a183c1c383bd0165147e03685c30e4d02ce2a6854b0aca0da46408c6d1906316c3058581209e1d9c3b7876d200e1ef43a887e10c6a18cc3fe86cb0da219cc63b8c7d18ea1d5463980b309960f7c28f8c79023e01b41fa80868eab09d412182db05ca467c6384581830615342b2824704b209ac1328c7318ee31d41208243052a0b6c1728c6f18e2160c2e29075233d0e1e2a6854b0aca1524013800f001a002c05887550c160ef43f88c9d18ba1f7464683870f821ef43ae877b0fde1604123825b1912090c16d82e5233e321a2c0cc9d0c16408431a8803023e1b2c2908c98870f0da422b8459091e132c1ca83df1922324c2c0806d0b860fd4430838720a5248e365811f0a3d24760c187c10ee21f323eec26d206e04943f9907f20411e7614a81be8eaf1af437747558eaa0ef463547558eaa0ef46884755816215342a58565004e003c00683bd193e184482787670ede1dac3de907f207e033408f81271a161d5466180b309960f7c28f8cfb0d96170c1fa85dc8eab02c464f904f0ede41fc066812519ce1d5413a8cd503a2257a3aac40114ad1846123825704d2330c6738755048632cc16d82e5038e184465e4755848e098c120829519a91c9e1fa83c48c1f15342b28549004e003c00583690c1e02c43938fe71d26361c6878755062f060c013800f048e095c1348263062e3c547c88f5d052a090c76f82e5038a010c7798ba71de91d56058802706791c9e058854b0a92009c007800b0eaa3a446868d8504de1c9c30580b1004e0034005845708b2123c265839507be3f0c7e5804500da1d5a3aac60b016215342b285490eaa3ffc634879d08ae123c1ca83a51ad91e7613787268eaf09bc0c180b106d21d5a3aac0b106d21fc464d8755048e096c13682671c9239a472e824104860a5416d82e51c5638ec0c280430b8a01ac8a68d708eab1fc464d860b01621d5422b87c10f7a1d743f790210c6a200c08f86cb0a423a3a3aac7f1091e0e541d28e7e8e4f47443e0460f9c2e38646ce8c7f1a3a0f243078613891e0e541d28dfe8793091c12c826b04ca0f246e38ded1bb6090c14a82db05ca36b46db81c50c23171477a906d1ae1183e305904f0ece1dbc3de875108ae001c14443c9848e09641208dc6867b42048274317848e095c1208f1484631c1437e822d8c8a1bba0eec66b22e506c601d819a8247048c59541a78586070c0e28be501e62c1a091c123163a4714161815f02a200ec2ba8b251636095c05781b11646069c593828b038606643b38ffd0f0a08bc29f86090c2606d45998041008e2cbc07c8349069a125c1ca90a50aa600740f841a7834e1224241848d16762cdc0ec8b46834f471459281b1164602bc12b857500760d8c161834906960d340d38b4704f629245268a3f0456067c0cc87670ee20a320d3d1c5164a06c45918b9d237a02bc12b857500760d8c161834906960d34306833d033207a40f580690b7a2d0c0d383ef081a29ca0d3c185034a069c82941b1815e095c0d8822d04622c9c13d81dd168d08c6161828b046108b6161834906960d345248a4d062e28fa0d8c0af04ae15d401d84770912120c2468b3316762cdc5a3861903622c9c0ecc27b0d3241ea0d8c2c30516070c0cc87671ffa1e14805822f045a150429f81b1036a07640208047165e125c1c8845d082a132c26883c91661175e0b6913c867b0d241a3876f0eda41fc3f080cd236618d218cc69705b1077601d82c3030a07743e6431783b215d401d8363030a067c0d48b4c84630d2c4ee41dd815e4202059c0b30c261162091cb29163a47140a8815916562c9458d8135007615d4128819b0ece1dbc3b6876b0ee241fc3d9903f03ba09f4142831916861e1405782310c121504116900706c62bbc161818506920d340918b23237a0fbc18b83790bb21b2c2418b370d32191c2a5857703e22cfc03485a30e6e06a45204319815e0d8c1a5834d068e0b7459191bd067a2d0c18b8307123a0c64491433d85ba46f4186831716850c66115828c862f0fbc2e185dc851b0b0c0c28349069a0a320eec0af06c624840ee831905ba0c5c591431985860d244b64317858606141a4834d068e08ac1828a3d051b06ac0d487550e6e16f403481f083bb02bc06341238f3a02bc16182dd0b8a048c11681dd033e2612091c0af05860cf416e85c503ba07841188317063208b42eb81f703ea01bc30786110e4e048c14687dc930b091c1a48347130a031a8efc5830c0216aa8eec307138528ee3d4880092db0d3451d819f12d9476e4ea89b5936a067c4ab51d9862627ba8ebc7b50eba03228eac11f066129161a48347066d290e2a5855b0c8d24861a4834b068e290c5228305124147168e28b1ca3a71ed48e8c75d0195473e7fe81b2a38b47142ba856f183147362aa854d0b6d472e1bc90410bb126161898984a38b2c6c8e28b2b058600ec0e1826303321dbc83f91b9166602c423b80caa38b2cac58d82c3007646e40c28b33164e47245a3826f238a1f328e4c3490696186c13b823ea38b11e40589080a06f11e43059036a38717142eb51c1832a468e39f85d885871c5438182c32345) (ReplayFast.packedGroup 6 0x342e224843d155d33ee2188a8c94ef10c453b4c93992637141288d9a992709a41298e469913324c67d8c89074633b267dccfb19270ec46494cfb991233a267bccf704b2095c7004cf79b8209bc7854cbd997a3c541378dc6997b096412b8e1899270ef41d28f9699130ebc1cc8cf297df0b0c0e381c317dd32060ad815918ff44ac1214c7d8a6202540b34c7989ea14da139c22304e517c62f8856298e7186c3234c7180f213641ef4ad980762b62637c6ff0e0e1bb2635c72b0d451f6e0be87db18d645fa3e9c10306121c840b784f50a6e1f543e887d30ff61e543af86811e8a096c0964c6b8a5a455262dc17920c1315e0bd8360982f0b5407c494388da12142418c17183d24d649a8433128531560b7812c845f18341174c4f84de096c5ba4c458802314261dc277048130ce12b8b8a984f0b2c07c4c179482303a5ffc1fd05ca444c2a981ea97e3098c0cc4bd997b22dd41348bca97b3095c1298b7c96830d645a04abb95762b6c21a88e0949346745244bc185ca0ce25b3c35905b12bf61d18afc9637029420b860111a92bf658d8afc968f2edc1c84b41852a0b624b7c15302c225ba58dcb1b0e261c042ce86070a62284e518842d14252c6e59f860118512c563b7907f018d18ce23c863295fb0ef457e4b0b8a5e14c41c74afd8a5e14c458590dd15f92c1e1d3839d18252bbe27f850b15a92b5e1bc914f010d2ade20b87e52016147a3ddcb3f170515162b485448f730ee40c447b182ea1ca41ab902920b11eb61d181888e8706241d18b5d167e0ef457a4533975e437461244518822280a0d8c57503610f168d3914f0fb10f0e248853315a10e2629b90c70cfd06260c48c170e261c04297852d0c0e1d0c1c483c3078a30ec22f90af002e15548348399184d0f1662a8189182e1ec461983ef163611443dc8b15078a1eb43ec803916cd0f1662a8189182e15b43d88c3307de170c1b3852f0a62402c1e28417184e43740278bb320d206142bf85468f7306241d88c1687871d0c3d88c330a620f0c3dc8ab88e87062460b8b0716cd062638987010c0e062461d8b1b0e86113c3d88c3302ca054c29887bb15722b6c20b8437184e2adc46f47bb8e261c04303818918762c6c3a1844f0f6230cc0b281530f76105c2198435184e238455bcb3f01551eee29887b9888a2aea3a1c18918762bbc62b838908f22d9a1c4c5310a5a2adc56a87130e02181c56b41898f6230cc297852d08be42bc00b855520d2309c0c4841718aa1ec4619851f16810626296852f08be005c857855520d2309c5778c5716ce0dac82e8bd9015e18340c48c550ad61ec461985c306ce2c6c3dd87b90e860e245a0806d00621cf2577caef0af62d1c6228381174f42d45a6c69921a12d1e58d816102a612c42488c2701ee2cfe297853113092b5e2198ad695bf0fc41bc4ad986f2448c0d847b18a5e14b43d88c3b0a622b641f0801d08bd2b663d88c3b0ab642ba3d8c7b116812506296894115b213d456f47b18f622d9a59dc52d0a6201ec2e883e090eb186c12147b198aa1ec459d8c1710ea315c23c8b3f1687102c5994b3f98ae1c24380815302b6313c09b86ed0da2250243ac16502a6056c8cc8b33162a102c6278137015611cc0528874967700c4058836908ee475c3fb47b18a5a047c0938125189e2ffc3d88c57165f1bac28e47b1824e313c08f8b1b08f22cec3d88c4509222cbc61347b1824e313c08f852d0a3604945ff8127189e0f8c2058c170f624094133825b0f6a2fc45ec875301e62c54838837b17812cee29686cb0a392cce296853107b60f64006854b20111ec6297852d007215c481287b50f621d743f080cb0c6a02b4058860908ca30ea598c52f0a5a28fa597c52f0a5a14c41c783910aa600541f04b2985ca0cc2593c03b23160de2592c6f104f61bb2591c61b0c9d07e604681f8919f14c429788ce963729cc38987010c0d2c1e246847718ae2bbe5208c3a95831ad48bc915e94e714bc2988a73157e10bc5714a73888a14bc298842d1581295e89286da948318648574a3f86e2417251ec26f03312616027839092db13cc49d42fd8d8e046c17e46dd8e3e1ac436e48618b86202e2b691ca9007016488447fd8a4a140c314880b218e19ea3f7c7310d551ab639686ac8f83052c88147978fbe1dee3cb82e28c27184c12c825b18d9184e639826f19110f1e03685c3078d14fe2ad81ee86f70b9484b40c9a0fe0322059c0b306f90a2639886a303671c3430340b3807a009c007800d00160dcc2a485650a9615342bd837b0af202cc1448479036614fc688901518d61844827876b207e184c2a08755880218042ec4613a09e1dac81f87670f7a02c41c38cfb07be132c22d848f072a183e1d18cf68b0307f481d453f801600340078027051211e41de81b2862f10040528088836702c42a6854b0aca15241b48fe71d26361c687831703650f2603683f5010506ce0058581209e1d9c3de8ffd030602c4013800d06d20f2476f80430e6e01ac0368ef31f9a0f7c265860f03e606cc29f858708b63f1424783948c1f00340f643c980160f222c0c1c51dbe0f2681d81f303fa41bc77942898a9a152c2b285811c2e38646ce8c7f1a3a0f2482787670ede1d448e38e0307be132c68e87bd0c16152414480070c26116a2c0c54906d20ef46408c6d1906316c3058581209e)) (q (ReplayFast.packedGroup 6 0x493c122479b86062a223c8d16915d210bc564477b8ef62b120f8c7150e26172c0f8924d00e6059a1a0c3410cae0acc11186f90f221e6c931cac5028b05141715083850615341224f9b8c521304281908287db3e6c1f648ad885a22b2930ca3b0cf91e2e7f481dc8ef71dec3c54a8386220c2c541525f88562b1a92ed24f0049496e05f8462a4b348e4257522f846648bc17d52578cae0adc1a94cfb99f622f292acc97074a39f2436c86d085a10e442f525382da0d4a928cf391ea60e74797515f8e2a1c4c38682ab02ce457c927c7150e2602dc8f4524d80ee48fa925c64d0dd949266cf825b1c95491e30d8240a48b025420f524384b237221a9c72306a5490609391c6a47f172c0f84a958b220e3a2fdc5490bf52a4654884bd152917ee2a585fa90db219c212886ca27b0c4489e52338e2a1c1c38986ff246548f62e483dca0871c54389922d2402410a91dc00b001a0282443c88b085a221a91cc053072548de2e581eca2af088c8ab5235935a12e44d4515da182457254cc07702cd2a5625a8a9495232a642618a90a46742b40e04ae5898a12e457247fd82de1ff2918c56108c548be0aa82a6819f033c155522d8b9607aa915c7070dfe1bba914c18f055516ee18785baa2f7067c8bd52278606255a912c5890b69488e223889ca44300641c9521f8c260e9467b520d858e48327b5c16d06260cfc51d8f6aa43b15542ad85faa437145c63742a5854a240c18289c0854b0c3c181890681c30a9c15280e12075486608b81eca42f1c1c386823b0556055417f50c7a18e19f25d9c7070dfe0cbc37747df8a522ecc35887c90fbd3de62c485b08be317d42f84f6b8e3218a433d43f19ef20fc47b55215862a2422071c4ab094e038c1c94851909e21442b152138dfe1c3406d84c70d4618642555211856e0212907c0d9059e03f2906c2372235482e1368e8c9c8f096c7235209898a12f45124a27944e12f425a8a20944f28642618a268def168c2d489668d031864326467d8d021bdc33e5207822204da902c6290db521c60b78870a407067c6d44a0d8a02140c506489d885a22728f7c4ad23de129a900c07303d947fe31789d0a3fb47f45088425140d47f621c842d140147ee18989128a4f0b940f543438a4e0d0a8fac01d002e02826cbc233205d2b0607282aa8927034c249434386862b0265ec2cd0d4923be65e8d9723ea3a4a309c61311dd47e618e8245050547de027841ea3eb096c1378e48a3e70c841958242a2b30d0c32c915922f51c7638e85030a6d47c628583130f5547be06f84629bfb37d46fe839d1c2147b62178a10a3d705541554d97997a367267bccf71b2d0a4e3c682929feb241418989e287e70fcc7fa437980760de2546c42f151947a605d8166a29f453c3b351e78236044c23151e581ca0aa28f1c4451141478601d8198a39f473c3b351d78176457a8e8d16f08c5472e2198964a33700cc8cd8b9ea38f00cc000919ba3363bd28e0c6a10b71184e3098c8304ae330a8dec2e5050508b638386ff045946ce137848d15b146761728336a32f01540df518b9ca20ec4645501585ae16e2741c25b1b19391680a8e8a9b2f3a0c6cb825b1c8939e67f482aa9a53355c73c83fb1a5145f628886eca2f3046c17f4a9b80b240ea547ca8f085a2a6a477c613193d235646a88ef084e231a1a9c35322e728ec33f47fd8cae1ff27facd051fea33aa8b6c11b02220ce224fc057093e0e528afc2e704851d8e06281050ec5410638c862b0cf51f6682087d8a2bb03cc07384aca0b3036407a47a98ff220043c487a90526050c1a9502985d607ba3d5d05920521eaa8aac9c9144618ac5104089a2de1192042c6570cfd000604480010109453e0588736a29b013c850513d8c560af47945125a24a0c4418189eea24b279418589fe9a9f353c1f78d4a9aaf0fe42008d2487e30fc46ab510b8c5e18b451c5109816e0902881c179026943060278392a15f033400380868f3b15342a482950f3a005c122410b8216030284ec56f23810cf6019833c878f0fa41e350818a2e04f283ac5c921d91ff638c87fc8fbb15ac3ee431780520c5a3aac5670ea921861f78860825f05bc0975069858e4512274c6c709d120568c8881490270d344094c818176320263cc16f18f12b662ba8ad8a0bb00cc77a4bf1806e2fc256fc03515bd1ab61a486ac870f159c1c3503782fe45b25d9c4fb21811516016854493230c348be485d82da442a3fbc3630fed1f360c187cc8f571ca43d54859812a40e242bc72f2139209e296899090472bf45d948219046208442c8305104d208618383131041208e42b885d061a208a80ac3b9074639f27f7c3330676043c17f4fe78022004c8664fcd80d617140ef4fcb89a20f7a7ddc3cf0132107a7a2c66b22b93bce2bb8695219d39fe2c4858b0e2d385e30d82770c9916062c785809c0715e48da47fd89821ff2562c65705212346468844708622b12468c8eb085a23426ffc26304ce327a677cdff077a0e8c6774dff9f760e9467f4dc180ae0e42678ccf107620e947ca4cf199e20e646754db782aa053409b4d6d9ada36dc2188449158d36de6b688d3085e23ba6b8c5c907c135b62238445085a2352688c5910725342e0298166917f3fbc45f88c508622a8245fc447085a22fa21dc43b088e111421c88c68877342c477843b1189) (ReplayFast.packedGroup 6 0x9dc1b8817d228a205490c929d0e1a2094688915b0702289c43280208c7b1c1c11686ff0e2609dc1b8817d228a205490c929d01461c34431882507c6104c2068d110a22456c6b8807b0c7a216c432d15d195518f6365863c90c709dc94e882523f9216e91a8a9114fa0ad416084bf14f120962fc85ed042d157e4be88250abe2a2a412c2b5058229d231ec63d1fc50dc611680a9014e09dc38680631e9e205c1b885890c0647b42da455f857229b21b8c70d04ee08b405480631e9e205c05391ed070209dc11680a701521c340318f4f102e1c5438980e902ce019494e87070dfe0dc45d986ed0abe01e408c840d0a3518f67958ee886e3493c31e8371082610348e5925a86e3493c264863d0e2a1c4c074816709621c1c37f870d24ba17b47d18d1107ca12bc92d837123a21bc4940811106022094432885b21ae218a92ec2170bf210922afc7070dfe157a91ec645250d157e3778283064a2a242af925ca4133cac1d68f329d5b3d4c72c81c71d5947b62a68645050e0a0c1928a88a2bb45740e881cb1c4d457674581c31dad35762b3913087cb35741f24ee99e6615b47744fe39e7e3d6c1ce8f349dd3351477492771e65351e6a383f9080234ea6a3cf3507f6351a7d1c5ed06de48f400f92809de31c8429b4e29839607447144e9d9d6a071c7304b259d5e3d640e38e5a84ef2c9474e822d0bda1c5438982770c8a0e040be80e7014e47b40b38511081a01e46b8427785aa1c1c37f86ef06023a742f78277164a13b42f5822d0bda084c15686cb01461c54389870d01e6457483e920907c6289c9508fa30b523bc47f152099d3a47b62f691fc9f4728cc3d589fc9d3b3a74592822d23da191431e88570702085c7d18424a3db08b46888b250e0e1bfc38686ef06020cac07982d522b613b48f692090f213fc62c485790b6927764ee819f13753bc693c8d7b1d163bc401991309f3b075c3ba87a49aeb27c4934890a87cb0f941f583fb1f390f966b283e51ae93e8e288840d06de35c400f85f29cd73b0c73581c71f1d10967d18ff1084a10b455152959f0e0ebc7b34d11809e3442916c80f1d8e120c2348e0c9f6f3e1c75e81c71cc9262e4c58da89f473fc42128aae9317262c1d78fa31f6d2b1e1cc83af1ee510967f88439084a2b1a8e5c5910832430256ac04d251d13f627e850915a9137e03c84df02393f9e8e589669f6f3f6c23b8e189f4711d42468df9038e382a4c5cda92512262c0e38fa31f6d32ee6fc8cbb1b4137e623a848d1b31369e7c88ec5038e39b24c5cd951b4e071c6fc422d959208b43a3c17d01ed08b693787c125561d1c2f7817d0c060ab459284ed058e0b5442b84b10bda1c1c37f85e1252a262c180822d0dde48b431e8fe72009262e4c592af09da05b43d88a3313be16a492b498b89da262c0b692a8a55f27ec956c42d13e5262e4c7842d13154aae1979102a55342ec1a787a10efa259450889bd13be02340cf81faa52b244c3d8890894fb0ad41608a7c995b32b494a81d3038a3b6a2c9c59303754a9e75e8cdf038a399292dc7150e1a4a14264925b09aa1f8a8f6ca8d217647b4518522d8156418464480911a2132c64f882b513b132ae4ac8969056e25524bec99913120adc4be4c9d9962397c6558c9c996348b465581c3196148b666981c51d6532ae0e781c91c59325e6828cab038e325a13bc7070dfe172c916832504ee42a28e5d1cb12b935761f4840107f235726b7c40107d235ba849d07121263f32949d2931dba3a440e28d0ca5274a4c64e81c719614a4e0e99292a54b2b2407e5169a2d227ea951c98f13020adc4d648fd82ea05bc47e4fd788da11fc7eb4e09890a11f42358e0893d327d4486830513d14a864ac87b112c932b66568c99038e34223a3c8570e8d4a7e69381c51a614a760c0832b214d4a6e0e781c51d694a660e48e2e8e8f1d1c10b5053808e414a62fcc5f038e31a294bcd27039a348294ace8f039a38a23a3c0930e8d4a4e71681cd1d2138ae6e78ddf08ea3752657c2c10572275a64dc287052a0a12642ce2b1946326c64281cb1915328e65181d1038632ba651cca319a138ae94981d50392073c7155293a52238840e68e5ca523074c0e28eb0a51f164c81d4f4f8b26081481d4ca3838e328a744ce89091a11dc7a74e899e6e11e47964cbb88ee3a22650ccbb038e3282946c60b0c694a2e9458ce3191a071c652528ba51639a40e68e22a51707140e98ec0a51339cc6ca84791cf54a1e32085b6a50b44ec2644e9d8bf23a72940c64525014a0e38386ff0dde08b4940c63d219948d691a89a7897a13144d3527f92ca42ec4ac527d8046063c869811c9d3b215c10b4e3b8b52169c5594e1d9c7607340e98e1c9c7738ec0e28e9ca4f749ec67183af19ad49ee1de83b11ed149e62b785671d15486637f870d243149760c7925ca4ef00d4898525ba4b649d213bc2770ddd1896312925aa36301ac8d8527584fa1bac14151318b8a01ac8988082a4e715b407f527188ea2b62592c7070dfe2c92937c17d24db2b2407a526b81ea03ec06d84c89e570ebc1d18f2aa4d30c144f352618e4649841ab5267a2de117a932c65506a5474638a871323a12a3e70484751bed2a365478445151945a68b48912a49f1bfc386924d8c821a9290cc6410d4d45a618289eaa153434c90c90a8959305340ae80aa9513)))) (q (q (q (ReplayFast.packedGroup 6 0x1ac2b785c5032e413c13885fd208e1f943f490070ea2078404180870146040c467806711a2010435a8737099e051c11280d108a602d43e5427196762efc62885c50ade2cf4035806f162600cc00482731c060f8c2bc8531229a30941b281830a5e14b42da8d6d0aa615542bf858f01460f845d78083003a011c3a4846514e61cdc2a384551871065e03585310ede1dac3a8903f0106411c05185fd1ad900260378b13032e305459f8c250012380c3d64009967a00246188c5110c61dac81f8b3b177e17142b7853107c617648cd843708962672004c06f1626065c60a80090ae646646294009967a01b40378b13032e305459f8c2506ca00cc0c18ef50ede2d940a38009008e2bf48428188832f01bc5898b3d006615d477a876f0f66065c387853104e2314c5208c3908ee11a43a18c41229a1a549424271891a2d920cbc7f718a101be59e833f18a615cc22c8c3100de00cc77a876f0ea22cec5df907118a101be59d8bbf00d609c42b983410066060c578852f0a4614c413981c5175e43746128365014a14cc1f18197010631443a485c52262150c84a909300de151c36986cf0d9a413c11285e50b0a1e5a299c58f16762efc296853107b6314400a903b03e6424a22cc3c100ba05940a985310156103c45f433f867e0d06297853100860114299433f967a311459e834118622cec5df806b148230e41b4833e86832cf41b3806d067f065c0a38b64832f00cc0c1873d0e9a065a171cc150a620ebc1cc83b1031230948a68b12828f02c4057814684e706240e38afc84e31834305814797ae2cc461c4145816211e43058458828305046e584751b85050624684771e1d041e8e78ef481930acc11186570d661c6431587890f0e1fe4403827304e2410433c86db0db211fc2b381410f32264417181070b5200dc77a80c90edd050631586b30e32088c1598789100e1b6432b87f90cf216743c3904104e205140a0833f0f1a0a3c56281c7028e0d042f085ff098a26ac4c792638e6a181a0a0c2b3044605023c4c7890f2a498a3e4c75b013e1662084c4f90211133627d84cc8f871f243e142d385a64b1208cc58d071d045608c8114a5d705dc07b52d1883a4b4480752cba596108a7b5c2b71ed54ba608d86c705f54b9e16b817f06c14b962c685c6a5c715dc30352e18aa2158432352df8af60df296ec57b200a00442b152db8aee191a96cd0b30c3218540af84aa843b0b5c10e52d78dfe107208ac11500494b5616a80faa5a717b491252d182ae106c27552cf8952129c0ae870d08454b36197851aa597057425752c9878e413a88fc11b223d4b1e1c0840ca58b0cac1b046bf8d7e1b0c2b152c38bda403a960c57308e21b54135928ca57f02542114f799ef216c42c68422a57b162c3318562a57707f43ad52b98e62181a95bc5ed1e554ad601e877aa567106c91c52b183e60862955c449208d4aa601e8066a54307445f852878b1a171c2db865f211901be803806f03c2041c39b528189aa118c22f866322b549e603180fca3df131c8f752778c7218fc2f852698696198438b459980b2166292ec32f0de5496e2d785ad0ac5493e32f86a49fdb3fb40e04e439c8609bc12c8dbe9af7357c6b4839d1af516662cc8392a0db41b40cd524b8cce12b28b2c2ed22c9390e6ca825b1c8548f62a9854b0b6d4886895823ea1c715cc87151ff8c5247fa30ec6210c3a1c5a90cc6630e2e188425751c38b1e06fa859c6170c2a1c5a741c27b0d2e41ea718c2fb01821b1c360845c97db02348594beb97da2fac0b3475f8ebe1e8c1a74c598cba196c2b14bc58e660b4c5b44bc385aa16e25cec2cf102d1ede1e487b70a3d2da61948c56969f1cac37640818e5a17b462d80810a2e181c58ed08508251ae67418e30810317b4396860702f2025442c8c5b06da17b480785310e5a17f4051858d0b8e020435c85770b6e197c80b87e720d61aec00f83de8d7305e45a78b1d026e1ae43764b4fa2061bbc35cc6b91fed2c7637181310e2e12940b340819c061b2c08f870b173a2c7490c86ef065e048c0408bc5169e2f0c200826f13890206091803300d602043a987510fd61dbc5b4927323852da65b487cd18b148660af85770b6e1a5434b80f8963b2dc458e8b7f172210042b6927698d718e46354c4385862e240e38c429eaf3bdc7ab82591cb148362518057072947be32f84ac878b101c1e240e38a92153407191ef08c6005c1c951ed871e2a548f2c5950e2d47462a5855b23a147768438136a3a31ae492551ad84f60cca4bcc5a312f145ce0c5820a962b15248024a7f86160c4453f452b8a560d142f391ad03f5066601b8b15033141de2a48fe39cf210727d1c61908b93d3e2ac92209e7b082c10d4f2b80ce012402784229dd30e3c73cc39500a6403a5d9c9c123ba274a3bdc04f00cd0a468b9835682870ca41688c568283050c0a0877a828b1e943d0878d0f2a05141484b218e0e1bec3034a9b81ca3d1480e875b1cf12a462d785ad209929f657e818894f316342da4a759642064a536c17d230204d24becf2b1e660e6479e47dd80621f72431c56f20b9216e332920c904b19ac8f2475b8b322a6a31ec32720ed1846019861086e302c43ad429d869a0a7213bc7070dfe162491e86ee845b09dc38a87070e261c341b89219045a41f42dc422d8c7a1c1c11686ff0e26) (ReplayFast.packedGroup 6 0xadc43f437188da0dc2059c0b30de91fce04a92c28fbb036c32f84c709551e2e2c785b08cf3145c20945b181b2465a23ac66b15810e3633c8e7a87071344312433582fe416218cc5af18b10b7603d85d103d90a3630e8462844f15542a685b083d309bc19e41df8af6193a0d7c4d108c506b612c826b04de36f20d5c1ab04ae09a478341ab9be209446e541a98cc22e720d2c23321b1068e2f6838d0845058e39992e6819b1e2c81740878a96156c3274069966e311c0668bbd00d62e240d4803300d21dbc3a88401010d01a65c48c4700d20b0c0af816302a205641a58347034a218c62581c318860c645f540cd988e2e24019856f034606a40668bf900d20d241a68347173630b4199806d07ea1b2c89941a9819a2fe40348349068e47520d2ca73209d068e1a4834d0b8a170c5de8b9b185903360a8815906022d8409a80cd024a2cda066c069019a2484161834d1236067c47d40cd96c209a45c4406996c22e240348bd3237230dc0d18c3f08e606945fc81290162091c161815f02c605440ac8037019a1d6483f876d0fe64b0462591c917d6070c8c441a582b201a45e991b9034630fc0a88c37048e0b0c0af816304f209d45c48c4b16c22fac2b984710162070c80c41a380d22f4c0af8151034606a45fc41a3966e311c0d18c4b00d22f4c8dc8c370fba2d820d1c06917a6091c0d1819306920d2c2bd861b166e09145c4800f0706311c2c28c2c80d32e241238349069a01a45de8b9b0356311a034c06917f20b0c1a4834b069a0b748ed4069988e2cdc5c48b61006e091c1618349069a413c2b78767035a2ef45cd81eb03d230b42de806906ce06940d7827b189506b65c48247166e413c3b387850ade2d840578037058601ac83785c5034a09ec62581af051a08ba0d2cb890586057c0b1815102b20d2c5f5828b0349068e0d18c46835309d407c41a386e60d241a581a3189606a45e991b9238a186c5c48c37080e2d8411f8477048e2b620d4c1a9177a17142b6836305862cdc203803500d62e240ef811f234e1d243a890070ede467c7e681ad0335077e0d48bbd166e2e240ef8bf900d600d420385c50ada0d8c1618335200e467c7e681ad209e1dbc3b58751207e020c22485d8835b061411382250a8e06b439b433586920d1c3b387e5033609cc12386cb0669077e8d08251200e1d9c82741a9835200d459b41a983522fe41a68349173630b45b080af04a60fbc59b806d024a11d20d4c34d06922e6c61683ef0346312c2b6837306c60b0c0c2834b166e00d40368b61015e077c52286eb082230fc0938489123e249456f81a921dd077e0d18c4b069a0d245cd8c2d166e2d840af816302a2056408f813703be2fac12680af00da00d41f78475810e1d3c3ac80c683bf1bac1a483472359068e1a4834d14ea11d461b91b917a62b145c481a3177a2e6c0d5cc2d0b0a2cda0d1cb89007629d423a8c3723722f4c562860d0ada0d8c16181850b8a066c3b390070f0a151c0d5822f000e077c0d1834b12a906ae16181ab1f9a2cda562c259171106be3c281850c1a02bc2a38737035e08ba53ac3f914e92a6601c91d294eb2e2456c8a7384de2d824eacd690732357a4dac52f225926ce8958244931f080c81d48cf85ce091241dc15102be03da2ebc71f020a13fc2eb48378a92155432740c986160322419c51724b920ae0f4807315311f2e16288248f330b3433086aa8f2f134c22e45858ade16123c4ce891c551d363a68d8907f2359a3c3c62503b90ffe1ff83fd1ac91d361fd84011f711cf61fd84011f691b663868ad505511b3e7b483a31ec109fe970827e86830fe41a046cd817a48c489c46799c863c2412b8dfa8bff38ec4cc85a3132d17967978f4b08ee375a2f0c40107f2357a2c2c0332591150e6b78d7d07d63f22299c5590aa216ca291c5530a9616c222cc18d22e511567a2875b10490fde1a580dd23d208ae33082a6845308d415141a78cc2205a0d0d1390269064e5bf834b08aa06845958bab00662d640d38bcd174209bc0c989be834f0b0c1a58257034e26fc0c282290446067c0d4883714e9069e1a5834d1362088c4d941a19656091c5bf81a1209e30620d0c1a7179a06840578b58834b070c4aa41a18ece2dfc0198bab0696069441d834d13660b0c0c28737034225520d2c1a7179a091c22a8b7f05860d34114828b17ca08ac5fa827b16b2048c60e803717561f343b381a510660a360cf882a834b0b0c0c2834d0e6e06a40d2895084571154115822916fe0d241a6834705ba2ee484b81eb1812306459585bd06ce0fdc2b7904f006643ec3b38771060e0a344db41a796b20d2c123819312aa0d2c1a491b7181a02c48e281a716fd064e1a58349236e303405891c516fe064c0d3c1a7182211b419e8c1883270d2c1a491b7181a0da45bf82c3238a00cc5d580b1030a0d340c987670e6e06a44a8445588aa0b0c1a4834d136911561a5834913a9114e2b791a310c50fde1a4909718120fd4595434187f60fdc6c0433f8d2a43c2171c0d9069619ac412871705560b1c17a8c8084e717142ee400980122e32138d12f234d065e0c3806b0e6d051e34a84c881a3061482940b58a5e14c408c406f8b1e16d2004c2e300de2c4c00482731c06103c0378b13167a00cc00482731c060f8c01e8531229a30941b281830a5a0f0459d8bbf18a2)) (q (ReplayFast.packedGroup 6 0x25417c87f307820b3442490e7108234b42008ec2859b13d43e741db88b21e540c7818b08ea211c0ed850105f1076e109883f1052070c0e38d9f109e12ec932407f831e06340eb90d3107a006422c81db00fe116416687958bae20e2166c45903e6140410a407f9032207c0c7818d03ae434c41e86cb08b207cc0c58ea11a5a01fc761856f21f608541118e3483f34ac422c401983f20b3441482130032063c0c681d721a61e8a166c82903f2063c0c681d721a611640c5827f1c963a64166819f107100660c6801900223b1c0338cb683f3063c0c681d721a611640f9818b107e212c4148215042e317c3948e990f2a067c3d088390efa11d40fc87ed10b2210a3d1c8571c951dd60d488508db71164324c1f304290bde42184271095075e36d82f70c9211640f9818f031620fc4298829103e20f4425871f060e43d43d287a10eea1df417c821502f21e8c1618ea117da210c42c80950fda11d441c82b504463a9441a87e305aa075c2d4884e8fdb00642ac83948f471df422c818f0032062c2ac819f107211d43d181f910860e5442c47a3831e062c22c819f1072212c29281f7231a194c06c82aa819f194c0674795831e062c1a890f5055a215441746db85ee192408f882110a6063c41f883d10961c7c42e86b30206142c3d387a10f461d843ca87ed18aa264436d825b0c4e0a1441a4d9f88b2062c0cf81a910710be622c81f3042d0bde429818f031a0bdc08782f9103d1abe01a91a685f3192417c8313107d0be622c8f0705f2175e0cf882885f3062c711818f1d42063474c82f7021e0be4357854f05b6192441f88291092207c15a84ff02da175c52b86dd006609642b9906d233d19260c7818d1052367c17c86fb0c91367e22c8e351052067c0c7818b107a09fc6cf883504463a82783cf07107138d62808838859b15440c58559031a3a6471a81c703863bac1668ee29e0f063c0c5818d05f20bdc38291ea829b05341b04501831e062c2804ec78316063474c81c51c6909fe0b1827e8c9311642b0818f0aa2062c429817f02c609fc1b0884f0c9220d4165862b1072067c7518ec504a238ba166c2cd0b653a260bf90a690ab0ad486588549cfb4574756427f831e0b4442b827e9c9720d441e8309103d367e41a8853061620f2435c2c7031e062c865483181b647ba40ecd9f049a392a40dc505108911664188e7d04221164435881d085a206a435c83108b2111c218886a9d0b1cb43034e7d909a20c422c88430866212a724ceb31eb6071c72f4c5f903e0c1441e4beb97d6317c62e45d38ba6214a22cc09f0bf21162084c6590211390e0c7832904f938ee2638e3a8a9f046c2a74e3b81b605fc16b80f89c5705bc2858ef09c4f004c548907c97cb1c1437e831d17ca0bea11cc23905fd36c6390808483af1f0402e81d694db004c5364d8d8d0a1a4438b4d899006361628488169b0317bc36c4c0d8e1a1bfc351459b8cba166a5e9c447115d203e763880f17f2303209cc14f02ae0ccc09c4a578e3e295c1a8486d99e20eb44364ae780261b04362925a81a3161c06848bd84b2438a436c3bb074233a242fc4fb0a1e1414573455789723eda0b5c16f02da05ac45e454f831e063436382fe8927027c24944e5813e0b5c249c09504290dbe27584e50d7614821b6c36d19ae0eac7b4436d873e0e74671436b85ae085a0d6c2d7043d006e32c8492802706b400d801306da0dbc1b58067248a217a1b5c54f035a155c2da836b06da32220d6c1ad17a621b26b7c5b50d55217e1b5836f07ca103442f4d678e5649326b2c7330e62086a5cec661055121a628187b090cf195c15b867a8f871acc0ba8b9c8213124c3e1810890bf219c434885e8927113c2494869886621a26b1cd8d1b6209646dc4d5f858247c25b4c73516d131ce8f990a698a70ac48bd4c5188da3e82625c4671be5311e18985d6988b05dc09a8c4382aa03e2620c3b91f2d30fe0ad8716987315d48f04c3787320ebc7df4c31830615bc2e1917703352c9e2ba8b26985b0e6473e4c2584d609a47094c1d805a15bc8d18ef487df170c1f785d898333b5c0e28e8a982b074c0e68e2698231c1437d86a6981b384c23b8fd298131c143774bf9896248b20d6c36d06de2f320d5c1ad03552fd6196816297d74a5c0e9929e97cb052c1b046d7a52632b436b928a97af05ec19690a697a70dac1b7840c979b17b420e4bbf90ea3fa405d9012977b0b3c8a24bb9a37a0a1a5d7c95912d625a489e8952975705dc55e4ba182ee481a5cec3071f352e3606d84c7182d2e2635d846296ff1f747f490d896cb2d9413581aa96cb2d946d082551b1d2d96129826d1c99137638b84dd05192d862628a6285df45b4177907892770aa4284c5950cd6171a280c2cb219513c627885090a0224ea5acc07907c12cf62ca865f0b8d2cde2168a68965717b4688438d9c860e32589ce131b3609646e24afd8e561aaa578c4d10a3915f6321857c95bf11d405f901c958b39d474284771b35186630c846295831c3437f86aa94eb18e431f856294e73a2c3398e8c8f331ccc3cc49a9a29626a46f084811be126a624184851ed9025e1a6809700f2059a3abc4c1096626a2397c72f0ead11f66fd847d1bed29162008d2e8e7b1cf46c2873d07f2358a492c65f095524860368082923f36741298e48923731cc13e48fb9106) (ReplayFast.packedGroup 6 0x2036924826f2485202621a843715b5196e321863b020916262c48579176e0e4a06fc65b01be12a217ec11b0d8e0bf417d82dd0eee447a400c26f1b751fb635d917c8fbf197c35347db9c1e3fac6fb4019803220b23e8c697227d1f3e00c88288f47144c08887608f2f15dc327479580ae342a3c1c11b0d8e460c23082fa8f03157409b47758df61c1c57386068ec305e409b471b82ee42dc09a46f98486092236ec19d215a163c53e46db9cda096c72046cd813a009235fc17702aa04d2331c75b0842166232dc4a71e8a198c12042e382b60b8a324c6bb0ddd18d63c188008c431c8c04682b70cae1ea2308c0cd0b3220922f9c70d0dfe1a922f8c59123c9004e0098a748633004c18c45e780261b322e9c01325b9169600986be8ac7004c95e4115802604520d0c0130341157600991388a9f004c548453380263162294c01324ed10fe009925a86ff004c941434f802617c21a2c0130fb50be6009917e85bf004c8c0408f8026023a166c0130be508a600990cc8447004c835413f802604fa0ebc013209904be0098ffa825b004c538402580260092082c0130ac503f6368853880472024368874f0ea61f843f586350a820dfa00fc0370c1a22f200cc1490446169431082c3002211641a280a3020a20f400c82ad05720ad4427883f02fa0be4114835d0426207c429884d0d66178c38d801f171a211c29486590eca1be43e8878317da210c07e802310961c3421f88410796040a07ec4b1108a431442540238aa215646b7401f90a6213438d84590bc6207c0be85610046007c2ae88490d92047409688470a5e197c06d8831098e1c5c07e8c7d1a2104b622c83450cb21f7c42240198c42088c008818b00320cac1ac832910a6207c096884909fe1474757412d8032084c299822300220cac429884d0e36169431080a3020a20f435984590bc6075c423818b06b23acc2e98841031a3a5c0c78e9f05be0ca440f835d048e0c042a885591096142c096880d211e189c2da924e825b1d840c58e2100220c0409784330b0a210c1e58eaa8033188411180a3020a20f4008830108b207cc10b883f0032207c0b6834f0f4e1e843cf877d17da210c3f9812d21e6210421c884a825b0f0442486b5059a212a082c0110602116419183250a9e0c7440f8853109220fc0b6885d09fe311c36e81050f4e1e843b0879f0efa04b48808bed00621eda111c5a500220c0422c81f3106a0ac41118217042a20fc00c8331103e153c0b68849069e19243d342238b4a20d41588621002215840c7855103160d642f38e9f0446096441e8eb50642193a2d2c18f031620e4308865a8a67213c310845903e600440c5884d042e14cc2d283591d6118863108459033e063c0c588390cb7432c41a8011060211640f982ad06b20b3c10b8215107e213c00c87230662207c1a8854f0f4e2124324c761019e2112310c459033e184643588388bcf11640c5819f056238822ebc5510ab216d22ddce1d1942321a29bc22d1d0901fe03f840c8a4b0b0c5c781cb16ed140669581c71a8913f60ac8c3e899b15442ac85b6889f0c045b243358a5e4b620c0c18119450be61688e428473044c11c42f78c421e5a0d1c09d03450b8605d88ce85a70b2c19a42938ad24a8213fc0d724f108a639982d283f7037411441f98cb631aa04dc01303e6116404d41f78ad218420fac0332361076e2e5904283af14a48ac4181839e4a420a1c50d09f9034e2428fd6819f05b42dd408d8e46484203fc4130a260f8200cc84b02f20064008830100fe214c06790f50119033e22c818f031611d441c819f05861e9c3d0879f0efa2fb442180950fe60f0421c884121e61f8c424810109e643fa03fc07f00220c0422c88471072067c0698659011a43d415a82930f4901fe03f808d842620fa03fc01900220c0487a87a70fae050c0ba88530e3a211200cc011060211642b0818f0046007c2ae818b065a033c040883f1096210c2f3808d0032067c41c8475028642ec276842700fe21020a1c18f031611d4423884b0ac215442ae855909761dd203fc07f081d033e008832d0db501fe06783e08023075c03f80110302020440c884b02861104420418182860bdc42041499032111c42540cfa14a209a03fc2f91c6a01fc0678459031e062c414819f1d42088c13f8834819f033c4208143802242040eb40cf8022075c42580cf087e109c42680811085040e04a900e819f116432488290022075c0fc872d00fe058c71a8459033e15840c785510316050c41a82231c3e09ac3268ea280ff075c0c7818d21a620f200cd0f520ae07ea008c011031e06340eb90d31c96317c42b883e8023212c40f816f031e06340eb90d3107a040c00c8011031e06340eb90d3107a390417084590316388c0fa81f700fe20e40678501107d033e2928459068a063c0c5872921ea1e9c3d08149019e1d9203fc5d708b10046425881f02de063c0c681d721a620f400c8459003e062c03f81db1d420b843ca8213030221342f1881b1d7e13343c081fb0116004493e884905861584011818b108a118c75d844f0fc6211a008c1d70aa2062c0088511108240246968ec3080e3ada266c79f0ec21f5c392816f031e06340eb90d3107a040c0c5843f1d7e04b429b88410a222114424846d09991e5640f8459031620fc87a87a70f421e7c3be8bed1086))) (q (q (ReplayFast.packedGroup 6 0x54c5c5433d82c202d484287b8808f058402380b50e0214bc38784c9210a03cc352418782c2452405a418581e60a1a0b0c1611816306c0ad8b2d0b0a2e020b0cb2d183610040238c1f0ad62cec5dd8531030a028c6b685fd208e05843f24185965a061460d815b03b22e020b0cb3b1776306c2e28047183e15ac0c38b2d016a2cfc60381610806401c2a38fcd0afe161c0f99113174507668278033235d05962aa854d0b69011e0b28b2d02ca2d6c0b28c1b02ca011c60989431482303c058815b067a2e02023c165030a20fc3a18031008d0616036806b1081011e5208165181e02c405a8b3f180e20fc53e804701e62f9c0c4818506d21cdc3b38293170105968cc80b482a7056c1e18c48816b051c004871302ca1c040a98531216a0e5c1b18af9163e02d45c081d908122d0c0c48b83170a2e4c0558607163502d61b18af9089a062405a839f170511361b9844c86c70e5c85a836303b20ef40c4446793861eac4e6436382b6051c0048af306c62c245a18b0d0b0a2c5a1b1caf515e6056c233846b0f6a1dc41b1446b8fee2c5a233c48d08ee2c645208b0e889b0edc5c0439792de0e5a1e1cb390b0a30ba1cbc397109606221cbc0b5109e308a1b1d04f162d08862aa864c82c30d8c1b28c0682b7056c1cb816104421a843d6422182c20e140ad83c30e1e4a120ecc52f0d4213220b0c44d03b202d459f8189044210241db8160881314bc2988408889b14bc2988b83016a2cfc0c48af9076e2e04204cb0b0a922d1a0ecc1d916ba09bc615422183b22c641378af482c3076460f826f16b5056e0b0815301ee056c5b1822102b607644228b6d08d61022110c15b16c6076429888450e8612448a68b5c82b70f0c0ec8531104e08840ad914d089a1244615826f170511360ec83c3104e11b4204c52f15a214c42168ab482b708840ec87010e1e1a8c0ad875684430764626826f1715056e38081d90e1e1a8c204815b072e091c1108b41104508860c481c717160e9c3dd41d982b60e5c0a3800903b218340c4844d044221241d983b716210886226815b028e0024375839703b20884123857b0c9e186c4b78bd4889b18340c4815b072e051c00481d9089a4664424444d8c1a06240ad8397028e00240ec8373160e0ecc233415b8e12056c22682690e8511363848189089a2cfc1d18bf682b70e5c22680f317161c243a183c3170e11b45be87130e0214bc0a9815b0a6204d43dd8b1f0922181c092893515a1113622683970442091c4148b0515f22bfc134861b0fa21d0a414c709105220f43a1844d072e09a45a68bfa907b11341cb8b4d171520a638483bf03111c26226860d90860e5a226c44d172e30141348b6c889b11345be826f16ad1136135826d16950f0e2268a4110890e5e41e839717e62de41378b52872f20f41108bc7048e051c00481610a5e1c3c298861b0786062453e819d0552090400b88510dd62c8c2a4857b072e1c245f343c382c2054c1e142218442094c1288b4a844308844238bd9108e095c41e8b79108e095c11081470012214c0c4860d03b220a41d387bb077e2be2429c221028e214c0044847844220f40a38009108e2d4c3a188539d061832423c853108e2df2429c743107a2f8c421c2470d2e473489f47578a5e210c4d38757135920f641e885314fa20fc156816102a603e2429c2ad048e051c0048851107a1bac429826304961d0c5a885771645214e156870f02c20674154885310a2051c004883d0dd6091c5a5824d16ea186c380870f0c961e5c3554853855a21440a38009107a1bac52082470a5a41ec34a851d0e86047c131824d163e2e1c5ba80310c36193c11f857b17260b945c08b7308ee0f1241ec83d172e099c5a5483d84c609945b640af815e20f2428c85110a62d4c12e8b5690a7098c1348be290a32de45a5825f16f9213e1d083a51621211e4238c0504a22f7a426c5532225212e1de83a308ce2c42424cb070a5e14c46098c07077e2614584484784b209ac5e548458a5a14bc3068a3f104e2d7a420cc0b16762eea41eca9920491c261ce8be888cf2cfc61143e7987215d48918378878720fc07c414787ce05840a9846701ee42140c48a7d0786071c0a3883d0a5a21021e1c70908ce051c520852f170e1eec1e18b8a9013202455c48438a5e269c4d2446788ce1c22420c901134613d44d04467a3322e9a0a3c7090a5e210423984671086051c5b14843908211cc3a143e787ce13b420948418e1229044208c0f09122d7a420c70914822d7c384883d148246645878b3502ca054c2968127014a02ac43c84ef10ed1c2642084ed0e121c043764841907a210c4208940908714b442f884309de13e44a648438a5a217c4a385031289210641e852d108225b449e48418a5a2bba41fc69521a120f6276815302b604da41cca2309e6286a41ac50309de28ba417c8dd0a0623b21f3c3e7140e14b41f38a0309de2812416caad09de2aa2414cc3317a9209e61e826f170d18362048b6d169609645a84409989e2f7c12b8b96880b412449784ef1259100e305860d181e2cc45e743e788060ff41f38c3488072ccc2018c1b08122cb2201c403080a2d12410c4c12189207e167866103521aac2c7911301f5206e37a837d001615241c948198cb61a9a292cbef0a490b161618bfd038e2dea0a6c2c517ca48bc15386fb0299) (ReplayFast.packedGroup 6 0x27564ea83a1075a356a5b2cb6507420eb47374b4b9696061a5e3ca590f622942068c36501a128ee8018a3b1b612ec65d88d4e977729f4927853097630fd47b1461d8a36192429044e181b20d2c33581dd0c3a061c05e84e0975706ec0dc854916dd13860aa84af09c2118a5d3cc850a4a1b740dd4ba3a42e457a5cbc58b0cd92e4e39686ee96c32d844e8461390aa0e341da8612971f2c441534b8b9622446a5c3c077205114be85b90590a5d2e1603b81ee97070a342574b4188d640d211cd10d004a2d0411c4b818b5a22f411183368ae315c42ba92731d291b1617f86c10d892df658c8e14902318b4408452f8b1e14ba5bcc233066d0226044818696eb1c3437f86a695e72bcc6694b738b1a492a5b6c3a51a0d2d966168e74960b2c143844b638a661a8a5afd0df0d4a19840e04b578b9e2d5a5aec0b7126d1b1e363917896b742dc17f4b5785da07aa5a9c58721492d460788136969b0f3c8074b4b80ae106c0b346c98f461b223abc7330ead2d1e39990de968b00241ca4b4380aa06e25a0c70505d20aaa3a1c74307d92cfe32b8f6a8dd31b8c3744b3b9622061a59cc70505d20a9a59bc337045a0cc259ace611c7e096c6c84b338aaa4292584ce5f16123772598c6610592359a596c72b09212c8e163911a963f1b740df40df8eee037a589c48908dd2396237848d217d199e4da86670209215658988551c8e3a32417c8ef075e0e32279c82f09de13cc4724af1802617ca362c6c502092336466843311bd2b861cf90a48dd31ba40c3494f8a422bc4206493f95ba2b84285893e9297253c281894a963712342458fa69633120c242847f1f652c5e2f88392962319a43328104961f1b840c34b0b9f3e2c2a586c5cd030d2c2e22088d49613095c77d4b078d0e1a4c0c34b0585d6059a57fc6230d912be657c8cd90732335a57cc3a507623d8257ac34d025a2052579c3b11e692bbe00881d71521129666283b11e31015e02b84a495bf32d41d88ee4958f05dc09a4abd875e3c6255ccfeb1f0a12246f446cf958e1b3a554cab91552338a55ccaa9155b0e947b94aa987460ef466c43b79e4a0ef4662436d86da0edc7b04a9b95221c146b34a9986ca0d9c7b7436f86de146a548c6410e561bba547d23d03dd22e667d842d117129f638286fb0d490ede7b983b719b129d60bb87e294e33ca41378dcc94cf14cc1114a5f81ce059a520c44714a928fe07480ef02cd28f61338e6c945f15740b34a1b809247da2fbc5f7173d285e0ab815d0181272e0eb86ec938f169444949b3825a41124bdc97b137e270c15b89d0933f226444a82b7114922764cf889c934f0cec8ce8282934b456c51349a1806241fc3a890ae933f488c2188a10913b2274450499d8ae600dc51e499192ca25be216895c92db218c4a6c73f01f9248601989208e931c4438186a687a30f444e84197973e065c3a44947858e24d2456c8ad1165250e1378f889283273421689c6926f100c1204935902e06a42c585b6885f10bc49b492f925e10bc59b492f94be111452e492d89c6224a480c6032449224e2e683e0907b20f444948ed9f3a0d5a46eca17085a28d2467c6bb023902262d28088917b0d245738186910f01b40ec4877882e1eda435c9d31206270c4e68d5f12a50f4626284bd14cd01f608a83d100f9217616b87330d4d2156589826f04ae3c42429c33108120cea428cd231cb6049c6c8484f84ae098c77b484b822e21260898024908f0d2438586ed066d007e00f8bc8908b273425c89ca9087221c218844713391296252914690830f8c8fe483f80f20f7a2f3c1110bcd20f622389cc905705e4414cac901ed209e0a7912090470d2c06c8166902b05f404981668db706ac36d8d92900b0ec482f47e7a57e3caa3e8c7d1088a10bc44592bf13391f464d5888d085a4afc4cf47bb858e42aa0a6c233063a05323dcd0b908191eb61728fe882c3143c0b043798aea0de204dc09b04151e560fe82dc80ab015402881668ebf02a40b3475d8cbe131c353446f8eba11bc70684871be511be23784711bf51d765478e148eaf198465e417b82f6043c18f81348e870f741ed85cd09cd1cde33580e515362b7c012808f022e059a0cac56f0329002600487948be300242f847278012389a38cc0091b191c5e0049220812f002404b44dd80121372146c00905191c4e0048baa8bbf00242ef470f80121c9a384c00910551c0600489b287ef00241fb46ad8012499a30ec009243118360048c7e8b0f002430e4547801242ca298c00923d914be0048fec8a5b00248644491801249a2235c0091cfd1136004907c881300243564403801244aa1e1c00915790e7e004916e853b002414e404b8012012a104c00904110e5e00487e686d3002440a43638012419a111c00904450cf6004901683130024402418780121c5a0b3c00902cd058638c9204819f05b4187875f019d056e0bb8db701f10226004861d0111054e16084c10f61020e29986a6800f00243ca83928007001c0018082828f00cc0188d90816b16345cc404785ba43da004c009008e02d42988743229a0e645ae40af8c02411a023c009007202d40ad852f0a5a14c41cc83af075a011c4c28c23031220fc615848d204a02bc3da8bd10eba28fc5d88c20808f14c429780b5130a00241cc83f9185100260238161028e00240c3840b067a)) (q (ReplayFast.packedGroup 6 0x2dc4939904687a7062426383d28a33048c1fd819287a7084c04a87310c061f3c0c48689117a0cdc0bc85ad008e49b42e380e283130254023821303120f4c19b8349254a076e842817d0c061cc43e7806503b50f4e0be86030e621f3c61e80f900ca42140af81db87a610320c4c0950b5a011c0be827f171a0e54071c85923f902563e780470e62181c2f485eb0cb617ca045c66b0991011e04580470426038c36e81890c06025419882d90cd6102204ac1890b3a025407184b1055a084c10882c703b6119e346853518fd076e04a80f320c5062604a86dd01c603ac079817d0962022c023872d055a084c108851906620b643358607206206242f581db08ce31bc8fe87c12116174c209446789da1bac23386c723f91d3e64480b319dd1b1e3f687590d8e1eac4fa89090ec627e236ec0e309920252346c9fb137a25944ef8a330a87067c31045358a6a10b44f98a1524ae276a13dc19d037608e616186dc81c70254258808b008e1cb4156821305aa1a3434c8331081217b463784ed08ce31fc3ac87ed23f902560458047055a1f3c109821101c6025419882d906921af42a1827b0b3a1134329866b052e08e462684ed0a221d3c23386c70f4627ec92989128f471eac4fa881112111d3e1e886c70e9e1d664fd89131456033c50e474f898212ec50c46c793fa245c51080cf145908e606c834902fa029c03180651092059c08b823884f70364109833102fa1cb4108860703b609ec07b454384261f3c023808b01c6025416c83310d7a0d2439682110d8e1134235866b052e48f42db8a270aee1bb42768c47189e03643e780a70a120d142a1885907b11b1e023872d0d6740c48fe427b814e2b545d1409584261f3c023808b01c605f4396822d04f60b1c28c80950d661fb43638b1d10511b1e063923d239a05f439686e30dd211ac5cb85b701b646142bc80a7081a2d640b346b3812a47f2063c711107601a48a689a4812b084c3e780470116038c28c827b247a1cb43f988592112025442387410d76104c0be83df20c601e40738c7c812b084c3e780470116038c28c885921121fcc04a82ad045a09ec91e817d0e5a13b437180c71866418c17c86b300d20e7c4078a1d0f5627d2359c65917f231ac1cf46599442131450e40c798e2031c0348b4a818f289c06d87e30e22031c25545198a6e011a071c72d05aa0cc462c81f90c0e0a2431f8228818f134428d408b808e1f3c109832f018e0b641a58c91010205e40459104818f031c34c86a1008e02048fe921b1d09031e023808102f21f3c41582df026e022e28b91fc808f031c258821301160cec16382d5066e0ab410880e30ffa13b448880470d8d038e51a89fb13be244c5198b3f1439031e0be808b04261f3c19b8349105205f4053806517f6297a045c2ad0426084428c808b018e12c40798c5b0f461f1427680e318fe28d44fd8a33139a28ac295c62b0d62295a071c2ad18b61acc95740c78422084c28c808b023e05f43e787471942029c031806519222fbc3c087a30e2201a412380c701c60e045e740c787c61f3c05187f31866102c17c8123032602b401a80010e9e1d443ac876f018e2d22045c17d055a0b3c16a8333021e30143a38c5b015612c42638b5111ba022c3d184ed18fe27ec4de896513be28945088a2b0e3e067c32c86b10a5531fe3d592ac8a331464079906323f9146663f8ca11056036c0be87cf00c6019464887810e2214642554b4983622d2228cc51909a21fcc8fe4ca18f9e289c034882b192305f405382df14bd321e0be918498ff084c16a8333180a1f3c62c8c7f25be0a22618c5f1168930160be80a718090d9e1b38c3098ff05e4398860720621c542f587c1000e3222635c1930902120c5b54c5f8c0e40c46b84c598e62180c34588bc940328042168a0698ab2cac30347fd8f62275c4fe89ff13ea1ff4484474795921d1a626c7c1189a103a359c7c5064613b43594c4f8f82150c626c2dd05fd1ace3d88a35146628744f586290d66295a624c4f91455141e5018a1d13ea141c85d4c47940e42ec4f84bdfa4022f7a620cea5038e3c92425c84b147d04be1a5812f004a059c05d82aa907f045441f4c3f8022018c03281a0987b2b248554ad3999e29ee7ac81d31cb51f163e087608a0f43d428387a514f62b4c3e2911c98730cec19b8aab84662c8a278c40515562a9c27d8930880b13c42024c378962414491a46c98d920cda61ad03b0f820152619c3cf0fe530be6178c371f2a0e8c7d44c2f875a0e8462040398072344a616c3ad205930ae7538e51038e3cca614c1cb03a23892611c1c31dbd14062808d22984317bc56a4c1f97f6208a299c5331179306e1a481669827004400986ee8e2b1c0c38a8606981f302c1de83b11e6506ce37e81b29817331c1d78cd0980f0fa46b94c0581ce0f0a5fed1990d4921260c6806301ce059c384807710912fee03182df17ef212c19b4bf3962a444a5f7c3330676039c3894be98a9215543234be787c213642094be580f204541f04bdf97be07b25f1cbe31f860ef467a4be387460e946864bdf80ee28fa5ecccd90742337a363c33b066e09d43634bd58dc20cda1e9cbd107a60c6421f85470d4d2f4609680f8979f0eb40c94b6d96da3f041dd8cf496db0e845b64bcba4aa0eec1d08c9097932f247cc83a11f552f261d683991f81) (ReplayFast.packedGroup 6 0x4a2c0f4c75b155106ae16782d50e6200043e783d30c061a5c3458c59003e21648428b65135227545e48941035608f438b80ad180607a45aa401f8b5e029c0be8001229a4a1c3f98777210a19bc4d4851916f6300c00f8b548a33180c398839f09b90f4e108918f00023edc1bb83a187720e847b943778e6231520edc11305f102565ec83bb074a3dc2023c9c313a647c44814001808e084c000809512b2254c0ed89690e460af41a887a50f421fec3be81e706ea0ddc2ce80850cfe2554329881686ef011c04a81db12d20dd410989590002254c15e872306a21e843be81e706ee25540d9881686ef084c4ac82bd0e460d443d287fb10ce18b44af4375898a25920edc001012a254c1098959008e259487a87a10efa079c0d4895506ee0dd41e980690872256c0ed926e87a712fc4af437792b20abc4b290f50f4a1e3425884c724fe257c4b085030a0a455c4b588f9064e255a1bac7311582181a0f3c2110a32254204ac04724de079c2ce80950002011c3e78213042202a40539085222a018c03291cd071625ec1bb8b1d09da0f4c28b83750662036c2af80f887a7084c02380a9014e084488a91cd071625ec03280630f9e0ccc09183490fc60dd21c5c82323ae432a1bbc97b0ab9079e02381e702fa084482c83d283cf025400080470f9e084c10880a700c601941bb897b231e079c1c58e850e1a2cac2928535166e157c756453582fa0b7c28b81368a4b12c44d24377814e05f43e78213042203641bb86d91d090e2e0008095008e084c108897b231e14041c5914918550e2e1fd83ad137227c450589d9075e150a0f3c211231e084c4bd852500ca018c053817d0f9e0ccc091855f0fc6289c7564095808e025493740e3858614d40e481c315ed025604a8001008e084c071838b03b7180c3e781e70a9e177c0ed40e384260254023800101c60d241998331010247f2071c5ad0b5e180c3e781e704462cf407141e7842244540d48065014e02a42d786030e621f3c1098bfb066628fc0b38ae70a662f445ae81e71fdd0e2e1a483330662145c58e40958e62000402382110a4a05f41c58c85012a198486c86a50c36475c02a81928717019405387310f9e084c0d986070d4a1aac2f485eb147e004c5fd4095842202520c9d28f0c0d02563988b21174d000602380950716064c0238001012a16740be8969042625640fd86c70e920adc36e47498e460d443d287fb011a1b7682c89548d8f05f461b4519833a1d6c5f6885912b907ee4b4821312b21f3c10880a9014e445428c82b712aa07ec34683e5081a256a28cc211222a029c05487cf1a8e256c58e840d0d8e084c4ac89690e460d443d287fb0b3a255428c84b10109064e04a804703260e2e842926e8327064c023926e8327064c04a80470f9e084405480a7222a10341c586c783f61a36411807905f10e2e00082130716188665789fd056a27821c5c001012a064c58e84ed042244542ce80470426146425883750d1a31fc85d88590716275c4db89f5016a0cfc901455f8692212a28cc4ed01520dd406d80f886eb0844109859d25ca289c42c8c7f0d19064e04a8001008e084c108817d0326416484f83750abe327440283f9194e070c6474375a13e16742838c9d07f226e44f88a0b13b20eb43918657033e1ea4042419382fa000404a923d0b3a011c3e782130422029c88a806300ca064c411881705be20fc329906907ca12c44f88a0b12160b04929419380ca018c1089115014e05f491e859d0f9e084c2ae855f07ca20fc28c86210fc601a40c983750cb1188697288591081146628c8a3e8abb351c4dc89f1141627640cf8ea7075a188229ac2c3160207145bb4507a0be331a0d8c75b1275025604a81b1012a14dc3e782130152029c1bbc065183d06c629b8213036603643dd8c38812b011c04a837724de1f3c10980a7007a06c21bbc001008e084c10883770a0e32143ad8c888a0f25644b48955056e303a1e9cc850a4a0e163e08b42836314dc5fd81b086ef025438a80e900ca018c05380a90f9e084c0b3884b17f60b7c59b8e8483631c5451f41238aba2fda04ac001008e02540d892a50a6e1f3c10982110152029c8c7803d17f6048c5138bd1186626144328f3907463d4a0d8c095008e08448a48bab190a06264b2843912b502560238095254a029c05485370f9e084c0328bfb02462f446198179930a30ba091c7150fc5025629b8047254a00043e782130152029c04a871500ca2fec3f180e317d2171a04ac0a70152000402387cf04261c540328bfb17a21f8c00e8a2701c626141c285c70fe60f5c2aa8465101e141a000c0470f9e084c1088731012a180c2d785ad00020d2c3308b8102f20d2c0918c3515922e72091d1130351000604a8603008e1f3c109821100020c94320854f169e13b409181890962177c161927f13ba4154320908503260b0c93a91b70f12070c6fc8b9483131904952874903b5048e0008641012a1f3c2a78b4f09da1b2c301866f048e011c10981230962177c8df8193188e1d341bb83750c6e1fd43b881b11aae2e42091c6410f9e0c9430187310e924a940be806517a200743808282800302542d786030e62091c02387cf042608442fe80a303121a5434488bd066e047c1e983e3187a029c1c092c700ca2fec16e8a3f0246064c00087530ea21fac3b781b11722))))) (q (q (q (ReplayFast.packedGroup 6 0x244426380db20a201a4053834483f71cc425c84bf03f6197c45e89e886eb02a4301873100020c043e782130422196408084e905761b1c4e98661060e22f44e0410194da1b72054c7cf020202a4156853481530004054830102021c741e984670d6a0dd435a830f097e243238ec2d5153502a6080800106021f3c36c86dd01521c7416785348e3b02040008301096a119c363c2bb056a26fa25ac9cd060627ac84c91fc8153000418086d90dba0404040817d042212c490780a9055a0aec8288844815312c40548a1d096a321c51240a9897e400c82b80a882031cc400087cf0426084438e82c50d8e06c408084c706a20ad40d2873793a61c7e1898902834b069448c89e3060a4364355c23313dd06961898307120e0694482435182ea0d42080c101055a0ad435586611fe9040616281750e5213a43d8900305aa1e9c35587d70cbe0402363c001058a1cc425884b903f6197c35582d50d8d1c760be83010db2196436e84e9055a0aec15a9059137d1b7616a871a89d30c0436e8a351446274c3d88a0d224a13b427488348dbb0c444e688691391196618084b10cb21b1a36cc17d187d1b1e35a8311146a12fc51146b5939a12fc4e4465994da4b522e6c54f17261a54034833c8b431af45c9456386021bc437986bd0c4e49844f645438f6213b48fe8b1d0275119e23387b08a6b1cc40d986a50a3318e431f84cf8452181a233c4ed06ab1cb41aa43d3939a0dd6187891286ab2c8437843518e52400c3d887a70fae040219ac85913e50b168fd8a3483f7243c1898a2883d31c8c38f8a3883cf325c60a8c1882771f0409d41b186220c3c48c410189da0c04488878313d2431438e891881c70d2c161819f13bd02a64dd8a0f13ba2fb2003c82112bd000600389650002001c216906312b9007e66f83bd1f0d0006109800712b2000410880a3003e02a40718969210a48f41ba81fb12a60af45f08d391e4e393c6a38f2117be15bc8cd8ee281c708440549115000e084c4ac80010b5e16b40d4896512aa43d40ba87a70fae038c157895315de257c4b584bf0e39038e054801f000242141e940a9800e007c05380a90426256400087cf0422038c4b483750e46040415b895514da036447c816d06aa1e843be81e703660aa2080c06500c6028c5f08d391e4a3c841a88a3f0b4203a42af87a702020b7c08a8dcd12ae1c243cf88f912c6049c77186b5099e393c1f5919a803f02a4109800712b200043e780f300c601940d0896511f223f487a87a70fae06c4109800712b203cc4b290f50f4a1e3410881e9222a0ab43e781a905aa1a5c3458c5912aa254c00f89571062455c4b041e98152084c003895900021f3c079806300ca06844b288f911fa43d43d387d701c606c64b484c51de237a40938d5281c7001c4b2837710b225ba003c213000e038c0d8817d03d2416431041e9800e14d40d8c0e3000e00043e78213042202a4053806300ca07a43018605222a4214162862108ce24d406c8823219615dc0d880bb066a157c143860c858b07a484280070002393c78c83ad07323c8478d80b50b1a373478f833f0fe23ca20f4c06501c6001c0008213042207a431080d903621b3c5f9809483d3001c00082111e4a0ebc78c8095222615241c040e3800e000410881e9058a05f407185430a5e072628c81cf0392388a2a1c2c5000e14d600082111c9e33140e28ea50eb60e9478d4519991a070c65242c583d2421410881e9000e44542d780a70b5a180c00087cf07a6119c1628859066a47f42ef8a3f081a01e44e342c58002001c0f48211042644542d7893507a6180c3e7914d25ca2cf43f984c70589119e16181c316f50cd65b281c31d7a3ae41cd8eb6858b1cc43538335087e17341e6833d19620b1460043d39c9e3c641d683991e423c6c34a80b51e5237343f88f1e85c7271c24841e98a321cc400380010422025456a8606818f031c0f48e69039e338a0f4c1d103aa3232063cf251c9e074c6624095812a393c71181cb1cd1025662081d103863b02003c0950002084406381e90a8602540f486050c06031c00083d3058e001c06c834b05c613243358475095e113431280bf20450b8e1a586050c0605f426482e30012158a003c0d9069605f49538a271e8a0b8c5b98c7d000d0f4e04a821305b207a42ce80c7055a000410885350cb212c41e9844d0d8e216423346c7a39a05f42c6833f050a158c00b800905ea09122b1d06321410f4e91e91cd00021f3c2c5866d093a0f4c2b1465980024a9c2aec659098612fc51941e9818e000410881e9018e000494545438eb6433c1e9c57915f10e8624684791ec90e7e63b8da5038a364a1a8c72306a106ae43589d0818f02540d5839f10b203cc91e9085014e02a43e780e7018e0d140b38b5907ca1034500439f81e606ac04a858d0b6e15dc108804f25ca421488a80a900021f3c1098065073e0b641a58736873f26a488a82c70cb2277475e41ab81e606aa162c3f90802352a0d5c1ab012a000410882c51e8a289c7c383a31ee10b168c783a11f6d06ae07982110eb6029c054809500021f3c1628fb7144e039c3f18345035643042aa8595211a0be61cf846283571fcc03c82f9017a06cc84640958002084404a86a101e60f4a04ac0010356146404a85ad02fa418c91c80aa8a6b0b0c58181c516f51466000821107a7) (q (ReplayFast.packedGroup 6 0x9446e345379e0a095c6f645358e6222f2057c567015d13a635b8b88834300440d044c5890a2c6a0afc15f16b90f1601a83c4810b188c04244bf8c3630ea25ac34d1029120606c87ba88fb1344205854b07be00742a684628473067411c41f784de07da089c1131c61119e05e928088ab05dc8ee437f80220dfa213c26904d6377a1edc5e11f560fec6be438988f60e221e9c3d3163211f21e9cfa71f5a122c6fa435786ae373c2368f2c87930b1c40b438989022df21bacfab07fa3e9a1abc469090637521aacbd314c50cd65f3840c85c30a0c1708286835727440d584c513990c665c7818b05450c5618a8319057a19644cc431993120afc545431592e21964528430d88e62c4c7d2430585460aa40c78b10858b2af4792428f8176059a13fc3c9225e412a119c5ad0e620c6440c42318e621a92064c981135e25dc4d680c9130d08b66498de91cca095c780421387ea221a108c54f172507ee85f88e521aa11ba0f4c65f15f9079e3338186808f05bc02341b18a9e0d8a0d2c9d30e3e270a0cfd125176505be0d8921513fd011e02389cc827717bc2c940e399ee0e6c1c640a985060c94122408d857e19644fe408585d208fa040c07907b501a602a903a80370ba413a860c800f26c40cf89be8003084410980010602006c4ac800702fa01a44b5808111f20c14187895712a608cc1ba82c72196154c889901081030c043e781e72206254c0879226800f006c4b2801b0002084c4ac806912d62554180808111f20c14187895712a61af45488969056e1ca480187a70fae001a040c01b0002084c4ac83010f9e29b40d286bf215612c4156813a80d305f41888313060e254c47c916b12ad006e00083010426023404289c301c61cb4034816f0696006c04089090612279435e846b067e2e4a040c00106021f3c0f4401b8426000404680a9003627ec4fe808501c6270c15f8081121216a408089f48103084c0008301010227cc21389f10a2e0d520b7c2110426000404680a9003627ec4fe8721010a038c4e182bf136e0c044eb819f02de1dfc3ea8bed13e60204484830918f2279417e89f882df195c3c687fb051e095433d40698426000404680a9003627ec4fe8721010a038c39689c3057e0c043e780690b3a180c0f4890902de0c244f286bd08121bc432984ed071107a688182df0f8101a6109808d0152006c04289fd13860afc00087cf0b523d4c034918712110406390862d218e2082034c0690602440c648908681c7270c18089ff224a0c54484810f22050216109808d003602a44fd80010602084407189ff0e5a08b40808231010a0d2c06c82c7099219ac817882503d21132042c1010b3a023410980e313fe27ec00d89fd0e4202a410889b713ae02140cf87ff0ff21f5c3be81fb17da242404089f2846316744fe87210f9e069448481fb0faa1fec04282c704fe443440b8231128d07ee39090c513e907a611a875b0d762e0a0f3c0d914da1eea080c08d0426038c29b89fe81c7084c046801b0152000407189fb0202079c06c82c70f762424264830d1b2e27920f3c9fd0b521c8404287ff085a1f5c4f98e2b18b62422080c3010f9e029c031806514da157c8dd890881c7084c04689fb003627f439080a900020c043e78211034a24240b7901f0faa1fec2d480e313ee02141638454810b27f4310808513ad038e4fe85a90cee18a44fa401b8152000418087cf0036038c30185cc81c7023410981e913f5006e109808d13f602a407189c30e62000418087cf042244944fa81010c062b9c45e84910cbe006c4fb410184260234000830113f602a407189c313fe0c5448489f5224a05f410886d90202131c4fb801b059e416200dc9c3136e275c17e8c5313f21e3c3e3801a82030004180808d042627ec05480e3138627fc18a89090e621b64892810f069208440be881f1686079a071c00106021f3c10980e313fe1c7411685cc81c7084c3e780010602040448482d50e620c344f2834903f6180c2d68ae7117a177c32f827f01c507ee10981e98e6210b481889f281c70e5421683348153084c04689fb097e27d2046c0010602084c10880a9058a1674301860503f6023432c81e901c61af41e983570102150a1e9c9cd060627aa071c65906021bc45c984ed0f6226f4071816d8a8e44fa046c1fb058a1814301859d015205f400083010f9e084c108923d03d205b40408a6d202218842a189bd1466277c0468a1082db0c040b683570c420b044f68375846642a21abc1750f6213b42b142c58152000418081e903f60b1432c835701520b1432c81fb03d20004180808108ce12d20b6d169122628cc204816d05821c8c2d48653052102360cf808d0c6a2fb21abc46707a50b1629b81e883f702a42ae41e98152000410981e903f613a416281b106ea05d40d582c106ae1ec43d287fb0b52023433e867f0daa194c48c89e316460c1435544e98152000410982110a6a13a432cc2bb0582274229ac0a902fa000418087cf042629b480886210a6a28d4183916b13d514d6180813b8f6213b409d41fb815200040fd82c5098a0dd648b831314710d4618291d883f712c400083010f9e06960be8a6d0d7e03da054c00106021f3c0548603034a153c2e68b930d2e0cf48ca8bce834b02a430180010f9e084c1ba82c5036207ec39b817d05aa069415a87b106a2) (ReplayFast.packedGroup 6 0x180c29a84c7096206a4084808d005e03ec0238689000205243018535042e1c9c10a869501120ccc47481aa81130a1c0cf81c8808f023407d84c7068e00040bf86030a0e2272017cc0f005e0004046821701f61a242d6833f0b5e1cc40d48149008e42ac38d80d50c0614d411188410665011e023802f0002023410b80fb0d1205244844047805e023407d84b10b5a0cfc2d78731000205240eb8287008d00be4138001011a085c07d8689098e16b419f85af0e6205242fe817f02c6083c3018089107600ba484c72701f61a240008149066e241e3018534920b05dc93548ff8e6a085247dcc712585239e26480fa90ff1cb488748298a3a07ea159c88f10fe0acc43e4313931226544cd88ff13260c4c86b408d91f6239c04681b3102e1fe400088288ff31cd43fc48fd8932132247dc08d190923de39688d891e3321442148e7811a303a186c30d067d0af64ac8969057a254a15bc9fb14660adc4ef41d783ae1bba472c58d067d2106143828306461c023ecc3df0132108a283d0b7104e2102017c789005d12963ec8538805f2bcc56f85c50a0e00ba046c08d24d506ae413820a832b10e421e88a0805f351c8c58af308a600ba0a8c5390e7e0652046c17702a2053c38a86050c0603ec10a91cd0962082c472808d06620cec59488e705da10243a090cb172e13b44bd849d09321e2490f82f6811b2394301814f0e2a085410581770c0a23c4252897b102e1c145c981ab011a2eba252c0fb096200040238b930d7a425c210889c808f011c25248f182a205b2472c603029e1c5410a820b01f605dc0a886050002239447388e9842a00045dc90970842103445f48e7867e11ac1768bd491cb053c143833f0b1a207a41fc83f102320444e882b9137d238e00088db9136111c503471582fe49aa298cb2120621c542988c88821325544b5895712be258c084896091b3000436d465f8cba197a463c2fd0a3922ee45d8408918b42943c448bd8dc21c6245dc001029217a42f58af08a331cc400081490a312246099852091071a1407d48819122220c183888090cf1cc400081490a6a1832405c5c510c900be6308d3b1a6a00bc402c5c51015141e283880507f2219a1bacfdf06e9219e433880a910f029443d486b8d7a0cc2434c98d0f62268a433c03b191502a6054828680b7055c02d48658ade468c0cd485999aa09bc63a484b91b6212c47384b711e118c67a286308977002c1ca41198ade253477a4053872a046402983cd201d12ce73c8118886b10d425d84c109662b0a425c4c1096623a225dc8e3086a12ec55a4055802e0152310c621195521262d38a3680d308e403442a98b320aa2423c97f131a0abc4b943bf877e33a2422c17f0e6a0d82420c82108451f560c687d50cb61e9a41fc96912aa0acc4a9483b86ba2d5c0c3482b92ca111c43d4829a546111c47d888e904316345a2481f8846227240cd1671ad9205640a8c608cb3196404689c2902b35140e98d2290230afc15889e08fff259422289668ffb108c04e910c8b2b11ac08242a9904a0e3c6e0859505511fd62fc87f48cbf197c1ca47fb8ff634141d78cea8ff70ef41d88fa88ff3000481888428feb027c10547f38416085202ac015023a01523edc0e1213d1f5e2bb85b28fab172c2e7833c8c6f02dc1224631a32e12b229dc6370a7618c23e3c20f0eb51f165eb821e8f833d7c72f826f1bb907960f282148f77092c1328f108f73080491b47aba536398206ec0dd17391e9e34786830f4d1ea6401901d1306129c2548597232d1e9e11185470f2d085e1a382168f4b333c3688cd28f4729c472747a18e6a315a3cfc0b704851e3e1a7841c869b293c1838a6a842f0d3410ac21704291ae66b186b904ae09bc77041b78cc206da3c6cfeb0f1a11fc625478d9fd631443ed478395723d9a1c4c38907a51dfe7648e75038e3ea23bed097084106de16681b689af104c20684d711251d8e1dc83ad1f5d1c0e381839487ff0ffc94a430f951a0c3c21743ff875a3fca185ca8106162a721a0c34107fd1d66221925e87ff0ffc7d884011ac110ce65d9288851f0a3c21988f3086e2b2a219c433089623620a1c14312791d360e38f8a836f06dc11146db842a443c10f42178002085a227c44f0db51d261288e688e0741e42f8446f98be1032099c1330262059a08ac11509d50c36370846a851f23dc5758435159d02de05b828e83f707ec237848b06191a9638887030d491ae635c8e3c81c7038c42a4737a41249422cdcddb1cba095c77c41b7836e166a0d7cfcb0ab606ba390d2470c361c7e05d80b7183608fa38ec9d10b5225e236ec6ab07bd1b6639586a48dab48742a346ab8b922c322f0c6ab0bc11b1e4cb844513291ade35e864e8d6b224c6b884908047122c01142f794c61ec452940c185ee0302355cf9f118e10d45514103930a171c2fa81028d47124458f41f1883e10748b3814f02ba07c2316c03b0c5919fe1a58b3a8cfb35e40928e0e8a2b145409e467b8aa6152c2ad87b88cd319a488946778aa6152c2da466789a23e8a31ac28716f20a0a01cc035007118b601980371a3117864628aa1086e2aba089c01100f6044c84b45cd8e0a1bec35140d18b8a0342217c939085e2522089c1130049158e45d87b111bd150e7ee8fa7073a3ef229bc34f084509a67c48de909163e12128c53704d2))) (q (q (ReplayFast.packedGroup 6 0x1b1c27f84b105e2019403187cf014e157c09082c30ffe085c0be83450b72166c33284f50e3e147425e46658cca262c408849712f9166e51f806500c6157c00084ff01e603a426486c705e216e40be9199200a1534170881111aa166c38e412189fe16e410a86210c2e35146ed8a8d085e1e440908127024a495c3d846c7814e46440c58063068a1b1c0df89830aaa165c17c84ae8d8f46440c5817d205e17ec05b852f0cc513d600085b9253a429c375841309e9199614188570c4a20a230bc77d03ad0be60be834505f117ee3c3902e820325a44a9895f11f204044b24523a3fe442c4e945058a46141428189188b9f1b9436f84fc8b770ef47ae4571901a3c5c74a82571c3514fe8fc828681ff15c407f4523946a143c4894091812249ba202c2611392273448190d713850e162fd922486bf1e4c569430989c60f7a178c82503521322161ca1d088a287a110c2bb0562275a109c5490441073600080a3042502460be809105a215aa048c21705e20d7c00082c3039a0b5c32586df168208340be80ab20c202442028b1719110b0e0e682f106be0d6410682cb042e05f40009061125e113c161872f118d07360e682f105ae0d64325835f041a1bc430b864d0af61af435d82cb00020c220e6c2f1041a0b2c10b817d070a0bc41af8359041a0b5c165821701d605f400080a3039a0b7438482fd0156480410385530ab6173c291840f030e050c336849d195a1f420e6c2f106b20b5c0be90610056000405186f31fce10941f185b9195a4a2c2dd8beb25261b5c3328d5d03990bc60be856a80ef01dc178853f0f3d10162bd864b0dca101215ec2bd095d0f6e8ae8c2d0efd0e2e36383db07721cf21a1c34305bd04be914812e834b0b2c86588170dfa187c1c5836082df05bc0d244f789ee25d443646f7814e28fa2f1c5f500f6075a27fc5e309fd17fe0e18eca8bc71bdc42444f5868217fc4e2895b141628144f3890b140e0afc27a87630fa513661988215022e0d0e0f9845884a3094448f874886130d0420989c5140e26e4504890b141627644f38a050bc61c9432b83090685020626c808087e3200c10587f515290f465d883f0822b1aa42a680f901aa036c06c824112f600841e887c111de18045728114909b3b5419d47bb9eb2376c0938d448633432c42683188eb31aa4513892f0d521e447ab87bb14e512f625e8b248e3b273c22289cc8e230d6410a41cd8e221d640e6456b8156024c10a40238ad6008a27fc6f712d1084e227871d042513ae7e88fe51c221fc4745442b8856215225ece8f03863b6a1e8c71d07a23d4a0edc91109fd045e08b81da84273ddc7c78e690426355208ad2350b4e2b8c25e8ae880b713ac02d81148f7f1efc14b92e884b73db477f825b1bc11ec64eb87b113bd037e7a280de8ff71fec49b48e993861ec44e648a991521ec445948a785a2087a44bc9c91316254a3e1c8971142226445387c3114923363fa821490e311a46cc474d9d7e1d34733485f9f123df423c8de89013246c1434793811234240e88c988137082c50b809a8f1b01d429b45338b5e14ca260d11509810e2625883888df712c43c6401b8df6006a057c401015d1cbe190872e840f172c103474380f224b2352c3e30e8514ce39885328d1b1a945dd452f82fa1a32260c7930a5d006e383801a8203130408047a38e56304a38fc91110be244a27fca35145613fc489444b9576112c466450b8a162872095c427025604a468a444b88962022332c9d31206142c4e645f98f72061a213cdcd1e46049c69c42a58bf2027c38f4261854a270a103c207240103862aa866501c1097e21388e904be28f46c9425f84c2097c6d044278f46109c730826d1b2109ae1358f5c857b1bf415e417382e621c2474c26304ba09946f848d5816e08f2469c8d3184a482c6cd401f91aa007a46bc437154923561dc83bb19c5234e6f489431cc917d6807841f0bea0e52221c04d255110ae1dc88ee813b10843ad809c885310a4221842b159910a647a842911ad233e23684851f0522d66d58ed90fe23b4227cce0f1fc211e47e744f389e613e2446c15708462f92420c099084520ee41d88b5088e29a241dc449088a22ca3fdc34904791e0e0128099169916462c885c68dab02948cd41f1973607c227cc8df11e613e44754659927e252c282850f15d9137e14a8ba4880b1b543264143880a137c0a1409d883e107404e928e8bc317845858658826b055c0a7813489ef13dc3fd471f85ea13f40b347118e221c7a3acc26d1b391c7e1358d0f038a3b7a388c26b03a6071c65946cd888e111444646598eb2234c21488d481330264366453180a2108a286c0b70e01141e3c6878289ef0eec1d683b919d913c6227892e85eb059c17a879e869b04946bf430394fe2a5c1818a8486170d34185831106062a1a0a1c405028613c2255c7dd203a0b620f3c0db09561bf40f3434d869a295226fc4f109ee14344a241e78e0a1c340f343478482035407b40bd817a137a0e6cc9f1d26073471742c3847e487438b42bd8e0a1c3438881e684471c7c12041d7a2ce260c3fa41d598ba075469341ab8cb20af2046c1bb04721af40ce82c3037606e45a18239002a005c4674089839e0754747402f805e023439880fb098e14c2023c31d02c500be04685ad000205242d780fb0d12085c22685a50e4e) (ReplayFast.packedGroup 6 0x5c03341178092028208ac3b5073633ca081c29b0375038e6338d7f075635aa060c5170de502ae0558d1b0cf902ae6f48d53024e3e12049c4451229023e04783bd0c1d023e7e283a51a1d01963cf82aa80c7126c5704057a37627fa023c583036900663f688930dd9001e10b8019000e05f400085d702ca19dc2dc805705be018c023808f0fc6059c4118ac725ca0354032916b06520cbc12282150506459c32d868f08d61b242124065800e015c00c80010bae0b7c0318047011e2b1c0be88230fc6019408a408f82fa4442023c007000200642eb805705be01942dc817d01ce2f0c1678ac70ec2059c25a8c7d011e0e148a683631062011a031c007000200642eb805705be1bda02bc0010032001c0be8ac90156445c8e090aa8033030402b806500c6001c0be81a1003245ac19480a7042a07cc22c82df15ea28fc41187e3003a178c049919902f1024e0bc90830701006602b806302fa001c03280c1000200641c09199229215342a882df0f02102c0538a3f10461f8c2fa82230eb1006602b806302fa001c03281a10182029c00c80e305be1e0451f87e30dd620dc04940e38aa2158422c864f03e62f5c10a401980ae029c031817d000e01940d080c10002006407c80d501b2038c0bd823d08561c72071c0f901b2036c10a81f308b22f442f18dc1185d006602b806500c6001c0748a3f02660b7c2f381fb0031030602b80e7000e05f406082d1014e08541a181668183015c031817d000e01940d080e701e6029c1ac816705be179c2ac855109560e04049c5c7185d015e0be80ab00ae209a048c4c313a101f622788e880af001c0be80ab072204d2023c0850181001e10b8047000e040c048809303e6116400085b902ca0e3c972916702fa2b848428065177a428c02b8bd100fa15dc912820b00f61b1a03ec01d177a459c5ba880f0416078c122828301c5015e0038103012200042dc817d177a011c04981f308b205941c792e522ce039c80a8bc30d2e12d41118117066213c2023c0070206015c048817d01f2036c97280010bae019409680d502ba44542dc81a90cee05948428063042a058c08a8857008e07ac122807d0506104c2bb8664822b4b940b28ae10b724214111830916ea203c3f380e381c6298c2168a5a80af001c00080568207024407d8007000205f480a856a80af405410a400780ae024c0be840500c60194048800703e611645e88103229208348cc86a9070215342b2854907c6007405180f901b603648cb839515c2045414380a9134e289c17c4115812205f40008114820705f4202806300ae024c0328091000e07cc22c8bd101f2036c06c85e302f1015e02b8007080a02440be80f920d203540818381233215341438283048a0c7410a4103880a015c0be809120d2463c00380f901b603540ae806500c600046178215072a040c4c2859110ae156416e878317a201f41eb81430ec60f6c1c54057880a001c032809102fa000407c815502ba036c06c81e7000e02440be80f901b2036c0ae840500c60004617839500ae15242aa8223068a084c417871c83cf45241c091990a9215342a88b4504462f447dd875880fb147403e852082030d5c2f240bd854619a488d4007880a02440be80e7000e0b1c16880bd03e6024c25a8459022e185c0f38c2f070215242a5854d0af642c45c2820b15122cdc14240bd89b2001e20280e70122001c0f98093096a116408b8101059e0b5c05e8c2f070215242a5857b216230340e6cb8504150406202800703e6116407384b5022e024c0328063012205f410680bd185e459c1c0854b0a9a2f943cf857b066210ac13081cc817b07cc22c80e7096a045c049809103ce108484b80bd09560fc2003c433080a039c156809102fa00040538167042a1c441658011231e045c46a84ff0aba040411680071dad1366168821488670b5c10a42f99c8a13ac45a83a3038e35a48cd8eec83cf43042a4898521823d3c2a9855505f2079a202c0910e8d0e461ac856a871f036c17c8924868b1aa457e864e861316e40b286830aee1a3c3cb9225161d0aee2f8839483f307e41a34185844e44fa03cc079061213f2091ca4905760ac4537412187220e3c0058b14812302440538121098e024407480f302fa000410b87cf147e0d143568123210a1a5433b92e5030a083488a87ff05860fde3c4830f9b52070c219418581221f3c0328063000208548b386d6824705f404882170242131c07487cf068a1ab403280630abe03cc00084f5024608340b18185165e104c1a08a07088a28220c2c73300c605f42f9875716be166c286882f112d048e27a809100ca018c3e7855f042e28fc09084c701e612c40be8001042a169c091818522ce1a4418783f70a5e1b1a187d167061e18ec321827d059a1432187c405061e1b3a0c2c0f30962061412f84048247019403184d90245169e4c28d890c2d13d60be8091042e048426380e90f9e0d1403280630abe28fc07980012332401427a85f30a921ccc3ab850d0b8e166c95f85a711de24ba2d3c9910b4e284a36bcbe50d8f103421246658a6e10922cdc5f30a1a0a0a26cc72b042e05f426c8b370c820a0c598850c89eb024409084c701e6019403191990dea401453e85f30a92152c2a685c7111a103c28e872b165a1bbc17084d8810302041f241218002024407980e90992)) (q (ReplayFast.packedGroup 6 0x11a68df82e1800e11a41708c8288d30ef470c43eb87d637ea1cec469073a320c00088871a3d11a62418e19073a320c2348daf038a3682241c39d1906074c6d0439d8002120c0278e0105c20e72241c00107d64aa46fd439d9bf60a241ce8e1888d30a24641846903e607f46dc8e1b2126347a234c75b1c020a241d28c8287df013403343eb87620ebc64182891c310d2601e806685f7177c1b180fa85c30a2470c92b507463802144cda1210a37ec14483fb1a3d0a268428dfb0aea386c17d8d1f051236bc88a92bb03e636e47e68779200e1d443f292ab07d50a2600382fb25ca036c096834907de106c8428dfb16d606741d68e1301e6131c51f8ddf1276473417081c304820a240be42fba10a0bec6fd43ef9c360d242108e05082a42146fd8575000e40f41f787e52016147c68f4349a10a37ec8a682fb87323802144c24b004909864568431088e29720a7c157029e04da103c7a1043107e639886a683cb087c10a85ef0415057e41a8c49146900d601a8ad681ef098456240a182c6087a039c177000e0d24087848300e6057c07b871301f2012c16b868b041a052429a85ed0bde409c050415f80e6120c003814902be03ec62c848302be12f407d415f8906081c039815d03f205dc5de810f000e039c8518c1116ea079417f820b1aca057a0f2c48303f2039c144831f16ea01cc0038149043e0794299428981ce3112103c1f906460b5414341f982ee45ac039817709061a5c07c80fb177a05742bb810f0692001c0a487210c7a021c41b864f0d8a1e9c0b290270bde07b2039c48300e62b0495c81f883ff0984131824b1b7e11a46e141f982f60832039c483021e07e40738713051201cc2e682ff05f607fc3884073851207e40738713021e0d243438693158e01cc17f84bd000e05243ba407380e6081a144c00709060b5c0a482890ab6153430d8b630e620832144c17703f2001c2418bbd05aa04b412041f985aa120c0bb8bbd051207e431e428989064bac06a80d7222e0b5c16a8177177a043c14484bf09860bfc3838837037e1fca261c4bd05121a4c16b82150402181a144c2d7000e087c2418288897b0b5c10643f587ea412c03691a8897708c410f44b582ee043c09b448389060c7c0038149041a1cc446c849b8d12241a241c1771d9d11b66148c2a82b30b5c00381a921b20b4c02684c116be186c096824282ab05540ac8b0488671bec50143eb80662e7a1bcc6011cb908de1238bc104bd038611b80e082071c1437e823902050c664e4862913a50a46305863283331c8c160829082f30044320821082c31cc488740cb9006459c0bc40af829e4442056c125012501862dc90cf005d00960308f15093634dc0308f1507723c4400383af1e1200f41d18f0b01e63bf472683191d46071c6e5856908da1da439d85831e2e18042d586750ce21dac81f876f20fe098c01b804f02922f745ed8585015e100478687550a723b8403d85bf0b8200943b280ad100e032c0cc812502c10506003877a80c3372c030837919864214784848302823c4405a83991e150de625a84bd07c60c6475180431c9a07146e583791e1a12ec69b437987c60c647518e4d038a1362030cdcb06323a8c72683791e1a10cc66181c5008634dc05283eb00c112ee052806088670de425d800708664ad420643798976372c18c8ea31c9a130c1f184eb1986001c95a8f090aea0de2275c4c307c6372c18c8ea31c9a07141d88f0909b3102c69b8f171e2602942b79240898710cc66184bd876246fc78444339b960c647518e4d1c063c242ba8d3707f60de61bc87b50ee211b477e80f30865018601b89210e961d1403044bb9e160e647848f0b210a0e94661446d83862fc218cc46d0632330c0268007255203cc7848433875a3c4218cc31908663c542c783b11e120ed62bc85b686330c640fe83b5000243640eb889c876b10cc78a846d0d423c4425d8579076a3c2225dc43300de3c5225ac3b11e1111b677e831903fa3b840f9846d1e2d126e1de8cc288673c5c18c81fd1dc207cc2198d3688db393469b8dcb04c641ba219cfcd200e1f9405743ab8cc21b6218cc31908663c5400383bd1986463c10a82190596211218cc4331e2a0c64661875b07563c2a18cd113231e1c442a480d9063110ce2198d3688a7001c10c4433a22a330c219875b074a3c2a219cf1703e607f48498ee080cf001c03340a7814e1d7a215c86308a61da429e8ba8827f061c38c9143027d1096412875b01991016166923e87e31bf460441238246211a1edc6e50dbe151c2ca43d79182111c553439b8292003c00b878087230df437a854909750e3e24e8c308717154c2a5914313950e168a1801884370b3410d406380c6059a1abd12f0d5d0d0e53e86ec86370aa40ee430980660c6c82e4207a2ca081c0c342f98d32385a139d1a7225e09ca16fcb251c5212f2151c31d023907360ab810f039902ae09e80ab01250986130848310e10986739846d1b2908b63bb918322c5014e00081490c0a15e42c68587020a1aac250839500a62dba032c3c300c9088e3cf8243003a045a049c09312250836003821e8127024c223800110dd07ae5228ecc83cf45942fc41e18b8a07820f1c2150e222f5a01cc62d007107062b985751e6d06d67fc8f311e9a11a47a8417d92ee111c43e417995f614c40e0412d801e) (ReplayFast.packedGroup 6 0x85c0b34205840a2b52031c21700c508ce10b872d0d7611aa118c8b9088e33ea0dbd1cd25b506b652181ee82b31224243410b84ca0a2205dc15d24b1021e0038087035a1b62050c6cd111611244d54087800e06b410b800715fa021c00381490c7e18e41668452810f22f40504045808a0b3c33080870db218fc86c861b000e05240d48afd098e200c0db815902c60852043c217000e05240228159035219842c782330a9e0e5c3d14045808a4364118861b0f2e085c11890d90216011443a80bb0c3605640b1819f16fe06a4167866104661fbc4018837010e174c21a8a3f06d908ce0ac8163041908c60ac8163059e198400384bb008a05640b1810b033e2dfc0d490d90cc2001c118869b100608cc10f83170b5e003c8028af88467085c09682430c1a30840b2423182b2058c1678661000e07e410f410b821605640b182cf0cc2001c25d81a902b2058c33080070292430c118410ba1b208ec022864f0a9215dc119823502b2058c02280d9035243641678661000e087c88987310fde080c24880ef021508d62bb857b008a05640b1807302de06a41678661000e087c3f784c710060db2119c15902c606a41028214846314d410f4159842e011406c81a921b20b3c11a861b23ae08c4348823302fe208c1018159167201a20acc17f02b108ce86c861b008a001c1198695059e19840038073187222ec10f4231808a0b3c330823115fa1e6414e4231808a08d4347823084670ccc19882430dd608ca11ac045059e1984151823510ba1a9c395829c85470114167866107561d5c14ecc3904ab01cc19942358d360114118c1a90462430c10b804521b21984003849105d20ccc198860d0dd208ce0bb839a846306a42c780d921b20b3c0bf84c1086a08140858490808b03640d490d9059e001c11a80450e6605fc0b18b8d04f211843ab8b47206e130421a8bff0886409c102829d09220a8c27184db07da07ec2284045842e1984167820d0e62011486c82351556216c06c81a9000e052464d86410c8608a424882310fde03ec11984f508861aac36180570a3a0f442088619086602aa118c045041a06a464d86950e62001c0a4885b0c86133a022c21721b209e43308aab03520b3c0038149043e1cc411887270eba085419b880322ce12048428045117d015e049835100ad094e129825505110bee10b82fa862f085c301886685c7085c0bb8a2e8533036482241a1807a05020cbc1770341011639885ad000e409c06c8d81008a1032081d1670429014e2f691670ff901162d782e2800714bc6f6851f1bc2345c001908518ed000e10b852f1bda01746f78d930006218c1cf81cf1b9a0a6428f8de1008a378c331908909fe06f440186a100a62492022c0a51b2637bc0018863039e373402e839f209e00cc28f8de10a5e37b42bc80451b6a040c43b8de48207163c08190b8808b01141b280a51bde10046c9800310c6073c6e6904f048e01741cf80330b8a4254849819705b607cc26f8dbc8207085c2c781fd213e2e6c08182950d82113c226903480071dbc3a88def20e236d46c9856f00660f1c6f28401014a000c18b87670f7a147c6f0852f1bda15e41dd8de9074a378c2c690b90c122edc2978ded0a3e37844ba9193091e379c22b845b09f646fc2058dea80b301642c0452f8a5e0ef463b452f8a3e378400392b50746378a28fc51f075e37b228fcdef076231dc28f8d931a2e101c2c78399075a378c6f480f31de62e64144825f24e2379a28fcd931b4a0ec463b8007075e37b41cc8de30b1a0eb46f480f3067e373412f8287038605f2285c05d01f514162d08a8e82db085c0b64487890e0a2227fc57914f113f68f188a286bb08148864155842e07f45ab821506b60d740aa8068896717b42598bcc833316a40cc4273806615bc13944f582ee305a1abc2930eda1f84131867309161b4429d42918eda1f8414841af881606ba112c56d06ae411a0cbc5f7044a065a279c58f0fb513c624b8bb48997026420f44c5a4563a121a6c4051f1904a61a68129024e35521a6c34d1f15121684b8983042a07940eb923888e7185c10a43a1874242f21cec1710cae0662069c39d01a6122c2398fd288cf001c3bd84670a5911f61e984c5071212247f04405825204946c1426984d2121423f8f8c85930b245ce43fd8aaa216c0df43ef807a0fba17ac3810a922e620a2c4011a4e0bd41f183fd1afe05146bb81af88fa4024006800f035d05161f1814525be361a0a2cd1d006e0ff46bf856f07c609bc0a2847909961f343b7876d20fe1f8481089232519051648e814485eb1004603415582ae05520c6c18d080906960bf81a482171c2c17a40d581aa042a21ac051131d00e61b9803880371c2c00d417382ea001c0b9434b8aee1e9a0dbc34b036d0c36373830c8147028c21a42f58c460bd2259c58d096502260448a7a89d715dc3ea44d9800e21ea213c2a91e890f661ef878d07b104ae09584271a8604946ec42a386520a8a261c0930a0a142c511448382ee1e021f4c5c307d2147c3db900b0892406a234c5ff1ced0fae1748286873b034c27c42b993a20ae452542e19cba0e8c729428987d60b841ce848323820b84144882705c20a24641839d090643a468f80a508d2002c00385791ada3de426385f512ea102c1e584231c2a31bc279448385c20a2464183bb1c25)))) (q (q (q (ReplayFast.packedGroup 6 0x91c365862f078a40ac08f82db06710bbe0c7852084f707ec1c48158837706ec22b82ef04f50f261e4810b10b10f266458dff18d90e268c98497002e136c34d84c881bb180c00081490a6a18141e880dd062d0846000814904210e1e1c38001071221ca1c5c54f07550e262238930870f24cc003844910e50dfe0a58c42869f2adc1c343279d3a3d72190ce9f038e3be2186c461104a1dda169c1cb1c5d0ad67c081251aed0abe0bf80d9184d0a868cc86a8850317b42c4409181222d8211fc1870b4a123a114c76d0a8240ca10dc5ed07964b4424b8bcc831f439c28e417985060c8c1cf410b84c6042a0b6c8fd030d04fe2038b26822f002c874411583c60302067c0fb019e045489a8179040d045607d83c906fe1cb40c38001025a436c13e40cf800204b414083f117260f2486d40bf869e045a053c6e1014e02fc3738491027e186c31f818f04520b3410a92250f3102fe053863f0dd61b8430d82790482003c80291ab027e1ddc190822d031a001c05f86fb113e111c50e40bf803a0dd405f90750822033a05fc00708b605b2053c13f04f21bac373861b031e029c8d58241045a0c9c190801d0aba19341c5857b06ea44a415740a7827e186c13c91d70dd602fc08a82b5052e0a8414f821b0aee15ec05380fb032e24ec5138d7b0a8637f4093809282db04b407d40a7814e03ea08ac0bf04f2186c003864d02da04fc13c86eb0dce1b842bb8115064208fc10f41158c36090c00b812d0576045211fc5ed082622fa05fc0070cd60ad409f8f4504f240747f486eb0c3602fc23190f708321b843738599086648e48f987ad03c904fe0038197027e09e430d823f04860cc4007801700ce0b4a11fc3210dce0c3436d413f800e08fc09f40cf812627c450289c514060e24067413f8c3609e48eb86eb048200743bb816d027e1a948d58321045a1b840cb841f07da0aba20fc27923560c8420f85ef0429107e09f85e0855f25ec04989f1140a27140678a02827f09e437386e1031e10ec2f692e3027d08fe0b686eb0825086e30d82790c9905b613c86eb0c36063c2bd816d048608fc5df800f003a193480082af081d05b60b6800f224d05b630d8279048215ec37386e1031e086c1148607092205b210dc61b064215ec0c7821b0dd6186c13c82410af61b9c370818f09220e2c33f432d8aee0cf42da42af8dce1b8424885290d69065e0cb83270c360cbc3758243001e005c0c78482832f186c1578645065a065c121432d821e426c15786450a9605dc87088230e410abe09a86bf0e26063430d82af0e5a04f4326818f04521b7c0c38e17065a065c122817705e241a20cbc00f002e065a196c29f0b2e06fc00b839e855f063470b87c4831b18e431f818d055e0cb21f9c001029208a2196c18d065a1b8415a872b0c8208840d9820c855f078c153c1f308b20b320c6c07307e61cac320863f0c722f5c157813d0dbe04d4008800702ee2b1c38d8c45099e0434342813f054e06341b481e487e71a1c34b8519010d0f4e4ad8a03141627c40a98a06856b1b9c3708186855f1afc3758db6844308d40b6420989fa111c2248a30835706ac15a804504422564157895480d3082403442b592a6270c0d582b5008a26fa1c4c9f1055e27620acc38907a611f40ac8e0e87af0f5c21c843d11bd0ece53e848686530d640b142b18aee0d940824277867a16da031c4d500c5081e91e91cd00224b6c2bb913f04ee0f6a0f5c44713f5069e10381a7076634a40e1846d03d5081e00382ad040e08520d3c2ad042a0ca44e282b1057e27640d38a0a877f001c81343b3800e4ad48da92a902ee152c024804b1fee107c8fe43a98aee2eb21d3ccd3080231820c2c1850c950d4600188cf10bd09a61348002860f0e5420d83508607236410641ff96421d02080c30314a629341838a6481ef040407b81ff0496213c6e2411587e60e9c1d98114874f0efc1d483a719d90efe1df8f96899b036c822419982e206620c2c1850e5a05b2055c6970af248f42db85b9211213342f5858b0e5a0f6c0c386e10a4a02aa238c6f310d61bb2069c47101a638241444501801617d212ccb3504b20a2412b802484b3096440044f99126005400e8393051a12ba238c0d309f20a242388e0688cf119c280446988d230aa236c3fb07f234ca234c46d08d113ee27d81c303a23b72233c4670386074469844fb9d22072c71644679a4e072c6904217842e119a27ac2170c6d04fe10b813e87b7085c1ed438f842e0e3a053c217014d019610b80648447085c11141e7842e079a15dc217057501de10b807689d7085c46a42a5842e0a92271c2171121137e10b850c861b085c1864069842e01a226ec2170e050d2e10b834a89b7085c5a944cf842e1e7a260c2171041015610b80548977085c275448f842e1b7205bc217016d04ce10b81328913085c3554487842e1a8a0d8c2170361120610b86e888d7085c51f445b842e2c1a22bc2171685114610b8a74889b085c5334009842e0022219c2170be1100e10b872687db085c38c43d1842e1c5a1ddc21709b90a3610b828c8757085c2ef43a5842e1c3a1cfc2170e010e6e10b89b4872f085c306436d842e161a1b2c2170a8d0d8e10b852c86a3085c3f1433d842e11aa151c21708990a7610b84028097085c025423b842e0d8a11ac2170679061e10b818682cf) (ReplayFast.packedGroup 6 0x872138c57b0c360fca134c8b3115212e445842378c5a34940188d94832744340c9422f830e424425d86a6844b10ec5e688be842f17bc2f691f484130edc00282c48403003c146411b8a464552073c75b0b26108a06fd1fd0876030e00092b6812b15bc2154067800e35b2023c8090c9500d621b8ae280230f343c74005800e00d4002803d200a153437a91990022039c07680f30342019c09683630092011c14282c709ea479c2548351012a102c2658a0f0862227a04ac11b021e1bcc51381db1f09011e22181a1000a03cc01a9199210a025413480c3089e037c02340c38de625cc5328da70e9a1b447354095807a019c0d0800501e603b407380350dea46642058217143612a41a88047115e10c452d4047944e234a01ac1a12332001416a82cf007a40142a6812d0482113c37a8011006a102c2658260806b001401e90050a920b3c858919905aa15340968241089e421416a80f3106209a44b98a610aae298a002c03d200a15248cc9085006a1aa404a80051eea0e8c7c74005807a40142a48035210a466435480950dea00142059085008e39a41d18e62812b0bd43ee85c6808f42148cc86a904be02540238d550b0a3dda04acd390b0a3c72023c03d0dea19bc1f190050aca074430083a3085608046a640058006466412f8287210a00d453e803d200a152c2a487a30aca19bc04a80471f163c8c0028e66808f1b442458a64800b000c01b9085233200f48028565006a19bc04a828704be07443b98357008e1d9c7bf84431d7e0c340028f02812b3e4c7948f911cda0a4c0e887690e76110c8ef8ec4806b4664842828704be274401e86f508860254143825f00060f8c4e482090632274c6ac8f931cda030c01a80931ef6102c09e40c38186143c1124209a4563a14104422587c63e4c1a68f911cda102c2cf85a3213a3dec2a08366843303cc04a4201a332356417a8d510006011e148899c800b1e147fe828b039608bc002804683c3001c10441c984f2186c053864e830b1a5419f81b70c3208cc2dc40fd8d2a0cfc2c6858b250901c62c6849e80b3001c0f040418392073c15680c700e203f402c824b0082330202ccce500b2335c2c783a9075a337a07ec1cf03920ab4063807119ce099407e40598bfa335c1fc803b10162be402c8cb681fb339c66b8003091a339466b83f915b101c68df80710b1e0ab419f80fa80e3339c1328c630b1e33941f1904f0ed640fc0388ce10816161466d40718af2403407e40418b1e15dc008861b020a01040c285e9244901060208003006e091c2c785770022186c08285bd19ca01c42fe88650307100463140718ade00dc2bb80110c3604143eb83a9046a337c361819b0c4a1dbc1b88cdc8083000c01b82470b1e15dc008861b020a060c38685e9037a172c1ae85c919ca0ea43188cb700822a6466d856f08c201c40cd914f19b907fe06c910883ef1fd491c41d982e605ac49540bf82920b3405f40218042076479740218042142c1c08ccc83e3459c22941d9985a142c66681d9210a3cba0ecc0070042076453c81e1903208620ecce5900760dcc39c8f550bfa35040ec8ee7100a089440580c50051076630186050a16333401083991e72163497285b709761f7a0e9c017238506162c7818b069606120e2c5b5023f41e419e40e39b6e42aa047c3ab04ed00ae8a491bf004612c496f86f50e9e0df4047800f0a9215345f1846323fa10ec8188bcd0bda1cb43988735035e108c1eb84351742038c314802b087a10e447940e38cb232b407184010625046632a81988167061c1748396804746fc08c8023229202cc68083bd1fb1046624b8390805700040ff88cb088e2ac2011c6f500160df42a48395092e15348a4802b237e02cc96f8119038a047c01141c5801e07140e98601038e319463d81f71952100495d880b197107160a28d771c1633fc7ed80a504de07140ec8ed300d64aec777411f816646fc8a486f500160df42a48395092e046424e849f10361054007854d0aca00ac96f81e1028a35dc7058cff014a1b541f491c71dde3f1c08f82b505ba0804240852083c310541de860118ca340c63d81f708020fa40a88cf90d961b4c20d84e319b9046664a83bd1d0d008e08c8d771c163f5467f8fdb014a09bc0114119877a18046328cfd1a06100408c415f848e1be2083c15f1072287205ad16703e101be969841c80db131c852404384e2411a01ac56f061100a668a80431bb600a463a80351b9e06841d18dd0808700a463a8035210a373a014cddd1b2215bc0368dd3080200d46e783bd1bb615e4052802900de36cc16e909703e6010c0fe8da3038a471c4ad840b0255010e480805d02aa368c1768043038a041c17d857f0b6d01be6ee8d910ade100401a8dcf077a376c2bc80a520e2466c3a981c50fd6368c82385fd00dd01b66ee8d9108020ef46ed80a5005200d46e7856f04fe1edc2fe841709fe374201acd15006a0ec463a40359bba0ebc6ed83fb06e63644036803515b20e641d687891ba202d46eb406d875e376c1cc83ad1ba223946eb406181f615dc34a8060806b373c1448d910ae6097c12c8247080e07846d982e50f5a425c3c48dd30fee01b42e187af006a40fc08f85dd0d9608da0f0cdcf080e3644144857304be096412385c500d60e242ee87e50fd2401c3d981e10fee0b6c7f487888713)) (q (ReplayFast.packedGroup 6 0x4017840d204e04b426b811d07764b2c235858d2565009e108923d07e21cb437786490032000401384b1237e00bc813812d07be211440b83e521b609241428971148e22ac4e88a510cae0662013c211247a16843968649003200040a48603060e46fc0179027025a057c1ef80cf07ca028a00cc019237e009c02d803f004e0064037809b0c0600040a481b10e5a1b8c13b85790156203c1eb40ab8c0600040a481b10e5a1b8c13b85790902162c26880ab09b6289c774812d19e102ae00084a10449026e3018001029206c43968019004e00fc03786e304ee15e42408307013619ac9668b66813700040488465002e04b427b4091901e046a037d1bf02b100fe00c91bf004e00fc02dc72d0c9201bc00c80010c0605240d8923d01ce146c56381cd042900fe037800101e6180c0a481b1090200fc3718359004e0064048832f066a09d410a851b099203ac163849d0932185c02d85db013502463018001029206c4240858b06b213b407984b1247a0ab45b3866b052e03c4048921f178e10f41344091846e31c4774406f804e00643018001029206c491e872d0dda1aec301800100de09ec08d406fa3fa1f6411240278032180c0008149036248f4183872d0aee0ac4119858d07b2180c91e800102920ac42c6857700de47f200cc603012200040a481b10e5a15e413b86bb0e0a422484283e3060e17f436590e9001a003c013828d250a02ac5e584a7144e2db408c8481081e006488b8536823315bc46985390e7e066a048c603000205240d882ad0e5a104c20684ed0a2e081c2888075079e024409680f3051a039c407812f259e289c15a8563088e2b74549811915a104be00080e701da03cc096858d25ca0024255833502390246209840d0002180c0a481b10a2201d41e78207059604bc27680e70c0600040a481b10b1a4acc91e82ad0e5a16740f2850503de2e1c18081e7064a0b94004865305b2184c0b4847513a209a40488353148104be3018001029206c42c692b3099201c40d1849d01ce03c4204803f025e121203ad23d07c22d6400a8075204e42841d2886c8027004c878435d8116120219ac3250b410c4e3358802860f15542ad854d089a4732103c6eb040d0bf600388e1088e2b6a0acc15902350b4616781d706d500d625b80348597459c073821485171814145421f84262fd410f42138292084c144c4030d121a2c05a80fa8427063495c85ef03c6131208dc00707ad0386867909f0e6203841f984908013002418340e7800e0b5c16880e7023606e62f6889c8237084c878926281cf0b4410783590e6a0b2c16b817f000e20f41ae844f042e3b3c04982fd066a046c1898405051101460dc805101cd0d9e003889c86bb1cd4227872f042d0cd6325851d089e0bf410b423193ea2884160895e842f085c1e841f583ea1124405405980b2001c10f823100b2040a118cc89185e06cc00380ef01e625f402c823106c611ac91d81610406205c3104231800e22fc6448c2f000e03cc4be902700b20cd42f492b9108608c488c4059800e016439a9031113909664d38286810302041a04217847a085c275424f8eb6014a051ca59088e22aa01ac0071096028c01a8abe847f02f48c741d58d5208fa0e8c1db1e45073e0ea81d1039e31a2126c259049a09941274357a31e02cc05e4351861e23121a6c25719810c36198830d06750d2e4e88a8313a21e6c54f43438be64ae20f5c2c705aa0b44156800706960cf41a181eb069a22844528a3b11290d362238a33073a277a0f5c1eb11310d2e16a855c8687001c19e85a91466111c452433d92ca111c26c4327878613aa18cd161102d0c4e325811b020e3e32186ced508110c262dd8cd485f32da436d42d396d20852118c2c104610a4e2b79046846f1c141694079891201e205cc0b9052500e601c823685eb15ec340407782ae01da10bc001042d0bb627d8e4885b715dc1ed42d38dfa0e3a0a5c72b068502f606c80bc80ef052c03b40b38ff60a7c059424f849e099c6c742cd8796027212ec32704ba074416941cb80520b340e881cb1b150b366ce81c31b5909361448025049a0962162c3ed0c8d0ad64d184471111062e0c58555037e156c30d8b8a854f0de472f4105800e0412149c4a316664832082c29323fa13b40a4843b0bda0a9c35d872d22a20f543a0836525c604141198e84854f111c21c88cb0a062302149c293000210e4222882c852710e422388c309de2302046c08d037509766118e92847f26b40038447111d037e06f80010055037e00080fb007a037a117c0fb210a1aa2036d1bf229208bc011837d0dea1534007806d0e9d08be8df92df0d510886382822107e106a62bd82f88217098c12e851e816b08bc3448007204e421415182930e62001c096822f098e16bc48084db0292126c2d685c70d421a2434a9027210a17f40298f2b016a12cc0d48027047e0e7c1f1828305220e3412c85710d72042c65d8804852305f41fb8354845f001c813812d210a16bc117868b05ae240415182910527135c45f42918d161cc4081829125ca0eec3ee429189ca4b0a117c007015e16bc2d680452146240411781e51c76171c40f422f800e16bc4808731210a16b40a484bb045e020c59e85d10cf60892145c603056109fe2a485550cba0d120a3c029028e00dc6914279800e3caa10ec007054e) (ReplayFast.packedGroup 6 0x52404c87831082194406b85c72156076a00dc115003a034c00d82d505ae0b3c35080f30d3e03ac116808f010a076c0398139064d021637680850de5023e08a80071ada0284656836b03fa0b4200dc0d3003a131c003801b007a0e042a485c706c642142f9800702ae108c6b6401b822a42dc09b8115003a131c2308827216e416408780b701a6001c08b801b017e15e434d80af244a023c1f587fa811f15e434d9225011d006e41380b701a6045400d4117816e034c08a801b03b5043e27391830c4613d2069c01d098e118408a8007004e06a4893861b233203d482c800f1b6e07fc12286412306076c05fc35f014100760038bbd01a615ec30d810f05aa12fc39091ab068e007405f86b708b5043e08780d3845e2ef408a82d50eee034c161401b8de62d3c00d905921b5045608a811725720472028d16700a1047625e8022822f1bfc08a8023000e0b5c36d41158af2240401186a1210a445c34e82cf05ae0b540038149047604543fd83d1002e0bcc3ba91c31e7904560118007029204540d880070292008c11d8579022a16b42d286a1210a445c84381170a3a04660bb84510981045e00380230d42421488b805b05aa108c90f8260822b008c35090850af2445c003814902ca13fc29b8d6c821f15ec1c080fa8047043c0118689022a1c1c1518ff0822b131c0119085104e43a400591bf081617d40078579000e35b41d58827216e1a6c013800702920e2c57385ad0b4a14740bb8ac720b2137c0bc824d04c1008e2638119022a209c08e81170846102c011411d8be64b7c893840b0a0104568cc85f30229046600381491ada1cc40b092b903660d0c13885e917fa449c2bd8b8b001648cc4784117904e403a08ad1490702102c83b410f81f642141504105944e132401040fd8742000a067c105217503060b7810f033d02be2bc85b90d360712031c06308c502ae84281d48137026c84440a98af60722051d0790589026e27f81170cbe07e2048c81d1cbd022e131824b1b9102060e7881480fb001c096402584b6094c012826d1b7d01e694c87aa80eb016c013857700ea16342db80fb0b1a02d42da4075800e016c0138577007e42144809027015e108c03a85b70b72162c15184d723f901d600380b51ad900fe02d803e806f00dc405405b8d2e016c0038227114e44fa02dc009000e052402d406182e205d4450405b8d2e15dc5f48a43051616ca013c02700b61a540db82070825016e19f869517d247f419f85590aaa1a5491e88e50aee16e43c7823307b100fe07d8061004f449c07e800f0309004e330909e801300242c780270002052400990f10bd201ba013c0090b1e00fc21a85b1004d00fe00081490511009e3968009219e15e4301923d0b1e00040138413081a1fb43ca803f0902016c2cc83e1002a409c0df808b10d9016e12780530626075a01fc0090e5a433c2bc8603081a1e5420984ed0fda163c00086ef07e2168401f820f00b6075c2ae8075055a1e74163807c80eb326c12f81ab11d1016e20684d700ea13e481388e6807f4434127801509ad009e01f816700b61bcc39680270c39016e004872d219e15e4301802706b6016c0c384810d760d040a183d280b700240138603007e016c1ad82151daa01e4335880300a647f203cd0cf0af2473491e858f2146470c4c186170cda21b400a849907ba0dba02dc72d0d7a102419a85a102aa0bfc14f81d3016500fe3968009219e15e4301800100b61684175803e80b71cb400490cf0af2180c91e8001170a00fe01f824f00a610840eb88030cd601e201fc08111b5009e004858f0002084c91e90cf086a15e43c5817702ce009c33c88da804f0f8c7fb83e480331634000821503ee0792004c0010292180c004854f016a0bea004c603004e016c00c800102920c1c91e803f0a9215e4004809b0122006401f860300020524183802700b648f42a48579001200bc09690270e5a118c26d86bb030e1bb42508fcb0449026e0008019007e15e4017812d0c061cb404d828d0d7605b204dc019007e15e4301800102920c1c013805b247a1524004809b03f6046a04dc019007e15e401784b10c0600040a48307004e016c91e85490012409c240865301360cd419581ef042a204c1f289f11136282c0cc895a8137006401f8579005e03bc074860300020524183802700b648f42a48009025a1cb404d824d23fa1fec639893b0205026e000809b1a8e028a04dc02f01de0004096809b18e606aa04dd0cb02fa0ae41878bd280130004017812d204e1cb43f68413081a13b4240846307c2002417880a904820934148400986fe02bc40784230a120024054824106b609340918b6105ed00fe01380190e5a09dc371809b0826421407d80190c06009c02d872d04ee026c3718413081e1af484b90850d761c14301872d104e082c08a803e813716dc2c6872d04ee1aec91e86030002052418383d90449016e396857700de1b8413b4027803200040a48603060e009c2bb806f247a43c402d82330b1a0f64878858d00020892037c0010292153c11a405b8aee180c00081490e5a48f4878827705b608cc2c586bd082604f401f805a804f0064301872d0002084432486ef07e2168401380c1007e016c017840d204e425c26b88451199016e84280fa807f48f400081490992036c01f8579211243a410082bc807f))) (q (q (ReplayFast.packedGroup 6 0x1f3c0d840d3800e112a067c0070ac5032e3e78c5881931f3c29a40bd800e05aa05dc7cf0b4902e63e7854e814b1f3c21f40a3800e2342048c0071191023600388b68117001c43c40799ca209bc79b4041a53601e201bcb0901160242009c40110c9001600984f280073234002803719ae33941fc8041198a016c67391b300050106002808d008200dc66b826507ce1234001403799ca001403a8ce700061f3413780a30edd0016002833d005a4a2c95d83a319b1001693d8ce5196e00b430085c50306029406380b9000a00dc00140b9805a0ee466f40a5805a15a430085d90fd61dc40524005800a02e467381a9069a000a05cc26f000502962b4854520ba318a051c00318c610042c28cdb0146338420591be8147318c09389a10916023603a8ce68003039c744808d00ea06cc396808d0dc200040dc8186811b002407380a50146039c5eb8857108a05fc107872f0e5a02e40468425099102e6396800105e2085c126883c8147039c397885702fe1cb41578217049a028a052c1b30db1028607382d88133095c0a8409781b2008c855407f8e5a17b4240903100ea48f4238821502ee108404f916700ca025c844807e80c30904126403b9ce20b7471b402d805a00141ff803b01e63c9201dc03b005a04f47c780051ed23554734810b00c100ee01680051ed235541fd803b070e39a47c7800302520264030c58500c23dda04cc02d000a3da46aa83fb00760e1c00180c50235018601680051ed235541fd8e6907fe0164079800301323c941318f9115b211dc7c084970ccd00ee01680051ed235541fd80991f22000c734803b1f1e104c206809307fe01640278061027e11dc0628f8103ea13c424b838301723bac007811280c30014209840d2396086440187c90b3211ac24e85cf20e500b601680610ffd00b693d8f8f19c6051405e802d0b863ddc3ca8d5525160294050402d9f1e051405d85fd1cd2338c016825110c902f67c785fd1cd2338c77585c500c2307205dcf8f028a17f46718e6901763ddc6aa80a501424a2c3ca8eeb20e244bc14940bb9cd23e3c2fe8ce30b863074063928b20b62ab2050ce691f1e15bc0038885238e102c8ba4099800646cc7344061a4f6338c9458f8f00c21d6c95d81f31dd6424c6aa4061800a2aa2025c0010195008e025802307c600048fe85ed1e5600f46a3404b80460f8c050804b00c2033a025c17700c2000402580bb047e444c88a85550132088a05dc20f00c206aa025c061000202ec0258bd703c625ec8658817032e0fc205dc0610002083c05d897a8097008c1f180610002069c02580bb81b204b418c404b8002032422082b28047012c0308001025a02ec067823d01b23604000812d017602f4011804b00c20c641cb84430e6a104c18a40bd82ee01843988073042e0e5c06c8d808177008c0258061000202ec039821f21b206ac1078e3b047e056c5d080b50962042408382de817702f402540238096008c05d80bd80c220fc0d5820f017902ee030804b0176033e0bd81aa81770004096804b00c208f412180d91b020a7439a81aa804702843988001016a409c011851308dd012e00088e3204e012c06780d30a2e144c06a80bb0e6202d4011846e817703a4000812d02ee01843258105049a189418d8241064e155430f80ba81ab000428b80cf009603a409680610bda3cac01e840d01ae097c06a8133063e124a06bc0272572192a06ac5ed04be093409983971fd2106c37e87312509034e471800101a617b4795803d0825034e000889c819f0184051c0011079012e000902702ee05241bf80f9004226cc02584cd1b6e00f451385170a261cc405a807309ba1cda030c001113a17b403080cf0846361405140cf8002227404f82d28147028c2ae80cf004203a4000889d16d21c4c23940cf82ee028c5b480cf20d21882067c00101462da403080cf088e0bc44cf40cf81462da403082f1056d028e3988001016a0be2030cb69000205240268205042a080c1fe80d301d211ac1718713022200f40308731008a02d410f857d0766028c0df406180022da40ce805d019e03544158061088e2262030c061088e1ca445285a911d9035651989fb12ca1c8c2d4806111d9033e0008149009a2da410a820301a603a4171803d0e2611ac25880d7027a0c0420980cf01aa2592067c439019e27c206bcb69000204c413e82870462065c3e184471056035651982c113f5034e0bb8b6901f20a643c585b10b2e1fbc310817701f21e2c2d885970fde13345138020815f000405740cb843e095205fc001041e02ba05bc929085a249a03fc0b700fe47f205bc58f0b62014c04f81190266044487640af933e111c15b40a1816a1cc4359409991fe40c2047c64b224e0c8c00681ac810b102c96f4077813e1fd403b8822803b17b44138422803712f400d8115003a002c006800f007a03d46db808f21b203ec41390b7010a131c00380670846200c64280a0810b131c08a80070dfe1c1c2f982bb25be2ed427380851ae2103a042c5f30292459c294923303b60212047c01d007a03ec00d8007004e0a0c126883a803b43a400d90d9003a401489385490d52131c2f98115000e35b4065808585be028200ec01b022a401437a91270a9215340a585f30d52131c00e80671fc60f2c22e80d503b5007626390050a921bd40038d6d000e) (ReplayFast.packedGroup 6 0x1e6a38d3b1e6a01d479b8e510962078400383bf005219ec0f781ed00f2010c5dc820f11d1006e001800d03c2008c00d846903122644015d0310e5a41ca00dc1b300460134102812d1a76181c014873506ce02b40288c391e310036001800d0056006c3378035034242140d9915b020900d60d08021007a00d406d84ad0e1a09e403340358cde017c01a80d2803700840068003210a00fc024803d0036030c84281b300c5006e842805f0036102c08a80f900d9006e010815b0f2210bc354806f01a6006c31380d70052051c3dd8851025611fc0bf80c50c020c046a18a8d0026170452b405f834207c2024c3b91e8d00fe0109085007e0ee472e403f80424214024803f0b0901261dc8d44807f00fc0c882470ade0f1c02f804d00521f34024857b00ca44dc037864e80db037c55988d70121017e01f81910ade0f1c02f908500521f3412b804901520c8202fd08503420f0402f81b3179a018e3f7811c80bf0f04106816302fe0d8496b8790807f00f489380aa805700fc02f803d210a00ac72e86f507c6102c6a28f590052010e368826f008500ae02f908503420fbc300802b07460b841f1840b1d52071c1708d3d12da3cea02fd199007a42147ae83a302823d0201fd199007e3d246a48049a10a3d741a781a11e8100fe01f9149081e011e1c0854d00fa0d24077804900c500fe0149085007a00fc0748115008e0a9c72b847905fa04140d98141095d011e13787f11e86161469f403f881e4522019ceab1caa071c7a3400d800642147ad81a107463cfa001c09f198e334c1d38047199e000c019803f19a21804645806d005201ec00687b918c2017c093809503c2024c3378e85011d01ee014809f198e011c04287a500f502160018033007e322c6698cd10c0201b41d380850b8633241bd8099197d02160018033007e322c04f8cc719a63344300806d0ace0e9c2ea87eb0ee2267403dd12719a901b60aa8180807f322c01f8c6100bf011c66a87a5199e0e9c66980290792010e245805e806731846698c8b0ade32d40238ccf074e00cc014812704e6010c3d2860119aa00fc66840038052000c0238c61027a02b2023c3a7013e331c66980a3007e15ec6308cd10ace18040148031010a000c092804307ea32d4664807b0ba2102c1ef806d070e14540234085813e331c05180b9010a332205cc09f198e028c2bd81c9197e00a46308cd31916095c2c240a398c200a466a809f198e334c64583c90b0a332420581af199611e408d409f99a60dcc6458c0b007e3354663802907f246ca043d02f01ca19ac04382e90c4618441528424810f40bc072866b030e01a40de82e7019901be03a80b9019e02e40378883010d01be037802701463a1404f40a38c7e18e41f9809f80de009c342808680df01bc060806f0c7218fc1f9821c80df18fc1c080750146116c35e86e1031a01bc04f807d05ae13a428386fb06ea104c6ba40cf8d0e021a051c63f070201bc31f86390c820d140f4827f0146027c33090b1226a029c0da80cf01ee0422067c2df08d211ec8ae40a380fa2ed2037c6390c7e01bc05140c180ea2b02051c72b0dbe0cb437581630605027e051809f0e56030411a8302818318e431f83f3058502e631c863f00df0fcc0378e8481470004161409f858602e459040738e1a01ca046ca77011900462a5801080ff039c42240738dfa0882032c54d031500462ad801080bf15bc827822921f9013e106804b804a012c19182c700b647f407384728097016c027804b004a04c40bb80a100ca208a02dc07300be013c0258025026205dc050805b104501ce02f8025058e0c8c30b871080bf07ac02585130a2e013c012830109da039c156805e80cb47f402dc09f0e21013e01280e700e60b540948332804b012c02781150e62009405a83bf158e1acc088846e804b013c167807305aa05dc39882170096045409484ed01ce0ab402d91fd12824abc46e85130622028c00186b114ae189c1d8802480b71cc427285ed2062108c35090870231013e0f5804b09da039c0bb805b0a2e144c0278ecf026a0194080834b0616111c075815320724aba032c4ed055a40e402fc941023a4abc051852b11b9013e050804b00b6145c3258177158e45c47678135009e102c9618366809f012c28b80e70182144c27682ad00fe03f402784b101e6033c02f8868809f0364843804f0a12019203fcfe908be125c4d4844f022d017e02f800280cb05dc25587a9072a1554032405b826a2b1c8fe804b11f62b1c8fe85ed009648f47428494809704f402d81eb02261cb4359805b03d6044c396903102ee04dc073804b096a078c16c85ef190201fc26484750b32138203fc17700b607ac0898137021a039c02581e30e5a17bc8188ba108aa01fc20883ef23a2073203fc38516b1016e0f5805b096a039c0bb804b0666473416c87411daa036403f81370e86103c8fe411381ce05dc883813c817b04744a0862b11b900b601683bd0005022e05e81730116044a028c98300a104be1638096825b1cb48878192811705c404540f581ea001e00388da8253001c10f4123800e20f208ec007223100463e78010822f001c1aa4113800e0762087c00723e9020e3e780828057001c015410b8f9e0e2a084c00702f9041e3e7849a81f3001c21440f5800e0652075c0071101035e003828e81ab)) (q (ReplayFast.packedGroup 6 0x14006800f020a005400b85fa802b0084005801f000a04bc006800f020a365c17882a90eb61f1c00a887f066e015c0e840218016007c097800d05e2003c01082a90eb61f2443f82ee8043003400281050cd603d489d85fb09a6086c1b3401f801e003400280f5020a40bc412866b084e42341668624801f001400780010e5a40c401f400f801a025c00f800d001e362400681b300b20fbc40b401f801e003400288e6801f003c006800501ca40bc412866b003e00840ee862509a6135400e803f0e6a05fc0344021801e007c00688250016365c07a82a90eb61f1c210833700ae102c93d401f801a209407a801f05521f240c7401f801a20941f7894f03b9003e00780f50826003419e83ef00c5003e19e800f03b6005e1b3801581ea454c818400f86be003607382150bde03d4002800d00b6003c1b3833d00a2108487c9167081606848448e8503b632b2007c0e7001e1cb400488d8801f03d402d8014801b0b1c005c0f5001a016c07380050142002c14d800f002e17bc4294017801a1c44007400d8016003c002801f001a1cd4000817f041e06ec04384c8801b0854012800f001a008400f800b0bde0554198833b004e005c18640278d7a029c5ad40178016003c19d83310d7a08e4258800509da41ec1ae84c912f606fc1cd88e9002e0182012c00f001a0094010c00512090036005800f004601f4010800d004b1cb419d400d801e002c03e802107de008c01c8c2100ba02cc00780f507c617f404981ab0676003401481230d96031425280368043308439a820f06ad007e005800f003e1cd4000817f041e0abc0dd401f8016003c00280fb0046308419d833103561cb435e840900420da43358a268037017400683730023104c07a400b800a003c008801f0016048c011809300ba0cf407a83e30bfa119c17681cb0062049c06282df20f60974126826704de003400d880506f638ca005c01f00223214084801f002200bc07d8025000a192c89b912705ea1cb42aa8615250a002c8188392804b00444138005005e03ec0078025107e209440b8097034a0124426402580220f2400f8029061209bc1de8e5c803f001400891cd0012439400f8827005e0ed484485eb084625044c880bd00820f2200fc00901ea008c00cd085002b1034209906506cd0046008800f0012039c027833a8023003c02580e711ee0cea007c367003217b474290310e6a003c00a801102de06cc06c82ab102e085403b80ed01e2007a008c0230021005600c80f5002a1314012841306ce40c439a8027027a05ba013c3ef0059009600a802701ea0094205809d06cd00961b3801901ea13140d9800f223600948394015803200143258b2101ea1cb4096914100160054288912708dd009e00c8b21001e001407a8295004e00cc08e89411322166415f864b228214442fd8104806700142f68e850c95009e091800f052a097a00cc005004e163487880190246113c82d825e8033009c2c680f5000a422420692b3082600cc00c802305de430200cc03301ea00140139089082610343028603001e00bc03f8019212e013c3df851c806703d4002802721121034301800100e6102484b8018804f01fc10a916706cd004635f8032801f003c0088366801f009c007800501420114028813b1322181c74280c70e6a237418892ae808b009c0078005014232144c885ed20623a1439a897b000608241de8e5d0c9609aa013c00f000a02844a08051002232140844011800a028400790310e6a25ec2f68e85004605bc104400f800a028403a825f024500160268329009a003c033804501f6009c107800500a60a0c008860308460d9a008c163063a1cc407a815d0592180c1cf829d021e0044052405380ce03ec0228005005e0134344802702c6003c00080f50c06032419c80dd00a62f34211840b029d00160268067008a083c07d8689000a443400b8317008a0134107910d02c6427c2d785ad178a053407080bb06b60152022c04d041e019c032817f008a42dc22b40658e6240c403280678e6202d4818836680c7130c16f400f801e02d41bb400f80c61cc4007903100cb32144c8400f80c600bc140800e80c71f1c026400f805e01d4026816300c60004398809b00e21a245ce80c906720a0c14e800f0489018e01180fb00c601c48554063804601343e3802f178a000439890310d1a077c090921306c900f6011803c80bf008c38d40538506014a026c04d06cd014e1268940809b1cc42f690310b5a16bc029823b0176017c026810300a6017c39890310b5a16bc2f6823b01760354065873121d2002c3ee84dc80bf040c2f6873101ea40c420683cd014a0db402980cb212e1a843d4801880a71cc407a9031016a16bc2d685ed00c6042c1d581070176017c206802f079a014c0288aff00e208aa02fc05f00c5003e00790e880c71cc407a903100ea16bc3ef8083079a12ca02fc731206216b42d785ed075602ec083810b00ea02d4874800b0eba209c26e8422809b08048744049822a1322011c04b0045010e04592af11ba047492b808d23e202da01fc11d13220b04957403d8096038a019c04b2155006e2fe801b1cbe218472a401b8bfa2c9c17688610065003600d800d0006001e0f08f35000e3b942e28e5100ea070479b85fd1a8e17643f587710f9a00a2003c007004200d60f080b50ab9) (ReplayFast.packedGroup 4 0x78407a800b001a000c03a800100460014209802f0b1e10d43c58133050d001607a800b000601d40008833001a181400283b5000e047c191805e800f000407a851317410006002800d00121c54001800d210a003c003800101ea000c842840d001600340048367079601d400282830c4a0f048e6807d0a7e083c88a80e9127648f4182803901fe0cf41438527048e17f400881c31a5e3b3474d85c50025004601c859d1b2a00ec7128e7321d63ffc7378e7b00d6182c05880d0801f000c000908500fa03d4206800b001a00241b383cb00ea00141418625041e445419e91cd0a7e1f2c1a880e9127600e4143923d0a4e091c1f185fd07322b6471c88051d010006004800d0002000c07a801901f500260018075001a002c00780090c69003e001800d001e12c401a80fa801f003c0048002801f0854001800d001e01d42ce800b000a0a1c12c830103ae010a007c005015d000e001800f004603d401583668007003400780050aba0cf400183ef034239f40d980472509003e19e800d001e32144c1801d06cd000e007800d002e00440018215002a1fe2001c0050006003c05f4017801a008c001800f000a0cf43108001041e130c8c782de8007003400d800d007a024c19e8003011202040938028802b4694642400f8042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28248 : (runProg 6 (evenMask 217) (s28248,get4 s28248 0) p28248).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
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
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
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
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h40 h70 h74 h76 h82 h84 h86 h88 h100 h104 h106 h112 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28248 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3864,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 Z1159 88),(R (R Z5382 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 Z1940 40),(R Z6526 u118 118),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u40 Z2871 40),(R Z7144 u74 74),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4772 u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1337 u74 74),(R Z5659 u112 112),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2150,(R (R Z6746 u74 74) u118 118),Z2150,Z2150⟩,⟨Z3097,(R (R Z7263 u82 82) u118 118),Z3097,Z3097⟩⟩,⟨⟨Z618,(R (R Z5066 u84 84) u106 106),Z618,Z618⟩,⟨Z1500,Z5982,Z1500,Z1500⟩,⟨Z2359,(R Z6872 u118 118),Z2359,Z2359⟩,⟨(R u127 Z3251 127),Z7583,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5243 u84 84) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z6196 u82 82),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2597 49),(R (R Z7032 u70 70) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3542,Z7720,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4142,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1235,(R (R (R Z5401 u22 22) u86 86) u106 106),Z1235,Z1235⟩,⟨(R Z2027 u104 104),Z6580,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2955 113),(R Z7176 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z349,(R (R (R Z4795 u22 22) u86 86) u112 112),Z349,Z349⟩,⟨Z1383,(R Z5792 u112 112),Z1383,Z1383⟩,⟨Z2229,Z6764,Z2229,Z2229⟩,⟨Z3117,Z7321,Z3117,Z3117⟩⟩,⟨⟨Z682,Z5102,Z682,Z682⟩,⟨Z1530,(R Z6038 u70 70),Z1530,Z1530⟩,⟨(R (R Z2400 u106 106) u112 112),(R (R Z6901 u70 70) u82 82),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u63 Z3270 63),Z7638,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z923,(R (R Z5293 u84 84) u106 106),Z923,Z923⟩,⟨(R u40 (R u36 Z1823 36) 40),Z6254,(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R u36 Z2661 36),(R (R Z7052 u74 74) u82 82),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3614,Z7755,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4278 u22 22) u86 86),Z88,Z88⟩,⟨Z1285,Z5452,Z1285,Z1285⟩,⟨(R u40 Z2045 40),Z6676,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z3004,(R Z7216 u82 82),Z3004,Z3004⟩⟩,⟨⟨(R Z455 u74 74),(R Z4869 u106 106),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1412,Z5825,Z1412,Z1412⟩,⟨Z2254,Z6807,Z2254,Z2254⟩,⟨(R u127 Z3163 127),Z7350,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z5177 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6092 u70 70),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2518 49),(R Z6977 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3324,Z7659,Z3324,Z3324⟩⟩,⟨⟨Z969,(R (R Z5328 u22 22) u86 86),Z969,Z969⟩,⟨Z1871,Z6340,Z1871,Z1871⟩,⟨(R u49 Z2705 49),(R Z7098 u74 74),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3706,(R Z7789 u118 118),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4593 u106 106),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1301,(R Z5566 u106 106),Z1301,Z1301⟩,⟨(R Z2133 u106 106),(R Z6719 u70 70),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3051 127),(R Z7237 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4886 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1465,(R Z5852 u106 106),Z1465,Z1465⟩,⟨Z2340,Z6835,Z2340,Z2340⟩,⟨Z3210,Z7422,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5202 u22 22) u84 84) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1655,(R Z6150 u74 74),Z1655,Z1655⟩,⟨(R u113 Z2538 113),(R Z6997 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3456,Z7688,Z3456,Z3456⟩⟩,⟨⟨(R Z1048 u22 22),(R (R Z5350 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1923,Z6450,Z1923,Z1923⟩,⟨Z2806,(R Z7118 u74 74),Z2806,Z2806⟩,⟨Z3774,Z7845,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1174,(R (R Z5387 u22 22) u86 86),Z1174,Z1174⟩,⟨Z1944,Z6538,Z1944,Z1944⟩,⟨Z2912,(R Z7159 u74 74),Z2912,Z2912⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z4777 u84 84) u106 106),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1341,Z5707,Z1341,Z1341⟩,⟨Z2154,(R Z6751 u82 82),Z2154,Z2154⟩,⟨Z3105,(R Z7282 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5077 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1506,Z5992,Z1506,Z1506⟩,⟨Z2363,Z6878,Z2363,Z2363⟩,⟨(R u127 Z3255 127),Z7596,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5259 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1785,(R Z6214 u82 82),Z1785,Z1785⟩,⟨(R u113 Z2621 113),(R (R Z7036 u70 70) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3572,Z7726,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4190 u22 22) u84 84) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1247,(R (R Z5407 u22 22) u86 86),Z1247,Z1247⟩,⟨(R u40 Z2033 40),(R Z6596 u118 118),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2977,(R Z7184 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u88 Z396 88),Z4815,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1392,(R Z5799 u106 106),Z1392,Z1392⟩,⟨Z2237,Z6773,Z2237,Z2237⟩,⟨Z3121,Z7334,Z3121,Z3121⟩⟩,⟨⟨Z690,(R Z5123 u112 112),Z690,Z690⟩,⟨Z1538,(R Z6058 u70 70),Z1538,Z1538⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3274 63),Z7642,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z934,(R Z5301 u84 84),Z934,Z934⟩,⟨(R u36 Z1827 36),Z6270,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u36 Z2667 36),(R Z7062 u74 74),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3619,Z7760,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4294 u22 22) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1289,(R Z5514 u106 106),Z1289,Z1289⟩,⟨(R u40 (R u36 Z2049 36) 40),(R Z6684 u118 118),(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨Z3013,(R Z7224 u82 82),Z3013,Z3013⟩⟩,⟨⟨(R Z481 u12 12),Z4874,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1424,(R Z5833 u112 112),Z1424,Z1424⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z6821,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨Z3175,Z7357,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z741 15),(R Z5187 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6102 u74 74) u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2525 113),(R Z6981 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3372,Z7666,Z3372,Z3372⟩⟩,⟨⟨Z978,(R (R (R Z5333 u22 22) u86 86) u106 106),Z978,Z978⟩,⟨Z1897,Z6406,Z1897,Z1897⟩,⟨(R u113 Z2738 113),(R (R Z7105 u74 74) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3735,(R Z7810 u118 118),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z194,Z4612,Z194,Z194⟩,⟨Z1305,(R Z5581 u112 112),Z1305,Z1305⟩,⟨Z2138,(R Z6728 u70 70),Z2138,Z2138⟩,⟨(R u127 Z3062 127),(R Z7245 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z600 76),Z4892,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1480,(R Z5869 u112 112),Z1480,Z1480⟩,⟨Z2345,Z6839,Z2345,Z2345⟩,⟨Z3219,Z7431,Z3219,Z3219⟩⟩,⟨⟨Z758,(R (R (R Z5206 u22 22) u84 84) u86 86),Z758,Z758⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6162 u74 74) u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2545 49),(R Z7004 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3489,Z7694,Z3489,Z3489⟩⟩,⟨⟨(R Z1070 u86 86),(R (R (R Z5356 u22 22) u86 86) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 Z1927 40),Z6460,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u127 Z2834 127),(R Z7123 u74 74),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1218 88),(R (R (R Z5393 u22 22) u86 86) u112 112),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R Z1975 u70 70) u118 118),Z6550,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u49 Z2930 49),(R Z7164 u74 74),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4783 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1364,(R Z5732 u106 106),Z1364,Z1364⟩,⟨Z2191,(R Z6755 u82 82),Z2191,Z2191⟩,⟨Z3109,(R (R Z7290 u82 82) u118 118),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5083 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1513,Z6012,Z1513,Z1513⟩,⟨Z2382,(R Z6883 u118 118),Z2382,Z2382⟩,⟨(R u127 Z3259 127),Z7626,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z878,(R Z5266 u84 84),Z878,Z878⟩,⟨(R Z1813 u100 100),(R (R Z6226 u82 82) u118 118),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2632 113),(R (R Z7041 u74 74) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3579,Z7731,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4254 u22 22) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1260,(R (R (R Z5412 u22 22) u86 86) u112 112),Z1260,Z1260⟩,⟨(R u40 (R u36 Z2037 36) 40),Z6616,(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨Z2988,(R Z7189 u82 82),Z2988,Z2988⟩⟩,⟨⟨(R u1 Z415 1),Z4820,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1396,(R Z5813 u112 112),Z1396,Z1396⟩,⟨Z2242,(R Z6777 u118 118),Z2242,Z2242⟩,⟨(R u63 Z3127 63),Z7340,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z707,(R Z5161 u112 112),Z707,Z707⟩,⟨(R Z1547 u86 86),(R Z6070 u70 70),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6929 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3295 127),Z7648,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z939,(R (R Z5313 u22 22) u86 86),Z939,Z939⟩,⟨(R u40 (R u36 Z1831 36) 40),Z6282,(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R Z2694 u100 100),(R Z7069 u74 74),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3637,(R Z7764 u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4308 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1293,Z5533,Z1293,Z1293⟩,⟨Z2095,(R Z6696 u118 118),Z2095,Z2095⟩,⟨(R Z3017 u106 106),(R Z7228 u82 82),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u15 Z525 15),Z4878,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u76 Z1432 76),(R (R Z5839 u106 106) u112 112),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2326,Z6826,Z2326,Z2326⟩,⟨Z3194,Z7383,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5193 u22 22) u84 84) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1628 u24 24),(R Z6120 u74 74),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2529 113),(R Z6986 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3378,Z7678,Z3378,Z3378⟩⟩,⟨⟨Z985,(R (R Z5338 u22 22) u86 86),Z985,Z985⟩,⟨Z1906,Z6416,Z1906,Z1906⟩,⟨(R u113 Z2745 113),(R Z7109 u74 74),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3758,Z7834,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4757,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1310,Z5606,Z1310,Z1310⟩,⟨Z2142,(R Z6733 u74 74),Z2142,Z2142⟩,⟨Z3080,(R Z7249 u82 82),Z3080,Z3080⟩⟩,⟨⟨(R u76 Z610 76),(R Z4899 u112 112),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1490,Z5938,Z1490,Z1490⟩,⟨Z2350,Z6851,Z2350,Z2350⟩,⟨(R Z3227 u118 118),Z7480,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z766 15),(R Z5226 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6174 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2549 49),(R Z7012 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3496,Z7700,Z3496,Z3496⟩⟩,⟨⟨Z1075,(R (R Z5364 u22 22) u86 86),Z1075,Z1075⟩,⟨Z1931,Z6484,Z1931,Z1931⟩,⟨(R u127 Z2846 127),(R Z7127 u74 74),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3986 u22 22) u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R (R Z5397 u22 22) u86 86) u106 106),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2015,(R Z6562 u118 118),Z2015,Z2015⟩,⟨(R u113 Z2946 113),(R Z7171 u74 74),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4788 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1375,Z5741,Z1375,Z1375⟩,⟨Z2218,(R Z6760 u82 82),Z2218,Z2218⟩,⟨Z3113,Z7296,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5087 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1525 u22 22),Z6028,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R (R Z2395 u106 106) u112 112),(R (R Z6891 u70 70) u74 74),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u63 Z3265 63),Z7633,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z888,(R Z5283 u84 84),Z888,Z888⟩,⟨(R u40 (R u36 Z1819 36) 40),Z6234,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R u113 Z2636 113),(R (R Z7047 u74 74) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3593,(R Z7739 u118 118),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4262 u22 22) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1273,(R (R Z5417 u22 22) u86 86),Z1273,Z1273⟩,⟨(R u40 (R u36 Z2041 36) 40),Z6660,(R u40 (R u36 Z2041 36) 40),(R u40 (R u36 Z2041 36) 40)⟩,⟨Z2992,(R Z7193 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z447 65),Z4851,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1403,(R (R Z5819 u106 106) u112 112),Z1403,Z1403⟩,⟨(R u36 Z2247 36),Z6787,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u127 Z3152 127),Z7344,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z720 u74 74),Z5169,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R Z1551 u86 86),(R Z6084 u70 70),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2510 49),(R Z6971 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3318,Z7655,Z3318,Z3318⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5318 u22 22) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 (R u36 Z1835 36) 40),Z6310,(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z7081 u74 74),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3665,(R Z7768 u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4510,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1297,(R Z5555 u112 112),Z1297,Z1297⟩,⟨Z2108,(R Z6710 u118 118),Z2108,Z2108⟩,⟨(R u63 Z3037 63),(R Z7233 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4882,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1442 u84 84),(R Z5846 u106 106),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2330,Z6830,Z2330,Z2330⟩,⟨Z3199,Z7391,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5197 u22 22) u84 84) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u88 Z1643 88),(R Z6130 u74 74),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2533 113),(R Z6991 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3417,Z7682,Z3417,Z3417⟩⟩,⟨⟨Z1037,(R (R Z5343 u22 22) u86 86),Z1037,Z1037⟩,⟨Z1918,Z6440,Z1918,Z1918⟩,⟨(R Z2776 u22 22),(R Z7114 u74 74),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3763,(R Z7840 u118 118),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4764 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1321,(R Z5636 u106 106),Z1321,Z1321⟩,⟨Z2146,(R Z6740 u74 74),Z2146,Z2146⟩,⟨Z3093,(R (R Z7255 u82 82) u118 118),Z3093,Z3093⟩⟩,⟨⟨(R u76 (R Z614 u74 74) 76),(R (R (R Z5057 u22 22) u84 84) u86 86),(R u76 (R Z614 u74 74) 76),(R u76 (R Z614 u74 74) 76)⟩,⟨Z1495,(R Z5964 u82 82),Z1495,Z1495⟩,⟨Z2354,Z6857,Z2354,Z2354⟩,⟨(R u63 Z3247 63),Z7575,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z786 79),(R Z5232 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1737,(R Z6188 u82 82),Z1737,Z1737⟩,⟨(R u113 Z2570 113),(R Z7027 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3524,(R Z7710 u118 118),Z3524,Z3524⟩⟩,⟨⟨(R Z1153 u24 24),(R (R Z5368 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z1936 40),Z6514,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u127 Z2852 127),(R Z7134 u74 74),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1161 88),(R (R (R Z5383 u22 22) u86 86) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1941,Z6530,Z1941,Z1941⟩,⟨(R u88 Z2892 88),(R Z7149 u74 74),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4773 u84 84),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R Z1338 u74 74) u82 82),Z5661,(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨Z2151,(R Z6747 u74 74),Z2151,Z2151⟩,⟨Z3099,(R Z7264 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5074 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1501,Z5986,Z1501,Z1501⟩,⟨Z2360,Z6873,Z2360,Z2360⟩,⟨(R u127 Z3252 127),Z7584,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5245 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1763 u106 106),(R Z6200 u82 82),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2598 49),(R Z7033 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3543,Z7722,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4146,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1236,(R (R (R Z5402 u22 22) u86 86) u106 106),Z1236,Z1236⟩,⟨(R Z2028 u104 104),Z6584,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2956 113),(R Z7177 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z353,(R (R Z4796 u22 22) u86 86),Z353,Z353⟩,⟨Z1388,Z5793,Z1388,Z1388⟩,⟨Z2230,Z6767,Z2230,Z2230⟩,⟨Z3118,Z7331,Z3118,Z3118⟩⟩,⟨⟨Z683,Z5116,Z683,Z683⟩,⟨Z1532,(R Z6042 u70 70),Z1532,Z1532⟩,⟨Z2401,(R (R Z6905 u70 70) u82 82),Z2401,Z2401⟩,⟨(R u63 Z3271 63),Z7639,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z924,(R (R (R Z5294 u84 84) u106 106) u112 112),Z924,Z924⟩,⟨(R u40 (R u36 Z1824 36) 40),Z6256,(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R u36 Z2664 36),(R Z7056 u74 74),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3615,Z7756,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4282 u22 22) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1286,Z5509,Z1286,Z1286⟩,⟨(R u40 Z2046 40),Z6678,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z3006,(R Z7217 u82 82),Z3006,Z3006⟩⟩,⟨⟨Z477,Z4871,Z477,Z477⟩,⟨(R Z1420 u12 12),Z5826,(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R u36 Z2256 36),Z6817,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u127 Z3164 127),(R Z7351 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z727 15),Z5180,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6094 u70 70) u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2521 49),(R Z6978 u70 70),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3325,Z7661,Z3325,Z3325⟩⟩,⟨⟨Z972,(R (R Z5329 u22 22) u86 86),Z972,Z972⟩,⟨Z1886,(R Z6342 u118 118),Z1886,Z1886⟩,⟨(R u49 Z2706 49),(R Z7101 u74 74),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3718,(R Z7794 u118 118),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4594 u106 106),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1302,(R (R Z5568 u106 106) u112 112),Z1302,Z1302⟩,⟨(R Z2134 u106 106),(R Z6720 u70 70),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3056 127),(R Z7239 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4887 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1470,(R Z5857 u112 112),Z1470,Z1470⟩,⟨Z2341,Z6836,Z2341,Z2341⟩,⟨Z3213,Z7423,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5203 u22 22) u84 84) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6152 u74 74),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2540 113),(R Z6998 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3458,Z7689,Z3458,Z3458⟩⟩,⟨⟨Z1063,(R (R Z5351 u22 22) u86 86),Z1063,Z1063⟩,⟨Z1924,Z6452,Z1924,Z1924⟩,⟨(R u63 Z2815 63),(R Z7119 u74 74),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3794,(R Z7846 u118 118),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1181,(R (R Z5388 u22 22) u86 86),Z1181,Z1181⟩,⟨Z1955,Z6540,Z1955,Z1955⟩,⟨(R u49 Z2920 49),(R Z7160 u74 74),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z300,(R (R Z4780 u84 84) u112 112),Z300,Z300⟩,⟨Z1343,Z5723,Z1343,Z1343⟩,⟨Z2155,(R Z6752 u82 82),Z2155,Z2155⟩,⟨Z3106,(R Z7284 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5079 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1507,Z5996,Z1507,Z1507⟩,⟨Z2364,Z6880,Z2364,Z2364⟩,⟨(R u127 Z3256 127),Z7604,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5260 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1808,(R Z6216 u82 82),Z1808,Z1808⟩,⟨(R u113 Z2622 113),(R (R Z7037 u74 74) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3574,Z7727,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4191 u22 22) u84 84) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1248,(R (R (R Z5408 u22 22) u86 86) u112 112),Z1248,Z1248⟩,⟨(R u40 Z2034 40),Z6600,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2978,(R Z7185 u82 82),Z2978,Z2978⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4817,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1393,(R Z5807 u112 112),Z1393,Z1393⟩,⟨Z2238,Z6774,Z2238,Z2238⟩,⟨Z3122,Z7335,Z3122,Z3122⟩⟩,⟨⟨Z691,(R Z5144 u112 112),Z691,Z691⟩,⟨Z1539,(R Z6062 u70 70),Z1539,Z1539⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6920 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3291 127),Z7643,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z935,(R (R Z5307 u84 84) u112 112),Z935,Z935⟩,⟨(R u36 Z1828 36),Z6274,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2669,(R Z7063 u74 74),Z2669,Z2669⟩,⟨Z3620,(R Z7761 u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4298 u22 22) u86 86) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1290,(R Z5517 u112 112),Z1290,Z1290⟩,⟨(R u40 Z2050 40),Z6686,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R Z3014 u106 106),(R (R Z7225 u82 82) u118 118),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R Z483 u12 12),Z4875,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u76 Z1426 76),(R Z5834 u112 112),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2295,Z6823,Z2295,Z2295⟩,⟨Z3177,Z7359,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z742 79),(R Z5188 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6104 u74 74) u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2526 113),(R Z6982 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3373,Z7673,Z3373,Z3373⟩⟩,⟨⟨Z979,(R (R Z5334 u22 22) u86 86),Z979,Z979⟩,⟨Z1899,Z6408,Z1899,Z1899⟩,⟨(R u113 Z2739 113),(R Z7106 u74 74),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3737,(R Z7815 u118 118),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4634 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1306,(R Z5583 u112 112),Z1306,Z1306⟩,⟨Z2139,(R Z6730 u70 70),Z2139,Z2139⟩,⟨(R u127 Z3063 127),(R (R Z7246 u82 82) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4894 u112 112),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1481,(R Z5870 u112 112),Z1481,Z1481⟩,⟨Z2347,Z6843,Z2347,Z2347⟩,⟨Z3222,Z7441,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6166 u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2546 49),(R Z7005 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3491,(R Z7695 u118 118),Z3491,Z3491⟩⟩,⟨⟨(R Z1071 u86 86),(R (R (R Z5359 u22 22) u86 86) u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 Z1928 40),Z6474,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u127 Z2837 127),(R Z7124 u74 74),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1228 88),(R (R Z5394 u22 22) u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),Z6552,(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u49 Z2932 49),(R Z7166 u74 74),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4785 u22 22) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1366,(R (R Z5734 u106 106) u112 112),Z1366,Z1366⟩,⟨Z2212,(R Z6756 u82 82),Z2212,Z2212⟩,⟨Z3110,(R Z7291 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5084 u22 22) u86 86) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1516,Z6016,Z1516,Z1516⟩,⟨Z2383,(R (R (R Z6884 u70 70) u74 74) u82 82),Z2383,Z2383⟩,⟨(R u127 Z3260 127),Z7629,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z5278 u84 84) u106 106),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1814 u100 100),(R (R Z6228 u82 82) u118 118),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2633 113),(R (R Z7042 u74 74) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3585,(R Z7732 u118 118),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4255 u22 22) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1262,(R (R (R Z5413 u22 22) u86 86) u112 112),Z1262,Z1262⟩,⟨(R u40 Z2038 40),Z6620,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2989,(R Z7190 u82 82),Z2989,Z2989⟩⟩,⟨⟨(R u1 Z426 1),(R Z4822 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1398,Z5814,Z1398,Z1398⟩,⟨Z2243,Z6778,Z2243,Z2243⟩,⟨(R u63 Z3128 63),(R Z7341 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z713,Z5162,Z713,Z713⟩,⟨(R Z1548 u86 86),(R Z6078 u70 70),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u40 Z2465 40),(R (R Z6930 u70 70) u118 118),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u127 Z3297 127),Z7649,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z940,(R (R Z5314 u22 22) u86 86),Z940,Z940⟩,⟨(R u36 Z1832 36),Z6284,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2695 u84 84),(R Z7070 u74 74),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3639,Z7765,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4310 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1294,(R Z5535 u106 106),Z1294,Z1294⟩,⟨Z2096,Z6700,Z2096,Z2096⟩,⟨Z3018,(R Z7229 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z531 15),(R Z4879 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1433,(R Z5842 u106 106),Z1433,Z1433⟩,⟨Z2327,(R Z6827 u118 118),Z2327,Z2327⟩,⟨Z3195,Z7385,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5194 u22 22) u84 84) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1629,(R Z6124 u74 74),Z1629,Z1629⟩,⟨(R u113 Z2530 113),(R Z6987 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,Z7679,Z3380,Z3380⟩⟩,⟨⟨Z986,(R (R Z5339 u22 22) u86 86),Z986,Z986⟩,⟨Z1907,Z6430,Z1907,Z1907⟩,⟨Z2767,(R Z7110 u74 74),Z2767,Z2767⟩,⟨Z3759,Z7836,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4759,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1311,(R Z5618 u106 106),Z1311,Z1311⟩,⟨Z2143,(R Z6735 u74 74),Z2143,Z2143⟩,⟨Z3086,(R Z7251 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u76 Z611 76),(R Z4900 u112 112),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1491,(R Z5956 u70 70),Z1491,Z1491⟩,⟨Z2351,Z6853,Z2351,Z2351⟩,⟨(R Z3228 u118 118),Z7487,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5228 u84 84) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1712,(R Z6176 u82 82),Z1712,Z1712⟩,⟨(R u49 Z2550 49),(R Z7013 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3498,Z7702,Z3498,Z3498⟩⟩,⟨⟨Z1129,(R (R Z5365 u22 22) u86 86),Z1129,Z1129⟩,⟨Z1932,Z6492,Z1932,Z1932⟩,⟨(R u127 Z2847 127),(R Z7131 u74 74),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4018,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R (R Z5398 u22 22) u86 86) u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2016,(R Z6564 u118 118),Z2016,Z2016⟩,⟨(R u113 Z2947 113),(R (R Z7172 u74 74) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4790 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1376,(R Z5747 u112 112),Z1376,Z1376⟩,⟨Z2219,(R Z6761 u82 82),Z2219,Z2219⟩,⟨Z3114,Z7297,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z660 79),Z5088,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1526 u22 22),(R (R Z6030 u70 70) u74 74),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R (R Z2396 u106 106) u112 112),(R (R Z6896 u70 70) u74 74),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u63 Z3266 63),Z7634,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z889 u22 22),(R Z5284 u84 84),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u36 Z1820 36),Z6242,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2645,(R (R Z7048 u74 74) u82 82),Z2645,Z2645⟩,⟨Z3596,Z7744,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4263 u22 22) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1274,Z5419,Z1274,Z1274⟩,⟨(R u40 (R u36 Z2042 36) 40),Z6664,(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨Z2995,(R Z7199 u82 82),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z449 65),(R Z4852 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1405,(R Z5820 u106 106),Z1405,Z1405⟩,⟨Z2248,Z6790,Z2248,Z2248⟩,⟨(R u127 Z3153 127),Z7347,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z721 u70 70),(R Z5173 u106 106),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R Z1552 u86 86),(R Z6086 u70 70),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u49 Z2511 49),(R Z6972 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,Z7656,Z3320,Z3320⟩⟩,⟨⟨(R Z965 u84 84),(R (R (R Z5320 u22 22) u86 86) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 (R u36 Z1836 36) 40),Z6312,(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z7095 u74 74),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3668,Z7784,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z139,Z4518,Z139,Z139⟩,⟨Z1298,(R Z5559 u106 106),Z1298,Z1298⟩,⟨Z2109,(R (R Z6713 u70 70) u74 74),Z2109,Z2109⟩,⟨(R u127 Z3045 127),(R Z7234 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4883 u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1447,(R (R Z5847 u106 106) u112 112),Z1447,Z1447⟩,⟨Z2331,Z6831,Z2331,Z2331⟩,⟨Z3200,Z7392,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5199 u22 22) u84 84) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u88 Z1646 88),(R Z6132 u74 74),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2534 113),(R Z6992 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3418,(R Z7685 u118 118),Z3418,Z3418⟩⟩,⟨⟨Z1038,(R (R Z5344 u22 22) u86 86),Z1038,Z1038⟩,⟨Z1919,Z6445,Z1919,Z1919⟩,⟨(R Z2777 u22 22),(R Z7115 u74 74),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3764,Z7841,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z4768 u22 22) u84 84) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1327,(R Z5637 u106 106),Z1327,Z1327⟩,⟨Z2147,(R Z6742 u74 74),Z2147,Z2147⟩,⟨Z3094,(R Z7256 u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),(R Z5059 u84 84),(R u76 (R Z615 u74 74) 76),(R u76 (R Z615 u74 74) 76)⟩,⟨Z1496,Z5966,Z1496,Z1496⟩,⟨Z2355,Z6862,Z2355,Z2355⟩,⟨(R u127 Z3248 127),(R Z7576 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z5236 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1757,(R Z6190 u82 82),Z1757,Z1757⟩,⟨(R u113 Z2575 113),(R Z7028 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3525,Z7711,Z3525,Z3525⟩⟩,⟨⟨(R Z1154 u24 24),(R (R (R Z5369 u22 22) u86 86) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z1937 40),Z6516,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2855,(R Z7136 u74 74),Z2855,Z2855⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1162 88),(R (R Z5385 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1942,Z6532,Z1942,Z1942⟩,⟨(R u88 Z2903 88),(R Z7151 u74 74),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4775 u84 84),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R (R Z1339 u74 74) u82 82),(R Z5692 u106 106),(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨Z2152,(R Z6748 u82 82),Z2152,Z2152⟩,⟨Z3100,(R Z7278 u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5075 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1503,Z5988,Z1503,Z1503⟩,⟨Z2361,Z6875,Z2361,Z2361⟩,⟨(R u127 Z3253 127),Z7585,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5247 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1765,(R Z6204 u82 82),Z1765,Z1765⟩,⟨(R u49 Z2608 49),(R (R Z7034 u70 70) u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3553,Z7723,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4154,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1241,(R (R (R Z5404 u22 22) u86 86) u112 112),Z1241,Z1241⟩,⟨(R u40 (R u36 Z2031 36) 40),Z6588,(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,⟨(R u113 Z2958 113),(R Z7178 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4797 u22 22) u86 86),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1389,Z5794,Z1389,Z1389⟩,⟨Z2235,Z6768,Z2235,Z2235⟩,⟨Z3119,Z7332,Z3119,Z3119⟩⟩,⟨⟨Z688,Z5118,Z688,Z688⟩,⟨Z1533,(R Z6050 u70 70),Z1533,Z1533⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6907 u70 70) u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3272 63),Z7640,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z925,(R (R Z5296 u84 84) u106 106),Z925,Z925⟩,⟨(R u40 (R u36 Z1825 36) 40),Z6258,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨Z2665,(R Z7057 u74 74),Z2665,Z2665⟩,⟨Z3616,Z7758,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4286 u22 22) u86 86) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1287,Z5510,Z1287,Z1287⟩,⟨(R u40 (R u36 Z2047 36) 40),Z6680,(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨Z3009,(R Z7218 u82 82),Z3009,Z3009⟩⟩,⟨⟨Z478,(R Z4872 u112 112),Z478,Z478⟩,⟨Z1421,(R Z5828 u112 112),Z1421,Z1421⟩,⟨(R u36 Z2259 36),Z6818,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u127 Z3165 127),Z7352,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z5183 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6096 u70 70) u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2522 49),(R Z6979 u70 70),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3326,Z7662,Z3326,Z3326⟩⟩,⟨⟨Z973,(R (R Z5331 u22 22) u86 86),Z973,Z973⟩,⟨Z1894,Z6346,Z1894,Z1894⟩,⟨(R u49 Z2707 49),(R Z7102 u74 74),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3719,Z7795,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4606 u112 112),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1303,(R Z5571 u106 106),Z1303,Z1303⟩,⟨Z2135,(R Z6725 u70 70),Z2135,Z2135⟩,⟨(R u127 Z3057 127),(R Z7243 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4888 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1478,Z5860,Z1478,Z1478⟩,⟨Z2343,(R Z6837 u118 118),Z2343,Z2343⟩,⟨Z3215,Z7424,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R (R Z5204 u22 22) u84 84) u86 86) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6156 u74 74),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2541,(R (R Z6999 u70 70) u118 118),Z2541,Z2541⟩,⟨Z3465,Z7691,Z3465,Z3465⟩⟩,⟨⟨Z1064,(R (R Z5352 u22 22) u86 86),Z1064,Z1064⟩,⟨(R u40 Z1925 40),Z6454,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u63 Z2824 63),(R Z7120 u74 74),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3810,Z7847,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1216 88),(R (R Z5389 u22 22) u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),Z6546,(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u49 Z2921 49),(R Z7162 u74 74),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4781 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1355,(R Z5728 u112 112),Z1355,Z1355⟩,⟨Z2156,(R Z6753 u82 82),Z2156,Z2156⟩,⟨Z3107,(R Z7286 u82 82),Z3107,Z3107⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5081 u22 22) u86 86) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1510,Z6000,Z1510,Z1510⟩,⟨Z2366,(R Z6881 u118 118),Z2366,Z2366⟩,⟨(R u127 Z3257 127),Z7611,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5261 u84 84) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1809,(R Z6220 u82 82),Z1809,Z1809⟩,⟨(R u113 Z2623 113),(R (R Z7038 u74 74) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3575,Z7729,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4226 u84 84) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1256,(R (R Z5410 u22 22) u86 86),Z1256,Z1256⟩,⟨(R u40 (R u36 Z2035 36) 40),Z6610,(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨Z2981,(R (R Z7186 u82 82) u118 118),Z2981,Z2981⟩⟩,⟨⟨Z406,Z4818,Z406,Z406⟩,⟨Z1394,Z5808,Z1394,Z1394⟩,⟨Z2240,Z6775,Z2240,Z2240⟩,⟨Z3123,Z7338,Z3123,Z3123⟩⟩,⟨⟨Z694,(R Z5158 u106 106),Z694,Z694⟩,⟨Z1542,(R Z6064 u70 70),Z1542,Z1542⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6921 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3292 127),Z7646,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z936,(R (R Z5308 u84 84) u112 112),Z936,Z936⟩,⟨(R u40 (R u36 Z1829 36) 40),Z6278,(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨Z2678,(R Z7065 u74 74),Z2678,Z2678⟩,⟨Z3632,Z7762,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4302 u22 22) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1291,(R Z5525 u106 106),Z1291,Z1291⟩,⟨Z2083,Z6688,Z2083,Z2083⟩,⟨(R Z3015 u106 106),(R Z7226 u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z484,(R Z4876 u106 106),Z484,Z484⟩,⟨Z1427,Z5835,Z1427,Z1427⟩,⟨Z2318,Z6824,Z2318,Z2318⟩,⟨Z3182,(R Z7360 u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z743 79),(R Z5189 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6106 u74 74),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2527 113),(R Z6983 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3375,Z7674,Z3375,Z3375⟩⟩,⟨⟨Z980,(R (R (R Z5336 u22 22) u86 86) u112 112),Z980,Z980⟩,⟨Z1900,Z6410,Z1900,Z1900⟩,⟨(R u113 Z2743 113),(R Z7107 u74 74),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3739,Z7816,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4636 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1307,Z5599,Z1307,Z1307⟩,⟨Z2140,(R (R Z6731 u74 74) u82 82),Z2140,Z2140⟩,⟨Z3068,(R Z7247 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u76 Z608 76),Z4897,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1482,(R Z5871 u112 112),Z1482,Z1482⟩,⟨Z2348,Z6845,Z2348,Z2348⟩,⟨(R Z3224 u118 118),Z7456,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z761 15),(R Z5223 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6168 u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2547 49),(R Z7006 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3493,Z7696,Z3493,Z3493⟩⟩,⟨⟨(R Z1072 u86 86),(R (R Z5361 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1929,Z6476,Z1929,Z1929⟩,⟨(R u127 Z2840 127),(R Z7125 u74 74),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5395 u22 22) u86 86),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z1977,Z6556,Z1977,Z1977⟩,⟨(R u113 Z2940 113),(R Z7169 u74 74),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4786 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1369,(R Z5736 u106 106),Z1369,Z1369⟩,⟨Z2214,(R Z6758 u82 82),Z2214,Z2214⟩,⟨Z3111,(R (R Z7292 u82 82) u118 118),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5085 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1519,Z6020,Z1519,Z1519⟩,⟨Z2384,(R (R Z6889 u70 70) u74 74),Z2384,Z2384⟩,⟨(R u127 Z3261 127),Z7631,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z886 u22 22),(R (R Z5281 u84 84) u112 112),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R Z1815 u100 100),(R Z6230 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2634 113),(R (R Z7043 u74 74) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3589,Z7736,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4258 u22 22) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1264,(R (R (R Z5414 u22 22) u86 86) u112 112),Z1264,Z1264⟩,⟨(R u40 Z2039 40),(R Z6624 u118 118),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2990,(R Z7191 u82 82),Z2990,Z2990⟩⟩,⟨⟨Z429,Z4823,Z429,Z429⟩,⟨Z1399,(R Z5817 u106 106),Z1399,Z1399⟩,⟨(R u36 Z2244 36),Z6781,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u63 Z3140 63),Z7342,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z5166,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨Z1549,(R Z6080 u70 70),Z1549,Z1549⟩,⟨(R u40 Z2469 40),(R Z6934 u70 70),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨(R u127 Z3299 127),(R Z7650 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z941,(R (R Z5315 u22 22) u86 86),Z941,Z941⟩,⟨(R u36 Z1833 36),(R Z6286 u118 118),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z7071 u74 74),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3641,(R Z7766 u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4454 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1295,(R Z5538 u112 112),Z1295,Z1295⟩,⟨Z2099,(R Z6704 u118 118),Z2099,Z2099⟩,⟨(R u63 Z3024 63),(R Z7230 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4880,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1436 76),(R (R Z5843 u106 106) u112 112),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2328,Z6828,Z2328,Z2328⟩,⟨Z3196,Z7387,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5195 u22 22) u84 84) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1630 u24 24),(R Z6126 u74 74),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2531 113),(R Z6989 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3405,(R Z7680 u118 118),Z3405,Z3405⟩⟩,⟨⟨Z990,(R (R Z5340 u22 22) u86 86),Z990,Z990⟩,⟨Z1911,Z6432,Z1911,Z1911⟩,⟨Z2774,(R Z7112 u74 74),Z2774,Z2774⟩,⟨Z3760,Z7837,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4761 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1315,Z5623,Z1315,Z1315⟩,⟨Z2144,(R Z6736 u74 74),Z2144,Z2144⟩,⟨Z3089,(R Z7252 u82 82),Z3089,Z3089⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4901,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1492,(R Z5960 u74 74),Z1492,Z1492⟩,⟨Z2352,(R Z6854 u118 118),Z2352,Z2352⟩,⟨(R Z3229 u118 118),Z7567,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z768 15),(R Z5229 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u36 Z1723 36),(R Z6184 u82 82),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u49 Z2551 49),(R (R Z7014 u70 70) u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3510,(R Z7703 u118 118),Z3510,Z3510⟩⟩,⟨⟨Z1141,(R (R (R Z5366 u22 22) u86 86) u106 106),Z1141,Z1141⟩,⟨Z1934,Z6494,Z1934,Z1934⟩,⟨(R u127 Z2849 127),(R Z7132 u74 74),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4034 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R (R (R Z5399 u22 22) u86 86) u106 106) u112 112),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2024 u104 104),Z6566,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2952 113),(R Z7173 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4791 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1381,(R Z5749 u112 112),Z1381,Z1381⟩,⟨Z2223,(R (R Z6762 u82 82) u118 118),Z2223,Z2223⟩,⟨Z3115,Z7304,Z3115,Z3115⟩⟩,⟨⟨Z669,Z5091,Z669,Z669⟩,⟨Z1527,(R (R Z6034 u70 70) u82 82),Z1527,Z1527⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z6898 u70 70) u74 74),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3267 63),Z7635,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z917,(R (R Z5288 u84 84) u112 112),Z917,Z917⟩,⟨(R u36 Z1821 36),Z6246,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2647,(R (R Z7050 u74 74) u82 82),Z2647,Z2647⟩,⟨Z3602,(R Z7746 u118 118),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4266 u22 22) u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1282,Z5420,Z1282,Z1282⟩,⟨(R u40 (R u36 Z2043 36) 40),Z6672,(R u40 (R u36 Z2043 36) 40),(R u40 (R u36 Z2043 36) 40)⟩,⟨Z2998,(R Z7201 u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z450 65),(R Z4855 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1407,(R Z5821 u106 106),Z1407,Z1407⟩,⟨(R u36 Z2250 36),Z6792,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3154 127),Z7348,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z722 u70 70) u74 74),(R (R Z5174 u106 106) u112 112),(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨Z1553,(R Z6088 u70 70),Z1553,Z1553⟩,⟨(R u49 Z2514 49),(R Z6973 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3321,Z7657,Z3321,Z3321⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5323 u22 22) u86 86) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 (R u36 Z1837 36) 40),Z6330,(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨Z2700,(R Z7096 u74 74),Z2700,Z2700⟩,⟨Z3697,Z7787,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z141,Z4550,Z141,Z141⟩,⟨Z1299,(R Z5562 u112 112),Z1299,Z1299⟩,⟨(R Z2130 u106 106),(R (R Z6714 u70 70) u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3049 127),(R Z7235 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4884 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1452,(R (R Z5848 u106 106) u112 112),Z1452,Z1452⟩,⟨Z2338,Z6833,Z2338,Z2338⟩,⟨Z3201,(R Z7395 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5200 u22 22) u84 84) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u88 Z1647 88),(R Z6136 u74 74),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2536 113),(R Z6993 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3420,Z7686,Z3420,Z3420⟩⟩,⟨⟨(R Z1045 u22 22),(R (R (R Z5345 u22 22) u86 86) u106 106),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1920,Z6447,Z1920,Z1920⟩,⟨(R Z2778 u22 22),(R (R Z7116 u74 74) u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3765,Z7843,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R Z244 u70 70),(R Z4770 u84 84),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R (R Z1335 u74 74) u82 82),(R Z5648 u112 112),(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨Z2148,(R Z6744 u74 74),Z2148,Z2148⟩,⟨Z3095,(R Z7260 u82 82),Z3095,Z3095⟩⟩,⟨⟨(R u76 Z616 76),(R Z5062 u84 84),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1497,Z5968,Z1497,Z1497⟩,⟨Z2357,Z6870,Z2357,Z2357⟩,⟨(R u127 Z3249 127),Z7577,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5238 u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z6192 u82 82),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z7029 u70 70) u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3536,Z7718,Z3536,Z3536⟩⟩,⟨⟨(R u88 Z1156 88),(R (R Z5371 u22 22) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u40 Z1938 40),Z6522,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2859,(R Z7140 u74 74),Z2859,Z2859⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3873,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1171,(R (R (R Z5386 u22 22) u86 86) u112 112),Z1171,Z1171⟩,⟨Z1943,Z6536,Z1943,Z1943⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7158 u74 74),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4776 u84 84),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R Z1340 u74 74) u82 82),(R Z5704 u112 112),(R (R Z1340 u74 74) u82 82),(R (R Z1340 u74 74) u82 82)⟩,⟨Z2153,(R Z6749 u82 82),Z2153,Z2153⟩,⟨Z3101,(R Z7280 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z5076 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1504,Z5990,Z1504,Z1504⟩,⟨Z2362,(R Z6876 u118 118),Z2362,Z2362⟩,⟨(R u127 Z3254 127),Z7587,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5254 u84 84) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1774 36),(R Z6212 u82 82),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 Z2610 49),(R Z7035 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3563,Z7724,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z35,Z4186,Z35,Z35⟩,⟨Z1242,(R (R Z5406 u22 22) u86 86),Z1242,Z1242⟩,⟨(R u40 Z2032 40),Z6592,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2965,(R Z7183 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4798 u22 22) u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1390,(R (R Z5798 u106 106) u112 112),Z1390,Z1390⟩,⟨Z2236,Z6769,Z2236,Z2236⟩,⟨Z3120,Z7333,Z3120,Z3120⟩⟩,⟨⟨Z689,Z5119,Z689,Z689⟩,⟨Z1536,(R Z6054 u70 70),Z1536,Z1536⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6914 u70 70) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3273 63),(R Z7641 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z926,(R (R Z5299 u84 84) u112 112),Z926,Z926⟩,⟨(R u36 Z1826 36),Z6262,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u36 Z2666 36),(R Z7058 u74 74),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3618,Z7759,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4290 u22 22) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1288,Z5512,Z1288,Z1288⟩,⟨(R u40 (R u36 Z2048 36) 40),(R Z6682 u118 118),(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨(R Z3012 u106 106),(R Z7222 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z480 u12 12),Z4873,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u76 Z1423 76),(R Z5832 u112 112),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u76 Z2278 76),Z6819,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3166 127),Z7356,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z737 15),Z5186,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6098 u70 70),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2524 49),(R (R Z6980 u70 70) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3352,Z7664,Z3352,Z3352⟩⟩,⟨⟨Z974,(R (R Z5332 u22 22) u86 86),Z974,Z974⟩,⟨Z1896,Z6404,Z1896,Z1896⟩,⟨(R u49 Z2719 49),(R Z7104 u74 74),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3722,Z7805,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4608 u112 112),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1304,(R Z5573 u112 112),Z1304,Z1304⟩,⟨Z2137,(R Z6727 u70 70),Z2137,Z2137⟩,⟨(R u127 Z3061 127),(R Z7244 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4890 u112 112),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1479,(R Z5865 u112 112),Z1479,Z1479⟩,⟨Z2344,Z6838,Z2344,Z2344⟩,⟨Z3216,Z7429,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5205 u22 22) u84 84) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6160 u74 74),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2542 49),(R Z7000 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3488,Z7692,Z3488,Z3488⟩⟩,⟨⟨Z1069,(R (R Z5354 u22 22) u86 86),Z1069,Z1069⟩,⟨(R u40 Z1926 40),Z6456,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u63 Z2826 63),(R Z7122 u74 74),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3813,(R Z7852 u118 118),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1217 88),(R (R (R Z5390 u22 22) u86 86) u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z6548,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u49 Z2927 49),(R Z7163 u74 74),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4782 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1363,Z5729,Z1363,Z1363⟩,⟨Z2189,(R Z6754 u82 82),Z2189,Z2189⟩,⟨Z3108,(R Z7287 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5082 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1512,Z6008,Z1512,Z1512⟩,⟨Z2367,Z6882,Z2367,Z2367⟩,⟨(R u127 Z3258 127),Z7622,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5264 u84 84) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1812 u100 100),(R Z6222 u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2624 113),(R (R Z7040 u74 74) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3578,(R Z7730 u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4238 u84 84) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1259,(R (R Z5411 u22 22) u86 86),Z1259,Z1259⟩,⟨(R u40 (R u36 Z2036 36) 40),Z6612,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨Z2984,(R Z7187 u82 82),Z2984,Z2984⟩⟩,⟨⟨(R u1 Z414 1),(R Z4819 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1395,(R Z5811 u112 112),Z1395,Z1395⟩,⟨Z2241,Z6776,Z2241,Z2241⟩,⟨Z3124,Z7339,Z3124,Z3124⟩⟩,⟨⟨Z695,Z5160,Z695,Z695⟩,⟨Z1545,(R Z6066 u70 70),Z1545,Z1545⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6922 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3294 127),Z7647,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z937,(R (R Z5309 u84 84) u112 112),Z937,Z937⟩,⟨(R u40 (R u36 Z1830 36) 40),Z6280,(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨Z2684,(R Z7067 u74 74),Z2684,Z2684⟩,⟨Z3635,Z7763,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4306 u22 22) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1292,(R Z5528 u112 112),Z1292,Z1292⟩,⟨Z2084,Z6692,Z2084,Z2084⟩,⟨(R Z3016 u106 106),(R Z7227 u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z512,Z4877,Z512,Z512⟩,⟨(R u76 Z1430 76),Z5836,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2319,Z6825,Z2319,Z2319⟩,⟨Z3188,Z7361,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z744 79),Z5192,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1627 u24 24),(R Z6110 u74 74),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2528 113),(R Z6984 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3376,Z7677,Z3376,Z3376⟩⟩,⟨⟨Z984,(R (R Z5337 u22 22) u86 86),Z984,Z984⟩,⟨Z1901,Z6412,Z1901,Z1901⟩,⟨(R u113 Z2744 113),(R Z7108 u74 74),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3756,Z7833,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4752 u22 22) u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1308,(R Z5601 u106 106),Z1308,Z1308⟩,⟨Z2141,(R Z6732 u74 74),Z2141,Z2141⟩,⟨Z3071,(R Z7248 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z609 76),(R Z4898 u112 112),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1483,(R Z5879 u70 70),Z1483,Z1483⟩,⟨Z2349,Z6850,Z2349,Z2349⟩,⟨(R Z3225 u118 118),Z7476,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z762 15),(R Z5224 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6170 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2548 49),(R Z7011 u70 70),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3495,Z7697,Z3495,Z3495⟩⟩,⟨⟨(R Z1074 u86 86),(R (R Z5362 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1930,Z6482,Z1930,Z1930⟩,⟨(R u127 Z2841 127),(R (R Z7126 u74 74) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z5396 u22 22) u86 86),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u40 Z1978 40),Z6560,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2943 113),(R (R Z7170 u74 74) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4787 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1371,(R Z5737 u106 106),Z1371,Z1371⟩,⟨Z2217,(R Z6759 u82 82),Z2217,Z2217⟩,⟨Z3112,Z7295,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5086 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1522 u22 22),(R Z6024 u118 118),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2394,(R (R Z6890 u70 70) u74 74),Z2394,Z2394⟩,⟨(R u127 Z3263 127),(R Z7632 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z887 u22 22),(R Z5282 u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1817,(R Z6232 u82 82),Z1817,Z1817⟩,⟨(R u113 Z2635 113),(R (R Z7044 u74 74) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3591,Z7738,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4259 u22 22) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1265,(R (R Z5415 u22 22) u86 86),Z1265,Z1265⟩,⟨(R u40 Z2040 40),Z6654,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2991,(R Z7192 u82 82),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z446 65),(R Z4834 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1401,(R Z5818 u106 106),Z1401,Z1401⟩,⟨Z2245,Z6782,Z2245,Z2245⟩,⟨(R u127 Z3151 127),Z7343,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R Z5168 u112 112),(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨(R Z1550 u86 86),(R Z6082 u70 70),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2477,(R Z6970 u70 70),Z2477,Z2477⟩,⟨Z3317,Z7651,Z3317,Z3317⟩⟩,⟨⟨Z961,(R (R Z5316 u22 22) u86 86),Z961,Z961⟩,⟨(R u36 Z1834 36),Z6290,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z7079 u74 74),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3661,Z7767,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4470,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1296,(R Z5552 u106 106),Z1296,Z1296⟩,⟨Z2107,Z6708,Z2107,Z2107⟩,⟨(R u63 Z3025 63),(R Z7232 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4881,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1439 76),(R Z5844 u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2329,Z6829,Z2329,Z2329⟩,⟨Z3197,Z7389,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5196 u22 22) u84 84) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1631 u24 24),(R Z6128 u74 74),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2532 113),(R (R Z6990 u70 70) u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3412,Z7681,Z3412,Z3412⟩⟩,⟨⟨(R Z995 u24 24),(R (R Z5341 u22 22) u86 86),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1912,Z6436,Z1912,Z1912⟩,⟨(R Z2775 u22 22),(R Z7113 u74 74),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3762,Z7839,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4763,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1318,(R Z5628 u112 112),Z1318,Z1318⟩,⟨Z2145,(R Z6737 u74 74),Z2145,Z2145⟩,⟨Z3092,(R Z7254 u82 82),Z3092,Z3092⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z4902,(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨Z1494,(R Z5962 u82 82),Z1494,Z1494⟩,⟨Z2353,Z6855,Z2353,Z2353⟩,⟨(R u63 Z3233 63),Z7573,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5231 u84 84) u112 112),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u36 Z1724 36),(R Z6186 u82 82),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u113 Z2569 113),(R Z7024 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3517,Z7709,Z3517,Z3517⟩⟩,⟨⟨Z1142,(R (R Z5367 u22 22) u86 86),Z1142,Z1142⟩,⟨(R u40 Z1935 40),Z6500,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u127 Z2850 127),(R Z7133 u74 74),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4126 u22 22) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R (R Z5400 u22 22) u86 86) u106 106),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R Z2025 u104 104),Z6568,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2953 113),(R Z7175 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1382,Z5752,Z1382,Z1382⟩,⟨Z2224,(R Z6763 u82 82),Z2224,Z2224⟩,⟨Z3116,Z7320,Z3116,Z3116⟩⟩,⟨⟨Z671,Z5093,Z671,Z671⟩,⟨Z1529,(R (R Z6036 u70 70) u82 82),Z1529,Z1529⟩,⟨(R Z2399 u106 106),(R (R Z6900 u70 70) u74 74),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3268 63),Z7637,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z922,(R Z5289 u84 84),Z922,Z922⟩,⟨(R u36 Z1822 36),Z6250,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u36 Z2655 36),(R (R (R Z7051 u74 74) u82 82) u118 118),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3613,Z7754,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u74 74) u82 82),(R (R Z4270 u22 22) u86 86),(R (R (R Z87 u70 70) u74 74) u82 82),(R (R (R Z87 u70 70) u74 74) u82 82)⟩,⟨Z1283,(R Z5424 u106 106),Z1283,Z1283⟩,⟨(R u40 Z2044 40),Z6674,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z3002,(R Z7215 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z452 65),Z4868,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1409,(R Z5824 u112 112),Z1409,Z1409⟩,⟨(R u36 Z2253 36),Z6806,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u127 Z3162 127),Z7349,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R Z5176 u106 106),(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6090 u70 70),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2515 49),(R Z6976 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3322,(R Z7658 u118 118),Z3322,Z3322⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5327 u22 22) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u36 Z1838 36),Z6336,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u49 Z2701 49),(R Z7097 u74 74),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3703,Z7788,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4592,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1300,Z5563,Z1300,Z1300⟩,⟨(R Z2131 u106 106),(R Z6715 u70 70),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3050 127),(R (R Z7236 u82 82) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4885 u106 106) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1464,(R (R Z5849 u106 106) u112 112),Z1464,Z1464⟩,⟨Z2339,Z6834,Z2339,Z2339⟩,⟨Z3209,Z7396,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R (R Z5201 u22 22) u84 84) u86 86) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u88 Z1650 88),(R Z6148 u74 74),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2537 113),(R Z6996 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3452,(R Z7687 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R Z1046 u22 22),(R (R (R Z5348 u22 22) u86 86) u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1922,Z6448,Z1922,Z1922⟩,⟨(R Z2779 u22 22),(R Z7117 u74 74),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3773,(R Z7844 u118 118),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z262,(R Z4771 u84 84),Z262,Z262⟩,⟨(R Z1336 u82 82),(R Z5656 u106 106),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2149,(R Z6745 u74 74),Z2149,Z2149⟩,⟨Z3096,(R Z7262 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u76 (R Z617 u74 74) 76),(R Z5064 u84 84),(R u76 (R Z617 u74 74) 76),(R u76 (R Z617 u74 74) 76)⟩,⟨Z1499,Z5980,Z1499,Z1499⟩,⟨Z2358,Z6871,Z2358,Z2358⟩,⟨(R u127 Z3250 127),Z7578,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z5240 u84 84) u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z6194 u82 82),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2594,(R Z7031 u70 70),Z2594,Z2594⟩,⟨Z3539,Z7719,Z3539,Z3539⟩⟩,⟨⟨(R u88 Z1158 88),(R (R Z5372 u22 22) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 Z1939 40),Z6524,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2860,(R Z7142 u74 74),Z2860,Z2860⟩,Z3863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28248 ok28248)
