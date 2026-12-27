import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s33802 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 882808885621522440) (lf 57349)) (node (lf 100617059360903) (lf 123159128072270) (lf 1098979471933243428) (lf 100617059360903)) (node (lf 40136939708425) (lf 7896071254737473241142) (lf 936857581124190278) (lf 40136939708425)) (node (lf 16577781927) (lf 12818645028) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 3457359) (lf 882782497342259212) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 8855337961075482624028) (lf 9002893904764476096550) (lf 8781505959233624260750)) (node (lf 1695823) (lf 8855401031261475225664) (lf 1695823) (lf 1695823)) (node (lf 140753663541456) (lf 936852082962071612) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 3691175955) (lf 3375481) (lf 9002956940865608237068) (lf 3691175955)) (node (lf 9076653869361651925142) (lf 9150449844055423057960) (lf 9002893911361545863218) (lf 9076653869361651925142)) (node (lf 16443482261) (lf 1008926177660452950) (lf 16443482261) (lf 16443482261)) (node (lf 140754200477940) (lf 114355585351760) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 6936696433977169445004) (lf 1116999921649516590) (lf 882786896731209748) (lf 6936696433977169445004)) (node (lf 516155) (lf 981880382318805038) (lf 7674728343549600366652) (lf 516155)) (node (lf 16980353181) (lf 936825694683004940) (lf 16980353181) (lf 16980353181)) (node (lf 2023647) (lf 801722100888010760) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1335431) (lf 3162419) (lf 107759387836424) (lf 1335431)) (node (lf 57728185999399) (lf 131956429316208) (lf 990899676335603748) (lf 57728185999399)) (node (lf 57730333745161) (lf 1080987068085960758) (lf 936859780415881290) (lf 57730333745161)) (node (lf 8255283307) (lf 1004411579695415334) (lf 8255283307) (lf 8255283307))) (node (node (lf 3154239495) (lf 3490135) (lf 7748434228663000907788) (lf 3154239495)) (node (lf 63225610002451) (lf 1008926173768138780) (lf 7453286339975785627690) (lf 63225610002451)) (node (lf 8191291231262545068174) (lf 123158724706376) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846315731) (lf 122608700555332) (lf 16846315731) (lf 16846315731))) (node (node (lf 10738647188) (lf 3359103) (lf 882786895388770324) (lf 10738647188)) (node (lf 12953526455) (lf 1008926174573445160) (lf 8117504239017405317170) (lf 12953526455)) (node (lf 103367511432038389123694614) (lf 76972189384712) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16846315739) (lf 115455969452114) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319063) (lf 1116999922186387510) (lf 936830093333495828) (lf 1319063)) (node (lf 1153027620231119008) (lf 1117015864568119342) (lf 8117504244514963456060) (lf 1153027620231119008)) (node (lf 1153045214564843680) (lf 765693306889125908) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 17249050817) (lf 101158828146696) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 114355115524104) (lf 2483200005)) (node (lf 1507497) (lf 783712100559470620) (lf 1098989367538040868) (lf 1507497)) (node (lf 99740291233317385788735498) (lf 123157785182266) (lf 990906273405534288) (lf 99740291233317385788735498)) (node (lf 13429788193594314408012) (lf 1004413778987139114) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 10035389081661311385608) (lf 3277149) (lf 846753703007846412) (lf 10035389081661311385608)) (node (lf 33538661834773) (lf 9297942731852075089960) (lf 9002947950159027896362) (lf 33538661834773)) (node (lf 132505178595529) (lf 1135030264822464584) (lf 132505178595529) (lf 132505178595529)) (node (lf 16980582645) (lf 945864779774967878) (lf 16980582645) (lf 16980582645))) (node (node (lf 14698127515) (lf 963877533110681628) (lf 765693306419363860) (lf 14698127515)) (node (lf 103916399648923) (lf 123156979679278) (lf 846777891995222072) (lf 103916399648923)) (node (lf 51133398278219) (lf 108858027065352) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792886373586534460) (lf 120959097700444) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 4362346525) (lf 981891934036115520) (lf 909818389160312868) (lf 4362346525)) (node (lf 15369576645) (lf 927847081589604404) (lf 8117459212916736180292) (lf 15369576645)) (node (lf 1925351) (lf 105013293416468) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 990883183660941320) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 3293511) (lf 134148204068872) (lf 13355901063)) (node (lf 1392780) (lf 7379535384781250838556) (lf 7248609316) (lf 1392780)) (node (lf 42336231399437) (lf 9298059838636526469184) (lf 1098999263142838360) (lf 42336231399437)) (node (lf 16040911023) (lf 122607492726834) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161436819) (lf 3178861) (lf 9002902897670079692812) (lf 14161436819)) (node (lf 93091568025198314593337380) (lf 8855256902879259574312) (lf 7748461271151486107698) (lf 93091568025198314593337380)) (node (lf 14698602707) (lf 136354475212876) (lf 14698602707) (lf 14698602707)) (node (lf 16577880247) (lf 1004417079669555274) (lf 16577880247) (lf 16577880247))) (node (node (lf 85837127663781805736280076) (lf 1116985077504344104) (lf 828743702544842772) (lf 85837127663781805736280076)) (node (lf 68723570860061) (lf 864786791067549742) (lf 909828287046959160) (lf 68723570860061)) (node (lf 68725718605901) (lf 6980100104) (lf 68725718605901) (lf 68725718605901)) (node (lf 1056863) (lf 76968229961736) (lf 1056863) (lf 1056863))) (node (node (lf 10773348927599102173218) (lf 1135017070347386952) (lf 882803388063301668) (lf 10773348927599102173218)) (node (lf 98531217821735768159698950) (lf 1117005965339246644) (lf 9002956971651933814852) (lf 98531217821735768159698950)) (node (lf 7852564549) (lf 108864469516324) (lf 7852564549) (lf 7852564549)) (node (lf 3195157) (lf 936846584397053960) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 90119) (lf 3162407) (lf 945859281344233480) (lf 90119)) (node (lf 8486322024707362447522) (lf 981902379597906006) (lf 936852081955274788) (lf 8486322024707362447522)) (node (lf 57730333745223) (lf 9150449851752004452406) (lf 990900775847395398) (lf 57730333745223)) (node (lf 66528037642313) (lf 7248535588) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1155085) (lf 3211601) (lf 945832893064970252) (lf 1155085)) (node (lf 532527) (lf 123155771916316) (lf 936839987864404006) (lf 532527)) (node (lf 100949364644900102929432590) (lf 8855419045659984740416) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986913395) (lf 103361073111100) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237139) (lf 3473785) (lf 1098955282677694476) (lf 1237139)) (node (lf 35737953558581) (lf 8855337967672552390696) (lf 8117459203021131530290) (lf 35737953558581)) (node (lf 134155184259220) (lf 1080987070233444438) (lf 134155184259220) (lf 134155184259220)) (node (lf 140754200477880) (lf 114356189388880) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 8117414155484147122316) (lf 109964249595956) (lf 9002893894868871446548) (lf 8117414155484147122316)) (node (lf 1564859) (lf 1135002771931103278) (lf 882808888037507132) (lf 1564859)) (node (lf 778327) (lf 122604942458892) (lf 778327) (lf 778327)) (node (lf 1827007) (lf 891794094777597960) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1597579) (lf 3359031) (lf 945864778902454280) (lf 1597579)) (node (lf 7046766629) (lf 1135043458626453624) (lf 909835981346619428) (lf 7046766629)) (node (lf 114362699792580) (lf 864793388137316410) (lf 9002956974950468698186) (lf 114362699792580)) (node (lf 16040943819) (lf 122606687289382) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892706443) (lf 3227993) (lf 801717706734059532) (lf 13892706443)) (node (lf 92487031319406406267060242) (lf 9298239962830412316700) (lf 7748461266753439596586) (lf 92487031319406406267060242)) (node (lf 1712209) (lf 8043708267617806041160) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 107759119401023) (lf 2007157) (lf 2007157))) (node (node (lf 12349341844) (lf 3473791) (lf 945837291111481364) (lf 12349341844)) (node (lf 12953526441) (lf 1080987067146436648) (lf 8117513246216660074546) (lf 12953526441)) (node (lf 1108007568553951430) (lf 12818087944) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846119099) (lf 1099000918718709842) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269911) (lf 927848738104918074) (lf 81370840498196) (lf 1269911)) (node (lf 614467) (lf 9298276001523035996206) (lf 990895278289256508) (lf 614467)) (node (lf 876647) (lf 1004410478975811604) (lf 876647) (lf 876647)) (node (lf 17248952545) (lf 111055640756232) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13221601413) (lf 3506497) (lf 1098992666072973320) (lf 13221601413)) (node (lf 10994736874783047434250) (lf 8855220867485170778140) (lf 114356189265956) (lf 10994736874783047434250)) (node (lf 129207314768011) (lf 8043744288718243676218) (lf 990906274210873424) (lf 129207314768011)) (node (lf 7584211023) (lf 122606955855914) (lf 7584211023) (lf 7584211023))) (node (node (lf 3422724115) (lf 3514795) (lf 7674728317161321299980) (lf 3422724115)) (node (lf 64324987412501) (lf 900812289283096616) (lf 93465468403754) (lf 64324987412501)) (node (lf 123159329751240) (lf 981897974504865868) (lf 123159329751240) (lf 123159329751240)) (node (lf 2023543) (lf 990900776048754758) (lf 2023543) (lf 2023543))) (node (node (lf 14698111115) (lf 123158389817372) (lf 7305712375291212873748) (lf 14698111115)) (node (lf 138001260109995) (lf 7084369475098456277038) (lf 7674728341350577111096) (lf 138001260109995)) (node (lf 121510733439179) (lf 122609103093768) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719069) (lf 122610311331932) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15100813469) (lf 123158390112320) (lf 91266713174052) (lf 15100813469)) (node (lf 1630279) (lf 1080969471201902644) (lf 7674755369545411149892) (lf 1630279)) (node (lf 1990891) (lf 122605479493652) (lf 1990891) (lf 1990891)) (node (lf 3457287) (lf 801734195516096520) (lf 3457287) (lf 3457287)))) (node (node (node (lf 9740205152082650513412) (lf 3195211) (lf 6936642381429482881036) (lf 9740205152082650513412)) (node (lf 1433647) (lf 864776895462899740) (lf 7305712385186817523750) (lf 1433647)) (node (lf 51132727140421) (lf 123158187835456) (lf 120953527664732) (lf 51132727140421)) (node (lf 62129856946281) (lf 1098976173398679602) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 29139004465157) (lf 3342701) (lf 8117477196528920117260) (lf 29139004465157)) (node (lf 93696104730989123407855654) (lf 837761894768394280) (lf 7231970451485188653106) (lf 93696104730989123407855654)) (node (lf 14698569875) (lf 1135043453861691468) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 122609103208522) (lf 2039929) (lf 2039929))) (node (node (lf 103914386186381) (lf 819750800632234030) (lf 7453331363877431509012) (lf 103914386186381)) (node (lf 68723570810909) (lf 1008911881324724270) (lf 936849884811231288) (lf 68723570810909)) (node (lf 1567320846287716428) (lf 134153237331976) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 974959) (lf 882782497342062600) (lf 974959) (lf 974959))) (node (node (lf 1368103) (lf 117660831105100) (lf 945853783786012708) (lf 1368103)) (node (lf 127008023060679) (lf 1080983764853276724) (lf 1098986069003272260) (lf 127008023060679)) (node (lf 16376438980) (lf 111057050353700) (lf 16376438980) (lf 16376438980)) (node (lf 3375389) (lf 97863514603528) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 103361341259784) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 1080981571400237142) (lf 103361072824356) (lf 1384489)) (node (lf 57729796874309) (lf 9150485880549023481910) (lf 990900776652734534) (lf 57729796874309)) (node (lf 108807751488355205487820872) (lf 134155384815652) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 5167620109) (lf 3342673) (lf 76973061996556) (lf 5167620109)) (node (lf 925737) (lf 8043708243428550230044) (lf 91266445148198) (lf 925737)) (node (lf 131405666967751) (lf 1117015865776078912) (lf 131405666967751) (lf 131405666967751)) (node (lf 7718199347) (lf 1004411581708681284) (lf 7718199347) (lf 7718199347))) (node (node (lf 12282159251) (lf 3219847) (lf 76973062553612) (lf 12282159251)) (node (lf 66524816023607) (lf 123156577222696) (lf 7748542335944778924082) (lf 66524816023607)) (node (lf 1761367) (lf 1117015867520909402) (lf 1761367) (lf 1761367)) (node (lf 8389615723) (lf 1098992666073096272) (lf 8389615723) (lf 8389615723))) (node (node (lf 778273) (lf 15033983028) (lf 891794097059708948) (lf 778273)) (node (lf 4362575929) (lf 9150512897748741242926) (lf 891816087292264508) (lf 4362575929)) (node (lf 1827031) (lf 122604942589964) (lf 1827031) (lf 1827031)) (node (lf 8658067569) (lf 81369766199304) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1089541) (lf 3506487) (lf 108858899480584) (lf 1089541)) (node (lf 3825541129) (lf 6862945485923151052828) (lf 108858899480612) (lf 3825541129)) (node (lf 1663051) (lf 8855301948771138011194) (lf 1098989367538155594) (lf 1663051)) (node (lf 15772246187) (lf 122606687420454) (lf 15772246187) (lf 15772246187))) (node (node (lf 927837190347636870) (lf 3359067) (lf 7453313345080875483148) (lf 927837190347636870)) (node (lf 1089971177395601554) (lf 7084333443002902364200) (lf 8117450191423830261802) (lf 1089971177395601554)) (node (lf 5436465225) (lf 1008923977697640520) (lf 5436465225) (lf 5436465225)) (node (lf 13724936103172250681396) (lf 107764958199876) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 3959660571) (lf 783715955829489692) (lf 1098959680723779604) (lf 3959660571)) (node (lf 1116998273120780456) (lf 9298239969427482083368) (lf 97863514914866) (lf 1116998273120780456)) (node (lf 9076798001593970114710) (lf 122606686879752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366109) (lf 6980100184) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1237135) (lf 1080971125435793466) (lf 990873289130475540) (lf 1237135)) (node (lf 1663171) (lf 1135007169977434164) (lf 990895279363031100) (lf 1663171)) (node (lf 876611) (lf 936830092729516052) (lf 876611) (lf 876611)) (node (lf 3162371) (lf 6979616776) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1543577607) (lf 3195205) (lf 120952453791752) (lf 1543577607)) (node (lf 15772016811) (lf 864776894657495068) (lf 1098993765584617508) (lf 15772016811)) (node (lf 1053962173196812426) (lf 1080987068354396218) (lf 1098992666073170000) (lf 1053962173196812426)) (node (lf 7449731119) (lf 891817741525762098) (lf 7449731119) (lf 7449731119))) (node (node (lf 10134659219) (lf 3260771) (lf 882782499758440460) (lf 10134659219)) (node (lf 31339638464533) (lf 123156577026088) (lf 9003001993354556440618) (lf 31339638464533)) (node (lf 131956429430984) (lf 123159664312396) (lf 131956429430984) (lf 131956429430984)) (node (lf 8121147447) (lf 122608834904134) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537051025429) (lf 783718705078321192) (lf 801722103438393364) (lf 33537051025429)) (node (lf 9224227824150619963546) (lf 8855256906177794457646) (lf 882806689014251576) (lf 9224227824150619963546)) (node (lf 138003407855819) (lf 122609640030216) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606975708) (lf 7248609375) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 303139) (lf 1135014321366990912) (lf 936842186350477348) (lf 303139)) (node (lf 56630687948871) (lf 1080973869248479284) (lf 909834883848290372) (lf 56630687948871)) (node (lf 1876069) (lf 105014769303588) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 945849385739436040) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2885804043) (lf 3342667) (lf 7674512144379207122956) (lf 2885804043)) (node (lf 91277957943849737030778894) (lf 8855301932278463594524) (lf 7231970444888118886438) (lf 91277957943849737030778894)) (node (lf 51132727140365) (lf 7896134310629814681664) (lf 51132727140365) (lf 51132727140365)) (node (lf 8657969261) (lf 1004418177973239864) (lf 8657969261) (lf 8657969261))) (node (node (lf 10182836931262867980292) (lf 3482023) (lf 936825694213242892) (lf 10182836931262867980292)) (node (lf 101717107957911) (lf 9297996775047603634216) (lf 846774593728774194) (lf 101717107957911)) (node (lf 14832787653) (lf 9150548944137946316878) (lf 14832787653) (lf 14832787653)) (node (lf 66528306077753) (lf 111057654505546) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 103914654638229) (lf 900815587817930787) (lf 8117414150532183326740) (lf 103914654638229)) (node (lf 16980091067) (lf 900815588086579246) (lf 101162049798200) (lf 16980091067)) (node (lf 139103322218715) (lf 76972189581324) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105591) (lf 76971719622664) (lf 2105591) (lf 2105591))) (node (node (lf 56628003266567) (lf 15033983052) (lf 97863783039012) (lf 56628003266567)) (node (lf 7896134315035445444742) (lf 1117024657037197364) (lf 1098986069003403332) (lf 7896134315035445444742)) (node (lf 7047274567) (lf 115455096930340) (lf 7047274567) (lf 7047274567)) (node (lf 3490077) (lf 882806686598234120) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3326251) (lf 936856480001851400) (lf 1335429)) (node (lf 57727112241189) (lf 123159933640794) (lf 909834881834975268) (lf 57727112241189)) (node (lf 57729259970569) (lf 8855364996966898057270) (lf 1098987168515063878) (lf 57729259970569)) (node (lf 108807751488355205487591464) (lf 860290894061338662) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 85771370446980) (lf 3277139) (lf 6936777489418304241676) (lf 85771370446980)) (node (lf 32439284441139) (lf 8043744272225569259548) (lf 9003001991155533185062) (lf 32439284441139)) (node (lf 113813078204559) (lf 9298276011418640646208) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662547) (lf 936856481008582724) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429905047) (lf 3441021) (lf 765693303332306964) (lf 14429905047)) (node (lf 66524279119913) (lf 8043708250025619996712) (lf 909824988512075826) (lf 66524279119913)) (node (lf 65426915254295) (lf 1135039062526099568) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980599027) (lf 1004423677276291154) (lf 16980599027) (lf 16980599027))) (node (node (lf 188431) (lf 107214598144054) (lf 8117477200926966628372) (lf 188431)) (node (lf 869299194305118368) (lf 9150548926545760272430) (lf 8117477222917199183932) (lf 869299194305118368)) (node (lf 1153045214564942032) (lf 105013292859412) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 8657969217) (lf 1098959680723648520) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630585349) (lf 3391803) (lf 990902974870536200) (lf 4630585349)) (node (lf 12349415590) (lf 1008898685977034780) (lf 111056580591652) (lf 12349415590)) (node (lf 99740291233317385855918146) (lf 1008916280176607290) (lf 1098989367538286666) (lf 99740291233317385855918146)) (node (lf 68727060930637) (lf 1099000915765919782) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5435924489) (lf 3490139) (lf 828739304498331660) (lf 5435924489)) (node (lf 31339638579237) (lf 7895990182247599030312) (lf 909820589123387434) (lf 31339638579237)) (node (lf 7583965261) (lf 8855419050058031251528) (lf 7583965261) (lf 7583965261)) (node (lf 139104933028083) (lf 1098986069003329604) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 6107389979) (lf 878307490923020316) (lf 7305676346494193844244) (lf 6107389979)) (node (lf 94905178124558541550665770) (lf 900815587817979950) (lf 9003001997752602951730) (lf 94905178124558541550665770)) (node (lf 189124053770326) (lf 107764957872136) (lf 189124053770326) (lf 189124053770326)) (node (lf 114852675792889672658419772) (lf 134153237332056) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1826959) (lf 900827140743299136) (lf 1098959680724369428) (lf 1826959)) (node (lf 11953832472922519257092) (lf 1116994970222805044) (lf 1098981670956924988) (lf 11953832472922519257092)) (node (lf 1925349) (lf 122605479329812) (lf 1925349) (lf 1925349)) (node (lf 3252619) (lf 828753594659684360) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79187223900077411688054791) (lf 3342661) (lf 120953259130888) (lf 79187223900077411688054791)) (node (lf 8633913991695749628042) (lf 1080949679992504348) (lf 134148203937828) (lf 8633913991695749628042)) (node (lf 59928820162635) (lf 8043681241621995257920) (lf 115455969525842) (lf 59928820162635)) (node (lf 16175194287) (lf 122607492595762) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013723795) (lf 3211625) (lf 7748524300655548481548) (lf 12013723795)) (node (lf 64325524299813) (lf 7084369471799921393704) (lf 7231952437086679138354) (lf 64325524299813)) (node (lf 12470404365078690807826) (lf 123159932780620) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130791) (lf 1098987173548294214) (lf 16712130791) (lf 16712130791))) (node (node (lf 51129237020685) (lf 900827139132686376) (lf 9002812830075578630164) (lf 51129237020685)) (node (lf 35738222026781) (lf 837765193303277614) (lf 891813888269008952) (lf 35738222026781)) (node (lf 9224371956933029675162) (lf 120959097602056) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609204125884) (lf 134155384815720) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1368227) (lf 123158725419080) (lf 93465736462372) (lf 1368227)) (node (lf 98531217821735768226848834) (lf 131948912148532) (lf 936856481612562500) (lf 98531217821735768226848834)) (node (lf 7047258149) (lf 105015708942372) (lf 7047258149) (lf 7047258149)) (node (lf 3408145) (lf 1098971775351734280) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10403029131) (lf 3490125) (lf 666609717912698892) (lf 10403029131)) (node (lf 855780147877691534) (lf 7600959364060951412764) (lf 7305793449980110340134) (lf 855780147877691534)) (node (lf 59928551661581) (lf 9150512907644345892928) (lf 59928551661581) (lf 59928551661581)) (node (lf 111225898279995991999184976) (lf 122607895412792) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10537312389) (lf 3195253) (lf 9002947933666353479692) (lf 10537312389)) (node (lf 100617327796375) (lf 7896071247040891846696) (lf 7748515314347014651954) (lf 100617327796375)) (node (lf 14161584277) (lf 1080987069696573518) (lf 14161584277) (lf 14161584277)) (node (lf 113643749955258445950943288) (lf 122609103372362) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 103914386137229) (lf 123156980588590) (lf 7305793440084505690132) (lf 103914386137229)) (node (lf 16980091037) (lf 1008916279371300910) (lf 1098979471933636664) (lf 16980091037)) (node (lf 139103053766813) (lf 1004410478438940684) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056439) (lf 1098955282677071880) (lf 2056439) (lf 2056439))) (node (node (lf 100617059377319) (lf 138546787221571) (lf 945857082320945188) (lf 100617059377319)) (node (lf 1646665) (lf 837769591349788726) (lf 909835983628353606) (lf 1646665)) (node (lf 6912794663) (lf 14965997604) (lf 6912794663) (lf 6912794663)) (node (lf 3490079) (lf 990893079265738760) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90117) (lf 3260709) (lf 891816085010481160) (lf 90117)) (node (lf 127005875364007) (lf 123159128334414) (lf 882808885621522468) (lf 127005875364007)) (node (lf 48933703852103) (lf 8043645207327418089526) (lf 936857581392625734) (lf 48933703852103)) (node (lf 15503777959) (lf 6980100132) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476885643) (lf 3490127) (lf 891789696731217932) (lf 11476885643)) (node (lf 4362461225) (lf 9298059818845317169180) (lf 8117459196424061763622) (lf 4362461225)) (node (lf 44535523139655) (lf 9150548936441364922432) (lf 44535523139655) (lf 44535523139655)) (node (lf 140753663541456) (lf 1004418178241675324) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 3691175943) (lf 3408249) (lf 990868890010189836) (lf 3691175943)) (node (lf 9076653869361651826838) (lf 9298023796645367906344) (lf 7453376416366379712562) (lf 9076653869361651826838)) (node (lf 16443285653) (lf 8855419057754612645974) (lf 16443285653) (lf 16443285653)) (node (lf 1153058410315284664) (lf 122609505861712) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8117288054694580748428) (lf 1135002774548742190) (lf 8117450179329202356244) (lf 8117288054694580748428)) (node (lf 516151) (lf 123156979875886) (lf 7748515319844572790844) (lf 516151)) (node (lf 1135030266232520860) (lf 945832893937762316) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023615) (lf 828743699054886920) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1597575) (lf 3326259) (lf 1098986069003108360) (lf 1597575)) (node (lf 57727112241161) (lf 136354475827320) (lf 107759119400996) (lf 57727112241161)) (node (lf 99135754527527676485877768) (lf 9150666024534118629430) (lf 9002947967751213940810) (lf 99135754527527676485877768)) (node (lf 7315742795) (lf 1004413778718703654) (lf 7315742795) (lf 7315742795))) (node (node (lf 5301723143) (lf 3539287) (lf 801717705391882252) (lf 5301723143)) (node (lf 63225878437907) (lf 1080987066341130268) (lf 801734199408476202) (lf 63225878437907)) (node (lf 8781650092566125297806) (lf 1080973869248512072) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846315699) (lf 990899682979577924) (lf 16846315699) (lf 16846315699))) (node (node (lf 101165808402580) (lf 3383707) (lf 891794094777729044) (lf 101165808402580)) (node (lf 12416639145) (lf 8855419032465845207080) (lf 936846586007912498) (lf 12416639145)) (node (lf 135804116164807) (lf 81368088477704) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315707) (lf 122609640243282) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319055) (lf 1135014320695902262) (lf 9002947938064399990804) (lf 1319055)) (node (lf 1597507) (lf 1135030263077634094) (lf 936852083566051388) (lf 1597507)) (node (lf 843877) (lf 801722103908155412) (lf 843877) (lf 843877)) (node (lf 17249018097) (lf 103358119837704) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 990906273405468680) (lf 4630683653)) (node (lf 1400875) (lf 7084333436405832597532) (lf 945870276460675108) (lf 1400875)) (node (lf 129207314800843) (lf 1080966172667117626) (lf 114356189331536) (lf 129207314800843)) (node (lf 13429788191944845590604) (lf 936842187357421610) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1204243) (lf 3293533) (lf 9002857861673805905932) (lf 1204243)) (node (lf 64325524299827) (lf 819747494782468136) (lf 945849387216158762) (lf 64325524299827)) (node (lf 132506252353743) (lf 9150666034429723279432) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712114405) (lf 108864469663814) (lf 16712114405) (lf 16712114405))) (node (node (lf 12550627475) (lf 981891931620196380) (lf 765693307761541140) (lf 12550627475)) (node (lf 138001394393267) (lf 1080959575597154350) (lf 9002857885863061717048) (lf 138001394393267)) (node (lf 104576584825608357357961290) (lf 122608834625544) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139105067245789) (lf 120953259155548) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 532513) (lf 123158187737123) (lf 91265370996772) (lf 532513)) (node (lf 13490495621) (lf 963875879145439284) (lf 891820485338775620) (lf 13490495621)) (node (lf 1990887) (lf 81370840555540) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 91266444738568) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13356032135) (lf 3342663) (lf 134148204101640) (lf 13356032135)) (node (lf 12617859212) (lf 8855274910680699322396) (lf 134148204068900) (lf 12617859212)) (node (lf 59929625469003) (lf 927847081589702720) (lf 7248609368) (lf 59929625469003)) (node (lf 16040714415) (lf 122607492759602) (lf 16040714415) (lf 16040714415))) (node (node (lf 7748434236364146507923) (lf 3195245) (lf 7674755338759085572108) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 9150404808059149271080) (lf 828760194950823986) (lf 93091568025198314593337364)) (node (lf 16309215443) (lf 138553498501196) (lf 16309215443) (lf 16309215443)) (node (lf 16577781975) (lf 945866978798223434) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663781805736230924) (lf 1116999921246863400) (lf 9002839851673342902292) (lf 85837127663781805736230924)) (node (lf 35738221977629) (lf 7600923345159537033262) (lf 936849883469054008) (lf 35738221977629)) (node (lf 51133398229021) (lf 14966128648) (lf 51133398229021) (lf 51133398229021)) (node (lf 1007735) (lf 801717702841434120) (lf 1007735) (lf 1007735))) (node (node (lf 10773348921001831055364) (lf 113262784528460) (lf 891810587452260388) (lf 10773348921001831055364)) (node (lf 118211393167559) (lf 123159664312372) (lf 990899676335767620) (lf 118211393167559)) (node (lf 7852564517) (lf 108858027065380) (lf 7852564517) (lf 7852564517)) (node (lf 3277077) (lf 945853783786012680) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 155655) (lf 3211559) (lf 103359999082504) (lf 155655)) (node (lf 8486285992611741450374) (lf 123159664943190) (lf 945859281344233508) (lf 8486285992611741450374)) (node (lf 48933166964745) (lf 9298023804341949300790) (lf 108858631192646) (lf 48933166964745)) (node (lf 66528037642281) (lf 14966161444) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1946263563) (lf 3244369) (lf 76971719819276) (lf 1946263563)) (node (lf 7583834159) (lf 1080949679992700956) (lf 936839988938145830) (lf 7583834159)) (node (lf 114912858300615) (lf 9150566950839874437184) (lf 114912858300615) (lf 114912858300615)) (node (lf 8255348851) (lf 122608163815484) (lf 8255348851) (lf 8255348851))) (node (node (lf 1237127) (lf 3506553) (lf 990868890815528972) (lf 1237127)) (node (lf 31339772813353) (lf 9150485872852442087464) (lf 891810589734125618) (lf 31339772813353)) (node (lf 134154513055892) (lf 1117015867252473942) (lf 134154513055892) (lf 134154513055892)) (node (lf 140754200461496) (lf 122609505992784) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 8117414157133615890572) (lf 13086851124) (lf 7453376399873705295892) (lf 8117414157133615890572)) (node (lf 1564855) (lf 7896134300734210031662) (lf 882808888305942588) (lf 1564855)) (node (lf 778319) (lf 990868890211549196) (lf 778319) (lf 778319)) (node (lf 9445859000902036996286) (lf 909808493555515400) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1335443) (lf 3408183) (lf 108857557303304) (lf 1335443)) (node (lf 31338833158153) (lf 6420223628153316507676) (lf 936857579513495588) (lf 31338833158153)) (node (lf 13490503876) (lf 7600923351756606799930) (lf 990902974870650954) (lf 13490503876)) (node (lf 16040943787) (lf 990896932522786854) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222791) (lf 3277145) (lf 9002812825677532119052) (lf 11745222791)) (node (lf 133603213631667) (lf 783718697629237288) (lf 828755795830571050) (lf 133603213631667)) (node (lf 62127843434573) (lf 1008919579651063880) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727597867061) (lf 107764958167108) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1269787) (lf 3506559) (lf 81369766330388) (lf 1269787)) (node (lf 136902151184553) (lf 1117015864165466152) (lf 945853785262669874) (lf 136902151184553)) (node (lf 999917328870719638) (lf 6375637000) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9298289549712696230074) (lf 120952655151192) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269903) (lf 963877535123947578) (lf 81371108933652) (lf 1269903)) (node (lf 680003) (lf 864791188308672564) (lf 103361073053756) (lf 680003)) (node (lf 942183) (lf 891794096455729172) (lf 942183) (lf 942183)) (node (lf 17248952513) (lf 114354578292744) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221666949) (lf 3522881) (lf 115454627168264) (lf 13221666949)) (node (lf 10994736881380117200906) (lf 9150368772665060474908) (lf 114356457701412) (lf 10994736881380117200906)) (node (lf 1053962173398212802) (lf 1008923976758116410) (lf 990906274479308880) (lf 1053962173398212802)) (node (lf 7584210991) (lf 1098983323848310826) (lf 7584210991) (lf 7584210991))) (node (node (lf 5570207763) (lf 3162467) (lf 7748515293456293724172) (lf 5570207763)) (node (lf 33538930286629) (lf 92364077432872) (lf 93465736839210) (lf 33538930286629)) (node (lf 131955422773448) (lf 123159127375948) (lf 131955422773448) (lf 131955422773448)) (node (lf 8121147507) (lf 1004423676470984774) (lf 8121147507) (lf 8121147507))) (node (node (lf 14698373275) (lf 1080971123422527516) (lf 7453286327881157722132) (lf 14698373275)) (node (lf 7010609527555859234970) (lf 819750794793762862) (lf 7748515317645549535288) (lf 7010609527555859234970)) (node (lf 138003542139091) (lf 114355585286152) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224719037) (lf 1098999263142862940) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1581217) (lf 1080969474624847936) (lf 1098969576328445988) (lf 1581217)) (node (lf 47834058006599) (lf 1116998268757737524) (lf 7748542345840383574084) (lf 47834058006599)) (node (lf 1990851) (lf 1099000914557960212) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 882798990016725000) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1138699) (lf 3244363) (lf 7231790286609372577804) (lf 1138699)) (node (lf 3154468903) (lf 7896071240443822080028) (lf 9002812839971183280166) (lf 3154468903)) (node (lf 59928820162629) (lf 1080969471202000960) (lf 1098999263142936668) (lf 59928820162629)) (node (lf 7584211053) (lf 1099000916571226162) (lf 7584211053) (lf 7584211053))) (node (node (lf 1243008891726479364) (lf 3285391) (lf 909804097522712588) (lf 1243008891726479364)) (node (lf 93696104730989123407855638) (lf 1008908582387138600) (lf 7674692309255023198258) (lf 93696104730989123407855638)) (node (lf 120410953375891) (lf 8043744299713359953998) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528440295513) (lf 990902975072010314) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 121506572230797) (lf 837765199141748782) (lf 7674692292762348781588) (lf 121506572230797)) (node (lf 12953559227) (lf 8855301942174068244526) (lf 9002947957855609290808) (lf 12953559227)) (node (lf 1567303803656044572) (lf 134148203995144) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 974943) (lf 891789696731021320) (lf 974943) (lf 974943))) (node (node (lf 30239724216359) (lf 119857706909772) (lf 97862440861732) (lf 30239724216359)) (node (lf 118210990497927) (lf 131956428636212) (lf 990899677141106756) (lf 118210990497927)) (node (lf 1892455) (lf 122609103093796) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 97863783038984) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1106053) (lf 3195179) (lf 1098981670956531720) (lf 1106053)) (node (lf 2751782949) (lf 1117010368419266646) (lf 103361341259812) (lf 2751782949)) (node (lf 44535120437257) (lf 123157516746806) (lf 9003002008747719229510) (lf 44535120437257)) (node (lf 108807751488355205487820840) (lf 860285396503117862) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9887797112474035109892) (lf 3162451) (lf 1098955282677268492) (lf 9887797112474035109892)) (node (lf 925761) (lf 1008919576698273820) (lf 91266713583654) (lf 925761)) (node (lf 114912858267791) (lf 1135030264285593664) (lf 114912858267791) (lf 114912858267791)) (node (lf 111830139851395719213236274) (lf 909834889686761540) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14429642899) (lf 3375485) (lf 1098955282677825548) (lf 14429642899)) (node (lf 66524279136297) (lf 1080956277062467624) (lf 909824987169898546) (lf 66524279136297)) (node (lf 48934106587207) (lf 1135030266030424154) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615707) (lf 115455096979538) (lf 8389615707) (lf 8389615707))) (node (node (lf 221207) (lf 138551552344116) (lf 891794097328144404) (lf 221207)) (node (lf 96718788228421268288241696) (lf 9298086850338686091310) (lf 9002902924058358759484) (lf 96718788228421268288241696)) (node (lf 1827023) (lf 76973062479884) (lf 1827023) (lf 1827023)) (node (lf 8658067521) (lf 990873288056143880) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 872488965) (lf 3522871) (lf 1098987168514752520) (lf 872488965)) (node (lf 7046897705) (lf 7084306414808068325404) (lf 1098987168514752548) (lf 7046897705)) (node (lf 50033081294923) (lf 9150449853951027707962) (lf 990902975675990090) (lf 50033081294923)) (node (lf 1126030764498567338) (lf 105014501408806) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 122893) (lf 3391835) (lf 7674674273965792755724) (lf 122893)) (node (lf 1089973376418857106) (lf 7379481348182792060968) (lf 882798992432857130) (lf 1089973376418857106)) (node (lf 7583965263) (lf 8855401035659521736776) (lf 7583965263) (lf 7583965263)) (node (lf 13724918087124272316468) (lf 107759388057668) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 6107144219) (lf 878297595318222876) (lf 747678907909849108) (lf 6107144219)) (node (lf 1531963) (lf 9298275998224501112872) (lf 1098976173398622258) (lf 1531963)) (node (lf 66526426882121) (lf 105014769303560) (lf 66526426882121) (lf 66526426882121)) (node (lf 68727329366077) (lf 14966128728) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1564823) (lf 1116999922454822970) (lf 9003001981259928535060) (lf 1564823)) (node (lf 1728707) (lf 864793387331960884) (lf 9003002003250161090620) (lf 1728707)) (node (lf 942115) (lf 945837291984273428) (lf 942115) (lf 942115)) (node (lf 3187075) (lf 7248052232) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 3227973) (lf 6980042760) (lf 2617319431)) (node (lf 12550758539) (lf 900805692213329948) (lf 120952453791780) (lf 12550758539)) (node (lf 8634058124478159274122) (lf 900825483691229248) (lf 1098992666073202768) (lf 8634058124478159274122)) (node (lf 16175194347) (lf 1004411580500721714) (lf 16175194347) (lf 16175194347))) (node (node (lf 10403094675) (lf 3309923) (lf 882782500026875916) (lf 10403094675)) (node (lf 64325255864357) (lf 1080956277062271016) (lf 93465736970282) (lf 64325255864357)) (node (lf 1728595) (lf 1080981565829988428) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 108864469827654) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888187405) (lf 878301994170105896) (lf 8117369114535909539860) (lf 18143888187405)) (node (lf 9224227823600260169882) (lf 9150404811357684154414) (lf 882806689282687032) (lf 9224227823600260169882)) (node (lf 120410684874907) (lf 12818513928) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606975676) (lf 14966161512) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 319523) (lf 109964249628744) (lf 945849385739436068) (lf 319523)) (node (lf 47834057990151) (lf 1117002666804314164) (lf 909834884116725828) (lf 47834057990151)) (node (lf 7315726437) (lf 93464864047140) (lf 7315726437) (lf 7315726437)) (node (lf 3293453) (lf 93464394285064) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2885902347) (lf 3375437) (lf 7748299120674179547148) (lf 2885902347)) (node (lf 96218744414351) (lf 9150449837458353291292) (lf 8117414160427787976742) (lf 96218744414351)) (node (lf 59928820162573) (lf 8043708263219759530048) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584194641) (lf 101161445818424) (lf 7584194641) (lf 7584194641))) (node (node (lf 1243022086335799300) (lf 3424627) (lf 8117504218126684389388) (lf 1243022086335799300)) (node (lf 135802102669491) (lf 7379562412976084877352) (lf 9002857882564526833714) (lf 135802102669491)) (node (lf 16443482323) (lf 1008926177123582030) (lf 16443482323) (lf 16443482323)) (node (lf 66528305946681) (lf 122609103339594) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 103914654638221) (lf 900827139535339566) (lf 846758100785922068) (lf 103914654638221)) (node (lf 12953559197) (lf 7600959373956556062766) (lf 101162318233656) (lf 12953559197)) (node (lf 123709890977949) (lf 1004393985764278284) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105583) (lf 990868890009567240) (lf 2105583) (lf 2105583))) (node (node (lf 88858040197222780681601030) (lf 131948912148547) (lf 1098976173398310948) (lf 88858040197222780681601030)) (node (lf 8486430125394151096454) (lf 1135039055815114804) (lf 1098986069003436100) (lf 8486430125394151096454)) (node (lf 7047274535) (lf 122609640030244) (lf 7047274535) (lf 7047274535)) (node (lf 3522845) (lf 909828284765110280) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3522863) (lf 107758045659144) (lf 1597573)) (node (lf 2751782921) (lf 1117012567442522202) (lf 936856480001851428) (lf 2751782921)) (node (lf 57730333810761) (lf 8043744286519220420662) (lf 936859779073704010) (lf 57730333810761)) (node (lf 108807751488355205353373736) (lf 882810541465698342) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1171471) (lf 3293523) (lf 7231925394598193938444) (lf 1171471)) (node (lf 63225610018867) (lf 1008923974744850460) (lf 91266713714726) (lf 63225610018867)) (node (lf 131405532717199) (lf 927851479636213832) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662515) (lf 945863680263340100) (lf 16443662515) (lf 16443662515))) (node (node (lf 12416376981) (lf 3473789) (lf 801722100888141844) (lf 12416376981)) (node (lf 66524816023593) (lf 1008919577503580200) (lf 9002920932959310135346) (lf 66524816023593)) (node (lf 103367511432038939215151174) (lf 1135043460572610680) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980599019) (lf 115461539561554) (lf 16980599019) (lf 16980599019))) (node (node (lf 778263) (lf 963877534855512118) (lf 909808495569223700) (lf 778263)) (node (lf 1153027620231151800) (lf 9298122879135705120814) (lf 909830485801779260) (lf 1153027620231151800)) (node (lf 1013431976714698912) (lf 81370236092436) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 17249050873) (lf 91262015537160) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409392645) (lf 3440955) (lf 111057654333448) (lf 1409392645)) (node (lf 1384614) (lf 8855193845887406506012) (lf 990902974870536228) (lf 1384614)) (node (lf 99739700883462732043010058) (lf 8855337977568157040698) (lf 1098989367538319434) (lf 99739700883462732043010058)) (node (lf 110016824881924623630630988) (lf 882810541734133802) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 663565) (lf 3539291) (lf 7674692288364302270476) (lf 663565)) (node (lf 31339638579221) (lf 1008901985317273640) (lf 909820590197129258) (lf 31339638579221)) (node (lf 7583965257) (lf 9150566955237920948296) (lf 7583965257) (lf 7583965257)) (node (lf 16712114419) (lf 1099000917779185732) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537361555) (lf 900827138327379996) (lf 7453250299084138692628) (lf 10537361555)) (node (lf 94905178124558541550665754) (lf 95662612316206) (lf 97863783481394) (lf 94905178124558541550665754)) (node (lf 1549304248486510664) (lf 107758515421192) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 114852675792889672658288700) (lf 134148203995224) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8191210140627507527822) (lf 107215269232704) (lf 801731996492808228) (lf 8191210140627507527822)) (node (lf 97926681079912863791333380) (lf 1135009369000722484) (lf 7453376426261984362564) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 990896931314827284) (lf 1990885) (lf 1990885)) (node (lf 3260675) (lf 846767993437601800) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208351879) (lf 3162439) (lf 120953527566344) (lf 11208351879)) (node (lf 12684976269) (lf 1116978477548339228) (lf 120953259130916) (lf 12684976269)) (node (lf 44535388921869) (lf 1008916280579260480) (lf 1098993765584797778) (lf 44535388921869)) (node (lf 16040943823) (lf 990889780932476978) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161207443) (lf 3260777) (lf 891789697939456012) (lf 14161207443)) (node (lf 64325524299797) (lf 7379517376979811090472) (lf 7305739413381651562546) (lf 64325524299797)) (node (lf 12470512451469747699730) (lf 1080983764853276748) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130775) (lf 1098987168514957382) (lf 16712130775) (lf 16712130775))) (node (node (lf 51131384569877) (lf 963877533915988008) (lf 6936804515414115024916) (lf 51131384569877)) (node (lf 68723839311931) (lf 1008908582789791790) (lf 7748542339243313807416) (lf 68723839311931)) (node (lf 9224371956933029609626) (lf 120952655151112) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056891) (lf 134153237332076) (lf 1056891) (lf 1056891))) (node (node (lf 1400995) (lf 123158725681224) (lf 1098971775351734308) (lf 1400995)) (node (lf 98530627489893313900199942) (lf 136347495530548) (lf 936856481880997956) (lf 98530627489893313900199942)) (node (lf 7852630117) (lf 107764957872164) (lf 7852630117) (lf 7852630117)) (node (lf 3457297) (lf 882803388063301640) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11476770955) (lf 3359055) (lf 9002677717688710758412) (lf 11476770955)) (node (lf 1071961176664260774) (lf 7896107269240841109532) (lf 882796792335859750) (lf 1071961176664260774)) (node (lf 59929625468941) (lf 9298086860234290741312) (lf 59929625468941) (lf 59929625468941)) (node (lf 140753663541456) (lf 882810542942093372) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1286293) (lf 3277173) (lf 945832893468000268) (lf 1286293)) (node (lf 135801968418983) (lf 8043645199630836695080) (lf 882803389405626418) (lf 135801968418983)) (node (lf 16443400341) (lf 1117015866715603022) (lf 16443400341) (lf 16443400341)) (node (lf 113643749955258445950812216) (lf 1098989367538212938) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 121506572181645) (lf 1080959579020197934) (lf 7453367392674450538516) (lf 121506572181645)) (node (lf 1135012671898730652) (lf 8855337970971087274030) (lf 1098979471933669432) (lf 1135012671898730652)) (node (lf 16980386013) (lf 891789698409218060) (lf 16980386013) (lf 16980386013)) (node (lf 2056431) (lf 81366276538376) (lf 2056431) (lf 2056431))) (node (node (lf 96218610196615) (lf 138551552344140) (lf 101160975794212) (lf 96218610196615)) (node (lf 44535120453701) (lf 7379562420672666271798) (lf 9002920943954426413126) (lf 44535120453701)) (node (lf 16040911047) (lf 120959097602084) (lf 16040911047) (lf 16040911047)) (node (lf 3522847) (lf 101162049536008) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 909830483788398600) (lf 155653)) (node (lf 127005338427527) (lf 1117005970372755534) (lf 891816085010481188) (lf 127005338427527)) (node (lf 57729796874311) (lf 1008911881861595190) (lf 945864779305205830) (lf 57729796874311)) (node (lf 1108016365720617126) (lf 14966128676) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 13624369291) (lf 3539279) (lf 909804095509135372) (lf 13624369291)) (node (lf 385065) (lf 927827290380402716) (lf 891803992664358950) (lf 385065)) (node (lf 100948774286038799349235726) (lf 9298122889031309770816) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17181843664) (lf 103360469073980) (lf 17181843664) (lf 17181843664))) (node (node (lf 5838659591) (lf 3424633) (lf 76972793987084) (lf 5838659591)) (node (lf 9076653868811560468630) (lf 900812289551695912) (lf 7748524321546269409330) (lf 9076653868811560468630)) (node (lf 134155184259268) (lf 9150566962934502342742) (lf 134155184259268) (lf 134155184259268)) (node (lf 1153058410315284664) (lf 990906273606893648) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8117414157133615939732) (lf 107214597963828) (lf 882786897804951572) (lf 8117414157133615939732)) (node (lf 516143) (lf 1080959575597350958) (lf 882808886963765308) (lf 516143)) (node (lf 1826911) (lf 1004418175020449804) (lf 1826911) (lf 1826911)) (node (lf 1958111) (lf 846758097832804360) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1204363) (lf 3375413) (lf 909835981346619400) (lf 1204363)) (node (lf 3825541157) (lf 138553499082876) (lf 107759387836452) (lf 3825541157)) (node (lf 114912455614661) (lf 9298276005921082507318) (lf 945866979402203210) (lf 114912455614661)) (node (lf 7315742763) (lf 1004418176765280294) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301985295) (lf 3178841) (lf 8117369110137863028748) (lf 5301985295)) (node (lf 92487031301390908245950482) (lf 1117015863360159772) (lf 9002812842170206535722) (lf 92487031301390908245950482)) (node (lf 8781650092566125265038) (lf 1117002666804346952) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16309182643) (lf 990899676537126980) (lf 16309182643) (lf 16309182643))) (node (node (lf 12349259924) (lf 3408255) (lf 909808493555646484) (lf 12349259924)) (node (lf 136901614297257) (lf 9150566937645734903848) (lf 9002947954557074407474) (lf 136901614297257)) (node (lf 118211661586583) (lf 81370235961352) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250203) (lf 1098993770618060882) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564833) (lf 878307492936286266) (lf 945837292588253204) (lf 1564833)) (node (lf 565315) (lf 9150666020136072118318) (lf 936852083834486844) (lf 565315)) (node (lf 876645) (lf 1004400583371014164) (lf 876645) (lf 876645)) (node (lf 17249018081) (lf 107756703219720) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630814725) (lf 3408193) (lf 114356189265928) (lf 4630814725)) (node (lf 10994520702000933650442) (lf 783712102170083356) (lf 114355115524132) (lf 10994520702000933650442)) (node (lf 120410416439435) (lf 1135009369000869946) (lf 114356457766992) (lf 120410416439435)) (node (lf 13429788193594314358860) (lf 1004418177033715754) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 1543675923) (lf 3342685) (lf 7305793435686459179020) (lf 1543675923)) (node (lf 29140480991253) (lf 837761893560385576) (lf 9002956957358282653738) (lf 29140480991253)) (node (lf 132506252353737) (lf 9298239987019668127816) (lf 132506252353737) (lf 132506252353737)) (node (lf 16980549861) (lf 108858027212870) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698111123) (lf 123155771580444) (lf 6936777493816350752788) (lf 14698111123)) (node (lf 103916399583387) (lf 1116988373152989230) (lf 7305793459875714990136) (lf 103916399583387)) (node (lf 104576584825608357357961242) (lf 111063492804616) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245757) (lf 122610311299164) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1319069) (lf 123158188548160) (lf 990883183660941348) (lf 1319069)) (node (lf 15369543813) (lf 981890277923356724) (lf 891820485607211076) (lf 15369543813)) (node (lf 1892547) (lf 122605479460884) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 91266713174024) (lf 3350935) (lf 3350935)))) (node (node (node (lf 891803995751956615) (lf 3457353) (lf 666609713080860684) (lf 891803995751956615)) (node (lf 12617859212) (lf 9297996768450533867548) (lf 134148204101668) (lf 12617859212)) (node (lf 51132458688525) (lf 963875879145537600) (lf 134148204068952) (lf 51132458688525)) (node (lf 8855513644349823500462) (lf 1098976173398417458) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1220629) (lf 3244397) (lf 7748542315054057996300) (lf 1220629)) (node (lf 1499191) (lf 7084387486198430908456) (lf 828760195219259442) (lf 1499191)) (node (lf 14430134419) (lf 1117024657037197388) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 1004418179181199434) (lf 16577650871) (lf 16577650871))) (node (node (lf 86322065875085) (lf 1135014319756378152) (lf 7231970434992514236436) (lf 86322065875085)) (node (lf 68723839311925) (lf 7896071250339426730030) (lf 8117504242315940200504) (lf 68723839311925)) (node (lf 68725718605853) (lf 12818677768) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007727) (lf 828739301008310280) (lf 1007727) (lf 1007727))) (node (node (lf 88255274414891845003001860) (lf 117653516156963) (lf 909824986230177828) (lf 88255274414891845003001860)) (node (lf 127007486189767) (lf 1080981565829988404) (lf 107759119564868) (lf 127007486189767)) (node (lf 6778560549) (lf 122608834625572) (lf 6778560549) (lf 6778560549)) (node (lf 3293461) (lf 97862440861704) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 155659) (lf 3227943) (lf 990895278289027080) (lf 155659)) (node (lf 8486322021408760414342) (lf 123159665205334) (lf 103359999082532) (lf 8486322021408760414342)) (node (lf 57729259986953) (lf 1008916279908171830) (lf 108858899628102) (lf 57729259986953)) (node (lf 62129453998121) (lf 134153237332004) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5167489035) (lf 3260753) (lf 990868890009763852) (lf 5167489035)) (node (lf 925743) (lf 1134992876326453276) (lf 936839989206581286) (lf 925743)) (node (lf 131405666967755) (lf 9298140903429819285568) (lf 131405666967755) (lf 131405666967755)) (node (lf 7852679251) (lf 891820491177246788) (lf 7852679251) (lf 7852679251))) (node (node (lf 1499287) (lf 3539321) (lf 990868891083964428) (lf 1499287)) (node (lf 66524279136309) (lf 9298059825442386935848) (lf 9002902918560800620594) (lf 66524279136309)) (node (lf 1098999269451923604) (lf 1135030265761988694) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2056315) (lf 114356457824336) (lf 2056315) (lf 2056315))) (node (node (lf 270363) (lf 113262784528436) (lf 891794095985967124) (lf 270363)) (node (lf 1564847) (lf 8043708253324154880046) (lf 9002893916859104002108) (lf 1564847)) (node (lf 1843423) (lf 105012756545548) (lf 1843423) (lf 1843423)) (node (lf 2105473) (lf 936830091722391560) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597587) (lf 3424567) (lf 990900775847247880) (lf 1597587)) (node (lf 57728185999397) (lf 756690502795198492) (lf 108857557303332) (lf 57728185999397)) (node (lf 13960290502) (lf 7896071256936496496698) (lf 111057654448202) (lf 13960290502)) (node (lf 16846250187) (lf 1004423674323501094) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892706439) (lf 3293529) (lf 7231952416195958210572) (lf 13892706439)) (node (lf 837769598262853778) (lf 6715398561528040243240) (lf 7305793452179133595690) (lf 837769598262853778)) (node (lf 5436465229) (lf 8855365006862502707272) (lf 5436465229) (lf 5436465229)) (node (lf 66528306044981) (lf 107759119622212) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1946378259) (lf 3539327) (lf 81370840072212) (lf 1946378259)) (node (lf 16711688377) (lf 1135030262674980904) (lf 9002956961756329164850) (lf 16711688377)) (node (lf 1108007568553951382) (lf 14965571592) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2072701) (lf 122610311200856) (lf 2072701) (lf 2072701))) (node (node (lf 1564827) (lf 981891933633462330) (lf 1098959680724205588) (lf 1564827)) (node (lf 1614019) (lf 900819985864507444) (lf 1098981670956761148) (lf 1614019)) (node (lf 843843) (lf 909808494965243924) (lf 843843) (lf 843843)) (node (lf 17248821441) (lf 5905874952) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 107762072780933) (lf 3547567) (lf 115455700910088) (lf 107762072780933)) (node (lf 12550791339) (lf 9297942725255005323292) (lf 1098992666072973348) (lf 12550791339)) (node (lf 981897982089117834) (lf 9150548933142830039098) (lf 9003002014245277368400) (lf 981897982089117834)) (node (lf 7449927759) (lf 882810542271004722) (lf 7449927759) (lf 7449927759))) (node (node (lf 5570256915) (lf 3195235) (lf 882782498684698636) (lf 5570256915)) (node (lf 33538930286613) (lf 927833887449972776) (lf 990885383489945642) (lf 33538930286613)) (node (lf 131956429430990) (lf 1080977167783411788) (lf 131956429430990) (lf 131956429430990)) (node (lf 8121147495) (lf 108864469794886) (lf 8121147495) (lf 8121147495))) (node (node (lf 8043618171440365453450) (lf 1116999920441557020) (lf 7674647256766074994708) (lf 8043618171440365453450)) (node (lf 9224227824150620029098) (lf 7896026214343152943150) (lf 882806687940509752) (lf 9224227824150620029098)) (node (lf 138003542139083) (lf 115461539381256) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224522429) (lf 1099000919389798492) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1843361) (lf 1080969471201927232) (lf 891806189405683748) (lf 1843361)) (node (lf 56630151028807) (lf 1135012667535654964) (lf 909834882774548548) (lf 56630151028807)) (node (lf 1990819) (lf 105014500835364) (lf 1990819) (lf 1990819)) (node (lf 3211529) (lf 891806189405683720) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2885787659) (lf 3260747) (lf 7305577262904345001996) (lf 2885787659)) (node (lf 3154468879) (lf 8043645193033766928412) (lf 828753596807315494) (lf 3154468879)) (node (lf 44535388872717) (lf 1116998268757835840) (lf 1098999263142969436) (lf 44535388872717)) (node (lf 62129722695761) (lf 882806688410271800) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1243022086335799314) (lf 3408241) (lf 909804097791148044) (lf 1243022086335799314)) (node (lf 93696104730989123407757334) (lf 8855274917277769089064) (lf 846774592386596914) (lf 93696104730989123407757334)) (node (lf 133605361344659) (lf 1008923978100293710) (lf 133605361344659) (lf 133605361344659)) (node (lf 70926621122649) (lf 1004423676739420234) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 121508719730843) (lf 864786796906020910) (lf 7748479269057321205780) (lf 121508719730843)) (node (lf 106115557187741) (lf 9150449847353957941294) (lf 945857082723811384) (lf 106115557187741)) (node (lf 1567320846287716380) (lf 134155384815624) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 115457138689183988937637950) (lf 909804095508938760) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 56627600613383) (lf 119859854393420) (lf 990889780730806308) (lf 56627600613383)) (node (lf 127008023109831) (lf 136354475212852) (lf 990899677409542212) (lf 127008023109831)) (node (lf 7449944167) (lf 114355585286180) (lf 7449944167) (lf 7449944167)) (node (lf 3440925) (lf 1098976173398310920) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138821) (lf 3244331) (lf 891820483057057800) (lf 1138821)) (node (lf 31338833174565) (lf 1135024766928781398) (lf 1098981670956531748) (lf 31338833174565)) (node (lf 57730333745221) (lf 1080963973643862070) (lf 108858899759174) (lf 57730333745221)) (node (lf 108807456308923179341512744) (lf 1004400584578973734) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10537246859) (lf 3195219) (lf 7674593209172499939340) (lf 10537246859)) (node (lf 1369155863667130408) (lf 8855364982673246896156) (lf 990883184466690086) (lf 1369155863667130408)) (node (lf 131405666967695) (lf 9150666030031676768320) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577896691) (lf 909834883244310596) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159239) (lf 3391869) (lf 1098955282677858316) (lf 12282159239)) (node (lf 35737953542185) (lf 1116985074618302504) (lf 8117477217419641045042) (lf 35737953542185)) (node (lf 65426915254355) (lf 9150666044325327929434) (lf 65426915254355) (lf 65426915254355)) (node (lf 8389615675) (lf 122609640079442) (lf 8389615675) (lf 8389615675))) (node (node (lf 221199) (lf 878304194132918326) (lf 9002902902068126203924) (lf 221199)) (node (lf 106115557171361) (lf 1008923975952810030) (lf 7674755365147364638780) (lf 106115557171361)) (node (lf 141302345474257) (lf 122604942622732) (lf 141302345474257) (lf 141302345474257)) (node (lf 8658034801) (lf 81370839941128) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1409359877) (lf 3277113) (lf 945866977925742600) (lf 1409359877)) (node (lf 7046766601) (lf 7379454319987958022172) (lf 936859778536783908) (lf 7046766601)) (node (lf 50032947060747) (lf 9298023806540972556346) (lf 990902975944425546) (lf 50032947060747)) (node (lf 68727060930667) (lf 122606687453222) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 122889) (lf 3440987) (lf 7748461250260765179916) (lf 122889)) (node (lf 8929061901273685835922) (lf 783718699239850024) (lf 891806191687614506) (lf 8929061901273685835922)) (node (lf 62127843418185) (lf 9150548940839411433544) (lf 62127843418185) (lf 62127843418185)) (node (lf 13724936101522781798452) (lf 122608700719172) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3959644179) (lf 878301993364799516) (lf 747678909252026388) (lf 3959644179)) (node (lf 67623924949035) (lf 819750793317351470) (lf 990889781536456754) (lf 67623924949035)) (node (lf 1549304248486510664) (lf 105015306240008) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 68727329235005) (lf 7248535640) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1826967) (lf 1135014320964337722) (lf 81371109064724) (lf 1826967)) (node (lf 1613893) (lf 900822184887795764) (lf 103361341620284) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 1004418175557320724) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 134148203511816) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764803079) (lf 3260741) (lf 7248478216) (lf 4764803079)) (node (lf 15772115115) (lf 85767007666204) (lf 6980042788) (lf 15772115115)) (node (lf 44535388921925) (lf 7600959383852160712768) (lf 115455700959314) (lf 44535388921925)) (node (lf 16175194343) (lf 936846585403932722) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013707411) (lf 3342691) (lf 7453376395475658784780) (lf 12013707411)) (node (lf 64325255864341) (lf 1116985074618105896) (lf 1098971775352274986) (lf 64325255864341)) (node (lf 50033618214931) (lf 1117010363385823308) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986667575) (lf 108858899685446) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537319477269) (lf 878304193193394216) (lf 801722104512135188) (lf 33537319477269)) (node (lf 1548349) (lf 9297978763947629002798) (lf 7453376419664914595896) (lf 1548349)) (node (lf 9224371956933029675210) (lf 6376062984) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606779068) (lf 134153237332072) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 352291) (lf 927851487487967304) (lf 93464394285092) (lf 352291)) (node (lf 56630151012359) (lf 1135017065582231604) (lf 936856480538820676) (lf 56630151012359)) (node (lf 7852597349) (lf 105015306240036) (lf 7852597349) (lf 7852597349)) (node (lf 3326221) (lf 93465468026888) (lf 3326221) (lf 3326221)))) (node (node (node (lf 5033517067) (lf 3391821) (lf 8117234002149041668108) (lf 5033517067)) (node (lf 131403384971431) (lf 9298023790048298139676) (lf 846767996390572070) (lf 131403384971431)) (node (lf 59929625468997) (lf 1008919579114192960) (lf 59929625468997) (lf 59929625468997)) (node (lf 8657969257) (lf 122607895248952) (lf 8657969257) (lf 8657969257))) (node (node (lf 10537312403) (lf 3539315) (lf 936825695286984716) (lf 10537312403)) (node (lf 101717107859607) (lf 864783492532666408) (lf 7305793456577180106802) (lf 101717107859607)) (node (lf 14832787605) (lf 8855419053356566134862) (lf 14832787605) (lf 14832787605)) (node (lf 70926621024345) (lf 111063493083210) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 121506840682637) (lf 107214061273134) (lf 846758101054357524) (lf 121506840682637)) (node (lf 16980123837) (lf 7896107279136445759534) (lf 1098979471933505592) (lf 16980123837)) (node (lf 16980353243) (lf 882810539720867852) (lf 16980353243) (lf 16980353243)) (node (lf 2105567) (lf 76972793364488) (lf 2105567) (lf 2105567))) (node (node (lf 88859811120685952419553314) (lf 131954482479180) (lf 846777889042399268) (lf 88859811120685952419553314)) (node (lf 8486466154191170060422) (lf 1135043453861691444) (lf 909835982286176326) (lf 8486466154191170060422)) (node (lf 7449927719) (lf 12818513956) (lf 7449927719) (lf 7449927719)) (node (lf 3359007) (lf 936849882931986440) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3211569) (lf 990899676335603720) (lf 1138823)) (node (lf 7046766631) (lf 1135026965952036954) (lf 945863679390810148) (lf 7046766631)) (node (lf 48933703852041) (lf 1008923976489680950) (lf 8117504252211544850506) (lf 48933703852041)) (node (lf 1925227) (lf 882796792805621798) (lf 1925227) (lf 1925227))) (node (node (lf 385039) (lf 3342675) (lf 7305712370893166362636) (lf 385039)) (node (lf 63225878454323) (lf 8855401011470265925660) (lf 1098969576328986662) (lf 63225878454323)) (node (lf 131405532684431) (lf 963880277192048712) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880275) (lf 1004418178778546244) (lf 16577880275) (lf 16577880275))) (node (node (lf 12416458901) (lf 3506557) (lf 828743699055018004) (lf 12416458901)) (node (lf 11511056563710617616424) (lf 8855364989270316662824) (lf 7748569357542543196210) (lf 11511056563710617616424)) (node (lf 103367511432038939215151126) (lf 107764958093380) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599003) (lf 115455701016658) (lf 16980599003) (lf 16980599003))) (node (node (lf 86441664369572614215221262) (lf 981891933365026870) (lf 909808495837659156) (lf 86441664369572614215221262)) (node (lf 9445602264933595545760) (lf 8855419035764380090414) (lf 909830486070214716) (lf 9445602264933595545760)) (node (lf 1153045214564941984) (lf 122605478903828) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050865) (lf 93461307228168) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483134469) (lf 3506491) (lf 111057922768904) (lf 2483134469)) (node (lf 12349415590) (lf 9150341751067296202780) (lf 111057654333476) (lf 12349415590)) (node (lf 99740291179273090748661770) (lf 9150485882748046737466) (lf 945870276863344720) (lf 99740291179273090748661770)) (node (lf 13429788193594314408036) (lf 882798991828877354) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 270345) (lf 3178845) (lf 846753701665669132) (lf 270345)) (node (lf 64325255864371) (lf 8855220874082240544808) (lf 9002920928561263624234) (lf 64325255864371)) (node (lf 12396716465226540220488) (lf 1080987069293920328) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16980549875) (lf 1004413780866187334) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537361547) (lf 107212853313564) (lf 7674611227969055965204) (lf 10537361547)) (node (lf 94905178124558541550600218) (lf 927837185984856110) (lf 1098976173398753330) (lf 94905178124558541550600218)) (node (lf 1549304248486510664) (lf 122608700391432) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 114852675792889672121417788) (lf 134155384815704) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1318945) (lf 927848738507571264) (lf 846767993437601828) (lf 1318945)) (node (lf 11953940559313576148996) (lf 900825483422728244) (lf 7674737355146901635140) (lf 11953940559313576148996)) (node (lf 1876163) (lf 990873288258060308) (lf 1876163) (lf 1876163)) (node (lf 3285391) (lf 882796790993436680) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355835527) (lf 3211591) (lf 1098999263142838280) (lf 13355835527)) (node (lf 12617859212) (lf 1134992876326256668) (lf 120953527566372) (lf 12617859212)) (node (lf 51132458688581) (lf 8855337980866691924032) (lf 120953259130968) (lf 51132458688581)) (node (lf 16040943791) (lf 1004423675128807474) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013756563) (lf 3309929) (lf 891789699013197836) (lf 12013756563)) (node (lf 64324987297813) (lf 819747496258879528) (lf 7453313365971596410930) (lf 64324987297813)) (node (lf 12470512453668770955282) (lf 1117012562409111628) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130743) (lf 1099000917913403462) (lf 16712130743) (lf 16712130743))) (node (node (lf 85835946946058649289785356) (lf 123156577935400) (lf 828743701202665492) (lf 85835946946058649289785356)) (node (lf 33539064504349) (lf 8855274920576303972398) (lf 909828285704781880) (lf 33539064504349)) (node (lf 9224371956382669815962) (lf 122610311200776) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056887) (lf 134148204101727) (lf 1056887) (lf 1056887))) (node (node (lf 1466531) (lf 1080973874818842696) (lf 828760191729549348) (lf 1466531)) (node (lf 98531217785703672605851654) (lf 138546787221556) (lf 945863680867319876) (lf 98531217785703672605851654)) (node (lf 7315693637) (lf 107758515421220) (lf 7315693637) (lf 7315693637)) (node (lf 3490065) (lf 891810587452260360) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13624254603) (lf 3408207) (lf 801717702841630732) (lf 13624254603)) (node (lf 1071961176664260750) (lf 8043681221830785957916) (lf 8117450189224807006246) (lf 1071961176664260750)) (node (lf 100344827939109294114947084) (lf 8043744292016778559552) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17181843694) (lf 882808887433527356) (lf 17181843694) (lf 17181843694))) (node (node (lf 1220741) (lf 3309941) (lf 945832894541742092) (lf 1220741)) (node (lf 7010591510958326464662) (lf 1008911880922071080) (lf 882803390479368242) (lf 7010591510958326464662)) (node (lf 16443482309) (lf 1135030265225117774) (lf 16443482309) (lf 16443482309)) (node (lf 136905775554745) (lf 1099000918181838922) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 121508719730837) (lf 1080971124630487086) (lf 7674728321559367811092) (lf 121508719730837)) (node (lf 1564735) (lf 9150485876150976970798) (lf 7305793462074738245692) (lf 1564735)) (node (lf 15101304989) (lf 1004411577950584844) (lf 15101304989) (lf 15101304989)) (node (lf 2056415) (lf 747678904554258440) (lf 2056415) (lf 2056415))) (node (node (lf 127005338443943) (lf 963883583041880142) (lf 101162049536036) (lf 127005338443943)) (node (lf 48933166964805) (lf 864791189114060854) (lf 936857580050448454) (lf 48933166964805)) (node (lf 16040911015) (lf 120952655151140) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 101162317971464) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 286725) (lf 3326245) (lf 936852081955274760) (lf 286725)) (node (lf 6715398561535624495238) (lf 1135020368882270286) (lf 909830483788398628) (lf 6715398561535624495238)) (node (lf 44535120453641) (lf 8855301946572114755638) (lf 945864780378947654) (lf 44535120453641)) (node (lf 66527500755017) (lf 12818677796) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13624500363) (lf 3178833) (lf 936825693676011532) (lf 13624500363)) (node (lf 7583686697) (lf 963856087936237596) (lf 909818391173873702) (lf 7583686697)) (node (lf 100949364644900102929465358) (lf 1008926176184057920) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1990771) (lf 990895278490615868) (lf 1990771) (lf 1990771))) (node (node (lf 5838921751) (lf 3449251) (lf 76973062422540) (lf 5838921751)) (node (lf 1515577) (lf 1008916278968647720) (lf 891810588660383794) (lf 1515577)) (node (lf 120960373522580) (lf 9298140915524447191126) (lf 120960373522580) (lf 120960373522580)) (node (lf 136905708437688) (lf 1004423677142073424) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 8117414157133615939724) (lf 107214866432052) (lf 882786898073387028) (lf 8117414157133615939724)) (node (lf 1581247) (lf 1116988373153185838) (lf 8117450201319434911804) (lf 1581247)) (node (lf 778331) (lf 76972190007308) (lf 778331) (lf 778331)) (node (lf 1958079) (lf 882786895388639240) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1335435) (lf 3424565) (lf 936857579513495560) (lf 1335435)) (node (lf 2751766537) (lf 1117024657037197347) (lf 1098986069003108388) (lf 2751766537)) (node (lf 114362699792580) (lf 7379562422871689527354) (lf 945866979670638666) (lf 114362699792580)) (node (lf 7181262891) (lf 105014501244966) (lf 7181262891) (lf 7181262891))) (node (node (lf 11745222795) (lf 3211609) (lf 801717706465624076) (lf 11745222795)) (node (lf 92487031319405306755432466) (lf 1135030261869674524) (lf 7305739408983605051434) (lf 92487031319405306755432466)) (node (lf 8781650092016033906830) (lf 7896134315027861192776) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 1004423676336767044) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12349341846) (lf 3441023) (lf 936830091722522644) (lf 12349341846)) (node (lf 16711622839) (lf 9298140890235679752232) (lf 945853784188928050) (lf 16711622839)) (node (lf 135804116066455) (lf 122605478772744) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250171) (lf 1098993765584724050) (lf 16846250171) (lf 16846250171))) (node (node (lf 1826977) (lf 900827140340645946) (lf 990873288056700948) (lf 1826977)) (node (lf 581699) (lf 9298239972726016966702) (lf 9002947960054632546364) (lf 581699)) (node (lf 942181) (lf 882786897200971796) (lf 942181) (lf 942181)) (node (lf 17249018049) (lf 108856349065224) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 10000375941) (lf 3440961) (lf 114356457701384) (lf 10000375941)) (node (lf 10994736881380318601250) (lf 1008901984511967260) (lf 990906273405468708) (lf 10994736881380318601250)) (node (lf 129206509461643) (lf 1008919578711539770) (lf 1098992666073038928) (lf 129206509461643)) (node (lf 1957999) (lf 105014769680426) (lf 1957999) (lf 1957999))) (node (node (lf 1812111379) (lf 3318163) (lf 7453367388276404027404) (lf 1812111379)) (node (lf 64324987412517) (lf 864783491727261736) (lf 990885382684606506) (lf 64324987412517)) (node (lf 1080987069898670280) (lf 963883575726948428) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1135043461982863588) (lf 122608834773062) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12550627467) (lf 123155771842588) (lf 7231925398996240449556) (lf 12550627467)) (node (lf 102816351084699) (lf 1135002771930906670) (lf 7453367412465659838520) (lf 102816351084699)) (node (lf 104576584825608357357895706) (lf 111057050353672) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067049149) (lf 120953527591004) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12953329821) (lf 123158187761728) (lf 91266444738596) (lf 12953329821)) (node (lf 1026930679425286276) (lf 123158187737140) (lf 9002902928456405270596) (lf 1026930679425286276)) (node (lf 1892515) (lf 81371108990996) (lf 1892515) (lf 1892515)) (node (lf 3408135) (lf 1098969576328445960) (lf 3408135) (lf 3408135)))) (node (node (node (lf 4899282953) (lf 3162443) (lf 6567707499954620760076) (lf 4899282953)) (node (lf 1540236) (lf 7379562406379015110684) (lf 6789203551122010554406) (lf 1540236)) (node (lf 59928551710733) (lf 981890277923455040) (lf 134148204101720) (lf 59928551710733)) (node (lf 1974385) (lf 1098983324385181746) (lf 1974385) (lf 1974385))) (node (node (lf 29139004465171) (lf 3260781) (lf 909804096448970764) (lf 29139004465171)) (node (lf 30239992635415) (lf 7379535391378320605224) (lf 9002839868166017318962) (lf 30239992635415)) (node (lf 16309248211) (lf 1135039055815114828) (lf 16309248211) (lf 16309248211)) (node (lf 9150697582724241866934) (lf 111057050468426) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 103914386186389) (lf 95668450787374) (lf 7305757411287486660628) (lf 103914386186389)) (node (lf 68723839311901) (lf 8043645202929371578414) (lf 936849884542795832) (lf 68723839311901)) (node (lf 68725718491165) (lf 7248535560) (lf 68725718491165) (lf 68725718491165)) (node (lf 1007711) (lf 846753699786227720) (lf 1007711) (lf 1007711))) (node (node (lf 10773348927598900822020) (lf 117658683621452) (lf 936846584397053988) (lf 10773348927598900822020)) (node (lf 113812943986823) (lf 123159932780596) (lf 107759388000324) (lf 113812943986823)) (node (lf 16443547845) (lf 111063492804644) (lf 16443547845) (lf 16443547845)) (node (lf 3326229) (lf 990889780730806280) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 286739) (lf 3309863) (lf 103361072824328) (lf 286739)) (node (lf 8486322024707295297670) (lf 1080981569252753494) (lf 990895278289027108) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 8855337975369133785142) (lf 1098987168514900038) (lf 48933703852101)) (node (lf 66527500509225) (lf 134148203995172) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 42333143932939) (lf 3293521) (lf 76972793561100) (lf 42333143932939)) (node (lf 532521) (lf 7896134290838605381660) (lf 990883183661350950) (lf 532521)) (node (lf 114912858300559) (lf 1080987068757049408) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852679219) (lf 891820484734795844) (lf 7852679219) (lf 7852679219))) (node (node (lf 1761431) (lf 3187075) (lf 9003001976861882023948) (lf 1761431)) (node (lf 35737953558569) (lf 963862685006004264) (lf 7674755359649806499890) (lf 35737953558569)) (node (lf 134155184144532) (lf 1080987070501879898) (lf 134155184144532) (lf 134155184144532)) (node (lf 8389615731) (lf 122609506025552) (lf 8389615731) (lf 8389615731))) (node (node (lf 270359) (lf 117660831105076) (lf 8117459186528457113620) (lf 270359)) (node (lf 1581121) (lf 1008919577906233390) (lf 891816086218522684) (lf 1581121)) (node (lf 1827035) (lf 76972794044428) (lf 1827035) (lf 1827035)) (node (lf 8658067577) (lf 945837291111350280) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 7158066364012550996100) (lf 3473719) (lf 108858631045128) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 6715371533333206204444) (lf 108858631045156) (lf 57727112224777)) (node (lf 13960290500) (lf 1008911882130030650) (lf 111057922883658) (lf 13960290500)) (node (lf 16846250155) (lf 105014501376038) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892968591) (lf 3342681) (lf 7305739392490930634764) (lf 13892968591)) (node (lf 1089973376620322978) (lf 6862972514117985091624) (lf 882798991359115306) (lf 1089973376620322978)) (node (lf 62127843434569) (lf 8043744296414825070664) (lf 62127843434569) (lf 62127843434569)) (node (lf 13724936103172250681444) (lf 122608700686404) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1946378251) (lf 878294296783290396) (lf 81371108507668) (lf 1946378251)) (node (lf 16711622825) (lf 9150666016837537234984) (lf 990889780731117618) (lf 16711622825)) (node (lf 1108007568553853078) (lf 105014500835336) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727732084845) (lf 12818645080) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1826971) (lf 123158390063162) (lf 990873288862040084) (lf 1826971)) (node (lf 1630403) (lf 1080963973643681844) (lf 990895279094595644) (lf 1630403)) (node (lf 942187) (lf 1004413777510744084) (lf 942187) (lf 942187)) (node (lf 9482761497348356702400) (lf 120952453365768) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1105927) (lf 3178821) (lf 1098993765584617480) (lf 1105927)) (node (lf 11745452171) (lf 837755296490618908) (lf 115455700910116) (lf 11745452171)) (node (lf 1053955576127045770) (lf 8855419042361449857082) (lf 114356457898064) (lf 1053955576127045770)) (node (lf 7449927727) (lf 882803389875388466) (lf 7449927727) (lf 7449927727))) (node (node (lf 5570453523) (lf 3228003) (lf 8117450174931155845132) (lf 5570453523)) (node (lf 64325524332597) (lf 981877083783725096) (lf 990885383758381098) (lf 64325524332597)) (node (lf 1080987069898670280) (lf 981902372551442508) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 8121147479) (lf 108858631249990) (lf 8121147479) (lf 8121147479))) (node (node (lf 1286173) (lf 1135014318951071772) (lf 7748434233061047418900) (lf 1286173)) (node (lf 9224227824150620029082) (lf 1008906383766503470) (lf 8117450199120411656248) (lf 9224227824150620029082)) (node (lf 121510733373595) (lf 115455096930312) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104664395965) (lf 12818677864) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15101075617) (lf 1080971125838446656) (lf 909820588183601188) (lf 15101075617)) (node (lf 56630687899719) (lf 123158724673588) (lf 8117477227315245695044) (lf 56630687899719)) (node (lf 8929278100447367282850) (lf 122606686879780) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 909820588183601160) (lf 3293449) (lf 3293449)))) (node (node (node (lf 5033271307) (lf 3293515) (lf 7453151215494289850380) (lf 5033271307)) (node (lf 7449468967) (lf 1008911880116764700) (lf 828753597881057318) (lf 7449468967)) (node (lf 59929625501773) (lf 1135012667535753280) (lf 134148204101736) (lf 59929625501773)) (node (lf 7584194665) (lf 1004417078461595704) (lf 7584194665) (lf 7584194665))) (node (node (lf 1243022085866012676) (lf 3457393) (lf 7748569336651822268428) (lf 1243022085866012676)) (node (lf 101717107957927) (lf 9150422822457658785832) (lf 846774593460338738) (lf 101717107957927)) (node (lf 8929206034056095482002) (lf 8855401038958056620110) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077785) (lf 111063493050442) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 88521223348365) (lf 878307492130979886) (lf 846758099712180244) (lf 88521223348365)) (node (lf 12685107357) (lf 9298023799943902789678) (lf 990893079266000952) (lf 12685107357)) (node (lf 15101305051) (lf 666609717040283660) (lf 15101305051) (lf 15101305051)) (node (lf 2105595) (lf 936825693675814920) (lf 2105595) (lf 2105595))) (node (node (lf 30239724199943) (lf 15033720908) (lf 97863514603556) (lf 30239724199943)) (node (lf 8486466157489772093634) (lf 138553498501172) (lf 107759388131396) (lf 8486466157489772093634)) (node (lf 7986815079) (lf 115461539381284) (lf 7986815079) (lf 7986815079)) (node (lf 3473693) (lf 846777889042399240) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 909834881834975240) (lf 1204357)) (node (lf 22542605918217) (lf 123159933378650) (lf 891820483057057828) (lf 22542605918217)) (node (lf 48933166948361) (lf 1135007169977614390) (lf 1098987168515031110) (lf 48933166948361)) (node (lf 108807751456828358694338600) (lf 860288695038050342) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10537246853) (lf 3227987) (lf 6789203536828359393292) (lf 10537246853)) (node (lf 1466419) (lf 9298086840443081441308) (lf 990883184735125542) (lf 1466419)) (node (lf 131405532717255) (lf 9298239982621621616704) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 1004413780731969604) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429642887) (lf 3416479) (lf 747678904554389524) (lf 14429642887)) (node (lf 66524816023605) (lf 1134999473396219944) (lf 909824988243640370) (lf 66524816023605)) (node (lf 48934106587159) (lf 1117024664016584816) (lf 48934106587159) (lf 48934106587159)) (node (lf 8255135803) (lf 990907373118521426) (lf 8255135803) (lf 8255135803))) (node (node (lf 778267) (lf 878307492667850806) (lf 7748542319452104507412) (lf 778267)) (node (lf 141300197728441) (lf 8855401021365870575662) (lf 909830484728037436) (lf 141300197728441)) (node (lf 123709890896033) (lf 1099000914021089292) (lf 123709890896033) (lf 123709890896033)) (node (lf 8658034753) (lf 81371108376584) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2483101701) (lf 3359035) (lf 111056580591624) (lf 2483101701)) (node (lf 57728185999369) (lf 8043537106642709839900) (lf 945866977925742628) (lf 57728185999369)) (node (lf 58829979639883) (lf 900822185156345914) (lf 111057923014730) (lf 58829979639883)) (node (lf 68726792478797) (lf 1098983323579875366) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 106505) (lf 3473755) (lf 828739303156154380) (lf 106505)) (node (lf 33538930286643) (lf 7600842277067709333544) (lf 9002902914162754109482) (lf 33538930286643)) (node (lf 5436448841) (lf 1008926176720928840) (lf 5436448841) (lf 5436448841)) (node (lf 13724936103172250566708) (lf 1098986074036666436) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 3959644171) (lf 864776894858919964) (lf 9002758786880050085908) (lf 3959644171)) (node (lf 94902964506261946789871642) (lf 864786790262145070) (lf 990889781804892210) (lf 94902964506261946789871642)) (node (lf 189121973370952) (lf 122607492284424) (lf 189121973370952) (lf 189121973370952)) (node (lf 68726792364093) (lf 14966161496) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1564815) (lf 900825483422752832) (lf 1098959680724336660) (lf 1564815)) (node (lf 11953940561512800755778) (lf 1080966172666970164) (lf 1098981670956892220) (lf 11953940561512800755778)) (node (lf 1892581) (lf 81370236518420) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 801731996492808200) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 134148203937800) (lf 4765048839)) (node (lf 102816082649227) (lf 123155771719708) (lf 7248478244) (lf 102816082649227)) (node (lf 51132727140427) (lf 7896107289032050409536) (lf 990907373722501202) (lf 51132727140427)) (node (lf 16175194319) (lf 105015306551346) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161191059) (lf 3178857) (lf 7674737324360576057356) (lf 14161191059)) (node (lf 33538661720085) (lf 1134999473396023336) (lf 6936804531906789441586) (lf 33538661720085)) (node (lf 12470512453668972421186) (lf 1135024762163740748) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130803) (lf 122608834936902) (lf 16712130803) (lf 16712130803))) (node (node (lf 33537050976269) (lf 878307491728326696) (lf 801722104780570644) (lf 33537050976269)) (node (lf 35738222026805) (lf 7084387489496965791790) (lf 891813887195267128) (lf 35738222026805)) (node (lf 8191345281055680184474) (lf 14965997576) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1139548161054572732) (lf 134148204068959) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 417827) (lf 981894683016511560) (lf 990885382684229668) (lf 417827)) (node (lf 56630687883271) (lf 15033008180) (lf 8117504248913009967172) (lf 56630687883271)) (node (lf 7047258181) (lf 122607492284452) (lf 7047258181) (lf 7047258181)) (node (lf 3375377) (lf 93465736462344) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9597722763) (lf 3457357) (lf 666609717644263436) (lf 9597722763)) (node (lf 131403384971407) (lf 900805692481929244) (lf 9002857875967457067046) (lf 131403384971407)) (node (lf 51132458639373) (lf 8855365002464456196160) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584161873) (lf 101162049855544) (lf 7584161873) (lf 7584161873))) (node (node (lf 1220755) (lf 3178869) (lf 936825695555420172) (lf 1220755)) (node (lf 135802102669479) (lf 7600923341861002149928) (lf 7674728338052042227762) (lf 135802102669479)) (node (lf 16443400389) (lf 9298140911126400680014) (lf 16443400389) (lf 16443400389)) (node (lf 66527500640313) (lf 111057922941002) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 121508719763613) (lf 963877534318641198) (lf 9002857866071852417044) (lf 121508719763613)) (node (lf 139101174472861) (lf 8043681231726390607918) (lf 990893080071340088) (lf 139101174472861)) (node (lf 14832853149) (lf 882782499154460684) (lf 14832853149) (lf 14832853149)) (node (lf 2105535) (lf 76973061799944) (lf 2105535) (lf 2105535))) (node (node (lf 88859811084653856798556166) (lf 136352529055820) (lf 936849882931986468) (lf 88859811084653856798556166)) (node (lf 8486466157489704943750) (lf 7084387493895012302902) (lf 909835983359918150) (lf 8486466157489704943750)) (node (lf 7986798631) (lf 6376063012) (lf 7986798631) (lf 7986798631)) (node (lf 3408159) (lf 101160975794184) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204359) (lf 3244337) (lf 107759119400968) (lf 1204359)) (node (lf 31338833174537) (lf 131956429054064) (lf 107758045659172) (lf 31338833174537)) (node (lf 57729796874249) (lf 9150548930943806783542) (lf 936859780147445834) (lf 57729796874249)) (node (lf 7449976939) (lf 1004410480183771174) (lf 7449976939) (lf 7449976939))) (node (node (lf 647183) (lf 3424599) (lf 7674647252368028483596) (lf 647183)) (node (lf 63225878470707) (lf 9298122869240100470812) (lf 1098969576329019430) (lf 63225878470707)) (node (lf 8781650092566125297862) (lf 981894675969966152) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577880243) (lf 107758515585092) (lf 16577880243) (lf 16577880243))) (node (node (lf 101165808402580) (lf 3539325) (lf 846758097832935444) (lf 101165808402580)) (node (lf 106115288719529) (lf 1008923975550156840) (lf 936846584934170674) (lf 106115288719529)) (node (lf 103367511432038939215052822) (lf 12818677855) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980598971) (lf 122609640210514) (lf 16980598971) (lf 16980598971))) (node (node (lf 1319067) (lf 123158390030390) (lf 9002920916466635718676) (lf 1319067)) (node (lf 1153027620231151776) (lf 1080987067549089838) (lf 9002920938456868274236) (lf 1153027620231151776)) (node (lf 9445746397716005126304) (lf 860278798225293332) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 17249050849) (lf 97859890610184) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630618117) (lf 3522875) (lf 1098989367538040840) (lf 4630618117)) (node (lf 12349415590) (lf 9297915703657241051164) (lf 111057922768932) (lf 12349415590)) (node (lf 99740291233316286277107722) (lf 9298059835337991585850) (lf 945870277937086544) (lf 99740291233316286277107722)) (node (lf 13429734148749317144652) (lf 891817740988891178) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 663561) (lf 3244381) (lf 846753702739410956) (lf 663561)) (node (lf 33538661834789) (lf 9150368779262130241576) (lf 936842187961401386) (lf 33538661834789)) (node (lf 123709085573321) (lf 1117015866312949832) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104933028069) (lf 945864786217418822) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12550643867) (lf 927848736091652124) (lf 7748398204264028389396) (lf 12550643867)) (node (lf 103916399648939) (lf 963865983540690990) (lf 1098976173398786098) (lf 103916399648939)) (node (lf 1794139) (lf 108864469516296) (lf 1794139) (lf 1794139)) (node (lf 114852565098911132447113276) (lf 120953259130943) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 270365) (lf 963877535526600768) (lf 882796790993436708) (lf 270365)) (node (lf 11953940561512599404548) (lf 105558217064500) (lf 891820484265033796) (lf 11953940561512599404548)) (node (lf 1876131) (lf 1004423673115541524) (lf 1876131) (lf 1876131)) (node (lf 3293443) (lf 945847186716147720) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208417415) (lf 3260743) (lf 7248609288) (lf 11208417415)) (node (lf 1540266) (lf 7084387479601361141788) (lf 1098999263142838308) (lf 1540266)) (node (lf 59928551710789) (lf 9150485886046581620800) (lf 120953527566424) (lf 59928551710789)) (node (lf 16040911055) (lf 105015306682418) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161240211) (lf 3342697) (lf 891789699281633292) (lf 14161240211)) (node (lf 93089501971846011145191444) (lf 1008906383363850280) (lf 7674674294856513683506) (lf 93089501971846011145191444)) (node (lf 102158438020456222074355730) (lf 131956428636236) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880279) (lf 936859779543466058) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127663781805736280084) (lf 123158389915688) (lf 828743702276407316) (lf 85837127663781805736280084)) (node (lf 68723570860085) (lf 7379562416274619760686) (lf 909828286778523704) (lf 68723570860085)) (node (lf 1810525) (lf 12818645000) (lf 1810525) (lf 1810525)) (node (lf 1056879) (lf 666609712007053320) (lf 1056879) (lf 1056879))) (node (node (lf 10773132748219717271556) (lf 1117002666804314147) (lf 846774590507466788) (lf 10773132748219717271556)) (node (lf 98531217821732469624815622) (lf 1080977167783411764) (lf 945863681135755332) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 122608700391460) (lf 7315693605) (lf 7315693605)) (node (lf 3178773) (lf 909824986230177800) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11476787339) (lf 3440975) (lf 846753699786424332) (lf 11476787339)) (node (lf 1071961176664227982) (lf 1008916278163341340) (lf 882796793409601574) (lf 1071961176664227982)) (node (lf 100344827939109294114897932) (lf 1008923977160769600) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175186128) (lf 1004413780195098684) (lf 16175186128) (lf 16175186128))) (node (node (lf 1237015) (lf 3252619) (lf 945832894810177548) (lf 1237015)) (node (lf 9076653869361651925158) (lf 8855301938875533361192) (lf 882803390747803698) (lf 9076653869361651925158)) (node (lf 14832672917) (lf 9150666037728258162766) (lf 14832672917) (lf 14832672917)) (node (lf 141303956283577) (lf 945870277333106768) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121508719730829) (lf 1116988376039227438) (lf 7748515297854340235284) (lf 121508719730829)) (node (lf 532543) (lf 9298059828740921819182) (lf 7453367414664683094076) (lf 532543)) (node (lf 139103322218653) (lf 909804096918732812) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023663) (lf 765693303332175880) (lf 2023663) (lf 2023663))) (node (node (lf 100616656707719) (lf 981897979403911246) (lf 101162317971492) (lf 100616656707719)) (node (lf 57729259987013) (lf 7600923349557583544374) (lf 8117504250012521594950) (lf 57729259987013)) (node (lf 16577781959) (lf 122610311200804) (lf 16577781959) (lf 16577781959)) (node (lf 3195173) (lf 1098979471933243400) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p33802 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x54761d7805d015e0fdaa8dc2ef2911546603e844caa2f050409e844caa2b164408a802f027606ea3f5c9170fd5544e08781268e331c6c38c85ce84170764105551180fa113aa44c1d92911542ea8893db2a164f22a88d51108c2117c87b5511a84211e4871550f870e0e82a86c1330a8d542e233845f2191128e2c980af0945542603e8450aa0f1c842738558aa0318b42e754ffa9fe4f6c23b90f6a9ff11d423d90c8a9fb43cca25847927ad53e61ba8752a9bf011c068802ea99304340e58321024d4dd638b813906754db6329878a93f316342be859c91cb012c1e348d9839e0e820c5c6a501c20ac20c4c189033e062a3f1c5d903c91f362fc805707bd1f163ff87bd92221f323dcc6590d01078e0f193708f67011c04c41e39fee47ec11787c50f664d742e893730c4651f440087b911ca078c337863c83c73fdc8fd822f0f8a174446c937328fa200c3de87e303c627e49ba515d803a02624fcc73126de13c427f936d22ba27ce06582dd01dd23660f185e890b7134c282470b851a1852383c70b0ee21c1a3e2c03723f51ecea7c81e326ea16f42dc87b3074e0eac9ab936d26e6114422785490aa2122c9b793630e6211bc33689f913e61ede3ce87508f6753e47fb85d10b7a16e4a64934d23f64dcc117844f29fa42dc024947d0ffa201c3d987c5113a216c3db94df26c51ede3368ff7083e16f42dc94f908a214fc2e885bf0ffe20043db87b911b2239430a85a90b5617c42f9935724da018c01780c30c7e11bc9b7854909ba4db2a7ec22f28fa1ff43d9885b29be02e49b154dfa9be122c2069356a9d7536c40054c9a9f216f42dc84512992078ca7c8ff7083253f442787b310b60ed42de85b90b6e113ca6f842f0a0a1384a7f804f00aa53aaa7fc3b51fee1064a7e884f0f66216ca6f842f090221443db87cd29363fdc2de85b726ae0fd4031926d044601a2a64c1e326ea53e47fb841929fa213c3d9889310b60ed42de85b929fe53248ae844f29be4d8c217950108da42dca82c0472a0705ec04c55018ade3282a7fd4f90b7a16e422854fd8ba20ef2a7dc22f28f953e603e94d8a9ef1cc423d8642a9eb529442754f38e621ad2a78c1d1007a079aa77c6230c7d53b60e882d903cd53ae1fa9356a9d3072c09154e7838a048aa72c64329c3214ca6dc8ff11c9534e16c88118e661ad20f1d37303c6534c8fd85e7269a01142e894e28f83536c40841e3a3f6179c9a68045074a4dcc2e894e10f820eec1fc81e28f8347ec2f3934d008a174442b87c1100a538e114947ca9c3117c23c935d00fa42daa69c8050f82215c3fe87b310b647ec2f3934d008a0e949b885d10b7a16e4a6983bb08be11ac9ae93631fee113ca6fc48109164d5c2f8805507b9534e2f392aba69a4dc420c8ff690cf1b9408c830083c7219c9ae94df10ae1f0440285d103c5219e9b894d329c2213c3d98867074a16dc0358029003a0ffc9ab83f3090210f431392ab00f65366a6c90b68c1b51f4306863ea9c30e942e883bea9bf0e942e8807d216e00fc1df54dd90ce536e487884ea9b302dc7fb54d78cce132a0f1c07d216e00fc04392ab03aa535c0f191faa9af019c7fb54d590ce243c3fe54d380723fdaa68c6a30e520acaa67c0cb01e153362f182dd03cd532e37281190a59532629f854926da531e1d5868d01961372a62c0f12987200c47587e2a983200c3de87e301dd52fe0ce88b3122e1fdaa5ec049078d52ee32b8680a973196413f54b79052248c48054b58e3a1562a59c1a7034214b43c584e30c5e173aa57c58d0b4119161d894ae8c8319142d286408d0b047408d81ba8cff19fc3b98684a963188c2318642a95f18c4043844e81a716a430a40d181a603440dd54a39042243c47b4809a9462022251c663094552b61d6842509160f1c2dc844e84fb0e3413e54778b26198c253475982ca05bc04a81bb01a251da3abc7570ede1d62a3bc1d9013200bc0b2816f28ed52160ee9484a957109489c54a98b26128a430c8c710c1529e4878866a94b1ecc42d54a3921e235a43bc8f110ed52863128623239d527e4878810800f001c00186250491527608781ba91331ef444c549b8be20f72a4cc7b711b1525e30b85ab0d5d21763db885ca92b21ac47f8896a92721bc40b4279871a09e2437c7c110dd202e4058911102552464878808902b23fc40a548f8be6185a3edc8f10fb504560898117005d044608a8111005d52360858109005d0e7e1c3839ea9171c740a08558a913018c106548781aa0ac2571c7770ee6093c13e4ad995b20c5c184831515c52b6656c8c0906162c0256cc30d06322b62a42c0d50d360ac2a40c10d024d4d86a40936108f24d1aa40c46708c24d4aa3fc3ff08321054815547d83a2078a84cc1d90b860aac10742b7856e51fca3e507fa13241fc16390c2a8ff520490a82b925e50adea3f82cf056e0b2c8f954838eee1dbc09f834ea9030af416991de92fb25f44e7896f851a25ba4bec293051225f2a3ed47d28ff51fc16182d923b951fe90082bf25cd51f68fa92d7058e4d0aa3dc6730cee4ed2257d47d28f632842578ccaa8fb337c25b8cbca8f712d42558caaa8f3016ca3bc05f037551d6191810d02490ee61d283b8a8e751cca3a8033006e4192a3ad4731ef600f47af5473806a00ec0208f60a8e351c4883847728bd51c623c84752205) (ReplayFast.packedGroup 6 0xa9a1c9c37f07250eee1d283ba909b010c1dc43b7874a0eda1dfc3a5077d136e1d584da87b70e9c1ed43dd874e0f721f0c3a707c1135e1d584d689bf0eac26f44d9875613622a3c5870a8d121e2c584868a87161c2a147c9909a1f22425c84d109520fe426883e90672134419481b909a206a0cec8c903391fc646487f090f3232443c48839192220a420c8c911711f7646487dc8023210400848079082201a3eac8410fa91f4642087d09047210441147bf918e1efa461c8c7118522b646388ac911f231c44747d3918e1f4a44dc8c711351f0e47887c291df23c4477488191e22202432c8f110c9233e48388ce904f241c413489f920e227a47dc917122922ce48b88b290eb245c43a4839922e20e2468c92311a11f1e49187c69163248c458487b924621ea41bc923106d20a6491882891d723ac47d48c191d62302455c8eb115520d64758834917f23fc45f488b91fe222a435c8ff10d5207e47f881e914f244445348899222222240ec91110391fee48787fa8f63243c3d84893921e224a3b6c9290ed923d6496876c91e724943b648d592561db2469c9270ed92346490876c8d2723d434948cf91e61a4a2dac8d10b69233646785b4919723342da47fb919616d23fcc8d50b691fd646985b4833b1fe40ce47c98ff606723e3c7f5033901663e380588f871f2402c40118f8600423dfc7bf00211eee3dd80108f6b1ed400847b18f62004219bc381066d0cee1c0833a867b0e0419e45458b0e151228dc5890a3514762c4851c8a431624290451f8b12147a242c58b090912262c5848888770ea421d443f875210fa21cc3a9087113761d584dcab2f0e24acb54b58b1e52d22d0c58d0b410e860e783a0aaff1634abf55538b22554aac1c1db2b0555ce1c49572aa37180ca8d554b8c4e552aa8bc3b12a2d54661d89518aa471a94a91550987625422a78c5df29e127e60e489f8a9a30774a68537587024dd2a88c3b12a211f361d387cc91cb0eb447254bd875a52f2a83c58f2a0d52e61c694b8a91715e4a45427b871a09ea140c38d0501129e2c984a6878f0eb41e345558b1e1552229c3b108a511361d8844c88970ec4225548783ba521a250c5930941127e2c9849e894b164c25242ff87160bfa181c38b06050c161c5830486a70e241a9434d87120d321a5c389069508360ec820c84130764104420f83b2083a156c1dd05590ac60ee82b089df0ecc277420783b2081a1fac3af07e914c62c885308a5f1644297452d8b2214b217ec38b05f90c061c5830095c7029c57142b583ba0ad2157c1dd055d0ace0ee82b284b3076c12c43f7875e0fda1f9c3af07e50fbe1d783ee87e30ebc1f8444f8762113a228c3b108a114a62c885288a571644295439b870e0e6a1cec38707390e661c383988b3b16342ce455d8b1e15722acc58f0ab1155e2c785568ab7163c2ad459b8b1a166a2ccc58d0b31167e2c6859eab4b0ebcad255a1864e56821bbc1c706ed532e2c894ca831707740c548678716219aae4c58d0b420a445f855c7a91210aa3fbc7f70339571602183bc8fcb231c3f280eeab87170c36355c1821e0482450c8c9114120b6483882cab7f0a3c5e554a3a9460a92ad8d5b10d6556f632c867cab7356e45e555bb821a0cc409255b9851e2b52adbc1c5024156d609f8180ab671acc1de95b190ae23f2ad7c0c92a8156b60e5839eab57550c47e55a9839a049aad3c06308555696031860307ed568e05580a7005d0ef61d283bcab430e2c36e810d0601567e2bd859cab3b043cac4559b83820d64accc13102bd1fce42687f2ab2f1c7c1a655958caa194c2e755938716043417e4905920e2412ac8c7710ef21d42aa0c3a5008603bcaa083bcab1f0ecc1d6850aab1b04f404a8180ab171e743a955898b221b8c1f4852eab0f07340915585885610bc24583f6ab070ec431885ceab0316340e6879f0b390d3e1c4834eaaff07342ce557d8c4a01b42da824911aa20664208818aaf707140d48184aaf318042fe878aaaef09341a642a583ae0a92abac28d16d955ce38f834ea6db1e749b655718be20154ab7c6172adb01a446e87cf918e1f3aab5c10d06050d461c48350aad30e2438f8350aacf1e3c355873a84ff0e3413f5565870e071c1cc556384f65586330865d0b9d14ee289853aaabf0754036824a8b4313143d485a0aab710bc215849107ed4efeaad93e5081a4efaaadc4190802502a1d0c7ad07415566aac955b219e117c886555baab2556c22e90d2aabb10642eb83bcaab7118caacd0ed21d211d4863555796fa0a2462f55558ef21dbc3845553821e14b2aa8c46508c24fb2aa7c03f2a9155360cf81a90241552e0ea8075049555262ee83be90af231c42b5547833e06a409355458196010416e94c12999550e46387e4aa8321643f3c8410fcd54fe23a84771eed1cae2e085c30e5552263019488aa7b1e843aa553b8f5a073c1cf48ed922a245c476437786ee1e841cf55398f260e4aa9bc0950eb2016c0175535874a11ac2ee83baaa67176c01b94ecaa63177c31281d500da53c4124952fa93e1ff2a96c3af0b2616441fb55278f5a549aa95c075049154a6127825108a120864878820aa4f16340e785a0aa4b54942f185df27e5549691285db244d04a6113821b237d049609281a10251548e07084ee85d70e0c17555218f7a2142a8fc0390775)) (q (ReplayFast.packedGroup 6 0x130cb1956e186ca2482b6fc3810e2a2342b6ed6dd177a0d6c5da56dd86be0d9461356db86b6041c36a829906120bac490882910855b6602283b72daf57b4a3e56d583b6076413d56d38f4619f2b0ec6a32c395b463688299061a0ba2b67c7150e79593e01795a32c9d5b3602081dead9702440df8160ad93179ca5e56c784fa09fc12881fd0b9d5b163b8852ead8706a42ae561f814a587ab60c8990b695afe266842ead7b554cb5dc7710efe19f2b5cc1cb07315ade03487c503c95ad60a587290ab15ace3cd86c10e095ac63d28704ad5f15f4b56c7a52b0904be047812f02c15aae098871506755aa61b89568ad4f0dcc1cf569d8daa041c176432b86565a72b52c82d10752f6e2b38bdaad47201c3fc56a1a0be089c930569f8bca0ef2b4ec7a72a1d2f6e1b08bdaad375a6c11a822723f95a6e7fd82291f41537e03d81db29bd5a6636882ecad2f13cc2ae56958d9e1bea9e7d55912524f3c23c943481b7037c06d81baad2713a42c1560995da2cc4b048a3aad2350bc883846127cd5a3e2708528a8e351c49f14c4f8e2a1c4c627568d839215f42cd568b871204fc0dd5689827e0d42b43c1f905015a1633180af0949596e083965aad0759a415b568190722112b3fc717177158b609f962c920f198c09680af04fe241c0fd81fd07ea129ab3ec1070daa067441882eaacf702ac100827eacf303dc07e802eacef1384296566dacda0514156565d8cc65972b36c18b2cda0abab3ac7ad0b3959ce1b9953aace31c4c39e566f954a159c670566d8d461562370c77929a20c0217ec2fd0dc20acab35c29926e959960839664acd303541565667823214bab32c58907021b5414c82eb106623d2b31c09f013a2e42b30d5a304fd597e1d983b10aad5976057827eacb71b541755659824e049407e948cabff57fc43f56578ede1dcc2ad9655835652a2b29cbd302c159463f8883c97b704c438a8bdb02c157c632495f0ac9f093c13e564d821e54e2b25c1ab0ab55926a4c88caac8f07e413d82790efe06c4181564589c2532ab18c36b2c6155de126812d815e55da073c0e70259590ea4c8850ac831ea4340563f8392168228bc84102661c4c0ce85170a8958f6a44842cac775234093563987c6109ab1bc1610fe22122b1ad5ed077915fe3cf857eac671ea4a575631ac1e09341cf819f0346582ab17c77b2ba557463cf95d0ac5b0934ab456078262581ab15c10f0a5d581e1b09606ac5322cc43e5627879210aab12c79d0cf90976126825cac471b7c3c556218866587e3288486ac3b1a7c3c5561b8f560e7ab0cc6172c1b52643ff55b9827e58325f8c62f04b12fb6270855917971de42964b458e3a15c43aa47d997da56e45f887d92a762f2c1448b452c2f1ea4ade5615849a574c0d59568ab731f64a9d95b8ab5b1eacad656138f3a56f2b08c7a12b59583e126876f0ee60d440d595d2ac1b0934b05d5d30ef60d42b04c1312c0f1c5419e549d8b225272b02c8fb1089580e07c80f5005d580644188d4abff227c28f55fd8f5a5542afdc0fb024957e607d95f7aa9a576aafac4e12aa557cea4c88e2abe310c424355ef83d208eaaf6c80710b157ae2b8859cabd31c5c2198546abcf044418155e5814a1222af1c7ab2aa15786394855caaa3072caa8412d825a057aae4c4e10ab9047e0d181b1023d56feadf85308fb31f645f6559f821a0c0246cc6492b911f66acf87a90fb22f2c14495bd16891f663ec838706522362acfcbf12b3e1eb4adc55d3849a09f2acfd59f17e156fe0c58352ab3f567cadcc2931795567e3ec81cf2aa30ca4a874bf58296156a5f0c7eb0fed2f6e39e8bd38fe6247a5dcc1390a8d2b560d181b102411f663ec8bec94b70f942e747d9ab3e56e45fa952715aa56fc56a95512ba62f6c2628bd309862f8404f87d906e6296a3ecc06706aa159c0df809101821f643f5816102622ee41b595be8aff07242bf859eaaa32f6caa884b717a5577e30183f4abbb53ac32155db838a03ec0c155d982961ca42ad55d787c61282aeac33d048609f2ae9cbf105222b523eec7dd109157462bf9584ab9f039409055cd821a0cc2ae5c10d0245572604f8486ab3f2b541478375179556160e4859caafb196413e55778cc609f2ab8c08904c155ae44c8854aac703ec090555d91f623caaa8d55115a90e861c383a0aaa30734ae4554f90ae1fd2aa4c8190ff155160ce88d4aa730f8c29748ff8e2623faa9bc0a704f154ae32c827aaa53038435282b2aa3f23ec3a0550d8e76176c39e54b383b652caa7fc0472a6d53f61d89584a9ef0754abe54978baa525aa79c38b2ad553b61c69562a9c71034ab854d3806a03baa66c5db29e5526e2f194d2a6db176ca7b492da9fe53f2495c58d2b3d24a62339550924f11e4aa749258072557238dc71b26d9248e1c6957692430dfca9c491783a2551248ac3a52a9124461d2951e921f189ca954907876254a247fc5872a1923663d488d891e30e9ca4d48c980825332463c5e329d91f8e0e887e291731764a7141df83a2077a123c1d5048d092e0ea824a849307541244441875211021ecc3a707b10f7e1d383de85db0e0c17641f583a607d20fbc1d303ed07ce0e981f2887b0ea421e42e987060ba219cc381067109c61c2827083cb07440f241e183a20782122c1d50489079e0e881e68553075c15442a783ae) (ReplayFast.packedGroup 6 0xe3476cc2af055a170c761c01f041d37ee1c4838b1bf53ade1c4838b1d6e37347264dfb9ca2373476c4d5f87120e2c7aa8dcd1cbd0a8e1518eab1a9b35346af4d8d80f609626a6d70b1d9a100402a8e01008a3d3c1c5838d044e51f43fe8805294a215c48880b708ea117c6c68f411dde01f4a668d4d041e004c04c8d5982fe097a6a6c5c10bd6544469fc48107b918361fe8f2e85470a8c6fd8d391aca0a6c6a294cd0c1a1894699460d853635143fc8691008a5c2c1c5838d1d86084410382090c1a00742e08d3f1a9a529422883ff109e15241dd84751ab13b0e022970b1a7e0ffc706d63528f91fe614d8045074a2fe40eb88cb0ff22174403860d042251f2306d70b07160e341038209009e00742e08d3f1a8a113c1ff829d890223c214dc045074a2fe40eb845f0c460a7414d87f50ff2233442b880729b618341dd4bf9ae1617c469f429d8c46117c02281e71002536c70d429b87120e2c14e829b17f137ee69482a383ae5c2c1c4838b071a3b0c108822f040e08246ed8de11c1a381c027801d0b8217ac1d28039083209646e886250542379c227848111e2529442e884f119624443488dfb1bdd0a8631283a503ae0e241c5845f00ea0eec42787fb0f620a8c1508bf89d875c2c76197271d1a3784769972b88320114a3e88050ffe1f3ca4c866f07160e3430a85eb041e5ca60278068ae4f277c6ed8e071c8e5c9c6f34e478072103402a845f1c8d5c9e01c85f1081a01541d381d7299a37443128c3d0fea1a446f78dfb1c8f391c1dd4dfb88ea13cc6fd57258b82083a61ec039081a015461e571f80725c7ab91c0551b755c7e206971780aa5c5a4efc037081a277aa66c389071a3d6e318808704b13ce63ff94991deb19bc30a4ec39d6e3b6470680451ccf10644ef4e4790b21f4403449df80aa32d23dec7bd0782277a6fac5f1074e3bd26b4c4590c7d277e697970b0f7a17442f3838d071616dc1048211041e0e242dc801d04b216ec00f82b51ad2013c4ef8f2f1d860e241c682591bea391a72bd6e3299937d66fa840d006e3ce40ea85f1074e399c72b82c70fc61ff477ad4a50ff623c431386250902113c77a4e678d1e395a6b4cd691aca34fc6af8d291a6634d431283a70be2074434782c70ff61ff40f049df87120e3412c82112e16277c6b48d651a7e357c6948d331a6a18941d385f108121bbc0e8868f194b592430b49dfae1632943c181b30a5e0844b8f840b13be399c2f886ef1c1a3d6c01b866f1172583430a4e679c0236ee01b8cb5ae2e51f261ec7cf00d1277e20587770f061c041c481b3034a0e2c65a89df187a30442898dbb1e36392e27c81209b77102c1d38389071a09642f8861711ae52944788481089e36ec7338f5b1c960a7c31287fa9b77102c2f8861711b623acb908def1bce381c6ea84f909e2118cb888dbaae4300dca71571f9d9a37847288ed9006e1a3c16386ef0d665b8c3f14ca58eee1e0c380971f2e423b3476c84210dde3292b90c777034a102cb7284ff0b3a3282b8fc7770f061c046b48d3f1abe1bbc2048ca48f7b1ef4697571d85260a345b0571b8b82113ab8cc5c305691ef60d981a502421ef4472571587120e2c6e657118baa0b24b884f2587be16ac26d4d5389b6313644c885e983f1764b0c87e28f7b1e0cb8581b30a5e0e243bb81a507160e1c09381210a0613e4380966906620844b8e87bd1abe5c6c6a947bd8eee1e0c38083f900aa1ef47978f391cae37d416380372e311ef61c4838b0f7a00dc7008e0d1bde375437785130fb2313414c8c1e8f7b015403487bd0ffe3c947aa8e011cbe178c16381e49e4b015403487cb294a17c4b8a83df0a263c92b8ec7770f061c04b8e8ec2ae3735a469a971b1a515c767668de11ca23b64b8dc6ef058e1f62b8cc7e32e2f1f1403457158baa1bbca7157138b1602940ce56f981920b14b7c54d78902535ab88c68f2df95c3e44d8804ae1b12dc2568caaae170e2c1c697098c06018c10757078ffa2004a5394db087a12cc31f47d380de20143e98092ae0b122c32257038be20f62b80c5492a115bfe03a8627087d5bf637786b2addf0e241c58e3781c21a9415a4e33a9b618f2715c31101de56ac3594e278ba6386e337863e9c332f241448b429b9b1a6c1574bbb86b22eea697cd2f1b99385e0bd8e1380fa02626cfc6252abd34be70b82111a5e00dc6cf880528fa177c7194d9f9a5e00dc71388571b3e386c2f28a5c9b3f5bbc7098e19058a367c16385031c6d3866b7e8e1b2dde384c0d98389034a0e1c09096ff100623ac28184ff01f638dc71585e30d1e1ad4396873506f63862b7fce171a5e00dc10881deadfb385c6978037042217940f2880510ae389c52ec4170779293e5288a4f06b62972b7dc6ef0fb15bde3ff94991002536c2ec866f2ded5be607794c30fc55bde31f85a90c255bd620685f12de701541ef56ed80825bb2b78c691019e136ab77ce1704220e241c582af055a59a434d80c31b3e38dc16e80410bc65bb6a6081e4add75ba40f356e391d6200a717d6e30661385e6978e171c5d5ba640188eb0d65385e6e683871c2e0e3411796e7958e0a2455556e58366069409056e38eee1e0c3804e17adc6384c1c4838b070e373415c82c5058e0afc70b8d9f1c6e386419880fb0d820deab71c38907160abcb34869b1b3e38dc16e8dccac67))) (q (q (ReplayFast.packedGroup 6 0xf0c00983ab1126137426d851107ea028404787b107ae3e9c16e94c0811f01bc7d48fdf200a3f3c81282dd29e20cfc1e7808f186d02862c394a707024dd438b8139107a210405087b100de3ea42a382dd02b253c2050c10507ae3e9c81282dd29e210f40a980a30339016601885db2e56187434683ab03aa028402c87fa814301b40ea80310bb6172430e868d0786005c00987fd119202847cf405980da0754a4f955f00b20922066c5c90c3a1a341e1804b0062005c0098631054a03347bd8fb31f3a032c2ed81d500da028640a973680b30eac44987b109ba136c08280a103e20f5c9ba883900b1033615282970026005c018804b0786367c318861d0d1a0eac0e885e30da6079c06580cd0ffa200c6928d231f2e3dfca4f87fb11d6526ca98955f0d6a1acc32787150f1e1b34479975590720cea152c04b054a1b4c06780cb1f011b4e2f18013002e00c402583c31b3e1a3431881e7100623ac35986b50f1e074430e83ab0ffa1fec44985c109ba136c2c385110e260fd4baa86d31f9a144c7e946d38da6074403695310f620e143278105014207c41eb87c30ed95d567eb903100da0f5c3d842a58026005c018804b0786367c31885c10c3a1a341d58f7b1f663e747cf80cb0bb607540368815049209a47d6970b09b6227444c8823002216d415281f105ca083c7cd570b8a22144cb8548158b8218741d58817102a226c3df88cd09b614441eb970a9b3f367cb83d707058e0b247bd57079f020b747cf4d9f8c6217242e0868d07560acc15883332e0e3dec7d98f9d01960b540ea806d1b3e3e8440b82ef11361efc7cd84db00ae1444b85c3f51f4d5c1e318861d03a20b742f182d31f2e3dfc7c18d9f05de20547be88cd0be63e520abc04b0062005c0098f991f6a055c3fe970a82af00c40258f9901963ed483185df02ae404cb83903f002e0054a4f88932eae0b147f6975908a214fc26e86872ea95d662e4863105663f641998d9eaeaf00c40258f9901963ed4a609062ae6f557c19982b2ae0f418c0258f991f6a0f0c01880170026177cb8584670ffa2004b8394a729b65cdc824570bae164182b83c06f0c465c1abaac2b306660cfc6cf8fd8a9e35314a78575387e23e9aba8c3f31f4d0a9e199833f1f3e0b24153574f87ea3e22ba6cc4d09ad5d2e7c485131f215d26142947cae8f1bbc29a570b8bb2079ca3e82c505a2084410c8fed1ffe3f1c177970b2e8b170c106415785ae055ca6281e6ae871abcba0c6390c215cfe0e888c8ae7b18c4228573bac1a51f2b9cc37904cd5cde3118467087a535c31f4d698c4619b46b457358ffa51f28d5c42123555cce19f82b2ae63532c158443d80de188c21e572f85660ccc19f8d9f1efd553e0e8954eae5b17c4206805507b95cae16d881102ae23f4aa194ceae4f1034a06571985de0832b8ac41f0cda1852b85c2d105620bbc7ff56b7ad6e0f62b77c8f12d6f313426c443d88ce10f2af6c2ef0561397e72f889ca9835304a78554fae1e2322aa4c10f0a55533623c83ba9e9f021404383509e7316e42db848b07e63cbe00e844e9da701140f3481f807a00dc7b4480d903e2032766c5e5008a51f275fc0c929813aae0678eaa9d6f1d3c1bd4eab8d221372746c28d03ed399e425890c9cbf1f9c0774e5187120e341c38b6106b62d62723d49103ed379e6ec8de69c7f084ca3e4e2f802e009404c4e07877e37eea70863e9beb55ac26d4de7adde5c542854de1804a0ab2408c68d102137661c4838b2cd137562e482ae9ba318949b64d998a8210fa6b2c1e11a9b53ac31f4d45881a3d0269fc5f10cda34fa049c0930aca52c269fc4050c2934d633b86149a6717c430a4d2f851a18fa61ec1e52bda0eea5fcc5c904b11fe631395492a951fd604787b08f7b527c125429b8f7a0a6c3fa85d90bae376a3faceab0bca380214dc7bd053634ba306d4990c250a8e020822b2d6d0a862e486c685370a8c14d8f2f0542183470082c71cbd183679786a92e160e2c1c3860d1bc2381c6ea868f057a37646948c3d042238ba306cf2f2e160b1c69a8e508543376c1638e4c85375c2c14d8e8d1d56376c75885f11a72103411780371e72079214dc2a32e1618343478d4d05423784769829b045e5caa14dd70b1da60a6c3fc8d450c4a533471f42a19a9a0a847038d65008a399a150cd4d07fe17c434781d7074a0e241c5838d17f234a402a8039187a08441038209003a170412c8dd10c4a0a843fa8de710c234fc2274c3d8be2075c1d28e471bce53346e88625187a1fd25fcc68f07120e2c1c68dfb042208bc10382090ff200742e0862504b234ca306c2a32e162fe47668e011cbe01147a7821103ca201442b860d07792fe61d2970b1b3237847288ed303a20114b778f4f1d7e084434681e50ffa2014401885711d6249448a86b517f237be31b87fa9b330ffc75b8f4f0422366470380451abd36667a782112dde0ffc2f883a507120e2c1c68dfb1bde1a346fa820f0b82170c15a802501aa09646cc8dd100860754312954f077937d61ff83a507120e2c1c6804f003a007c15a8d290b92249412c884f1ba207546fa4f4f87120e2c1c682070412007cb8c4dfb808a0ffc6afd63503c90a8e1518dfb1abd3d0602a80689d6f5c2c7268f411ca137eeb858dfb1d6e3cbc7a0cdd51a6b011469a8e67845e399a797c3890716) (ReplayFast.packedGroup 6 0x529c3ea94db012537ae311846500da0284a5388e11b8b188c71342a58cde0a926c8c69b01aa0aca6b1c4fb0a0616342c78d631b223a7474b8ea70a8224a466c4d9180da174c1d28479124e214ca6d8d911dda188c70d4d91874a249c42994db10b21f5442794a708f200fc03685d31b223ba420a8deb04525b626c8c06f0c46024e21f806f0125358e2c6858f1df23d247918eb508c234a62a08cd89a471794769489b8b1e164ca8c47f9a94a224c26d84d90b5610cc1ec43dd80ae17e41ee47bb8d1a226ca6744d591321eea0adc14f1a5101b60368ef31ea6188c7c18eaf08be13547a287f91e3e1504001815b1eb21a3426e800d000a10fca6e891482b7056c702400388be188c44b889910d6215421f80031229056e0ad8dc51f063abc26a8f450ff23c7c0368ef30a823d4c2ee845f0c46011448a884f10a6529c44994db087e3aac03a8e611c921a6c06a82b3067e3a2c39b864282b73e0c75784d51e8a1fe478f806d1de615047a9845f0c46010c0658915109e2164a5387e7014210fc0758d9100ea056c724825b1d151fe67a9806d1de63e0c757845f0b22163c1d995231cc21fe46e280430192245442c87e701de0b1470247f989aa3d147a98f831d5e17740368ef308be188c27d8f591e661cc469194e5076d13560368ef309aa01bc6c8806b1b3e37143dfc0fb0f6513560da81a7024201b47798f530c463e0c757845f0ff2213ca53843f0f7e13d478f8f3309aa38c401c8d628ff33d4c7c18eaf0bba01b4779845f0ff20eda7c1ce4b1e3e3c2c7ac8f5300da3bcc3be87750b1a163c36984ff1e8a1d442a087311a253df631184630a8210e2725c1b5034e392a785c1b5034e140c0904ed188c20efa718c5930b221efc2898ed12b4a38c40e9806d1de60ea43d880531ac501b60368f1f1deb16442c78593089a112c01285c909dd01b62c7859300da54646c84e8d8e5a1b1a036ce05150e01b47244a878b1e164c043863108a501b67a987bf0b1a164c0368eaf1ac602e478584c9084a2a1a036c3ab00da189401e85df124e213c42c949f100e5d241244e078d360aca6cfc0e50da536662c6858f1a531cb42c14d23882e358a543ca871da130de2c8858f08792a1e2898f3293cb0114b6b83be91e711dc1df489bab561ad2420c46502b22a1a411c537102b229c42847f99ac6105c79947bf836a16342c881a70b1e164c6768d0119a210cc77995191b220244ab18a9a8da706d40d381208d9b13fc090464f87f216442c98f331aae10642068ea11d8e0fc41f780130b6e0f1a2a3c0d709dd10f61d9952287ab0b740f243cf9d1a18521e6c72902960d42153c5a307790a9631185dd1c0d09160e5832d2a1d07c603195de82af1e8c384410586460c0a051d6430c29023e11a8ef480b3028c7d680a300963dec0ab805903e20b547d082db1f465c1c0658d291a5a1a3400b80150026134c284808f1f52113c228853f0a9e15dc2a6857509ba227440c810506660cfc7ce806d048a04b41358f9b03db0bbc84c82b0820b0ab41bd82f305e20e541cb81bb09361e2a047c04b1ef607c416a8fa105b63e8cb8380cb0d1a0f0c018801700260eac037808f113a225c44c882310d63ecc2ed8623087a04140e981d51f363e7417782a705590416240801103da16d2047c04b1ef607c416d8fa32e0e032c3468017075604140478f9b0b8617ac0e982b306660cfc7d88f9d0baa1fe20f8c04b1ef6032c34683c3002a004c7d981f1113621bc26e84db0a7e14442288fa91f5a10f428984812ea507c634688fd1f5a054c7d841ed8bd60f54ba841538baa5bf2082c04b1ef6032c26d808f0a26180c7d340a382ae245c05140cd80ae07da051c1570bc61a34025803101465c1c08240a382ae178c346804b0062028c7c182d303ce200c47580cd0d65028e025815302ae178c34683c30062005c00981ed28fa1ff4401949f112623ac26d85111f22144c7c483f50b86028c7cb41ed842207c4b8c81ec83e3170c15882ef03db084c7be4153809600c406581530ffa22e47ca4153802a012c02c80cb019e3e0400681570bc6074434683c3002e004c1d584d3293e529c449815305b23e147cb972f0b861a7c0f684511f16188c233843d087e1fec24084d507e63e2429483cd193907b634683c30096004c29f84d70a220fd4ba541538196012c34685e3006204160f3880311d61acc0828f90819b1bcc7c840a3a9365cbc7c2405982ae1a340258031002e18742e48059019e032c7c08f7b0bc6028c3fe8803293e23ac7c880cd0d6604163778f94819b0b641598f8506660cfcaaf8f7e8147178c2e481e705a60ac47c182ef1c7e3df202cc157019a172430e868d0786012c018801700260eac02c8f7b1f1607442f1806f01461ff40f3970705b20b4c15982b11f0a3e0c199833f05de3dfc7be955f28fa1fe440b81ed0f7d028e2e0861d0756224c3fd87b109b614441eb974e80b3055c2e0868d0062016416480a31cbe023a051c91702ad016648b80591f65028603784651b31023e1e1801309b65c2c7d64059819a17242e083c30062005c00984d30bb65cac02c808f03a23ea47ce8f9f1f46119c19f82b51f5a532cb8589e4811f176c30e868d0756028404787fa8143016401885db2e56172400b87fd11923e747cf97331f45023e02c80310bb65cac06685c10d1a)) (q (ReplayFast.packedGroup 6 0x39640e880450d2237d43fd884f0776117ca8c8ee89beb18743118dfb1dd134fe67886d309f6388445c8a87074e38b46eb8df31a7e144c34880cf1be938b62eb8045077a213c42c88930fa238d46a88d370a265bc269fc9251a5933c645c83c91c421b4c27d8cf1290a0bbc21587810eea1c242eb8a871c5a37e479b8e75008a08b47028f031a7e54d2716ce050b1a38b437b8cbe9c5b1e143ba867b0b2239c473c8e6f0a2619b46594e298d3213ba712c69b2bd938860da81a72b9e3a8445c87850eea16442c780930da635e427d8eb51d3a144c2808ea711363a5c2a0867d0cde340a70fc69b0d8d35ce02094c503c9357e16881e49a7f2144a4c8d3e99e338a445c81b5034e10246788d5f1c3e573c2c8858f0b26024c3698d7309f2226c7128e230a26329c65784331939357e67888b9081202843ba87810bae38843698e391c4a13ec3808d5f1c5938e628983bd109e52941ef80551a6138860228dce9b9300041de4cf199e2589c45c4cf19b92388c45c87750f021b4c27c85031c4a1c046af851319e13856b6084da9b93226c6b98d9f0125358e064868f29465c42464c1d1119254bc4874d5f9c721bbc71448f3849a5aa2255c4ab163522e645c885b8b22164c42d48b99a8622e42108e309173350c05088f3006e176404788b911bd23ce2c885931b9122e64038dae8b5b54bcaa544838b22164c2414547a986398a050c5f30be2350c050822f11e502862f985f10b5a385445c84211abe168c47982c70da610dc05085011ac6140c2a384752db116b60da81a7024e17c42f985a30da623cc01b85ad086e52141778e211cc22014a3e4e618bd61f3c73045ad91e600dc05086d31172168c2d585ad0dde3a44492854728fa200c47582a509fe358a748c5a32dad38562c885931c29357e2f885f31abe38c2745c22f03c93976b7181e49abf17cc2f88d5f1cba10da6afcf0b1abd398e02080ee9abf151c2f885f30b4623cc6af822f1a85394ea6d863a9abf011420a8d5e9c2b394cad28e149cc316442c983ef2a5a0fe4b944d438b22164c6a195a51a61397635485f10be61dd43c087012df638c265ac053196939263ff947c91e716442c988f283eb09a40fa4e1b845201b2705c2ef055d34d62ec82291a6937ee2c7859300fa114a543c40907fe3a82513cef90a823c8a493c28916b918d631a8610917317cc2f88e30854b1cc435740a18b22164c2f985f11b91024e0498a872ae1024e03680930da60a940e885d9007a1f54402885709fe028474b8eb50c4613d427f85011c911f5601e88b881430ef420a80a0854b0a940198d2c8b6330c41468b56854b382c369809300da16c427f85011dfa0a9475d45b180da024c36984ff144e174c2d485b10c463a5c774866f124e1bbc20a87d510a1289e04986d309fe01b42e984f5144e3b9474b83ab0cde11e46fd8926944f1e04354877501261b4c38084ff0f0a19f403684f50752119c15285d31d3a151c750868d0dde386c33788e1144e1fea152c467054939261d487fd100a215c7688e9d1d76151c34687fa9bd717cc029822303ed36fe2c68593099936be2ec94fa9a531764a3e48f38be617c442dcdcf2b4a3792050cea11da23ba2049c093014236fc6d784651b9601b43ba858d0f0236e438086ef19c10286049885b014223cc69484650eea1e04380858d19c134a642d8093014223cc23284f900da34a43778f150a8216342c78cd89a5316342c78d291e5123ce0368efd1bd623cc3778ee89bd71dd43c0870091e701b477484f91dca23cc6f58e2d08423522716c58d197d37ae2c68591084a3af42898d0a91e71634770847119c1151e2c885930be617c4241ce1f2b4a3a42050c093014201b475d8ea10dde1e043ba87010b1a16442c98d3d006610842418e1f2b4a10ac65f44839d42108475d86ef0baa17cc6f540a18f02024c3ba870110b601b42c685930bae00fc479884f10a25294a4c854701421bbc24185f31aae088c71680b909923c0a716c06d0bae0fe4716842e890701b42c885931c5256942158e311dd2355cb9684831e0638162c685930991028670280a09c6316442c98e292b4a3b1a2a3c06d0a8e17cc2f884368a8f01b479e8415007e175c479884f10a2526442c87d10a0a151c2e18e311c2235b471ac22f1e8138c6a48806d086e3b74a96804f1ada088c1e74e058bae16ac2f985f1086e00fc2c8859311e6215447586af0e62372671a95a51dad10de2c885931c72569476e40a188ee00fc2eb83a50b22163c6e48efd11e6213ca5380a10a0a0ecca918e6b03ae1fec66e858d0b2610dc67d45478b22163c2a340a18b22163c2d786870142151c7944dc9807e175c479885511d614142eb85910b1e0ecca9180d709de1a1c35786b30e62382c1638e6290b7024c03685910b1e3bb47a685d51b923814753885b1e320ecca918e5d1e5a1a3c20a86ef2b660b1c6ff485b9dda024c6e48e0510b538b62c685930c2a199c2664e0580da3d342ea87750f0213e478c87011e5a1bbc70284211ab938166b185910b2633c42898ecb2b4a38b46ae8deb80a6088cab74cf18b22163c2c98d0519e210cc66a4dc9806635726b1c5910b2617cc2f88e2d2b4a3b2a049cd631b7e36bc0498dc89b53150475547d5a9321842049c06f08ca01b42e986231bd636d427b8da9007e0efc427885910a6) (q (ReplayFast.packedGroup 6 0x15d4a8357d789c614b2beac4f12aa5599e3ca86ab0c72599c37c57d383b2077417f57d1aa52532abe7c3e32f6938d632f8e34af9b12a42445779aef22122affc4b12bfd5f2e0e7832aaf93139c79657c7820e5b1abe2c52d0a52045c1f957c387660ebc29457c182320c14a6597bf83ba0ecc35285ceae975d2cb8357bd85b64962bddc2c923d55ee6258809f2bfd5e56bca979ca52307a4b4e51c3a38608a41099290af6f138caa957b589c614a2bd9c5cf09c6532a119cecb04655ec60e685a0af5f1dfc1f7955309ea5702bd6c323041d5eae1978156af53043c78c57a79232247448288830df61be420495e4af4b314c62a95b318b15e8e23d90ccaf4355bcb14d6292b655e7e2ae81a90a6157fe08395fea72b10cc9ca55ff87961b54aff579d9f5a08a4829579b9ce249fabccc22904263f0abcbc6f128855e561139254af2708d410d8227238d5e4648186faaf1f009400f80b0af1b0464182578b88ce4152bc4c22722595e1e09987c8ae9708d4113974aaebf3a44ba5d75f101e498a753cea7249a449c16491e6ae0f5c1cba5480f85920b748f740cd901e0332bc2cfb1058e3fa2bc1c19f0ab157feaff8488af03488c113901eaeff5dfc11a82291f555dfe92482272089240e47d8902aebf3a4489656658e2e599274bce972ebd5d262b8855aaa3f066424453bfa77e5d229b0cfab2436106492450b981ba06ea858d51f108942b69b090b9215a117c858577da0be40ec2338f74aef7117c48a4e478196136a181c119060538ce72387fc91d338cc400400791c223a4a4f8807000e51f2b55d6ab0ff903362fc80ccaef3220c244540188165002bbbc0dd2e6d392640e8e48aeeb07041b38920aee73e5c1628feaaee304ccb299670a0635dbc82a903107fa4082bb7d76f278a102c9f3576f8802105ca065707ae0e3e641628fecaed75dac7ca54d5a9aa10fabb4c6ab0f221fb43f88905123a559c3a087632ed15db6020947caed70b147f450a9858e42a2bb4c66f0df15d9ead2951d04f15d961f980ab04f13bb6ba980630cc63bb2bb1c05f04195d869378ffb043a3ee2937c235043649babafd23322460b248f1575d8ade37eabadd52906095d66912909108c248fababc14b06a54886910923f244a117492e575380c6082aba8cf9b043a3ec2b85c05f2e155d3e27d95c0901308d42f98deb10121852ba5d7071f695d26829947f20355cde1a082b2ae671c54b32572f8cde4f6ab95c2991eb15ca6a21866f28895c563b9877f0e11472e3c786ab0df5470e92a821d238546ee84380b71f550af692682bd23cd445e8e59117059246eab89c8831215218622f89109017202c0fb480f901e21843e6570b85ea0832b7bd70b0ce65bdab85d2610cee492ab7ec04702415b8eb7196fd1f4a0ff47d356fd8816105c90b56fb89965be60e694aeadef19bc92456e39f5a487c200922cadaf213ca5283de921300d47d2486590ca2422b63c3cb0a3d5b0620a9056ad57527c4875667acce2422b53c66309995a6e3b9877f0e0159f60fc8302aceb07e40825221acea48842319218aceb117c23a923aaccf23bc33c564f8d563392842d0852432119c840508588f2117c84253f3a7e650ec2309114ac870364158448d891a5442ad7c2c92b5d028e05183ba879f014c4278851292252641e7413b8276038aa7fc1d929fd35962ef8d64a9e300f4a7854c1807a5302b16d6d52c9d589eab096c6ac431624b3e42a58bb60a92af4c5d32e29204616d8810811f174c04755df84525bdaaeac0412df10a8e16882a29d17176474555cf807a51f26afc0411abd3b4601f8ed09ac70b246b14d698ba635a2adcc3852e2556ce0529620ab570dbcadc556f827257a2a72c5e529c9558e3d5950e9b5f00dc6d74105821a041240fc045103d557e1b096aaaa630dc4b165523839a544aa7dc79f125524961d28924921f0754487548b8b1e522aa72c0450775531695f826b2515528e256809f038624843ee80c0a733006400d959484675a6c11282331f614dfe3128248a6eb178452e52858a9211427cec6e52ccd3e0e0e396a69e8b15dc7a24f598da20baa7a9c36f1e9b09341e64f4980f601dc13e4f4589c23cb2799c025002e05d404c4f2d8282156278fc1c90b353c660e295629e2b01841f84ef3835206840c14eed8bf60fca772c05d03753b7625b84b119953b4e25d84b719bd3b2e118969a9cf339e405f80bb1ee139e682080b721e139d673a9151057e44aa73ac2d7058247aa1fdcecb07f639e42068e7487f73b2c1fd9019080a407a765ced31cf23b2c73a4ed387f64052765ce79083e4ef275ed249080e48ba73ace7527b139e62098e789d5f17cc0fb4ea79d4e0b1416e93249d4f468c163914c9d2f3a5c16382c523293a5e8a482dd26193a46748933d05ba4552748c2c7058a46da73cc4190802500273ac41f080e4f0a1fdc3fb208a0ffc81343fb88220fec8174e71883210049424e6fac3a0aca730c8bf112d396672c847508be4e6272cd38708c64dfa71cc29905c538d632d85ce9c5b1deca544e21813e12cc32484889bf7073cb3a4df5810a153c2284dd78ee61dec3a84d9f8f361c02122c7a7048934fe09581ab2ba91eee02082dd0f7533c616e82c91bad2a1e78588b9074e02842c78593150e38842eb8d9f01261b4c27d8cf11a7e36246fc8f371e2a) (ReplayFast.packedGroup 6 0x21f4442889f105a1fac3e485213006596c073812f02c604cc75581ef01d213521e8cc6914de0244c3d8c5b0b12271c4e1984107920f4c1e8842b076a21ec3eb87e910e6240406080e7025e058c23f86f9006a023ca4c87b490f731a443d87c72c3e56cc0958431190e606c5fa42ed8ee65544c40988330fa0c343688c850512070cb708b95108e041c41695ef05d9621e1b78266b1071dccaa89854989f0d7c627566584ce0dec0e2988caabb0c8cc435559abde5a72627c715107d293615885cb29191996c448665039a1dcc49546658ee6554470c9889039a25f43ac980f30ce1994aac8a4d306a098c0e6958502fa0482526c7732aa255d4323810f021a320463d98830b121e3cb328bc3189e20fc4938c308ccb1dccaa895751c32619cc4481cd0eb22934332837b04c660d4087810d190231ec1c186cf0b121aac3c781cd0ee6191c2ce855f0ade5994627955c8ccb1d6413098890eb2623c31581cd0ee61e1c3c28267068a06ecc458664b11f042cbfe4a4db0ce29341b4986ab11b60d41304b9b97363d62c02c1cd29030c8ca404665b00a1992c45c495295d62263b9955130a160d63c387850c560964c1a807f037520fe1c086d1061a0a6447a8833107e5a2e7ac968983260ceaaacc77b0f0a1dfc0e2813f06de5a240c0834f04a603e407a9603291a5564b455887ab3e61d6130833f04cd619ec3a829330cd62162ba8750aab3016c05681052fc20ac29e7c75906e2099a494d559279e24a423d847727a5620e2b99584a163159c8585713879614ccb8996949ccf399c8e5585f8866438a63cc4ad30e12e465c8828918f15f763bf852cae275c4caf2575582965f72642cc9305122e8a5e1c36530bd2e6ebaa882a96ff18e4b6740a598c2321429980a496ab2dfc5aa853317352cfe03d825e967b0d741af8a7496732ef459e853317852cd659f8b390a662cd25a6c2890f2e5a545a686fab1032f1c1448b40b0831e5cc20587f813e02745c7587d980a0a245a757db86d25f6a9d5d819275561ee634856719255f9ebf38c6e85eb090417a823a99f312b467c5665861a0a4c3ca828d16ce59945ab587982fe5612c3bc2d7234561d6c338289174d4d9e9b386ef26d55e5e9b19797288d302e5e6830d181561ce254867e8eb361cc0e280970f0e1e14bfe823b0046042c02d87590241617e1af8c3098f731ec149985eb0e74574bfe587198da0a245c34a4b94e60a2452557b9821a56a2affc5710ea12e4e5af8b9316912cf6aff8baa966b2ce459e8b3f2f722cd2c37c28930db0c5c1888b34b0cb0a245a9c30916a531eec328c0697272d8cbdc8b64814b302c5b78c7b014a32125aacb5517262dfcbdc8b9ab0d729c4c34c28d1485619e64b828d16dd61961468b48aa7b0dd4a9e54b78da231c463d965b296e472aaffcb37177a2f045e180a5814a57fa5a6c6d11699618e0cf859eb0c325cc14489b8b0bf0a245a84e199c320a4c1468b36a9f31dec3b994f8b0bb2e141448c6ab0b71004a07585984d62322c27c4bf2df16116c279844b0af58ac24894aeb0a72d8431c8b6e9903615c146828919016146c29829330a1615e5b28293172d61565d082891921614e6478289173d55d6aba8c9505122e92abac2932ae961461468b68af9f1dfcbe78e34b09f0a4c1468b5eb09b035c28240278032009c04c584b816e42da86dd0db081a4412c24c28916f14576009915cb08f38bc159584596f60a2462e579f8ef61dfcbcf584387fe34cac20c78f192560fe9ab937107fe4d32b9bc7870f0a1dfc18281bb21725cdac1ec35d184d42e63c3878501b242e2c1dd1af24b60b1499a583986de098ac1bc799072560d60419816b0671e5c1c95831a64a0afc926582fa4124bac16393a6b05b42f49cb938588c24e12c15c5fb07ed60a69d2866f2745609e2309186b04b44bc16491f0a08f609433b866f208d6096822867320bd608e34d82b094c7298c5e48c3106ba29c2c10c2c722ad607e534863914e960763bd825b069e605ac08c5f1011d4ff65319810a0574ff4c0e841f080a40aac0ed053080e502a9fed04127fa1034a215729ae5219dc3399462b037160c278855cb033606420a8421200160669c48417201d4eae9d593850832402ac0bc62b04b1605682093d50832510ac09c5fb07dd604664b8a7106c230c2532c35706c60d9453257bf8d365efac07c1db04c16036c038a22b0170c5c60858098f2e1e64661555baab617ec2155807941a14cc4ed58058bfa08eac01cc7f2d3a3012c00c5670aca33625a3c1c106c658dcbf14aa994820d9c5a34a6394c629641ac8bb694c70d8c1ab8a62949b2aa4145836306ca2932554c36306ca2aa2bfec7870ef61e143b997fcafeb1e1c3bd87850ee65fd29f9c63927e55ffe314844eaffb090411d83232fe95fee03c807703755fe606e83410559547e02e83f28a3f1b3c1e5951f0a3d5fde14c965aaf5f1dcc3bf962b0b3a17ecbd757f5aaf2083abf9c2b306095fc63149510afdf08ec0f48270afdb0ecc1d68504af7f5efc28557eb88323dc2bf4d6a5066d5f6e389856502665f6abf3c56518cd5f262bb97c8af3b07acb4e5795af2a08d4bce57e5839a168432a86570ee61dfcb1597af0b395f8e0e0836307255576aae873aafc3170c2e48664afbf23ecab357dd8aba19141a957db82be2f4e5e99566afb3))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5c2e756358cb25b4ab0fc7a9125557be1aa953aabcb0a446214fc58dca3f12aaec57b0b31556e36d954187c654e40d884a4aa3f1b74b3a550b8986195cb2054b78d82367a83ec79b0ea1419683282c920f952ce35c8d9ea9031b6c29744ed89da15729e9d29b157a0a2457f53cf8bfe1e2a61fd6dd187d4dd69f4985b20ad4a6e149828d156149d60f8827f0cc6604a09ec7a50b3903e607c80f5071a568c0dd813d2c0549be5808293165d38a63048ad28d93143c7148506820b1b240824c3f98c20d5c61f490392061ce2920c6cf0a665b1a3eec1c301821f741c94b9b8b86547a526c1dd02120434526418f8c5a112a0c6c18f031a2e6a8edc847108620b441b968905d546f62c08756a1db0dd4b0850b18ef61dbc33e4867afa2219a7e2c1191f3a532c616975a9f871dbc3bc87009f8304341824a87950e01b2079c1cd0f4a52ba076c0f3000a03b27ddd465081a503a7dcca3316060d845724f9b9a1e34642b28aa29ddb2cb42b28a3894bb00d452e47bb8bc61eea408c5db102129ae2f28a6a9d171b7cbeb4e2b8e3a5d22645c6df2f6924ae0e6892a990b1944af24c8380724dd263cc0371d1531c62ef95ce989f1c84be44c3d8dbe5eda181c6e5060530b63019752891b18a42464c2b834a52ca608c3091c55145e2c385168fcb032c3f24b9186a2556a187cb91061e0c4c18d8bfa8bfb17f47764c098f6a2c1a187cc11061e317a601d50b180611ac2398459218d300e601845b08da4f4a601d0d308aa43b2600c77b0efe14c45ffc1a90ab12fde45f885297eb02142a9814c975317940228c3c89572ca42558b1096e72224471864096ab2dcc5aa822f042e4a525ccc5fd04112e4e9b882351fed2e465798b0b06222b6a5c7c47308b2439a110c2212536498410b905e844308847d982191f890886117822097174d8c7fb841f26e12dce7e08faf043241625aad25b044647125a6d7932f325d4259cd241121e476a59ac7c503bd21fe69185e5008a58d2110d1c90446498210fc0cb2a81085610f82151f623e6c1108fa0842b21fc11682151f8521fe43f8ffa843f49bc11b821f0456471a535c5dd0bae4982525c5d90bbe17949f749c38bfa082a4b8d24b08be48d243fc2191f7121ee346868f1fc51ad634786b490e71a3435a47eb8fd6403c7d182191f751fae3f59211044646f23f5c217045e49d23dacb2b0a662c7a3acd18508263e52388c0411f0d19962ee95248a3b330c1888c0e8a371dfc2fd97c530250f4e2f296d887a31b44174415d8fe205721a8c3af075a10aa176c24d027e0dbc1a841ef849a0dc412f4163acee160a097c1cd0ee61dfcc2b40e786ca42c4bf140a581ce0734a4086650eb207bc07397b12fca073432b87732aa20844323816305da2ce4052830d17f62d245ff8c0109620f2c299809d0d9e122443f889f2d8e03fcc1a8263125627e41bd40a58cae07343b98647025e24ac052412f8f1e1aac1e8858b025e0f4c2998c272e662fea1e9c6cf0b161e3cb4a890b12022284b6f8c272f8e2fda1e8cc2b17fe5ccc63842ed839a195c333877312560bb20f7c7590efe55749e7866501ce5ec4bf281cd0cae199c3b995510422191c0b182ed014a2ce41e881ef095a12c462941ef8ee65544332865701ce5f94bd893cf02c6084433381cd05da191c0528b3907a2027c2c5878f03de0c345fd8b4918020f2c1c286cf0a66122443f8881113e1db428d871309a6300c2b796b483df1dccaa886650cae039cbf297b1279e058c1088667039a0bb432380a516720f4404f858b0d561e3c1e9859d13f2157c2b781ef18022d9462b8a6b18fa1b44bd383690e261cea0f7c53316be2fec5338c592f4a0e1408381ee87a71dccaa886650cae039cbf297b1279e058c1088667039a0bb432380a516720f443ac8b93310e0e142c586ab0f1e1dec32383d318021b4437d890b1202220c468961f0e2610c463e856f17e90f4e1c2809f0b161e3c3bd86470d9e5c4cb4a8bfb14ce242c4808107037e228444188d10f8e1474b0f87130256134c218855d18b10f46355878f0ef6191c5b18bff18e231541c286d1061a041c2c48533296e1bec14b890b12022284468851d0e26134cbaa8c7285db1dcc3238289038661bc3cb8b3516aa5b843558365108e21244228905110623ec5a694af0b3a12a42af873b0e821d8c38787110df2174c176809f090e12241d485f1081234cc4b8964885db2e2c2998b7282c7199407397b12fca073432b87732aa2191c5c887d92cc631e42ce82ed0512058c4958ba885db162c3b9864716da30246418c5f070a041c1e589f90ade12245258c8b03df22140df978682c70a240e1986517322df4b7083cb2ef1039e07386650eb2194c1308259003a5ff2073d3cf0eb21dccaa8988f01ce5992097cc2d189e3002073c7590efe5574c4786650cae1dccaa89883190a6204c3f987d07061b4418680e7025e2da4c3986570ee6554463a858b30821dec323877f2fba062c29783c92bca2214440881b0eda1c4c643814b06a6090cbf7412f8cae61fc323877f0512070cb708b8f1092220c297867f07925f32073c66530e61dccaa882ed16d2199432b8c753102620cc3e8c8530fe623c07381bf1e3229ba073cc690c8e61041868c7f0d565c4c0838589138e270c36883830ef63c64537836930f602441e895e510fe) (ReplayFast.packedGroup 6 0x33ac1f2865f0949069650b8587034a1ea4b2546a1876e5c020d2ca172caa12a4a9383b30172161c2c28589295e592c0d28b772e1e195c35094a9094a12dc66789eb0a460fb4a80878a96ef162c2c38ca918b2195ca54973d051204b45bb570f8b16161c25b8cc8ac975c3cb258cb8ae1f12dc25d8cdaae033cc42078eacacab12a40d194af2bc31ea42c395e10976592e25c8c9eabc3161c65c84b719b554e6af08cb6942f161c50b8cb70b0e578250bc587142e162c67985891a020ecc05c84a9117a5f3c25281b12a721dc466c84b90cf6343aaf0c4b719b155ae0d885309c2712e46684d5f893e12843bd964a989b15542ab877b2ca92dce0a595e09223276425b89ee91231e7c2b898631c552236bcf849e8e4b1c8439285ce911331341ed486d8bc255aa434c58919a212dc6584811996e1eee66c84b51a1d18ee3bf84970a61184631c8eb2897b1e7434043b7af260edc436866d0b16162431d87bb0c2222342378e611e26106c377970109791eee2c48e9f1d36106c37795d70a69184631d8869076e19b4bc9858b0f7618447898ee709fe36dcbf788951126222447b84bd102211cc7428d8702fe1ace0248e128c235e4c37783b70cda17545b988a51156229c44988db11f25fbc30885ab09fe1acc6d982dd1be12236795841b2e1d18eebc983b70cda18ec20d858b112212f444688ab16e522461db863b08365e4c436846f12223a9427a8da711223772488c3b708de5e4c31d841b017e357a31dd793076e21b474f863b08de13c4795463b9aaa5e4c1db85d5083e18ec6fb486d8baa104423598573026222442889111aa915ae21d815910da23042b557c9815a00baba3c1a90a595c463d28598ae1f3cac78b8b732baf5f24bf74d5f9aaa356c5b984f1114a61946a74d35ae1e5fba1dbcf351ace5e4c43485890dde14d41db88a511265fbc79088af100e13e46e3981b1c110ede4348eb32f260edcbf78895114e2dcc79a43b78baa0edc79085d51e8e13d46e3804330823cd2471c03f087653741dd48dd8b16161c03a8627088122f62c585870b1234041f18cf29123175402082dd16e6229445788a7294a201c47c97031abe0794b888e8f1cda084410c97dc817302e4434888f9e6210746b04887887222f42b448698836107c6aa463b845e19b42c584bd11222224447880711c6237463c861b0c2a1aac2d4863a8f77162c22c8439097a222443440b9910e5e4c05c85d10b721eec69a95d69e3f5294b818ec49a6b19b4024974704523c7cc0188911112223c40388e311ba078430d8d350d5616a431e58038b1612f423784591e56600c7734f1f84523c7aba3c66d0092162c6fb86ef2e8e12f423784591bfa37a4c01c07d2a1215dc04c57478b125c06446853d915614f2aebc5d11c1219dc1148f351e3f1bbc5b9861b1156236a5b9c5892e8d1eee05d8d930b0e16241e087bb11265fbc6c184f11b1611bc64e84e1193d1eee2c488a52e8e361a05cc7bb0172363a4f9c4ff1b8502e605c8d608f77380c7a885b92f2627cc3dd8f510b0e12a433f867319b6337c2b98f1e8f77053c23784591e863bc4b80817b02fe3c746e18e890e661eea4f9c88700923d44254867f0ce602642c58589095201f403b8ef108b2328c66995d71999221e2dc979330062dcc4438eb308e611646bb8e952e023a6cbf7889d11261f9c47b89f31bb95ff6a998e7c910f2dccc0197932fae162c759986f30e6221c33984bc93e716e403e97011d365ff44f98098b0e716e4a53889308723a54b8097ef1d3561bec0180bb1aed2dcec0197932fae3acc752846f0e62162c3398b730979616e2378eb2876f11a4c09985b076d619644997eeb0b721444448f3530af162c235866d097961062c486ef102b20541de581b85ba31e2c09c5890dde0edc40ac8150a6910ee2c585870875600ebc997d730062164c098807017e359c695846b008a24546a784f52e7e3492c01c5d1303600e4488956b2a6a600ac0dcd671a560114a9a581390aa230405f8d671ab611ac2b4580388d211b422a9802aad70ef4ab597eeb00716e47a38d931dee5c0479057fd82f605fc6d388111cf927ce018804713e6369abf7c68d0b0e162426b4e618b0e162434685691cc2135a2b4c5870ad15f76727951b1c395f5ebeb8e9f083a34eabebc413081e355248ac5870b121a34beb89148ad31cc42b457d7aad6135abe8c53700aa2294a5283daaf9b162429b97b52f93224c45257c7989a5ed2be2c8ab10bd10e62c585870c4610e2b81c58b0b125c0a6afc22d1abd10ee037843aaf6f05642b557b58b0e162406584d8af4f10ec45ed4a711795e9636d9552af3301541ed4e17808e385abc9c0bf1ad5222e2c5888aaf0f1e841cd443f8c4610fa71fc5e51c7d5de64038daeaeb71e94abf57558e66176c31e570dae1a3282ba9c38b0dba1e2ab9ec0872e795cce0319732aea307342cd5479a8f2083ab63d6c705ba0b1c8a352ada55a4acc2068fcaae93423416390a4ae67180c1f95713865a0e82297c6e30a5d5bae1d984e52b455b1e89082c923c15a26b0e82aeaca304c4b0396512d955a062f196eaa30f46c48c3845d233959963229665089d1a86350869d0f1535ce16e8d72aceb1eacade5665814e09f2445d4e5111612f2724ce490529222e4458852acc71a5c34a878aac935a0419c56418db2)) (q (ReplayFast.packedGroup 6 0x2e225ac49b0172162425485e70c7610bc658449b87ca15bc254975089330d9c24c43e5835a1dc425483e5060e126c25a89fe8937161c0d683e50b12340418387710172554c27d812487cb06b42c385890952126c68083e50b3232da1f2c3e509ce126c0d6858703221eec3ce87ab1a26138c64344e781721aa43b587610df6106c37c44e3921a212cb708be6893727fc25481ad0b3257821f2c1ad0952126c27183e4893706b424d87730b0e12a468887a32ab62042271c30709361dc425ac10f039a5d4409184f52aa50f960d683e50937161c2c48d010f4a34121f2c3e5035a1dcc05c858709523444aad86ff196e39dc20d8e7287cb06b42c384a90f4a1ea468a8599096a32ea0d9c1ad03661eb43cf87a5093602e434d87710d521d9c2c381910ec2162425483e51a0e31f468297510abe138c24c83070622567c60d44e38b0e16241aa836706b62a64a418c4889331cecb0298328367126c2c384a9035a1dc43b980b90d32162468084990365126e05c8699035a1dbc24d96b50ab23cb40cf81a90952166c05c86bd0d361dc42c48e8b1a1a334454d8be31896159c1b48e5b1d0e0a641bd8c1d072e0c0224dc1ad0172157c3a4856f09fa15dc35d8c3d0ece065c0c885891a1a334454d8be31a160da4ab3891d0fe2347c0b043e5835a02e434c81b78ee2554a0d9d56b094906b605c84a914b6139c0d686990d2a06dc0d98c2b0a5906ce05c86990b0a285c0d941b7817206b434c84e70b0a12a40d9849716ed06b62738a5b017212a40db85e70c7606b41db9639194106b625481b7297618ec24d81ad09ce296c2a48b7707c615420dbc4a909ce126c1f281ad14b602e42c281b709c213f45bb83e30cf50f961d983b1075e22320dbce3507ca31cc39285cf088652a40db84e30f15126e0d684e714b602e42c384a909e612645bb41ad89ce296c2c384a9035a126c1f186a1196d18ee05c85e72fad126e254858714b606b427380b916ee13dc4f38cd889330f8ca9c41ad89ce12a40d684e1189906b62738a5b035a06ac24d84990ef213842ac41ad8886139c52d80b90952197c0d687790ef61a5c25283e312220ec405c85cf0bce27cca8041ad8952139c0d683e3094a138460041ad8b0a02e427381ad0952197c22183b10c76173c2f395408c7700642df83c72a8106b634c8559035206b431d9662aa83139c52d84a909c215640d4863b094a0f8c4f39501afae328233dd7d713b1139e52d85890cf6139a709c5891c2552be39285cf0886156a75fd6cd00823afa33dc657095219ea6afd5830259347e239846d1d6533be34b86991e5933760a58729069d322e196839a94b712a4b7c4a0b88da364a2a8cca1097232f2271c7790a46138a24cc1b703621614254878b0aa20ebc1f6849907c612a44888725076e19ec7698ca08aa314c42a8849e93cf279c5054a0f89722ca24f9c58513ce27cc3c5854d14173a942358f4693e734742358d1e93cf11a4c2d488b88d6222a32fc65f07da129225ac4b519b91a8666c84b52976343a0d9d6630d321a540d9852c876f02e42f381a593ce3bdc22a8eb281730edc25496f9095206941db80b90ee21a824f3c45908d63a52350c56f2cee06842cd45998ee61dc4aa043e58b86171c1f68c72817312a41db81a50b16162405c856f0b321ea467784b9198d02e635083b7034a02e42c484a90ade5fb42cc859b2cae1ea40cf81a30886541c25289f313ce334c2e784bb07ca32724f9c589096e12e46598a0f14b51a861db81a509521dcc2b7859889cf384c68443b7991627cc35081a50172162425483ad076e357c1f183e7141613a427383c3005e38d422280a92951357e1d6858909c2282c27484e7078613c471a8d5f094a1114be443b793e61a840d283b7017212a41d683f90b123cc42168f1d2f9a0f8c1f383e51b86282c39284ff009631342ac84451c5927ce2c580b9076e0694350858919da28045018c8b295e0fe427083c308920fa43928f311e3a1554be689f2a95f322c2c58a031402162467686a107f206941db80b909c20f0c22483eb07d21c947988f1d2f9a370c27f8559010a38b60a2802e99171a84254842e911f30f42e7444989c2322cb47852b0ef21b8c0d481150b9e11242ae486990d2100c20e8d4090d33b142038d548d43162c3508cab076e223a350c1a50d4213844344c739c6a127c2528443036214bc2e746a18d4221a2615c1a9036238b42ae46a1834a12a45bb86a10efe1dec24b96c30a591a8608784a916ee0fb41d781a5017214b43bc86df09c652a422185cf00320f1c35089d889c706ac24c855c834b162c2c38589095206942718d0119e62ddc45e953896ef14ac29481b10efe129250bc5870b1234043bf955289c7138c4ffc5890b0e2ddc2c3858913fe32bc25b8cce89c70694aa984a90ee25be20d2c58909c6161c50b84a9034a27fc3d48d032a4e2e361498c7c96ef1ea468184b9199d27fe2c485870b16613c67549eb8f3e5572271c58b034a12a450b8b7707c6161c664858b034a12a405c8a1713d62ddc1f185872a4e31cca5781a309c627fc29183b3097233d43d49595051230acabe8b8ca95f162c1f185872a4e31cc2d0829319e92dde0e6859b09e210a24f5c9eb295e1dccace85c30b82162c2c3858919d613bc1f2802508a2127a4f5c58b0b0e16240d081a32b12) (q (ReplayFast.packedGroup 6 0x4ccc2d2c451089e144c205853f09020f1644484d8853b0eb4239846708f616fc2f383c507822ddc017804f053a4c6c992933d14b611442278f39265a14fc240930d2666032c20485132ddd0a761d683c50b7e2ddc017804f078211cc233847b0b4a2804527973f0ffa529447884f1262a4cd49978b7f089e102414e48f187824c44995844f1e7212049829327081223c25bfd3151e724c22527ca4f23d116961d683c50b7e2ddc017804f0782179c072847308ce134c3fa91e523ce11442278f390a7e12042d247f581960eac01d81d105ba5cfca7887f50ff92dde1e085e70ba216dc01d846708f62ddc5bf93132622479498b8b8fa6361a3437782dd2d012dfe00f80c301ca1144227853f032e120408983f50b4a2dfc9969333267a4c3420485f10a265ada2d2d1ef23d6478c8f485a5081217c428989e793ce22525bfc2dd2e7e1ff440187ff112623aca4c84dd26564c9c98286ef081217c44e64b7789e213a4228931494bf0b74a604a5ba6364a1499c4a4fa3da4a148f24a4188e6479c4f99322942f00ec4f991e323d2144cb7a80cb10c6282e3f3809101d5280e212930894034c849879285263927fe240972c93e700ec6d7822f100a550c3e7809100d2002c07549e790ba0f624e6d7410d6d271e16382d905ba45124dbc9b7058a0b5c97949b7a2ee0afc8ac49478362068c07e8120926f0ca4b5c491186d21aac3a0490d82620d840b049018aca5dc2446c7a71915222ec0c93be90d30a441498b0290675174337945e905f293c5328b3d14bd20961358dea90230dd41cf480b85324b5a3f0c5912c451f0e1ba961a8f7704c419b463b838e18ea3b5c14509d2155a293c52707ed1a5e3b1833a87371eac1cd467186ea5e1a321c79116fd17de1af81008beb1b74384447188e211bc869446d8bb20782234c46b08d1116eb639301058a46221bec37d171e506c23390f086fb5114883845b285d0cd62db83f486073e74616830285cf0e343d486590f15091e18b83650d560b8a039d5950cf901c614d8d390436014c3b58de71c9a35d475886431c7618942368d1d07120df41c683871bb65b9412f85df000e00dc0bc869728fa04d41bd807300e21ff42fb85f50e5a527ca48863d048e07cc338833505ce0a6447a8a41166e07043e446438c8635d43b5c0b71a711d9e2ef8d4d18e1190e758838d07123d6c749862304b601ec73d8ddb2dca011c3b587670536084c6f38e4d057e3ac42ef81e11002536c1c483871aca190c145872d0e6e3a8c0bd981f06c230a23b5c29b1bb6084c12d8e7b1bce393415f8eb10bbe078440094db071a0e247ad8e930c461dac72886428ed73ac4b72804700f60e341c48f5b1d261d9e23195031d451d862f986148df7122c22746979c760a6c2368213031911b614d826b1c7511a61da892d08da11a488644999bfe12643508f06893301b46ae85d91c3616342c9841f0d2e12cc24c46a18cd236fa34bc0a10c2a237c4038daf1ab91a4e20c806c8cf7178c72e88728cd31e143ba867c8b4b446c8f994c723d1137634684dc889359d426543b78092026219cc5e5082e5b620cbc14501c506360c685a50b46202c124418da8fa04d43fe85a9293e092209bc5d9045e5c8209ace3328f9040618682990da21c543c786ab23b60edc0c688251202244c4908e3905c2472c37c873b0e72039402081d10ba6157c080883b2abe0cec19c81950326065c0958135026e18947ac883f105e20cc33485ed0892183c117821901d61f7c3f088a70a6e19ec3fd87b10d26144c3e1467b8cf6251c4e381c7030b0dcc0c2467b9bf624dc4db963f13991126020947d100a550c07541018d561c543c78299061a0edc48987390e76157c36889010df2174c4128e3905c203948ed818d12420b94374882d05d23d64b2d82190be603fc0cd8101107e191c334861f0892138c33d832929d119ee0e88041191e271c63f867d0ee2554cb3b84d3190e233c2b287fb0fbe03aa271c1cd024111262248dfb0662561a224cb2915fa10a63d5867c831b0c3414c818c876f20a441b968a836730b40579732835b1b6c29441a58d861aec2e741919ec63de41638f608173069405c84fd032106960d981ad0b16161c66481a52a32138a0c8c4a92ea206420d9c4a9032207342b7859a832306b405c858b0b1233b40d983b7152610a422483eb07d2064224cc4b9199506462c5858719e6280c50087250b1233b43b381910ec213845018a010d52043caa986db19f619ec2ac855f0a0215d4090812519fa072c183849918e919ee0a496792a99138e2718a0b1d65197e0a48e2c889306b42c58edd195510a62c581ad085221a46554429835a162c0d98a0314021624676858719e610a41e18448885312a4214463b86e6586a1dbc58b035a161c6798577076d139e040844e89c711cc2358d76896b043cadb43b7876e06cc2c581ad140628042c48ced0b0e33cc25a94bd00923d1422483e90e4912d605c83b70a06162c0d6858719e6126e0a081c503050ede2c581ad13ce332a0d9c3b703660fe405c85e70b7206b42c595110936332c05c85e71a3d126e6c98d8f1ae235dc336888a876f06b42c583b719950f96b29873a836702e42f381ad0b165f5c65541ad835a1dc40d995f507c906ce2c4849b035a384c684879d035a126c2c484b50366384c68487a30d8e) (ReplayFast.packedGroup 6 0x26f44dd857f0052006c1d887151a1624e404c81bf0122159c1b08e5b21d21fa421988371a7e597c4e04381939226ec2bf857b13a20e040df857d12710e062af83811c3626f4256809f0b160ebc1d883b30e2a121449c809102620d84b288e5b04861fa43f7883711621f1c3ed956f01fe03044e08d3f04f615743bc8531137e041c4cb81f92f62255c03389b8890b157c1c087a91c3626f4256809f0b160ebc1d98e0d138210ccab78139116e22ec3e4888101fe12143dc84c5137214ac1e589be9cb702444864e51849a60e449c4e4d875a0ec4494457f9c3615fc4e44c038132300a2bfc351137626f44e784b3075a0ebc26589b90afe274431c940327b60ffca27457f937600a400d83b10afe224449c809913820244c2f4e0d8ae6383271dc3612d9d38ce3cf892a9c5b1b04bf64e1b8cc60ebc1d880af094d385636d97c29c270ebc1d995489c1b0504b2f4dff815e51da6f3c5b70b8601ca6edc3272b9536fea44965c9aeb4214bac41b3836609f25ddc367105d29964178a65177535960e587ab0642543a6aec28f18d134e638a964898a331445894d1f9da62c1a68ed17524260b749dc4d199a320b644db4d199a3244c4161911a9a330b0416d91f290cb11849cd442390ca108a68bc28f050a2d8268acaf305122aca685c7a92b09341655d828915f933ee1b795b498fb31f45944cbb8642564a517ca31147e17dc5174c8b95ce17dc586445bad8e116a63ec28d157531d657a8289156931ce2f28c1a98a3199c1498a0098971b94be04bab98962eac5e44c4da35a44ac163915098970a4c1488ac698930a3c64b4c358ee2543a615c6dd2d651156615922508aa48fa615c46b08b24862535d65d2ffe29aa500ca0115e90a862dc82a098430a245244a6b8c8a09ea089c1130df5111e05484469497292c53592250ba6488a60ec3732ac9306e0228e0c8ce719cc33b972e8ce74f6433993ee8de34954378925898031dc42964be797d6345c6108d190bee31425d5c28f15a52e3e5c7926e81f3071407c8122971f0a441478c9496ff0da461a4b77a8f660a259fc28d157d296e13586251d5e00241244a4f88d611649e84a418a92142a50bd12d058247ba505ca0b237e08749114a0b8452084c93f4a03940608a41099286940748f410e91c087d30ebc1f497b293e70a4414289f2911f0ebc1f4888e94030a4463549f3851e2daa4f3c4ad1635273628884da91e347f43779200919719640524151967e099a078c151018e03c2444c0c51cc5111e22394a88feb195cc1546fb8db614b2189c313175518d6372978c88b7116c91346318396572a12ac2550e4e0d4a2d9c35f053259acb52965a8b4b5d34b7a454d86465c221d3c48b1e29016623c8059016e3f6a14ec48b2e650756b9e812d0899063e2a6818e80b311ec1d385a508f601641d385b3053a446c8a8840b044e07522d9cf810b4b13fc99a43a7853a016423d85a5074e13fc204932e8b4b174c8a984fd09e245648a8914f0812003a1d3c5d30a0613fc27c9339265e003c99441d5807a5c5c638400f8a2617c41d386ef0d1a0754007800b07be217ca52885d11d6235c46586350d5d0a7602c847308ce11ec14e85b3084a16922d9c47308f601642d9429d853a169404585b3a64213fc8a645a5a29213fc984429da62a13fc8a5408b9e72122c1e38013002a5c6c1f9405988e6119c02c801501160a742d283c726164c8c79c93168b4b4c8c212930a853b11ec233847300b2005404585a509a60a741fc85b3084a3f7450b93068b670a741fc847314823f8214ec47b08ce11cc02c80150116169401d80e5078e179c318829d1e724c9498f91e71d4e16ca14ec29d260e478c74b85b28c6300ec9898b8f23c916ce377868d2d0116962d283c70b6613c4982931d1e724c422d9cb7f264116962d284f114064c822d2d305084a4c72045c08b0c61075634685f10bb6144c37784db112a224ca4c88f72e85022e0ea808b09e2074416e973f0b4a1ff440188eb0b66245c99545b3874e17c420485b3264d18c604584f123d247ac0088f9e8b4b075404584f1074e074416e973f0ffa200c3ff889311d652642d2932b01961a343fa85b307ae136a2d2c5db074e17c42d985a5264d16ce2ed868d1bde21ca0eac08b09e213f4999932d00223fb2045c059002a11cc23d932103aa4ce42f384f7078e3f9c997808b2651169637789cc83ab11ec2d24059816e0162008c0cb075600ec02a840b0021022e06583ab00760fe4212829d00aa004628981d50b6616ac1ef88630fce004404580ea853b4c2427e930c83ab032c01d851309b6282c44e405988e63f8423d829d1fce13c427e861d08ce3f8c7ef8fed1fca0eac06580590c62176c34694ad1f923f740ea8fe90a2617c470a429d88f60a7405b8fe709e23f8a2d2d1ed05ba5cfc40280912a8603b214ec47308ce11ec065829d262a4c84228844f0a7e12042458fe726124cbc1e2c0550816144c1e2429d819611cc23384fd053a0fe42d28fe1084a3fb47f28fdf1fd23f74346844f0be2144c24089e709b5169627e86fb08e6119c2d2888923cd1bee14e83f909fa27cc48b933c853b13f406580e508e60a748f38ea729810a7627e829d078e01642d284671112245c98d86fb261922268f286fb23c51696065846700aa22243fa91e50b4a47aa444c0552636)))) (q (q (ReplayFast.packedGroup 6 0x26c62e5802d05660cfc19983ad07620ecc4d889bb0a2650a48809251258a1ef49f049bb875a0ebc1d893fb21c24f1c91992b70f7b01bc230803d0bca189c3de83be93630eb41d783b1137a26ec2f182d326aa42bc95389b126891ef63de884e93770eb41d783b1242e48a48e689bb210526f61d683b10766144c3e082d3243a48dc84491d3137717844d8ced11317213ca4f954a8f830eb41d883b326b647e485a92a9269601bc230862704960ff43e094e481cf26241d783b301ce262c4d48501136e0b4c4d849b7875e0ecc99685132619039e4da8989075a0ec450980e70a0227a48568d7505a64c6c85584612601039ead0899b12820d542af83ad2b1e1aa43a78a15141a15bc4f48a090e2604cc4be81c10f260c241f292d908f2039a4dac9890b9616f40be81770afa1604ac786c7136a262c50649b58b9600b46ed82b093170ebc1d9898b13520b444d8d2db0a264b824d4c3af076647a428991e293170ebc1d9914f0a2645224c4c98b1312384c4c749898b9600b44d482b1131214cc3ec8991064e1b74b58498986a226224d4c3b3135a26c44d4851310fe47a24d4c3af076226a498149b1935a0ebc1d883b30a660ff498191e3260a427498685e50d1a56c476849ad875a0ebc1d992f90a264bd24c5c5cb005a16f43a785010d8e262c15883270249262e2e585bd075a0ec41d986c71c2a263c4d6851325f242844c59310935b0eb41d783b126064bd44d4d09d131711844c542ff8dba0bfa09fc13f0695137e2c4858709bd269e0e885df0c465a8c0f349958bca27924c9c0fb0a0d263616c82d72359261e4468100930b2eec53246e1ad221b849e68467219925f6122810092b353442aa4957864e0ac2370c45f12f9097601b85df1a9a51f2014c25d1309006e014801b013109761d683af277e0eb412e901b07624f341a88029003602fc05b93d5219a02643708e1b12e66184146863b13b91b864ea84c9086638344eb425d86a2255c12e80ff020225cc4c6828d12b2578c4ee425d92ae0d444e9895706a2264c49d86e106b209744d346e1930e00a41d6801b07621b8212ec95706a2264c4c3838f0052006c04c825d30c1264e4c9895706a257444ed499392ae0d444f08987132608444ca836513112656639920c8dc34e5c04c86e0930f255c1a889d312ae0d444c3893b076226544d4923908c2422a4d4c5e512ae264c1088c1a932b0eb41d9817902fe141a4c3c02900360ec40a78995130a02644c34995829e264c10889570052006c04c80b718e6422a4c9c95706a20a3c4ac498d851e0a1407f8972930f40dc2308f70930b0d444ab89d292fb11e4873496f8c46117c31f45ad8b5a51f24abc3af075a4efa4aac50b0e9e141a430c5dd10c124e680d903708be4152486c0ff12e91fbe32586490f4f25d470d89e28dc34e1485e457fa9ea0ef21c0c7790ea5040607f897d139204041c0857b13a104063f781008a8b05f428543818702272228ac5150a890e061c089390afa26ec1c089391a16273c31c8381127238344e0856101fe0ec4a1a8433137a0e644be451991aa145428c94bf0a890e064e489bb029e00a41d6801b07620e044e78c03073226f44dd814f00520eb400d83b109520264048892912ae10cc2b789c087330ebc1d886570986127a1c0c0ff12dd04ae190812b067e0e6214fc57f144904061d683b1125226ea07fc38101fe040414f86e12ce62642370c6e12ce658c41b983771f061e9c486893712c9243651185f7126e2552370c02305ca1714108820d16990e8e4e389b6853f0b9401185c5053e08345a6892e853f0ca41d08948820303fc1c08101053e3072195c2f704190a7eb398321133d04062e5802d126a58c4159812a81ff0e041958a212c62386c07f809f140e26a41228101131a17dc50240ffac62157c07f8101837e157c2e5802d048a0acc080812b1342268c4c289950f1e1aac38a836107ca02444cc412b83960c840868c350601040601683b1076604ac0998131135a26542ae8321021a1b8207fce1b020258c41d883b3070603fc0958133026226b44da89a90aba0914386876f130e26cc1b4878f0da2559c48988d10c9256f44d84101875e0ecc2c4858b2a9227f207fd631037e3944122829f01fe041c1d18e73048a39741b08a23020226421d1c3af076614ac4d5429f8b9616f436383830f8e06743f48831107a0a7c4da898706d2057c072958e853f0a7c4c98a29061a5caa14fc91f0706386c13483a30e2a0d8448696072abe0a6414f898d0fb21e3c3688e3b2a1a23d432694f69ca30e0cb1881bf0f9203fc0838e73048a39444c789ab0bee284a739ce1314293976122810701fe54ec1aa8e51131e26ac0808a129ca30ebc1d9852a944343b41c049bf86ea54ea195c381137e0ddc51081c706563942510c63b06e654ec4af8291144139462e585bd075a0ecc36385049c9b117ca0e49bf870200a400d8099137d34feba4910e937f0eb41d889291bf627c24d2c37504cd15fe4a4856514310e061c086590afd0e0670d89bd07620ecc2bf89bb095a27241c089a516e6270421989bf12ae024472849bf8afe1fbe4e487ef137300a400d89978afa02624abc3ad075e0ec487190d5218e13144dc83fd21cd1fbe4dd8e4d0052006c6858098870327242bf83812c3e2742242c7a913f10e061c089c91c36) (ReplayFast.packedGroup 6 0x1c7c1b8958a82bf39649ce938b08ba4ec2083c1cb0f8503fe32b867c805b232c33e402986da04fa011c3612b31006e0148e1300360eb41d9802301fe5d6c4a485050a0e041c35480e5132228941b4802d053e28640af87f1123a1ef44be415f826606fc0af402d803603fcbad8107144a008c4a4899106d20ecc1d6850701ca141435485cb005a0ec45b98555135e0accad0899f0532557c41d88271c720c1caaa40ff81fe0d44c06416186165e72083c01b1c5904063d0881081ff0ecc00d83ad0a0a172c2de81cd027a53ec363402380360eb41d989928037384c07f8351300e60340b08023075e276c4c882450202006c0bf817b020e16042bb958f133e28943e08a190d5217140f5851507fa0b14902401b8036008a0b0c0ff1419041e0bd81751bb503fe4dc802280770cbc09240238c4e00ec01140e787963212011c9f10c4e00ec46a857b0c4e008cbd8803b13f627d43f787910ade27b438980e70b12157c2be893d037e04cc28b851881cf027c04e87a680770eb41d783b30076212c16f8467109a432a01dc3af07661fb4356846121fe144c86f40238c4e008c36e857b052e274c299855f0afa15bc49e89f713da27ecad080f3133212a408383830e2604cc0df803b13c6386c1cc897513ea192c04e879101cd00ee0df86d5020e0e0c38981330b12027c1e585170f921f1c424891d114622143f48521190a1224067869112ea1d7c07f83672eea1ef449a950d02c200ec608484d8a26431216fc3ad075e0ec41d982de909711e422f884c8fdb0eb41d783b327be144c9e246dd8c4e1b7447f87ed0a66212c07989190732243248cc57d127d24362658e1b0afa252c146893291ff1b7431383ad075e0244426890d1232144c47f4919875a0ebc1d990d907fa432a486c9d51c360e644b9828d13b91b762b78627121a2464219884d075a0ebc1d887ed07961b749dd490d875a0ebc048884d0866275c1e588ffa18a117c86f48d586fe0e14486484d875e0ec41d990d50a264392313ce130c4d212e2be894c8fdb15f449d46278fda213450a83550abe28342be856f128227a45048627026627f421988ff11761fccb6547ed91aa212c3f6894100460a5c4f4872d1426172c2de83ad0762263c36383690d5641fc9c6891f88c24e7a425c7ed1282008c2af888d0202212c46aca15109b15ec506484b852e263c42595a11335212e3c9836707620ecc14c830913565dd45b98849108a28243f888fb0e2624d4164873a8fef2dcc2c147ed8afa28323e0ca23144a26441b289868dbb11e4356c3af07620ecca13851327f1189e70d839912ee0a3450840238046099a2e2c309109514561d783b322ce144c8b642dfa796144c9dd41eb875a0ebc1d993830a264df2073c587033a1fdc46a88b30a29015e21988fe8047384c2e585bd01ce1ba4011958f0e9e1b1a011c0e713120eb41d8850102fa008c4a08533129224ec2bd81cd0b4224f44a7894b0d564fca011c989005a140407385cb004617140f5838f01fe532410782b100ae0ca41cb82df136e47cc935821312b50b7e2e58989005a0ac401185c5071e03fc10780e7075e1ab435582df0a6626b44d48045077a21643e8862704262594495895e8c4f3edc93485f9844e3d0216fc3751429015e2e5802d05620eb41d783b107660b7c379926725b2425c96e92db25c2477402b85f907fa213428996d685bf172c01682b125ce26dc186899a83d705f407283550abe040418b879703820e4c4238849104e1fc4123893512861b7450e40e793120d542af83b10766039c183862701ca05f40f5810105be0c9c4a687c110921fc4acd893513662dcc50d47c1aeea5f8c5118a290f1a24aa16fc17d03d60404072830706aa157c2e580230b8a521c3e0832f041a247c4ad8941125e1fb4413895705bd24be1d883b32b3624d44d58b731411247e01185c5041a26a448f965b12ae254a48fc0230b8a083408083550abe20c43f88943123e24d44978957844e084c7db494386aa157c3a6892b0aea252450c8935838204cc0af47c1942625344d081c12cb620c441487f11086566cb7089b306e228a20f5c5cb004617141c7832906420cb407f8963041a521c4d08a13130226a40f582271f6d189e07383070b9616f4ac7874f0d8e189cad087c1065a247e08086dd141228744ce965b1052210cbba8a19123315f44a147c181ce563c354874f0b9616f436386272b420c1c1aa80230b8a0cb41978101041a24d44258a15135a1f04b2d484b8abe1ef448c891f105a212cb2d9775141a15f44a049358abe268c3de899f123e15f4425977512691f062af83b1106220ac3f888fb0f7a28942be89fb129e04cc0e0816108c2280c4b247bd8e261e4c39d46dd87620ecc5b9857706f5189eac785cb0b7a1d3c363802d12ad039e4c485cb005a0ec41d989b501ce0ac41598b730c4e284c61586dd0f7a376c0e685828f7b1404b5885828c4f172c01682b3067e0ccc1d789b10a021f04313898b137626f43de90af05a241b24dec3af0762462c168935493774a9c168913893170eb41d7934505a245e2426c5e51da1189e1d683af0762448c90b9229239a420c021806f08c2189c125881710ae5b8c1dc47c1875a0ec41d985130f8226ec90e9129246e42248e983fd08c2262c42649bb875a0ec41d982d120e645fc8cb87bd227d)) (q (ReplayFast.packedGroup 6 0x24c66c86a118820e7c634858517ae164c2c88cd10abe06bc1bc8ce32db6304c3c481b90a821df4a8c95da837316343c281b904fa2e0c3c08e4505160a0c1358cdf16220c94543830a8efb157c049858d0cd20de43c48ce30b0a163c66c8a270efa1cc477e4789835e096caed477d8b1a27bc3c487850efa06e43ba827d1c8218cc5c1826b034a25dc7114669812616343508c41073e31a45eb855f0efa1dd43348a89038204e44d18ce082730d5c1bf85910b1a334436783170f2e60cc09c8842933b150473f46a18b1a024c3508b83073e0a2463446a18efa06bc176824d2d5219a22c2c58d01261614634839f8eea069c1cf8f8306ea19a22c2c58d012630dc4ce8c4117ae1644668837f0d420d5c4d08ce10d9e1e5c09c8843067b070c1c941398b1a163c66c81390e2e164c66581b90b0a20dc468833d0c9219441218cdf2afa2e0a4d0c58d01262f5c61b899d18821a844d08ce30abe1df43ba89a38d821d424d0c58d0b1e33642c88cd10b665684609499d8efa06bc1a7837106de19a2350c093036a16343c083070602304c1848bd68cd3024c2c6858f19c633642b28a88898f3ca416e8df288af115c6e58d9d058e369222bccf11cd60b14708409381261a8422e84630cd216342c984571d6a131c2128f371dae26747258f228127163c2c9809308951a86334858d0b261a8426384568d431a843348d491dc201b42c685910b2610b41e495a51172088c11d84aa933f3b1c2128ea0932301544c8499d8b1a16442c785410a26340222bc45708de118c77044579df2115c78740938b7217042c785931dea5464226899d002a00741e3952d07f2267c049847b1afa365c6c285db00da003c6c440938abe365404980e50a11267e785899d933a3ad423d8d78933b11d423b8d9482c3058464288831061266e3bf96d29333609416e9820932730b47ce49918a26032c29b88a5294a224c792498f815202b44a7498b83162dca4c4c65709821a0a4c3c6db0e0926160df85671cb51b56270852a804f009c36a8029130a0a244e2498586e60dda36ac6d5004d260e1fe90dc930358a402b46d58daa603c3d4987906ed1b561bb83730da925fe16987d892fb24ec090497b80c23b924bcc289157125de0f48a872af10b2690a82c923bd25d6056802e8003000400580ee92e754445b9496d8f2218e4b38461b8ade16740d096768c33186c2d1861892d700d403445fb8bf64f3a07cc3171cce5b8200dc01b01f125a600d8de692cf006cb3041a5803606924b2c01b295d1c9600d872480e7006c039465f8036197a4b1c01b2c81257e00d95e692bb006cb1d495b803638d24abc01b2c59254e00d962692a3006cb01494f803659e24a6c01b29bd252e00d95609293006cb2c4943803656524a0c01b29d924fe00d94fe927b006ca8a471980361c62088c01b022124ee00d948c822b006c08a402f803600ba2e7c01b0b9d166625f8599309d0d364238843105a20dc1a64935a0ca424a499c7310c8124c613a8260925f3af47d8492ba96a0dea3afc5bb0ebd17361b385cc80af158402b4919871e2612486c3712c2923fe1aa8d188257072c0954469895211a2471c46111c5235638e9884918f011471f48a39dba5c32097c1cd025d223603d981c8a4f17fc29347b9807a231a318c7ab0f7113b6190863085cf16341734145828a13b232dc6d72965111e32d84468117109404540b9817236c2442c0b91d3121ee05c8d4a909b02e4784484b81723c1241dc0b91ca9204605c8e42901702e46f647ef817236023f6c0b91e191f2605c8ede8f8f02e477f47c181723c423dec0b91e011e9e00d82690052568a3afc5c32f7d147e299851e825f04bcbd740078bbe001a3a0c3832c411cfe1ab8b3c8e0704b4bb346d580520a2436a46dda5fe016484d46d5851a272a361c5712b011aee3cf8b448d5b0d5c184880a85ff0c9417f469781723a022dfc1410aee576a15dc10f290104fe89782bb23e100a609f80290b7e257434b8a1f2daa1dcc149955113891a5e0ec81db2a5516fe01481d903b654ac09f8291143d0e7638a856108662ee209fc0292daa009c3b99585301e076c6ac40298052009e013980e80530e744bc80290abe342a014c13f12d60ddc1aa83791306259c38a802912da070c2df884511f6559c4bf96af12f117362b287bc8b7f00a44b6836503ba076449083070612564c4b4413f83ba076c1b7813e873b25ec014829312d90dde0ed825e805307740ec8029197625a2014c24506ee00a44b581dd12fe0e744b382990bee0c3496b837513050e764bf81cb005225ac19489670bee260c1ce87c312f50e76014896b12fe17dc4c1829912a20ddc0ee860b06ea4bba1bbc02912d6259c1ae835f13060ddc498434d8d2e0baa014c1dd03b600a41b5959706960d340cf876f073a260c356893112ce0da42e685bf03b2223419486c712a249dc90a821720251ab64b386ab065a25fa313c7410eb61cfa2e5c6632ffd171603e87b28b7b330453f8565196d14862f985d90432185a28cc7b32b81145e1b28a8c8a2b5bf404c450790f63fb4348904e8807100c205841d27fd100e821840320590ece1b08bcc876327cc9e943af94020a3c62843ad80361aec3619626873317841de436daf3639c4206927886a31e8c380430b8f461c0a16fc41925690a7e3d2870883d7) (q (ReplayFast.packedGroup 6 0x3b0c15849f18e8e27c2504c38d04f609f402d8a00940f253c0904a0593f213324c1d65d09991f863f08983277d05b60b6892893bb47fc4ee916086171e6c1854a01837608323f0d0c521a210347b446e38fc21b8c2e7477d989a1df4bdd9258930710544c149fda1b63dc24fdc5f7197d27de215842f09825692341c7a9098a1a0a4fac1b10346049a4f9c7270b9d27c63a681a693df609c8ce49eda0d641e422f906e93d314ec1f949e593ca46147ca8401232127964f2841907fe3e224f2cf87081a45e24f1c2690052198432e81a52d35278631681a693bb0b1497249db8dfa1bfc0d349d7831655224eacfad24aa106490f49d3884210247b5445b88b65c1c20c975e814708d405149d197f60c3462f49cf80fe02c23bbc7770f0e19f24e5cfd32592106495742dfa55a272c16f8fcc93970ffc2008fd493934414bf590cc8657180419549c7ab4a10aa4e2c79b0ea527069b089c11f4a107c91149c18822104c7d8417582ea05ac0ad49bd825a13324ddc2d12dd926e60658d72936f0714a4e49b5a6860b748ad4851885e5cca38dcc830dde1c6c42847898f124e9a4d9c229044e403a4d8c4a7099926bea4a8da88147175c05149ad85de5c224d5c2d5242926a60dd820e9347035401743e582661c4c1f249a19276539a4cfc4f70a55267618887d88a8f151cb66465f8cbe15624bdc7250aa925de08480e2929b188c6974737829a056a39ac7370e6a514a49fc285051e2cda1a2c261068a099a1eac5e300820f52499d4eb126523362ef85e3237122e6b5a8f5a91470a2462b489baf8a14d23c0c7810fb1216e31194d48fa34914a2382c7263d1e2e12283b08f130b748b545b585ba4eb2145c28b05611506142828f16c906be2ed86230752150434688cd0b6a21ac44c81ae8f032f3c2998be28efb313416e82c52665050e0a38143005d1dd638286d705611c6ea4c86188da70e2c086815a829300940a494d10ab91b36192964685930e8c164911e84af095c0a3960a8d4b089c11490608d270cfca9446858f3e57aa327c48b2b4917ee02f805b02b5038607086a52bd917e62ea948e8b271784ae243cf846a17cc1e741b38bfa06cc61645918106056a2c7c2dd10fd1636227844d0c5a15622c2cad915861f641888ac680db01b44bd453b80da17ea26ec06d2d11006e036801a893301b4737448380da5fea22bc06d2cc510f60369478861701b4ba9428b80da587210fc06d1299036e03680da843701b438d41bb80da55e20dcc06d127d06d6036868481a301b406841a780da1e2a0adc06d03750286098871507c9024ea7594ee80db024c0368d57017e3c0a036c0a10c9e355c6fc806d03723cdc11386d31752362422f889b1dd101b60dc858d0b26267c03684cd045e31e42ec866702731ffca4c8d32814338142c6859311463c0a049c4571a5a06e40498499043e178c0d380a11a7a0114b4f885511d604e427a8d5110e606d478c821a82731aa40d380a11a7a349c28584d3087a0c2a050cd2d0bc606e4049849909fe13c46938d5100821a34065815b09b6144c6a1806d01421bbc09c8c1e82b706e404984990b1a163c44e88930fce23dca67815b10e5069e0498499036a069c14586cd1a790a2e1da828a843f024c24c8d6d0a0213f46938d3d051634b42f28093093235b42798d510372087a22bc457090606e40498499036a069c090850109fe384443f8eba890706e424185f90fb1120e3ba878109ba1c0222bc42100d910f62f095ae886f08742c2430b8b22163c69b843d1aa1086e0498d99093106e634981b909ba024c24c81b5034e048427f821b061610dc7088df31bbe34b42f08039077a213c42a94a511560a0c22b4437836a069c0908093093213fc18584831a7a3a7401b877d0a7610dc457477d89ba17e475d4483836a069c0908093093213fc18584dd008a17941de88551156120c79485130a6d120e2f28045036a069c0908093093213fc18583bd10aa22ac2418d510a7617e6377806c8907179402283bd10b210de3e885f8843706d40d381210126126427f869309ba086c14584831d7635b43be843685170a2c03644838bc606d40d381210126126427f87891a7a120c3e6c037042e32d23c4c5e3008a0ef442894990f121df445c806c8f13350c03686ef0a411e161138068843706d40d381210126126427f869309ba16442c98e111bbe3794696885b00725694641841700a621643e8821a8d2737e43c28db91aae024c24c84ff1d421e2471886930efb00dc3be969e8f13024c24c84ff1d42355c01b830b2d3e21643e88f41045e01b23c2c4dd1e7a0b746fc428b882a0a2a3bed5210cd11b4e23c83d28d6b5de446f46a1882e31ca334c03700a6085c034445788ae14da0dcc0930932134c27984f50371161620c83cf1249137604984990a021b4a10dc21b00d1131eb06808e88af37cc289885a887f00dc115867a873f089c12e430b8616355c2008ea08617102c1fe8d3c85173a842108d3c8507144c3e6421b843634b41098d308437086c1138dce8373163c2c88457087a131c6da41af887e003426e41878bc60b1c35a41398452088c6964093812616345eb839f18d21a846208187038604e40dc8ce0830f19a42c68093073e31a45eb86a118820d5c2c2858f19b2157c0d381af0b26061c7419519133906e6334858d0b1e) (ReplayFast.packedGroup 6 0x2894a79831304aa27d4a5c8a2514de34549554545aada185212ad6bb29e628940ab83132ec219fc26289f52972289409295472d761ddc858825501f631d421583f91cba17143d9915d161605445c884f50a0227c42ae854484ab10ac4fa96bb29e60494aa387772aa626dc0c596bb2aa60fac51290b1004e253c27a84fb0f6e05442f4837b04aa223a72ed0ad2e0a098272dc6bd0d8a173a68acd1526a210847f84d15882a105c7fd4b0ba44231cc9a9934f08c64d1a57cc483013102c604080b094df29bc68a497992f22be2580c6591b092afe5808289157d089611282311f552bce50c85828f0319644b3431b86362bcc564831716150c0e18983030f02302418c8315192124ce2ef893328f939665958afd062e2b4272ad44521e211eca2048e991d251f21e9d34d07a647ea728c7071c97140c092444b89c2148c2254e4589fa37ea721caf305262c225dcc1bb177114be29792de9c83108480a495d80962572507c1cb12b918065078b1086370c6c62f831917790a063318280846f605411b90530822406a11bc41f08264f92116cb93046e08b43004e3fa8c65c9c82a4e3b9f5a10349164281815e0a0271cc1a70a761b9a35bc347029914f642a86ef0a791ac635b85a70d61180611590528a5f4dac16391f68a5307c4104d4cb291214a429586012ec5045e1818207185a082408b852e936b26d48fa4e3592b6127a541ca8318c20da45334ddf9bbe4602718c2c525d1377e90f82c525f530feb5a8dde95070d941b18a8297ab5b7461f8bd49c5b41dc16290a699f34bac162916a925b0b64c3b47898f124822238d529059111a6496846908e12f7625c8cf888e311c49f68473219d295688a90a92121145e28b8bbf14aa0d9c5ee48ff85e20d040ad42c991fe0b2228bc51718de0da4534451786c6145a714cd7d2421388e8f796f1249d386e331982a9c2b5cf4251418183520602691c2d71a45384e2db95c29a1703646854c8ba6f20b1c9714adb95b6322c58545f58f4a17d2708d75f0452087488b462b8c5606924f7d15f23fa0b1497149ed93da27bc233847922f538362ec961928f9372e1308dcb04cd38161148c72889718a42254df9b0ea0dea6f9d5d92a5137b6c11869b14cb037406c8a65055d379e3ec8de71592182c5e84de78c1e38a26f2c5830d911cde1c3839506d61cda6efcf2d06f5373e16393229483290428749e186d63d6a314c62913c136fe1c3828b055a36fc15842c385860b648f345218a421764b9d4dcb849a0dea5a1cb4315a60a345554b43850a0a445a14dbfac625f82317d875056518ae317862b13b536e6239845921d136d6c1f8db526a20ff49ac4db5881210549a24db18346129a6d4ca6b1b2936963d284cc9b3b36fcb424bf9868e2fe415a4d99999612cc66f4d95ae7a33747ad4b3f9b2a2cfa556c28d1559365e1488285174d3656148828517492cfe59f8b2e9b13252c13f4b85850a0a445c24d85acf6255a277c50f0a1615bc2774d81985a180c3814d7d9afa0b5c15f91549afb4bbc16291729af3478489082c1240535ce3fc87de9adb4f4491e887f247a4c5c162919a9aaf243ca4996fe9aa317641148e48830306840c0471b882a1c6a21fc2d3087d345e08697f2875b009c1d6400f8812003a4b6c56112d9259eb6a896697c7159c68b475f8b921d7a4a9c02712a5250601389408d471a8c5f14257814e095a46cc0452d3d1c8625988d88a4f018429341458e4205126a6c0270b9d06ee0f481ba801f175400749118f1e244268bc3612ca131d668b8c749a970b5c16c916297df142c287857709dd29be142828f16bd26ce5f78a6f06ca0d9c52b430193663e8c11a921082230c04be981109a931574278855a9a870984c3a82589a7b3fd411391f69a6f00741054d31a3ee31cc9a44a6f978e0da45374bef954e324c1b18bee92bf5f4c4af4d2f88ce50aa696c3712a5225524e8c9d10612602a693c317061a2ff268cc25306a5342e06e815a99e331b43558c6e99773fc423c8ffc996b5aec3844c5795be2cb45688b2b0bee2baa1b6c26b06da3ef2628ce7522de483416292ec9743422c2339238969f2e8c5a78ba1168217dc5ad4c4d8f1e1aac37c49fb93f633025bfd817003a5fd21d9c3b317651cfe39f8b7e98732efc5e68057178930deb84823a986b04542964c2b98563db422f8f76985711e4230903c983f294c5de836717a9306e48c8fb89823089c92d46e38dc6069a4b4c7a312d1300e85c82ac8127117c0494b998cb22e625f1c343055d2eee042844c977317ec105431b862a0c6c3ec47558ef61d525d4d34123ea08bc7f74b45a01e102480141bb853606ea4d3c3a9134d05b6a8b816c9327264c31a4b3d881a3eaa56cd20f201a08bc9d74a399642158c51c4ac3803a0fda543c567147115162a2858294cb0e240ad431395b20c4a514c061021e0fda06dc0d101b6142a4f9c0832939101e20f8fa6880b10142038fb08b0b27cc4ae4237a4aa08dc7d643138b0a1f6418d8312944f0cbc1204a258396558a511c0a7129128865758715165927ce02381248ccb17842f2866524c91c8e1a9872313e5287e03e84a68e0b1dfc3b98704943b1c8c1a94a1b882e10749a4496392c61c0250cc7292ead285603683f6942731845de86ab18bd27ee61c8c0d13f62f3a433c8672b4928462fd8206941b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9f27a2c28516d93cf608695b69e732b54abe4c119822416279bd049016e43e2797c1bb041d3856301842a9b7327dc11d44378bae10da5c0c2891701287e50f8ad0950f2a1c5964ce399c62a2455385611541346eb378d1a9b13414405b91028e7b11fc39e8877123518160d386050e49106e20d8d8918d1106e1d9841b192236261448b4e927f24fcb734b3b977e0a2459d4d4b81ea06e2688c229046a3dea4e7c273139d302e7c29173045e447a52dc7cf001601a20d7c463035d087610e8a5a97f35a0c16549a381062fe24b4c46f1b71171e0138d88860715dc18144a58b8e25a20b6c1dd134505a60b4816c87cb15941f244378be610da051c03901450f9e1f384a4942b59f40d89686936b5b944d542819c2a0a024d5d54d0856570450a40dd85620abc06e956883030604adb42cf929609f2166d67b04021dfc4af41b983d20a6c0dc42cb936a0b2c16689ab223d0b3616782cd226126d64da8d4b24020b6c88e4af18ee2302a552caa50ac634421afc35f15e20d7451f4f29af2e4d9c37986f728a10b2e16882cb05a645da792c42b085e12fc1fb4f2389fe04924c6cd0b055916d62da898d2f7a44aa671d80119c5323604c807900ee06d253ad7e714d129b66468a6d14e916d68b785b524193c46637829319cd1fde3fb837a9e1f07f411d4f0d852661a24d8c9b109a13c2e13f83b0894351343779448893f0c8c251854d093d02b62518c2d0159127e24f84a100b65fd2769d75f1d4e107cb834c8d8ac6159c6464a6d8ac229b22a8ced30aa131264348c4916613c2656a827c9e0f0a4c5344c53804e109462984cc9e0b3eec82b4ec783f63b1a781c1fb12ad26c621289b09e03255c1074eff86820dea77ed5ed0b865c62721d65d1c850d0e1798343034d12964ba84a49df3459416e938c9deb0e241564ee9849e3b42721ce430b951ebe1cb87ae9dcb2504b8443ff87fe108420b93d087ff409481d83ff202d365e6cb8ac1051a2cc24a0c12d12813b8693a80ab015e0fc276fc3b327553b768be91a108323e324a0c9412e6616dcbb24ed9804e25f2671cce30ac6344a4c5c98b055d3b5ec26850e80cb01940174cf999f20b5c15f914c945f28bc51e4ed18f4e09e2763c27512ad3b0e11a82291f5d3af65ec828d167530de18f8c369d7728ac0488ab4955b2ab45704eb59826338462085f719c53ac65a0828d17d53abe1488285173d3a8e04b897c9d43024451e4a07836e55fa432c1cd140d106ec16841b0dde42fc43293889d3b547413f4e9995aa09e2749c23504523e9220dc41b27193a2e3d289628e7f1cfc2174e438c8a54da60dcc1b1c853a1e096973d1bfd3a0e01c80431ef53a065e3829317d539fe5ec8293177d39ee04a8097005d2ed604a8097176939d65e88293177939ce1778ed894a7180c0318a52976b07144a8897c94a7360438197ac86b32ed45de835914a526f64de83b0946307c4a6597088a9b153411d49c386ae28c2056c4a1093e02b44e14d99816e424a60dc291051e31725cdd3fd0522306a4a0c12d2e6625045cd827897bb2f746cc4e7183f208ea737c1e9053539ae4f1827a9ccf09e41d849198d4a3ed411a92628f07278c371c7a704f9103eaa987830dc508de11b840f1232105421090189233103c9ec8417208920be417891886bf0da41af491985b2418410b929c905f0b6411782191f8d1cfe25f89c685830b0489343b3876620bc48c873e876724641d9882e86bf0d7c51843e9a9120fa4ad24c53894e25d6054897494c30d5c530491f98a60a4c651464b9f820cc2247c64b0c922ada20ecdf5091d05160a282ac8837247c86142c3858660ba207c41d081e106c80f4e5d85ae0b648c441358be604d224ac2ad09ba0abc68584952fc1394e00f97189b532b649078c73270d349e416929097eb5e94a6583308dc7043c29687710ef21dfc37140df81be2fd268ac76f0b3932ee89682db24c5307e285818b05910b0e161983098171de43bf87830dc5299653282b0925b302c5eb4789925a1e22605c4b917d524b6496924d05b6449a189c3130c7d2f56a9f902108f63da25dccac5145a0d6456340ff81fe19fa5d6cc0b193103fe07f84c88a8b014c2f98544975302445194b93839a1ea42ce4b0b80da056c03f802e80cb24ec03241578472055a4e8c9d116152dc66368d27177d164603f859096171f645d6831117792b0e729880087df0fbc1f885c11e5d27264e48ac31eea10547b44ac3882e10848684447888e2b0a541cc5305122dc2051c4190145123e247815a943f2bf41b28b2c93cf306c0af49b788f24072433c077143d20260438da88feb09ac40443bb9506307a18dccbb1ec90c4ea7083ba860713a479642e780da1fd212ac9e71621055e12a81e905365aec858954705ce28944fa812506065aec0ab831304aa26dcabe824f10ce2c2c0f893bf063526de61693bf14dd219e5c993711fee4d3420c8b06860742c4b5d825503d20a6caa382e7144a27d409288672d76055c1898255060655f41278b0b04663022433d0b12d7609540f4829b2a8e219c173c7a9039a0b9c5dc4867944a27d40928d152d76055c1898255136e56f432c957d2ba61e741278b0b181203ec1bd88669617009cb158063129d26de68a8a6e90cf2f545d4431384aa10bc21584c1185a522432c89f52ba6219a12ad6bb02ae) (ReplayFast.packedGroup 6 0x3b0c20b841928c93b0e9f8842127d139be737836906ce2b1a737ca2d06ca28ca1bcc42b091610ba1bbcbb32cfe2f1209dd73906f20ddc04a809712763c6207ac0f502750e063b883809cbf0de42c091bd0a063976abd8f189ca739746ea4e2991ca38a2474c5df11d1333e8c38f692306118c8bd4bf78b12161c66748f197ee0efa3e9c03d0fa6573a37bc8f10dee1bcc9314e4d9cde08ea552caa519c138ee2dd85b71ca657b2718c18b2d6a59b22cdc59b0b3a1ea42654e29a97a57da651c4330e41326e312824a96eb09840a8825306f5194e3299470961b4f6c9e4846327ad1d5623a8e4c8e031dcc3aa4653961a5e8c9f344a58f4619f432984a52d76009c0d2870092bb04940e6895c961b11dc23a9106960b532c2968f652e11186e2b784e10c3616743bc978295cf069c17984dc94d3328c2598c9a948b29141448a6894eb51fc20b8e289147228c5ba4a35960a2b9c51a8be3161929b65368a749c530ff48174dd99eb6129a6a1cdd9081210848194b1b8712350c7d84aeb95d62c6c55d97a116413766a0b840b20c126a61b9826685ef069c17b89a88827104c7f0932308324bda66ed57319ba160a19ac335078d375677c9202941b16dc2dd8a0c9b731284a20477b8ef635226bec2ef14c90046a2c80112369350e205922e9a175d7c337899899f31b6c6cf4c358cde4162373d3af27521084806469d9ec601647f545238a4617fc34e86e698570cfc4c645e98bd2258a611c5df2bba31c2557c53b07e9298620b84151f610d661ac8aaf06c629824b8c971243530466158c348e6f177c39b47af8e9a1eba5f7d3eb0cde4fb24e2c71f13892eee06f866f307526664cc933f24ca0b148dc46658cca54925a2ce5f298d2c3e0ec8063005d18162d094e28abb15743bd86048a632bc429840dd8d360372557d83d14cd285e16b96ec93e738c4901499588ea26524e3c309062e308a209c4131fd210447ed4413883e104c97e499d933a2eba4d1d0491f560b1c7f0492b982a17dc621488f9afa285c714454f8a9e2eea155cb0505564efa1c5cfa50842488a091c93b129e048a041c38b0da6342c041454bad6a24aa226c54b08991fde0f8823c85cf175417347819d86304239bc5a124c2176c93145a18bb217542e992648a0b14147d3454b8a961abc20585a0889b3c1439b844d24a91cde1c482c71fca103498346b7a8de0b1c99d408381061ada38dc5bb078d1abebc290608b4348bca0b82c72615152e2048421071214167ee82c720651276a32844d858e4cc2225d25b28d60b1c99a441b88f61194a1743ebb0ea37546a143899c7610842048fa685cf1bbc35742c182b6342c4d142ab962a14cc587417d83520dec1a981db04a624ea0b0ccf923ce0b049044107968a1084205939081bf49748d882c5266d036e576828d155d02c606f80b10f3a235406d835121621d4c3a884f5023a03dc0838dd902c20c8cb5d867d08565fe4aa982e682c3376408e817d17ea0cc417989f105de10ac5c8849d003a01b4155814c820f02c43ce8351005a036c058879d01be046c1a88bef0661037e08380b181b603f40b080fb1bb2037c058837b023a046c57c987482c319fc058835101be036c01384c5098205842828ed701f6046c08e80fd06f60e2457c83eb0bd210ac2a6826104a2223a1f5c0fd023a046c2a5833082c313d40be8af30c8a1fda058c67f0652036c08d80df072a0e1c07e80fb15f20c8407b84c1095216843d58351085642c421495bd291214ec058850502c213842258ce312522d54588416188560e541c383f7003a01b402e97ff12521cdc21583c902960582058c38701b610ac3d595bd01be0e5407d83210b420d4427a858301622dcc1f5416196222f5c5a78c1319a2058466543eb969e0a1462b40df81be10ba058c0270a9e06d4036898f0161037e06d80fb0236047407e80df1bb236e206fc0db13e610ac10895ad0836141407b80fd023a046c07d84c1098a199c013877721622be406f84e107d6338c017844d0a2e0ecc7a78928889b4ea49c393b3201a1c6c9d740dfa1621ddc21589c70f02037c66e834f19c6051c22689290a2e49cc9c3900d086e4eba06fc0df12523daa06fc0df1f5927cead680db01fa047408d80fb1ef1152e1c5842b0a962fbc4c983eb0ee65bac37189f3005d106e06d80f701fa047408d80fb098213142c18cdd2b5a3e0c19783230856160c3bb96bb15f2058c4e387810836153c7d6c1b500da02c27c1c11b023a56b47bcc35106620e2c6dccaf904cd2fbe2a595bd1325036e06d867e8a975aec4fb830481b7036c2a583510a1607aca94879d2d7656f433e88cb0662192c7e289f681b71ddc2608db9038a12d456a89b501b6170c5f74db986a2152c285850f098a160cb4984e11b720cc46828b01128e27dca5c4d059f0634122a5c54b0aa753e4214454b8a1e142c31d84c50b06152c3d5838703963de42144351ad760d42226c55308993e0e142828f16d13a4e74997809ed311d422f9198986b408480b84671ed1139601284e51869275e7ce89d69deb07e4b2e4787a10e43e416e907085173bd4145458d8b1a155a24ec78705e25ddcb9b806d093a60aa7bcc42b024214ec2488a289ed731a41448b8295e72bcc1bd488f8856223c6dc4d3da0ae3f941638fac99db16242c58cec844b089469e4f658efe)) (q (ReplayFast.packedGroup 6 0x1e403b843f036a4d7a3f2d23d0fca507c4e7814f13c250e4b6484f7285a1094a12903b13224fda4f0c2dd1ec65cfa4e7d23d20761f94a0f89cf2d9250e416e8049013201ac03d973f122e4aec3fe8805284a1894a4f95430496534c19980c92a524c5a4e7c5df07f210949fb80551357089c6dd47e5949e11bca1984ff0fca466a4cdd54f298d1f9622c923d00821164527846f286613f4a1c82dd0bb6079c3aa84f128491d56402804105ba1f92248c5df09211396235875487cf005c272402180420f9a4c8c40b1321087e1c6821e932f0e3c2a1470f8f3e1c3a145c77f051503d608480f48d071964341492f84ea2dfa0a3c1471a310b3e02d89ce840f08342e181d90b6e0b3c10348a3986e09021f4c1d907d120260ed8b0a87cf004c1f347e1897212b465647c38ade04f2387c71d2bfd150e3878c5b0a8638cc630454394de61141c3870f2aae1e3cc228a830f8631642b087130b0e1ea45af83852df2542c2548c550ca256cc219887d110222cc1b6876d0a862fec36784d32996228a387c70f30911f0ec2287ab8f520ffa387c289308a29bc387838716f91c3ec228a6f0dd200b21ffc56f2afd0e1e4cd97aa87071e7407f436d87061e3c368876c85bf42c4013879d0ea201ce35e8072855710a46b295e317322d3415597b12b5a0914876836b18ad0aaeaf18d6508522e641558b4d0caa195c0e58997024228a456a82452b5a24bc3e1836b1806315c722844d0e1d0aae21486550cae072c4cb812114522b6c6b295e317320914ad6838713562d34214863b06d61f0c5cc867f0f5656f41c78667125e4efc81889e50556278416f88090fc2123458d8a4b07fe0104724845f06d920260488a2f1011278612d89e11393272405b8c10925f1f0c4974997ab5a28940e5811b08521eacade838706d660d44cb826095b710a4bf286570cfe5aec51281cb2aa6570427c84fb0162132228cc10f09061462564c64504c1265e023817915f124be1b5840795b62b22202c92f132e10142034997967a48aa466ce6f16062b5c1b18a3e8bff14b429585ff07e510467ca84111f0d216e65f879718b51e6642d87990f26339a42dcc6b0f2231ba3e9cb7b050a2c223b3cf9922621d9c1378f7923111d9e8d6826f2312105c7cc4565aa0e2592137c26f1f311246233806f18e2216c31184670fa61594611429b883e1d9a137d1b7237219bc05f91a304de10948ca8139226109be05b907b017e468c8db91b90cde012411a829b099613448988037027239948ca8b7301161244584919f048209bc231984523663d244cb429b9f320a6c05b907a85370a6c89844c788be028a14dc29b1f4e467a14dcf83231201247cc8227119a00dca3e880129b646e433394ef08b2118c8d191b3236e5aec09c84c7232a0a6c21297d506693e9e7c191891f32199c8db867f0272022c8ca4f839f323e0c20b91ac9f073e647bcc22718e53a8e02e817522b939a61348a309ccb04e41cf80a3232a188c8c4808b233d393611797228ecf1764336847301a61d9a263d1372372131c5b9c4212359131e11185f3006e131c694498b8572024a0a2c18b13162dcc0a24e47a80a412c2069454805b1ea401641ad87da06b214dc1e90536457402d805f02e938165c4828918dd32361c680471919371608e8af88eef5c74c2e438d870e39341c6877707612f86b92825897631f645d8831117992ed60138bb4959b07146ed803b159a2f8456a8dc51bd7278c13f4dc58076049467dc32d07612f86a4495f7159f13f42154acd838a25be01380951d4525360e280272b1a3a8c0c04913965a158458848d381f6233eadb810b038a009c5da8cfa918f3b84b424809812218ec516470f959612dc3d58ad703962b44b3a89f92eba2aac5169633159e2604566428b8ee20bcc145470bac5e248a17dcbe12d9508e617d82388d971f5437795de87bb178c01b82d304560792137c38f186e09a46a840939fda024c05f9324842710246994093812625bc935933d04261ff4a488deb1fd9084e385933c812747cc99f85df12de49ac109809321560164638880129b609bc4a6931a84df47cc99f896f24d6084c04990ab18e21ff4a52826b254a5c14322930d09020f747bc8fec812725bc935826b254a024c98d825b1011024e99f933d0cde25bc93585f304de47cc2ef821303a239a473283a90c46024c980870b0ffa20043ff87fb29b652646e2863d0c26118c387878f0d964ce446988d109fe233c48991590196285c39d470ba3e636bc7f640938bbe024c46345e58be6231c3ff94990ffa52442f2821308321c2c6f5496fa67a25bc337933e92df4cfc8f9933d12de4c3409c8fec92df25bc8f9933d0452176430180631f064c6c3118e05264a10941fa85111fda36bc12e87fd0ffe4ccc23188932932108499c861509fe13c42d591591c8e4cb27c1c08b264a381605f8fec92df47cc99e82290bb24c0476688010ffe536ca4c896f30864c6c9868e05267a0fe4208829d26493de620593329dcb089c2ef8dba8723096c772431d87220c7209cc5d9045e36bc20681389ed3176409c976c9ecb17644efc22f13bd028e01c80a286271524b9e40a3883219bc2e980a30b520c4a691cd231ec7530c076460d98e21d9c3ff85a90c193d3e312862325793be6a6b972c9daf15341204ec39d864184b6090229d87) (ReplayFast.packedGroup 6 0x4e249f285df03ce2004a6d86232eaa1ccc40188eb100a550c076888901e2526c35881550d161a24376901f1d5a3aa433580b52a89031e00080310506177c21f845f01d6013c00b8047230a01c40f388052a86030c9f8901f1d5a3aa4231835504b64acc464826d29a603b444480c7037e0bea061c43f08be0a0c075804f0002005c0188047230a01c42ef81e7100a550c06192fd0192398a061c00100620a0c2ef843f08be03ac0278017008e461403881e7100620d43fe949f203e1a6c703982306660b94aa592b3067e4e24061935104560c72061c04f087e117c00080310506177c0758017008e461403881e70ffa527c199954b25660b94a48901f2bda49fc10b805303e609a411d812b127d01c62ef82dd05ae0b1416893f127124bf49a88e07067e030a000c43f08be013c07582830bbe00049f880710a02461402082d7058a0b449c492fd26a2096c061d2b30d3605fc7178e072bda0ccc50585ac80e310fc22f804f00024fc407580710a024612038c283087e117c027800127e203ac2ef901f006e079c40295431cc6032c27993dc800310fc22f804f01d60a0c061918505ba407c000814f02fe4e247b19532800310fc22f804f01860a0c075845927b2461480f973f0ffa527c04c806b00f64acc64d8333119201dc03c880129b62014aa194a705ba1aa403885df0c46142c44494d301da000406380c925fa1d7c71b81490232056c0de8129088214fc2c18d2d04bd04a624095b9099a20f4333955f0c7904669f2901f230a0bc417c811926a21c1c094823d0f6a0a8a0a4c50b1c5e165c2778af90a4a3e72061c43f08be013c07582830c46177c038817b09ea4f7434681d10752407c01b8e9328fa1ff4401949f0ff623ac2f5949b2712096c9598075049209a4135927f22ba083c10582f51b8a0902027c43f08b203ac27e804f28a20a0c27f84f12342245ca1f406180820f54b768a5b1009013e07582830bbe10fc027806109fa13fc13784f128b613f483080cb02924de406194bd07f21094a0b851300aa1fe43e586a512d50526168822b2dd9030e2dd80cb09a6039427e8f550092030cb768a171d224edc0bf8e2f01320ac41598077029223fc1b885970b05030e27e86a480c3013c0ce828301d6018406185df056a0b5420583d789e2501a16ac2dd2e7e2014aa1800113550ad6278904c83cb054404c40c3922e0a0a030c19d050601240758425297a16dc27880c307ea007402e8061122e3c6c0f240c381d6109427894bd0b7606740248283087e532c48b904d05ba5cfc3fe8805293e550ca6980ed018603240a7932b01320ad403d83332a964b0a0cec2830bbe03ac27f819d084a52f42dd84f1234a3e5416a8511299603bc34687fd11265bc426d915501860ac216ac425297a16dc6e0804907ea007402e806103cb05d404c419d81d613fc7ca82830bbe03ac02784ff232210fc02a840b09e24694346851305aa1ff4077c037044e51f2027c0eb009e13fc8d4404f81d613f4a32804f09e25152027c283087e266c21a868d01960b7402081d107525cfc4d387fd0bd6224c3d884db009e14441eb940b084a0fd2075c43f08c6517421f846320b210fc231845f27d603ac14184592892119c88585df07be0674a0884f901de515a0cec7cd252a140ca3584250c0613e4a2b819d0d1a07921efc0370a0651ac02485df07f2102ca5e94110b6e16ec27c819d28ae51f434687fd1006527c44988eb29364ebc0bc825b1c5e02648ae92cd00d60fd464d851129960cccb7882b52669079601b947d1b761ff4005804f112627341fa419d842214a45aa40ef887e118c22f93eb01d6140ca35868d050600dc02a840b0a260b543e5878481d70a0c21f8463235e0104233910b08be4fac22c944901de51acb6484f707f21094a2b90592822032c28987e500aa1fe4c1d82d10f961f7c34d937712d603ac5aa814f1c5e57b2077c43f08c646bc21f84630506119c885905901de117c9f58049044e177c16e80410c460794402954301da053c04c807b259a23a414688c881df0a0c16e8041087e119c231910b0e661cbcb9f88052a862224077800d018e032482c973f0ffa527c9d78f3f1e86096c96688c9193609b419d883d017a0672141c43f08c60a0c92d42d5a94a224c1ed843309ad0a0e21f845f244610fc22c92491f6213fc21f912d08ce423c27e83df0b76498c7008283245e13c492780cb1322203ca6987df05aa224c2888e22932313f493184f1249e1a340658e01006a0b5428894cb09b622743f380eb029e21fe71782b085ab1094024833500c23a8a089c1132e610a0e27e83df050613c49274283a4aa102c931803501961a343f2975f05aa47f41e492551636144c3fc84db0f9622547a0885d04220a0c71d91c687bf00d4233908f09fa52f427883f9084a49549279263245e144c3f280cb0d1a01543fc84db2ebe0b6c16a87cb112a48448fe8f4110ba05fc108828307be45748e385eb2e311f9606580350a2635cc077443f887e43ac05b903a887f10fc9e8847528664f443f2919b285a48f44c88e2f22ba21fc20b903a90ff48f48cd93d110fe31cc6b682d104224d7c77e8a029323053c0bf939b05ae348a3f2d505207650b491e807900ee3bbc35081b504564d7a21fceef0fca466c28184ff09f250e4a1994250e6248f407d87b32076))) (q (q (ReplayFast.packedGroup 6 0x4b40e08337099a009c19d8237085e247a19dc5030bce553470f8722866f073409696f90996167428084fd13690706344812f05d2039c396824d025a066c19b87730f320da41348261011206fc1f281c107be0cea0e0c68901ce04bc174812d0382133219dd2c11aae508a19bc65d0b9654445ba41c18d121dccab881c085d31cb467882930a250706396879906d206fc1f283ff18ce0a4c66d419b81ce0934ae981a30362029c28a8260825f039c0cd81ef03361a2409780e718520a4cb098c4283371a2435a819b025e145c6378c4519d20704c198847105a3c44073824d020a54acabe81e903f206ac60b83d1052e0d4c3b795bc83ef0a4c621412f8d1604bc34480e70d4a584c340419b860e13ba097c68905ca1ad40df812f06122dc2097c13106ba1a2425e829901ce09a4097884910860d34441883703320cdcb35833b0486355c3b18765025a0ba40f4952b04f609e472181ab03360a4c33e419b99b633347158bdd090d04be14c813106ba1a2425e965b01ce1bb40cd81030de220f4441843103ee60dcc198ce119ca3354341812f2c4907de34481050422039c1348c6d2da207a4b2e8c6303ee20fc3ca961318d507de324864d052a20340fb44318532596c34480e70eb61d8c38b839305d2319cb0980e703d259746318105042209a463587211c4210c406683f90996224463446f18532596c1ae813101ce0cdcb35833b04861d6c3b1839305d2319c63281e904f61dfcafa44bd85321a240738269106220ac41488831072210c19b966b0676090c6ab875b0eca04b41c98c630e42027c63584870cb212a425e46ed9eb20bac636875d2fc51ad6277832f02091a2e34481050d1633a419784ee8d1731bc0e0835d02621e5c18b8393108e210c41688370d16305c352c105064613ba345c0e705325b4419b81e9048654ac7884689820a0ca4277468197fa0a4c60a467d8e42318a336c1f92c8e093c4af466b9e0e2a2a328c02713ea1394127957c8b5b00947744513ac9e2f62277c241020913960e6894889b70d8c1ab8a8b2a62310a1e4cf0312cd0ebe013894e820b0ebc588810504650ebe08283c907420eba082c3c9075e136c1e4810501ce0c84b1890ed09ca13bc28985f72bc9144e1488ce689df0a445ec44e58522305226dc3c9020a039c1d790ed064258c458b8add15d217dc56543c985560f2458883c91ab9121658080fd024911ceade80e688bb009c432444f8f5219f21e4d61701cd04160738105162a0a441478ce52cea31b2082c105063f58d40734105848a0eba073c0e70556039c0828b8516260f246738ebd19be5f2c1d0953b19ca0c7c1b5892a879343b4073410581ce0a3408290ed171104161468291156a039c75e810516b20db61b58936820b2e0cbe583a1170e0c7c2fb8b4a81cf1ddc63a844f014a58947028b3b020a117435580e7062e1e5cbf1884511f617345c087ab1ed5041652284851ed5039e5b0838508ba31d422780a508e6039c1e48f6b0f520ffc719950b0d02319c7028c632e6612a42c3878f0e261944642888106da1db40828bfc81cf5aec1c6845d18ea113c05296251c0a1e3c239854316c20e147b587a907fe58aca858681034e2fdc6328c6309521c3436786512c02039a239d7b11ed51176c38844f8eee0e1c63a43ef89160fba21fd7891f2910d65548b3688530b541d9441f849a3ada208c67f17b90f7eb7c8bdc87af24fc1558b428697084414887d2863b0aac19842f9ae12532cad242f589ca508422e944a84bb45cc88f82f922ca45d47c28c0b063a45c412e916b07ae41a463884910ffa0d2c8b494a501160bd477c916687af09748b5831d22e2447c7c28037181645d42ef82f922ca34a43fe880106965294a6d94bd2d9216e43b38731296245a4045951113fe459a12ed11f1f0a36bc60591751f0a447c18e917108de19b43ff94992bd216a412e429b85365834638431da2ea19bc18e434b900a1f3c88f8f85006e302c17c9165084a35148b3431d98163e1488f82f922ca13f48b7876708421bbc35a861885eb3e1488f82f922ca022c17a42f985f23e1217dd49f2922087217cd11f044e1a848b742f58272459a16ac24d069606ac38542b58dee1bc48fd42a380024982141c38d00922be2137c013003a25f2136c037042e1084290423d85ba01820f9c68d0196144c0f9420982ae0ec20f9cd532de5079e4658428837b416ca34842128bd0676210896a82ff08246c04155891654420a4c46729dd04ae26480b1099904a60658b4481e32dbc1428b0281933b743ac8edd083e1042063c5f10812185a061c04f08f6030c06384fd2821031e038804f08e6030c23d808b09fa5122061c04f08e611ec03880c9018e030c078808b023313fca2440f180e211ec23980c9018e030c27f9410818f031c23d807101e2022c1eb941081e311cc23d944909e250fa064d4510116505a063c0cb14be11cc03880c7011648ba063c0cb14be4922061d1a101164642027d08f018e43d4237910b009e031c87a846f2216030c064891720ed032606390f508de13fc8854081810225d422740c7a20a01c404590dd1eea102c02a8ee480e310fc22f846700024344075828300e213fc83b407180e2030e27e911280e35cfc3aa804f89e243f2000c00100620a0c21f845f01d6013c00b8047230a01c406193f1018e) (ReplayFast.packedGroup 6 0x2314460880711ce5cfc6e88dd32e7a20a438787c08f3337a47758dad11121e64b9f48538dde108429a44c38626203409b800d09863b8cbf7889d112e201c45f88891dd613fc6d6973f1bd1130e18981370b12022c42984c32a92334423d889b1d9200344318f2a913716242bb88348987022c2618891ad1e1dc430d44c38e1e04dc044800d09862b22431c6171e85130e26188630b12224466b8cd30e6215bc1488f171bfa34d4638489181222a7c31c8a9c90c715cc0e48d151e59214e2c585870b12214c5fb8d0119d6130c68186390122341c72f8a9890a7022caa4483f99a220d60488a9a9053138466b453989c233b2189c00d026e203474a80e70a723a6c23d8ea501120c4c1304539afde22544538e9f0a721bbc75645398b1214e2406c13708ce039a3e0c5870b1233442708cd88edb11e448a4137826e3cd2037c06f0b16161c23297a70f8104de09b8d668c2f162420486ef11365c0a09bc1371daa14f62c5858908165f4209bc53d1d66022c77b8d670a7a3acc09b861708423d4230bc06f001a162c2c385890eda17447a88e090dde08bc29a88a51156529c46d84410b52185a3b6c5890eda3c8427c8dc70a6e22a445f87c109e23d1a3b6d7cd11ca371a29ec00d007e3cd429e8f508733138465441378eda04dc759803f101a3b541fc800d0732213ca528828826f00342128ed51ea23cd46b386ef026e38223b6c3f9001a16243b68425106a1fe441f86ef0a6a229445494a5117e5c0c4448852907f162c2c48ecf1ac201541ed886310be201c460883f111311ec2b447f98b161624444885f11221fe476748918b121bbcb8185352bae3b02444c589113222acbf785350dde3c72429c4f11d9120fe2788f431b5e37f2404c5890a6d1db600685db07f2162c2c38589107e3ab401f8809101a11e43b688e31d9e213c4298ef1294a536c1ec85a926da3d0c2a4880f097e336241fc3f9001a20fc01f880d0eda14f478f884e907f02dc69d483d884a3ab241ccdfd09e237c241ac0b71aa920a63508d66901f162c2c38589198e1384664480d90120fe400685e111c600fc2c585870732203c42a8f511de2230423c8569091620347a1480f801a1784471803f0b16161c1cc853d10aa3cd477388c108f215a42458f2b101b1524664480987f2003401f886d1e3a14f478947f987b601546b047e59c7a237474a47df9d3e1f4e2058d3a8f9737241ed453d8b1214f23e0c58708ca5eda2b5c5871a8e356c232856a80c317546f88f13045e0b7421080608f6b108474f453d882a14f41cc4799900e2312006c00d1eb91356bda80cb09a91e1622f80e68eef2264bda400d801a383a3b6c5dd29991a862c5858900aa10041ed400d801a3ae46b582270d423cea160c45f087100366b580370bbe3d5c11797350f823d5c2c585870b125294a5388932e5a3b6c0458efb0c4610e42208463001a3d2c26c84f11e4d07feb0996bb02c5017e02f81ff05811d7e39881868b3b01c4a2741b7836e16723aec331021a3c623adc3730d491d6682e925f1eca504a397c1c5004e56344be472181f6253238bd5cd09c51c2e70a8f248def35641304095838a009c5da8095012e01b40b2897c8de315f407d95b72bee042c5da46eda77e1ad653a86b50816102480f46b59c824f0a352d5bb2b6d1a8e0df83e48d17613c4da4689986a416a341c92901cd1a0623c80e689d71e445ed44bd897a13aa33ec2c51d7d19ae8d591b48c9b444421091068c930b14049462b98f200dcb8b451985de1a8a1c6c38d0a3116461c685908c530e345734613871a2aba17bc38d05ed15761c6855c8bf70e3461545cb871a18aa2d6c38d13190d0e1c6834285830e341604585871a2be224ac38d092910761c6841c82eb0e340ba453b871a202228bc38d1c7114561c686288a270e344f844ef871a27a2275c38d140113761c689da89b70e3450844bd871a17ea036c38d00d912661c6853a89070e3426e4473871a126222bc38d090510f61c6845688630e3421e43df871a52721a6c38d127906d61c681b481a30e3406841a7871a069a0adc38d02b50cf62109400867759dc2708bfe84370e3401387b70436396a174c2b905a24552123c38d0b2209620fbcd91024904be0138584820b5cec30940e78d6a1a2408286a517fa04bc09d8c6f18da039c19b8c290bee2efa0e0c015004a0f22082c12f02761a9407381052b7a039c09786b50ede0bb408287a91d6a2f5a0cdc0150b59041607381050d121ad42778307042209a43528e7f03ee07044238827105a241419d8f1105d21a04149819b19ca3d6412383d105c21b440818041189a04d62ec8134867704ec09741f781ce1a241b281f71e21070609784ef060e0cecae881c303810cee2778689060e1e6419e433786de0c7e126825e83ef0a4c26d41c1b06e337a0cdc12f01ce0a5c14c81f706de0b520cbc4eb032d04be34481c10cd6066c396812f1cfd066e34481c10cd613bc0828f110d4a39fc340831f065e31b42fb819b18510c7e2778105065e1a240e0866b1e220a4c35286811cfe33942fb819b1885070607386590d4a11cc3b8876f0f52070412695d3025a54ac0d581a303620d4c0c5867f09920984aa9828313ed070618f86a508e61e743d48ce118262f5c0e085f7188107060978a8c8337039c097872d033619843b98689049a)) (q (ReplayFast.packedGroup 6 0x1b5600185870b1232bc27b8c0113f11a5e1e2855f1de6000c2c3858901161a5c0e481832a2e050425f899f195d1a5e04583c50abe3bcc2c385890d2e32dc36a8cb08d2f022c2af8ef3000617864cf85358abe161c2c48d0119da050426081831a12071c1498c7e8877137c00184fd000636f427b875e878b000c00683c5084a10ec27e84f70a6a34946a08d4f2f8e0ee229ac5350ada3b142d2d7cd1d8115b62f0853d10be1ddc78945358006179c2c385891b6e36ac6e18dbd1b6617842d2885f0d0e22ac46085350ada1ba4746443b801a0f1400184fd084a003421d81591e56356c29e8ec8887734946d58dc31b36176472643c58006179c2c3858909fa0f1c27b801700321a5c3dc8d251b7a36cc6db83c51b461a6c70382b12d6a532c65743c58b16161c0678eab078a225c6d5886b011636b4232843a8f7305643afcf2b2f9a3c5a34bc00309fa179c2c585870b1229e453f8a7b14fa22441f6808b12f5185e26f88850f7a02e40018593af9a13dc3e344df8626000c2818ea509be00322c7cdaf1bb9137e75984c388f6039a21cc5031d1d0efe281800287735c0c2f08d60801b000c0068d6f0772140c6bb43b99b0e16241dc85371156215446c8d708773163c6c343138a02000a09bc691019e137a006c00d1b0e21544558589062614da006cd87001a362c09b8d7700860c4c1dc84751b250c4e09b858f1aed054e20a85d7077904de001858b09fa13dc6c58d832f6a225c43581371afe3df46c941379b0e054c3f741298bae1054030c82307790036690800d1aee16246c384170a6e22ac42a8a5d0bba364a006c4fd000704dc0308d930626000c00681291b0613c46c38d8b0d2e35fc0a9c08b1af614f46904129826e01840948d6f001a161c4cd8d70825304dc0308d930626003421c8d830d1a13fcbf78d871b16224c39888f705ce363a030c313001a0184278812902a63cd479586971dce3554001831301163b142f88f350b165cb420694a511ae023a0a9c31300c213c409484c30006003430b8153077e36f46e38dab0d2e022c6d643bf801a1d7c4578807114a529c18980033036164c0458de91c120efc6fe4593801a1d7c45788073036185c6f14153801a0c4c03084f10252185c6a0831300c213c4001800d0116356c6a386971acd04a60018313001a3d447988f430d2e3bc40458ecf0a7a3582030c4c3001a161c0a980611b863c7401a812905ba380a030c4c3001a01846db8f132fde2274403981b1bed0186261800d0ebe229444997ef00c236ca0a9cd4f001a5fbc44988f7001a1a342618d611aaa34940a982dd1a55130e1898049001a130c2c987b91ea2380cbf7889d100e0f74a998e771d1205e404c811b023a115a3dcc4c30b26003434685870b121ee43e485a51d891f2626984210ff11ee61898003001a022c27f97ef112a229c3af8ee71e561a5c79a475f8b12214a2c9c00d0d1a0c4c6b08d551ace1bbcbf7889311ee13fc1528d5a89870c4c26194a509f2164a2f0c58b0b125e622c9c003062600342c48d4f1e423c74b7a8ec1011613fc77186971e2d130e0068589114a10e47898d4f10a63c7221cc4f906250efe231843886270efc2c985e100720034189800d09863caa2c9c1371aee003475983bf1d4a1a5c74a87310b0e164c2b6814f0b8a1d7a2c9c00d1d660efc75286971d2a04dc6bb85e1118a201c3af85c502f2164a3afc3bf0a1d17862f08d3a8d2f118c44345e1877e17846ad44c389863cd22f0cd67001a130c0228d2a8b275ff46ee44c38bc2130a2b4c47501cd130e23a88f10ad10efe2618ddd001a130c74f83bf1b4e1624b9f8805115a34ec29b84211d5913d603e807b0fc90efe27a800d09863acc74d868d2fde224c47b83bf1cfa526c6ee43bf877e130c2c98da7001a3a6cbf7889710d6096c71e88dd1c2e3a522c9c00d09863a6cbf7889d0fce032c2c994d31a75164e261800d05ba3772261c3bf000600343af8d550072130c6db86970f7221b42c98f13109e1524a5295190d42122c76247b988323cc2261cd5500723cd42618e171dcd1e6601c80431a491db620b8d608ebf00341898d670f0a00342f0875f062635041df80031a8e385c2458a412a311d7e2c5858907fa14dc45288ab294a21543e546979e6a36dc773804309850efe09b83bf1aed0c4e2c483128b1f105c69044c385825374bbd43bf826e361c09b800d0b123484189cc83082e208a001c313001a000c44283bf0eda1f1a1dfc313000613c44424003862600343f681370fde202c00187c709ea02e42c783bf10f5000e2c397ef0006266c3e48e1701710efe20b87bc8627212c3f6800d0e62213440587bd10f61bbc2c48421045e14d445588a711b623e4a4b4137826e00343f683bf1096202c18987c71112231446088c3100e239c47e87b91ba21d7c34b88110d2620ea1dfc137001a1fb43de85db0986221401f8479077e215445585890a6e105c43d44c3862613c43e3431386262214261884b0edb13fc05c89171015130e23d8e60862700fc3b64137826e1a042618313026e003427884f90f32366c6de87311112231446088c3100e239c47e87b91ba2061c12e8da10d26368a3ccc00d026e203418984c309e213e43cc84d3105220e4b9f87fd294a3cac0458ec90b1616246ad805508160f6a414c137001a1624398847b1112) (q (ReplayFast.packedGroup 6 0x5bc3d9408d803202340068027026e05640b2806d12a1056600c800d0f6604de006800300ee01f403c86d307be521427d815909fa13d474d81371c9d05662c585870b12155c6758d012a1637ec5c68d02811b001421c80028033000c00c84fb0032000c27980b9011a05646e384bf003236f423a880e82b302346e380051b5622f400c8539000a36ac05c858909160f8c6d6845f19a102366928417011a00642c58587073200146d580b9091636b46e3886129ba0b02046c0051b5602e42c58589194e122c6d68c9d08be371a00cc0190eda0234030c58900c102362c48df11a5600e420b85370b0e162445288ab1126215426b85a70779006620a8589003234ac030c82311b1006620a85d70b1200e40304005800a3cd429e8d66800b00640028e9f0a7a34ea002c5dd0ad20234002800302b21e641de884f294a1a846a784f31ab50566001850109f63c5a09ec0d703721eca075c037042e51f2046c0190fbe10041fe8d5480df000c2f394bd00190066001800509ee0232002c00d0006134c00c80050bce140ca5e8db707f215b46aa40058032001474f4019800a162400c8895114e01bc3e9853680df006444a885d001a000c2f394bd07f20ee200cc0050006162c2c385892f6a136426b800b0b560f8442f88ab1012102c2048dc30a0634ea002c58b0b0e162400c83fd00de136426b8005030501be2c58589112a226442e885507b20f6c2d18dc88033006442794a502b100662c385890342136426b80050b4e0ef42008d54801b00640c4806f01d604f40068db72f6a068644a885d02b31a846aa400d827a01bc075800d003200fc2c585870b120ff40ac84d909ae060e00585a70afe0f6a0acc01900de03ac1fe800d007e162c2c488951132217442a82a707b104f603780eb0006060c279808d9e2614f46a7406f80de06b40c1808d0b2e16540c48019076a122c2a7818f00da126434584ee81d73b1400c81891b5603ac037808d001a04f425f8ed52f9a11e44078ec0827b023403781830b2a00344fc869681d7006420a876c811b023409e81a100190236073808d01220032046c00d003204f454484790b162a4c4a28589153603ac0c4806f007e0e94046815909a206a41f185491b8e3c8476a84d500aa359a0acc00d003211e4230813d0b162a4c03784c1067629fa075c313027a03ac0ac8a8886270034340801882b306240068dc702b23d1a09ec1890b0e04f4075849b19b104f609e83130aee01bc00c800d0b0e336465b846108f20cee77b848b1daa0ff479a43138aee22f42c385891a02000c2799548835b06a4073413d8b16161c6798577027904dea4a813683530064006846108f23bda0c4c313030703ac07341698c361dc41e2413d81d6162c66540eb8032003423c84771e8d01be00680190d021fb200cc00d02d20624037813d0006179c1fc83c7002a13f427b8503003206a4ae8958508763bccb4687710a5a0a840c18bf708a203ac7a8406f80de1ef20d4c1a910f6108442641a9800613f427b8503140e0fe42c481831ac23d0c6e1840b10823b3c1f78ef083070fe421084091a4a35041f7856a80df000c27e85031b6e35547958f3100de1034773808b1d89006609e80030312179c27b800d0b0e162400c8d0119a220d4627948b0d8d00660c480030bce05a41fc83c70032004c27e84f70a0600340c1877915e206a425a81a0835315642aa81a9088617fa0d0c5870675060e0c4800309ee554a09ec1890006179c0b483f9078e006400a84fd09ee140c006858703421bf409e81ad0df6060c779833b99b2024455041ad801a162466880912bee2a6a0d0ce4b0005060e37d81a906761c940d6858c827b000c36084fd09ee5c44722813d2d5a067c0d0852d0306155cb5a854b01160ecc0838e84878b1dbc19d418982d234ec3da8eac8307161c2c48a9901222fda0b4c3c51d6600341e284df07da185c0b48183031214d426085710ae6161c2bb85811a2618e468745738b0e15dc66c4571878a05a41f6853507c6185c0c4800d09be060c7528ef30a563acc23d87c08a6b062400684df0c2e0f141f681690306162c665858b0b0e33cc759847b0aee3a920c4c00d09be185c1e283ed02d2060c2c585870b321314ae88eb3087633d4664863919ed060e6d3858b0b0e060c2cc84c503122a1466481590ade3a920c4c58b0b0e02445488a951d6611ec31c8ea50ae22a5a0c1c58b0b0e060c6798e9f09c25f3474d418381ce1304001809115463acc23d86391d4a2a9c3a78e7d1bba0b5c52b416987da185c006858902d220fc2c58589097e2a3c0488cc682d30fb41e286170b16161c2c48169030612fc2b98cea8307161c2c48d0119da15e42608cd11a1a1844684416987da0f1430b84df1d4a14d40c4858b0b1212fc0e48cc702d2060a21dc573028207240c143ed89be0f146d3800d07da17847528159087629da2f0c3ed001a178434bc5870ade29f40488c9e8bc30fb40068a7f012232821f6c58707da1bc42bb8cb687db0f1475284df001a161c1f681c90306050464f843b88f63aca1f6c4df0b0e126c65b43c58c2e137c001858b0b0e16242f383c50876157c34b86d50bc232dc6558cb113b233bc0a0896512b6060c1f68db08bc3157c7798003084a178236ac3c51de6162c2c385890392060c0a086d5084a12fcac296c519d5) (ReplayFast.packedGroup 6 0x9e229bc29d0dd914d61f6852e80731e8c6d240338072207c7d280332101149e4ba802f0a4e52a2296c6590caa195c69b97fe8a4f02140ad44f5a9123614616446988d2039a26fca69097612c466644d98cb2195cbc740f5804e03f44a780f701e9135e7d98c732041135630483f689a71084370449b8f1e5e4439d40238e2a2f4c01144778c721e44355849b2cce19e43b1847689371aac3b487651206313223bc8ed0e7111ae33d8def0ff90f762ef860c87a71dac4ac42d388420552116c5e305a61bccb7483dc84470434b2141e399860a4c62f41d593da039a051c0a31fed03ae07984ae81474dc4111937329b211ac120822303c64dcc075926d269a10ac051845f08ea30b49ae936f00fa5c140ea854902fd088e9b9936303c610bc075926d23f6086c6d790b71002536c6b4935d0d66352c09241e3a6e6078c1119363171647ec01b821b1b5e42dc40288572a6a52f49a6422383c6088c20c83d32699088e9b980eb24da47ec1168daf100a215c23b934d2e3e2184111447783c60f4ea5e984a84474d5c14e935c82e301ec21540eb81d605c49b940eb817e4d742f9936304464dcc2e9808f11be201c07591fa8447103420c935701164d320b8c47704460f4c0b8936287a717cc11195e92be635a20b8c17108d60f4a23bc45908be4d8c9a6846ba6e205c47fb91fb1b5e1ffca4c846b084a60449ab446b83c652f4a6c41719fee612c7fb846b02e24d32235c3f903c652f20b8c41926e1059e0b3817102b506deba781b70a025702000c001236911860228e8288af010c020890885f70bec3fe41698ade05a2221c10f17d910fe21f8bf3065e1c1c4fa865b0d7e254a21fcbeb0de2059452c8bd9015e198cae9812d176e10ee1218be28873395c1ea400d89260032214c1a9169910462ce80e68803155479686b287fb244c59043f780e251a2110c22120c64994a3792d5253e00dc029826b02690fc616b82d90ecd0fbe29f950887230bbc1c843ed85a6262a1f0c49908550f7e02481e487b71cc49d043d984d23b5a0a1c71d08a21a0a07ac5910dc5038e00b80e301ea050c1bd43c78346288a082c2290bb204121e2c66f00e10a7e2c190b11a91068640d81a0853711ac073423d833629aa10dc22f053500fe37e81830d721afc4a54039807e00e40228f6083ff344421f41a7a8961ccca26416f8e861d240d34165865e03cc265829f00761c1cad485030a4e10aa0aac5d5045e08f209ec66f212104ae1b58aad167e365c2fb80da8223081c5a640959262029203dc2ab084a044409e807b012a1d3c0584095ac4a195485896bb043501ee252842509821314088809522ba5aec09e816500f6096c79c854d185a2d3452583f902560a841bd81552bb2338c0738ccf24425db463987fd27d649f49f682fb256105962c1812b2bea384c1fb413d884a044404a84c50982097cb82813d04763854ad2854d049a584cb3a83b3145207fc0af80e6827b01ecaa68095084a044412f97052162457426284c1027a2d3470a95a52e3230b4b8596752c2607fcae48ce308522b6209ec095084a044412f97052162457426284c1094a04f42e183f702ca59d4b09824d2b92160c4f38b1082cb16ec2e485c3185a312c18e413d855610942628111012a054404c80b104be5c14858915d09821294013813d0b6e0fdc2dc85b707f2396c46695c919c6160c6d4413da73258943634111824a01ee26084250222055cad2807b027a5af203dd5a500ee01ecabe8241022d0446646816f02ca01b4088811b08ad0efe28a815487730ee420b841520bd0ee69f7842120410e2e530838a874b274c86e840b1ee90e662ef83d50e622b0a1aec4ff0a061d4219dc543067614ccc2a433b98fe0a245ca431381f6323217ac73111d10bce01b87108583025c02642b385ea2c3202fc05b00bd0a9e55f828f1e89085e1aa8239042e0a445314239863e0ec2115c24d1c31085e5dc821714660d74572421786c6270a0ddc2f3047106e60dc83711b2234b20dcc74b06e21d140dc862903ed06e62f3869b06e20acc00b81dd12b60f1c15795292996007cc15842d0bce1a6c0dd81dd12b606e20efc46508f640f20ddc69b06e236442f3874b0e8a07744a18629024906e671984cc835b0dc434d813b308d06a60dd820a805309a4014894a8007000cb6f41a1800623d20c4c00311a1060e3a58745034d05662548410826f05845d54129a442333c16b815e8223009c4a840b982da0442037c6ed0856150a030cbcb0cbd006687a866f21ed00362ff83f080131ecc56a4003800600340048f311bee08bc002c41918e5000e00480031d3e179c002400d80123552002c009000a003476287bd026e3a7a004c0191c0600646b08009082e018200cc0190012010c2c4812880130064002800d0006002474785e7297a0fe427b85a4801301bc69d806f00123ab2046c1cb2b8100260378ddd084208bc6d7806f003200d404688850b16161c3fe8805294e1f3c33480691c3a002414e8e950882188c759408d80de0fe44428d3b107a162429b88af100e163a037c019001a000c2f3813700de0fe42c94019800a00340018019011a02e46d38dab0bce04de21294bc811b00640068003011a04dc03e807b023a0efc27a8ddd1a7639b474a8e3d10e200dc1158819100e552c0ef8333057236447274137801a))))) (q (q (q (ReplayFast.packedGroup 6 0x5d44383842d197d0466120843a80eb140c38340538baa5ba4236403daefe015401e8053251601d4946405380a6140c2d085f303a613e408c86ef030e490c92583ab0d1a06342fc8ca511b623ac173863701cd06360c3805308423eaa0c3c05302321bbc136867f0476411c011411980a6140ca2980758cfe19bc11d802280a7513c28194512492014c12d90f518e21ff4401889311d613e4a1f868d00ea046499182c72de214cc334904482334924a28944f21ea31c440188eb09f250fc34680751002536c3fe949101aa61d427f82ad09420b94248936d283e16a40fa8f5a80eb0a9408c4053a492098495f8179298a41140298037031a01d4359941e807b015401e8503288d00f602a977f0c5618240eb84f90d52510c944931f248a51143e885d50be613fca1e83ab0d1e510439881af030e19eca0d88f7007a224c3fd90f11d5618741f74609a8864a2492286730be6074c2ea944509f250f407d9041006e13fca2081af28361acc72a87cd0c1224ca339c0d5051603ec11d843b09fe52dcb889441150e039a315c6a90e0e3ca4051897f2489177ec2884ff2ea10d6e02a80fb0d41082607e816c80d330b410440558cfe015431590c880ab015412d93812436177c12693d90ce601a410893db0ba609a480c803701de39243ff949906b608dc30a435b871e08442d4835b11d1015602a85df085e25022efc5df1dae01522efc055185a2d34339802280d3008c11a901880ab486c9de93db0bbe406401b822700aa03bc40287cf07f601a2315c0b7203116c691d925d08ce423209ec13d211d168e2d185b085a32a041498a66827f04fc8ff42b985a20ae48ab440d881a18aa369c24d14310af661e812501ee0ac415e46a7899627aa15ec7071e520af43ec46a187be099a16dc2db0ece0b647bd42db85ae0b6c7da4669806e2cd4334469798e61b72330c4572241197e7c382c51fb5169607398670ace1692159cbdd2a220aca2dfc645099a16fa32ec37517551956a94864a8c3707341c646178972039a308c2b11431161e04885868307060c1bd43438686062a306c0530269075e0e881d723cd178625184df1c6a180c4d6872289bf426450e43e787ce137a2ebcfab20920b744d194871f19021e1b8892280ff01fc04384a682e305c421745bf97ba167226cc4d9090516f63cb8317168d0f1e2d983c72ba516ce32e87050cc20692011cb290b7a1bc47198a3b004616fc591856f1662008c2df8b230b66053c2e5cdcb076116fe5898aff16620d9c0a7813307625b2c3f488371162015c58e80af0cc604b4ae982432c1116ce0a78e2f16262b4c048802315fe0d9c3c981bf2eb655fc21d87730d560a240508abd15da3d3412686e3128e16ca011d53b0f5a06fc1aa837506d62cc45698aed048a10ec2fb8ae106420434abf95870abe039401145bd82822c4a2d9c36b2ba60ec200cd047016e00622d3c6d70d4d1696c358f0d1841168e14989268b3b0acc07344d9855a13642d6459981f62b322c8cb4f051a2f9a29ac14101cd14be4d78f7c89d7013c88843fd9f2a02dc83b437f9bae589215ec52f0a6a0af20e3c1bf012213aa0c4c8cb2c490616038945882830b7c09d855f031237ec16f81890abe0ff40a081c701f606120c4c2df0b3a06244698a20860703ec35241898b3a16642d185910b3a0ff41818a1f15fa1e4c1bf81c308763964490884303121b443678adf2c8a2c7a181c6470b3a0b7c1fe859915fa009c2d1828915763d4c8588c57060659ec73d85be8b4758d468245998b322bf22cec6f105bd164616f86f116590b7e16f8a870abe164451f85610b3a28da2c8c2df0ace158c59382df150e157c2c8859d9bf628cc3d582931475164616f8a870abe159c6fd8b030f560a4c59842df8b2243b451c8afd0e3a157c2cc87b70d8a0b7a2ccc2931651164e19083a08b23157cac0458f85de2d322c6c0fb038a25bc2c64111842204422c6c13b0de2324c2df8c872bf60c1c2c580fb038a0dbc6178bc70b1e32446ed858d1809163e378858b06de30bc5e380fb0bee3cf4602458d8b66570463f458b81f606022c4c0fb1cb9161e2b3977506ce58da2c0c23504523eca2bfc43b09563ca2223c5c1088d15e66ff888d094d15ce45c973c8ae32f542b8435b97860d6a2b8cf73136e416a137c02704dd15b61b9872082f3097c0bc826085fb0bf4a79456b8eb251aa1adcbc906b62eda2accbb1175a0c2418b8c24859b004c166454f881a604224fc6d90e110f9e25b87e0815b127c05642f38372387a022c04505e500ae01583e68043007c010452b98a6134210ccb050a5504d610c8134874b0e944fe44ef9a863c121f4c3e92e650e2e1c589d483b7076c2e544bb8b7a12ec7cd4281ad0a5224140443b89de2ccc595843b0de20aac51e8b2f0fb20da43c88b2b0de228f40df843b0f5a0ffc58a8b250c723a8448044ef965626fc21dcb8f165610ec3788a3c887713bc5998b15157e196421d80a7015606c4595896110c910eeae9827d08762bba277cb2b0af62e4c595418f891613242a7818f0b2e165403684ee89d718e427545578aae1562186c30d30da2d4c3ec430d96922cdc1868b6c8ab3301c5e4830d1929155e4e3899c8aab1cac1f0454d95ca0a4c576454b985a1bb22a4c03f1b3d14fe616806e8a7b1964b128dca8a735c240374279840e) (ReplayFast.packedGroup 6 0x9c05794b92a5606c40558243049a02cc5a6801b146902ce2a19613010d02be01380b3015e009400f894f024902ce04386510a8502be2a180872c6a09ec62d80b3061e028c057828f181102bea4480ae8167121404340afad7658aa043c0870166316c06b80b3019a39d405781e3010e150c37882d101ba55dc01384e515c65bea06ec6f113a22fec613835906b60a640988c6106ba1a9a057c0af0166035c0f18795010e03345fd8c1b0a8639d40b08c61142617dc613824d2aee0cdc13082d1077602243518c590da6062c4b985c910fd035e0598c1b048202cc1978c1a819b02cc60d8e710a8502ce15280b3019a164c58340cd848a0a9405980af051a2accb1890ed080d02ce14880af810e31741528b09048a0d2cb188c3b015e02cc66280cd074232f2066ccc317a217dc1908c0e81670dd412f40af810e317405790ed198902be0438c5d054a2c241a596311876090c2b68a8117c6039a04dc2970da5021e066838f1cea306c4cb81c30526026c04382e70166090ca8f838f1836303c06b80af1989035e14c830906ae34e4b7040b3871e39d404382e70526070c0668c1b132e250409686cd195a303c04f830901662a0409d8cc52db603a2059cc0f053204c40814087852603341c78e751836265c12680870d9a02ca066c38f132e306c738829303860e3c73a81e3062e306c108899704d2303c06b82e706ae0a642fb9833198a211c421813b02c220b441b82d12da25fdc3dd80dd019a090c4a092da81af0a4c1c78e75132e021c059c0b306ca3312059c8f306e21c7c0cf81ab05aa583c6f68752815f0584092409b81fa0e3c73a8c1b132e026c06a87a707921dfc0579669010e56ac1b182d0815f0c94336409b871e306c4cb809b03f20bfa04dc38f132e39d4059808705ce303c14c809b026202ba059c35506ae0b5461d409b871e306c197838f1cea303c18492d7013602be07d8a8081370e3c04382e71cea303c18480e50386306c4cb814f06f6026c0578cb32fee1d0441880b302b902be3cd83ad130d026e07e838f1cea04ec1688363010e0b9c14c81310612070c4cb809b036202bc05587a70e82035c2ff8cb281bb0a5c149851d181e60241c781e3132e009c73a818b06c65f8c043884705ce0abc156882d02625fdc2e185c90b76007c06c835d19660fcc2984087871e037416880871836265c013832f078d040e3a080e9857632ca06ec293132e55dc656836f05da3d4c12b872708a632e407384cb07ce4e52043c29317a260241c781e3132e09344a08c1b05260c5cbf18847108a20b447d80e92c8e303c0818cc5121a1c7c1b88773010e03743a94103862e1aac2e68cb90da60a5c4eb965b196503a6c04838f03c60c5cbf18847120a20b4413814f18360a4c144899703de33146e586ab01121a8c65c86d3052e0b8c17080e90646303c3688f5907a23134081813486bb597409681e904865fa41e84161865e0582173cc27052630ea0b0c13b054a090413d854303de0d641ae8c8d1c5e0c8c15683db07de38cc2a882e7025a096c5bb816117a10b9e71985512d9204ec6468e7505ce096c3a7859d2fe23c221f7c13b09961344096861b04b61aec48343db82760a9413d854307b6132c268861b0e1e241a1edc13b1c5e0a9413d854303de0c8c156813b191a27ac2a88ea71ce90d76152827b0a86098412880271c6613441ae8f0f1cb50d76152854304f60984127825101ce078c0138e330aa23cdc11d81fb012a253caa6835d2cca5cf4463857508850d7620886ef06f909ee15285432c6a19fc016827b1dea132213dc2a50a8658d4016885b21625aec32c962513a2316c60689fb179e33041b281c3072609341ae884704f6349c658435daba609340d581b1128256fa1adcbbd17f617dc62f42f59ed20972152d5e305490b9e2688c8d02c10af60138948854b5544afe82a5197a0a345bc42a58652072c0138ae3129103ae25480ea84db1d54bb6416782b6059c77f8304845b0dc44e241f587f2063c37641d981fa01320ebd43128c24424248925883a7119c81c41af8b025a820d3c389163649520c3c0230282135421d410f81f60f7a069c5d301a623a201ec10f00aa00bc0c38503007a0f6c9d34187a74a140c01e410f89fe0152030c02f06b500f639a81a6805f0154bbf803d015a00bc2819041248a13e4030902b1462250412d8e78815b0154bbf803d005e0fe492290410a060186a238037288a510c2e9972901de1ffca4c86150c3216a417a84ff1b7100be0258187005e140c07b806103b210b479480632b4a046c08e80ad092e149a030c4ff2ea213e428180fb03b2012caa4810f2aa6018c3b8877900c236e41ae8ce2805f061c37485031e5213e402580f7005e5524aa994cb00c6180c3bf8f00805f03dc27f975103b2012c60483290cfe177c0fd8ec70f4e098401780790369061e0c383f90a06012c0d7843b03a60c8c3ec871b290e175c21092491b9e51420e9c119035f140c3838187065e0c9ca4484ff0a6a100a0c6c1ab0f4e136a0c3c187023613e402580f7031a10ec194867f03c655d4763842d0f4e0864529418d89fe5d4419783272c7a2c1a0c3c4f909fe140c0c3818d29960af20c6c0f700962c3c30180630a061c1c27f97512a8e03ec0ec83f52b4a111c1e085650b9e2a94343944d20864d941169246830f)) (q (ReplayFast.packedGroup 6 0x13f4805817b20260974377804105ba04142d58052815f4044021866f1f4608a40cf81ad2002039c2319005011602bc801815d05e906b62b4901083533d9c3409010833f3e8c0cf9001200e0a6c808419fa022401c073846f201a13fc27884fd04ba402448b9012833b0b1412e415d820e402a0a2d37b058e4b92039c0730f3a56f409d823b22ba42c4797809986460902039c79d2b7a04ec8ae8145033e04ec0ce86a100e606743ce815d131209542af84fd0aa6012409d86b322ba38bc27f812501ce19fc03d84a5013201e40f595bd004e1d1c18e96bb0352345c32a85bb0aba2baa0cfd0b1085106760b8815c82c30aac682415d870605162bd8072826b0c5418b843a80e701cc380962480e704d41208072826b01cc3ce837f0e8a04ec8ae95bd047604c61918f2e80e70dfc09d915d026a0dd403981ad094a04c2039c13b22ba04d40ab837f0f3a009c2f38072826b1e741bf87452b7a06a2098d6bb0c95048e038905e822717642e99212820710e42d783988197484c065800901d348347d180e58842010a065c26707f201240658425240a039490780e708c6481c35980af0e5d039602185f1241a3e8c27e921509fe13c412e81f32415032e90480bf1f45010e80780b7217e03940658043217d03969da807101cd038e9d5800880874e24021900f017e4e8a06ec0750249032e39086b280870ed407393b500e211d49d7804307f2063c445404381ce4ed423a93af00e201f4a82825d008617741de8859100e403c0779210818b132433f405180a203143d8403d88421512017c5e705e5002e8438f6f21e2089c005841718e6421a005d0f1001643e401786ef21e900be87b802f20e2002c87c977f210e0f543c3880311d61d5487790c90d621cc427890f28017421c0179071007a002c065403da10e43d4017907121e20b1416b909f217600f42108f6e819700bc0719070807b1a6c0ee90870bb243242f3802f20e20374bbf82f309ee1ba408997770196383429089bb0bd617c484a90b3034a076c86b80631c16569437f86fd0a2a1782017d0c90a0643e401e90c92efe00bc87b85db2176421c16c81e1100623ac43984f921dd002e06e977f001643c47b790f50fc61f140ce40e3aefe151a065c0cb09ee43ba06ec0351edd035e18397b913a10336815833d204e102482240c788560022057c07d0f7d02b61fd8427001101d62818061023a1c1a030c0392eb6009c03a8e51015e012c07d811b09f2018405684250506031c7e1969b0b4e133407b83c1131e14ac0da8085129e019406682051abd03362b98260818f140c05740ad815e140c728832f00ea56840578061085a522427c80fb065a00e4bad83b51f8641f405680c7187e338c5aa8600818f18044d987ea815b02b401e977f05862b5a030ce51007202bc28180cd0eae13e407d832f2eb60ed47e1826709a210040638060819b394419680af01f600e42818fc320fa13e461f832f2eb60ed406384d100c1031e68f84bb0f0102be00d80392eb61344728832f065a0ec406380af00363944197832d00ea568401c80271b3a03ac5d582611d4e09342f3803f1c520dea063c0af00363944197832d00ea56840138049076236740758bab1d4e096c01f84f70f06007c08480e2815f006c728832f065a01d4ad080392eb613440578d9d076102be07581368063372c018803f2b2100c62a48dca803709bcae08ad50062394419780752b4210b4a44801b1c3609fa018c26f1ca20cbc19680750dd210940908109015e5a6c01840b38d660332018c3b11756255cbaf97071d2e5d2c0188604815f0484084954d1ca20cbc56a8425065a01d401c975b0b320ec40578dcb00921acc26685790f0502be37e94b68157009c012801f024501d60578075015502be055804b064e046c07d858501aa61d415640ab80722b546ed80ab03161422055cddb1bd900e627f8ad501ae02bc0598f23015613fc1938027018e29946f685c90b76196cb4d89631d16160c0668039024213441e184451499031e06380d7015e02cc79180ab09fe0cb40e684fd2d36037406686b3045a37e206ecf23065a02bc1978238818f035c79180ab064e0cb415682af0b5a3ccc32d80c681af3c8c05584ff064e07144698ad50b5902ce7918327015602cc46982ad02123c62059c0ab1e460c9c059865b055e0ac47179874816703cc0598582818f37e435040b39e460c9c05580af065e0cb40a286b30b9502be27e8350815702ac27e96d301ae02bc0458f2309fe02cc0e684cd09020cb419786e9018d02ce791832f065a02bc27f86e901ae022c05984cd0902031e5d5975f0efa3a5cb8385a12e5a529446b974b018d02ce791832f064e3f0c05784ff2a9a035c04586e90de21e9405986b3097a5d7c74b970728e6384430240d79e460cbc19683271f8602bc27f80ab019a07343d28ad52a9a12f478540cd95aa26c2059cf23065e0cb45d540af9e460cbc19683b5015e02cc5d58ea7015a0b0a059c0af01e63c8c193832f09fe1804496842d29123842057c4ff1e460cbc19680f31756154475340ab89fa5a6a043c3eb04c2094c6f0401b865e33ea004c08705560024390808704f6150c12f824d048619641ac9625060228d2004c543010e58d400d827b0eba150c04386592c4a021c2a186591b960dec7a480092ba5006e043854304f6) (q (ReplayFast.packedGroup 6 0x224183800100f219bc2e9807b000e44ec8a08f7f08b2108409c913d29560022003c625000e092431e88171026527c437881d0ffa0a540f080ef03863e2ca518cff152a5f6c220407b8ba619bc89594a1223244947bd824908b210844099127001252642128d33224501e67cb912f233a450cb558dae80ef01243c1403180360cbc01e83b700f2006c12d8e2f22ba55d403b807b1c32619c2af8355060e0c8c2788c7b04763b5caa481e900623204b4e870d2fbe20aa03dc077003602948ae87470e9a0bdc11d407780ee00f4aba801b076e01ac3598c8d04b601ecac0985080f7039c10898670b4a0fdc2d08e1906f61aac199876728da497c9688f4f049654bcbb64077807a006c1db8079191a614427e823b28ea56040e6819e807b006c25281e700e60edc03c801b2162096c03b957d1c5e457411d803186f6051c26f95ec8037039c00d803107f200f4646825b22ba01ec37686b3076e13f4a5e807709de13c42db85d102c60e240e8817f1c7e391c33783ab0d1a008c252957d0876082c30380db00825db416e846a82ff10842048f8904da40a20b1c07120be5054205811080f7039c00d84b7007a323403d81630002468404581f482c7096c646801b07f22504616807b01b600c401e915d084210547cb8f8700920cd4278816281b73e448959141226646a401b826b0c1901ee00d83f904b6250461680e7006200f48ae807b01b61acc02484fd066a13c4088816304424b2c92b929330b250ba0b1c66f2d7a008a06dc3f9128230b40738a4b08ae0e2c11b89cb28fa063c3fe94911272036c088c07128c5036e20c882524f501ee1fc8941185a039c03d8a4b08ae0e2c11b83b928fa063c03887fd08421054a4f94911f9608747de407b87f2039c35984fd297a13c42e8807b01b60a8c21086ef1f6610ec33784a50045036ebb6875501b610840c240db9fa240d4c2c8fbe80f7088403884211fb23ed47e382fb2ed900c600d83f9007a323412d8b4d03fe5e540d98b1b0d6a089c11484fd01b6418200dc01b04b600f40048c8d03fe00c448c979501b601ec21540db969a06bc073915d0d660edc0388077046a08a408882e505de358c7cf407b803606bc12d803d001232340ff80310e6e24648ae8b4d0656039ca8d8d8102fe5d2c28885250536058c27897951d2610bc22b8595102a0efc377807080632d3427e842b09e605fa00dc009003601ec018829b05620a92018c009003601ec06d803080f701ec33f40318036039c01e8c8d04b6008c01883750e8e0dc43a683b109321c0c25c8cf90e2e0cc414f94cb2a523a9a018c02300363234717915d05720e541cb836b006254a423982ad29960bc41418b908573039c646825b18920ec431c89992a363a6206dc009003600f4646825b09fa10bc0b880db076204b4266871709e605fc73540db807a002427e8171085e096c06d84cd025a31f20dbc28d1455036e1b5803d001213f40b88023085e12a4525874f0d52006c073855f191a0d5404484bf036e365c61680db091e18e43c882b90e2a190c22b873d123623bc1de8c7309ae19e41e791c8836f002401e84fd06d60e5c1ca874f0036096c8ae81b6857318e4313891d10f211fc7cb912f226a17948da41b789e615bc0db817f0aaa2e4474e401b807a2b3c00d42b186d604fa152c25b1c5e24fc5d5957d128e1e9a14dc0730cb9006e216803d191a10ac00d8375053e00e438b401b885610b401e8c8d05365ec425f82a50e2e165c00d42a5991a38bc1ca839706d60a0c01882f11b7d0a6e1db807900ee1acc14d85830ef6129a14fc25b00e60dd44de429b876e01e4359829f099900f6646825b01ce0a9415882b90d660edc03b878107ee168414d8023094a55f421d803d28564b1c82891a724a65184c2c8139251e30b4a04403d8dde1d9c82e925f008200f409c9299185a504a14dc66f0d1220cc14d925d05a646c215cc2b1191a143a158c2a504b61e0464682b114960ae41c5925d24b60024337817100450ae6022947d100a215c15c82c3235e4fac52e945c85870b0c01181710012108420c93e2858719bc5f7883314ba46c215cd05120b2407420a8c72856332343c080e722ba1acc1db96c907ee01dc1fc82b105721a247c980231ed219fc03d902c8573176407787fd0ffe527ca489499057250d496791b10cfa243caa58825266e09a41998e73252d0ae61fc866f011e153c01187610bd619fcabe807b04164a0a158d25d23ae3ebc2e9866f0fea008c8e284a500e655f4709820a854b039c16f81af08ea118c74986b300e208d41148fa8853751b49329063044e0b7a018c13f1a16008a013c02700610a6601385b2852f009c5074065804e019213dc0270bd109560138526807f009c01f4253804e39ea116c02709c902060138080840b009c4ae41f3804e25d20f5c027081d078e0138e5a83bb009c4d041a5804e06920edc027069906b601387188353009c49d4115804e04520cfce13086105ee7768b2082bb614c5b5413f80462b2c56b8a2d038e2b12082c9dd057204fa057d6970ab5014e80880430ba602bc80080531ece067c3378fa304521f5440087ff29b652640a490050116400c0ae8d32815f06a4029c043033e3e8c8088229015e4034073805320023b3422f8805200a215c0fa88d880a702bc8069011008619bc7d1822907be) (ReplayFast.packedGroup 6 0x5ec4014953b0762002407381412a162adc013843b15621e5c378803f1d762aac09a97e30b7a211c0c9812b113e490455c402987ae00a4075863b016500a60758029004e0a3c14280f1055601cc52182a71a0a039c048867f098a0024033860f1ee903c60148285051e03ac01380f105562db2078c0eb055600a418c8285051e03ac07886ab0f1e045c682950b2f6204ac5b180090a82019c258860f0796108c0b74117804e00a40758117063a050c2a08bf5132603845a641178332045c10a4199863215040a180a282f35ec4682416fad2a050e68285332f620022095d7e5089d03ae01483b106ea0dac6cb8027167e0a441428b5d0bee2d441d8832107423aba014c02901d60ec40118373036d03ae1558029007e02ce3788d04807f28ac1448a32805300a4155803f1a0902b6260867e807f00fc014802708761ea471980610d565ec4a9181252afe00244bc84ff0a0214cc0349374807f009c21d803f015a0184355814f06f600a418e830706aa3414a8587a92f621eacabf800901ce157c25b80b312f21b3c29991cb0936242c3b287131142220c28f8b1881671ea4bf294cb0686264a056c0291c660582030cb0305122b0201fc2ab0053009c1d8837502560c841d883a118f9009e252878b005203ec01484a5004e091401f80610a1e05dc056824f05823b62056c1790dee143a03ac0fb15a900fe2528027005200fc00482372d5e134201fc4a50b3200a61228027015a01d40598dcb0dfa196c01f86bf0052098c26e816f049e09440a140b3804e3f0cb4d80b30f360c2c504825104f502ce03a82451b9501d612284a5042e02b40008245094a03bc12f40618a1600e65d5823908e1009e0568327033202b4252824500ea018401c81c5039a009c35980b3094610b4075804081675a9c0594027804e099a0ccc4a500ea522456a8dea81732e6c1bd80ee815b02b4096965d0e0e02e41288203034902e6056965d094a522409280dd00ea003a056c7072e2a555405687a50bea127c5048251034902b64fa84a5015a133cb8a827f017203760928075085502e6ad2948900c6049436d80b8815b5c5425280ad024a27d403a885104fd02b625280dd015903be18080ee831f0ab4157801f2e89044e2d68277090503be1d8824d0a9a008c02186770cde19d402982670226484c04480ef100a215c0c783b507be039c09d814118921c5439e418f80a6010c492938a830b050457a417f81a2095205cc0fd12ae009405c4173810206d20b1c0012bf1034e1178daf2c1a034a09bc45512e104c68529075058a423206dc613001d031e1398952808b1184022866080d73e4c726918e80a301ac38f8073000204ec1ef915d1c5e07bc12f80c70476001c1a78d950356036c17b87490f3e01442df40db847607bc38097f509e6532a063c06b000201cc06d823880d7000409d915d1c5e381c03580db018e054412f8bf1302e096426e85c10662082c31a40c7800204ec035915d0646031a06dc0012c21031e0a8825f17c208ea035c0012c2201ac09d8c8d018e0cc415d86bf0d722b54a4485c6819300041ef40c782760e3406481a30dbe031a064c13b2aa60e3434c81a3018f1b144a9407b857e451a03cc237001101de37680c680d704ec7178e070dca323403980010c360c8403585512c9a2f72035c61b0c6a07e4372807307be097c13a816f0b7e5934268813680a352a425383e309a1000600080fb02e625ba020c42d019a002201ec5a330ce3864aba85f718f500d607d82ab0d49001e0f68e728003001c1ba807304b6323400d8001006a00f41918539047500f6096823b03fa10bc266879f039a1a2a01ac009000e0dc41ba80730002006c646825b22ba08ec01a83fb138203244a083911c320b1420940358476002426884cb0f3e04b470c8e7308b61d140984007800e00c6000801b006200d48ae823b007a07c4007403d8e1608ea01ac0310002323412d8e2f06f600d450c8de4806b0dec00d825b1c5e457401a858304760d04af680e10b92137c0968972806b38bc000801b191a08ec71280e10a1900c600d8c8d04b60c8c1bd803121625aec01a818b2aa500d6aa68352806338bc12d801b0c3600c41bd83230002039c01a812d30a100d65ee84cd056616742e486112a3100c65798583051657d2007c6ed0011001e194801a8003006c194803d076e01ac35980e700360844646825b1c5e0d54044803104d204b40e0819b0c8e07a40fc80770002001c03882a325a650dc33e88c92676608ca374007800e003c2ec976d0ffa527c01a890f285e40f4169867d2876608c98c4035a5963f5c169867d25aa608c951400fa4ae3ecc8ec923f084200d44878009102e1f3c05f8f4124961094918400781ce0c1c00394a10082118c22c8051049247448eb91d50996109427e84f1239a2ce400791d280a311642e9866f102e204ca4f886f2932207447082950c7a070c49088491106014404f94a30a9e1222028c1c3152a11040998586808348e47d491cf084200d41248009102e1f3c6a280bf2452109491a40078ba619bc18380412eda35443fe81c3293e001c9bf92b91f9e0b4c33e92bd30464a82003c5d32eda1ff4020866f0752116431188e912421e4c4238849105a220c00394a30fba33fc60c81992d31001e02081d10272014405a848919fe5a6460c40018d66)))) (q (q (ReplayFast.packedGroup 6 0x2a206bc0e7017201c433f80090a6e08ea05cc0e720be002405c80d70772518a06bc00928c6102c33f808b282902e682f80090482518c1dc80d7017219ac27f80650002043a06bc4fd2d92019205cd26104820844a3782dd07aa2014aa180ed029e0244064911081534164205945c80df0004037842a810b08cc0428ff11c96028c7fd8fff0e0e1bbc08c40859ffa02147fc8fa104662652042c085024a385c3c28ff2810b0ed418d80e681030c4c370837d084a020481b978b1ee1020618986e10102441c873846309fe440a040c111010250347b292568103119c9fa8f65174100fe0e6802101ce002401f83131392239427f84f9009603dc2dd975b172655fc2cd87710ee612040f99553094e07c403280810842470c0c38323290e021420d8d2f0379021632690fb2146439c2979102810302047b98f6d08c63dda040c1df03a606f2032c07109d60fdc2329436807f002401f975109fe08da01fc021023602a437885c51c66002407381cd01ae0ed447284ff09f2140c025808b01ee16e42dd8dfb02e60204042845100ca052c61f8d7d076600fc021844d00a6041c05c938e81af07340fa859b0ca615c4245841708165dbc9e0847b218902a60e6876f0c5a5be4abf807f9bea1074273815a8043008403f87a91969008603f82ab0f52548c0e6957f024e58cc27f8f1500421bb406b407f81ce01fcbad85010e0d01fe0e6812702165ee405484cb2a461bc408688e509fe012c19a82051c6655fc2dd8dfb0ede1dccb21817d00fe219c132410d9c660734093810b13ea5ee4054952300120e8408681f1074e272410f87f71ccd04366da90310aae18e42ac40a9aea213fc03c40219b6a002200ac10d097e613c3b98021039a11742718015015205fa044c3c907860762018c0310256120409180890ade2f1a018c58d14a204ac2408123179212cc5df808901222f1c3618bcd0ace0a3431c81c7166e512c8868bb317563d3436995d92d6a0934018818b0376123450a412b97822f1c0918e192aee2ecc5df81cd0b1a29440918bc9038e04ac3428bcc8247048c5e386f12f6229445de81bf2a162f0404f84b1177e02440a18ac700ce03043eb87ab116230e20a1c387005904ae7198089177e2f245e6858d14a20a340e3812a81132efc5e48bc51782328c43e88b311f602240a18bcd073a25b45d983550456098a0a1cbc517922efc5e08ca3178e21f4459843302c102265e28bc9177e2f046518bc710fa22cc43a8433097202240a18bcd02c35744528856306ee07bc70c41438c72158423e413780020492095cbb32aee2cda091d62502461964052412380da1b04383411f8d820e046cf4113944e009a055c017015503fe0d1818c801b06c400640f18de2186a075c027171d0296052802881430d8405040cd89b2125202ec5e31371003602e800c80bf07ec02f40b9845e1032057c0fb03b901d61308113010d010603a832300da0fe4007813b0de203ec25a88cf007a3b8426888c7008101d6181806d865e009a01ac3f90cc6133c11b400f815e15dcbd486f1018a195c057800f06de00d448380750dee3b5c6ec4035894a00d2007c0af038a003c2c5816b00da02e408482528173003c2c586f1018a02bc0ba84930cfd02ce021841900a5003e07d8181001e03ec024872e815f058c2c440a78a0213fc058406989a63042020c4af008100fe0659202803b05441044019805200fc126801915a2029c034803f0032096c014824d003a01540579669064202e2057c029007e09341af80690046006412d8d1d0cde010a034c03f0052093400c8069014f38bc7034069807e00a4126801915a2096c32c801d004e015418e82ef2cf652e41048ad480ab0b2c5fc80fd059a05b200cc02900aa00643188dca8033008c30b801900ab00fc02a8029049a02e40118ad106be007403480a7015e13b408f81cb0bf502be014803f049a0e541cb811305de260a053c02901fa05b406a96690352080419082fc80d3010c029866f016e430202ac0292cea372a01fc261005200fcabe81b1034604b41418171018900fe014812d003a00fc1fc8261076e133402a406182f637cc1e94055805204b42558055004631ccb7b403f803a00a409680091282133c1fd83b704c1007601480a7049e04b4abe84ab007e0fe40308029014e093cabe812d0956005400e802512ae066c498807d01ce133409b8c7300a9018601480a7049e55f4096801d0336009477e802704be1334017857e807f00a4053824f2afa04b40048941099e0332014c12b055603c4014853f169900a6013806902560c7408696bb01e2058400480290a960c12014c161001204ac49f812301e200a407580610d563b0c0138029025603ac03082a104be099c6c68347007e113c682403f816604ac144867f21621dcc24680af15f603fc3788143007d03fe0b080ff025505860bc812a828702cc09582890cfe12a4a858af71302039a095c0b302560a34011412b850a02ca091c027054d045e2b683de81e300a4133806f809205440d48f1907bd01a6014826700d203c41ef406981660a14014828d00460e6c034806e81e300a439040b381e202cc0148027022e54ec153812b089e5ec400480e70a5a019c307812282572d34059411782c203c60598029076254ec75740b381662aea075c07304cd02ce014953b0762) (ReplayFast.packedGroup 6 0x3d4081806901c612fc01f8009013600c4b8987d9039e0084ae083290196047c299905280d3040c03c80ad0066026c01887ad090204c46fd81070abe15bc0348057026622ec3f995ef2d9502b60198e3302222b5c14880ac822300cc04d95fd0061040e01986f10066026c01882912a7638ccafe836b027d03d6019816101370a4c03c8293071e0464088813d006660140a18e3302b61e4c0e18163020e0d9c1c988490fe2211c41687d902061b442c38985032604cc07a82eb013601a209cd84f027105963d683ff2a4e3a1c22441638de200ca091c36b126e00a2061c6c50d7a254a019c03301860ca409140c381860a445684033824a048c0198ad10396030c4fa94c9024e042c14383af006a2d02019c1cb057a00cc571955082c3549c018410d9922043461980c518da1bc453981c70d863262086c14b0e5203ac08686d30ade156c71881f90479057e13e82790efe567a0aec4ad01bd056e14980ac826315f40e481310b3d00d60cd824f040d000e001803481df000c077403d800600f206ec00301b9055e001815c827f000c09f40238006008a0aac0030b21053e001854c8287000c2ab413d800610fa09cc00302c904c60018a048257000c3d74129800626c2091c0031d01047e0018de681d7000c075411980062eaa088c0031c31043e0019850821b000caba410780062962081c003175d03d60018bb681db000c5b540e380062f7a06fc00318ed036e0018b9681af000c53840cb80062f92062c0031929030e0018bea817b000c64740b9800630c205ac003191102c60018ba4815f000c5ae40ad80062fca054c003173d029e0018a48812f000c5a840818006134203cc00317b101ce0018c9680e3000c5d3406980062fa2030c0031739014618985030a0213ec028806107f208dc341800d053a122c11d851b00cb09fc01440618a02140c234850300c2014427d850100c61a0c24582f91262046c08e80f480c3140c5a6806118e6000c11d8b4d0a02008c281853517dd01860018b4d0476008c09e806109ae489493084372391018633780b71f6101462818076809f000437883de808f08cc08c40399cbe0eda00bc2ef031d004e0018065012e011c0248017002638cc08f80390d8a1af4092805100e21b243a1874900e62e44b5f83e100d20de402784ed00c101ce01c8065002e0124023812500a201c436487490e86004c06d407180ca025c38e85752a7a018412f403980ca011c02480030a1643b401c406988562e4428b406582760792030c003042e03ba02ac42f00f1013e0d686331a9900ce0018eb0805b000c266401b857e024a001c003004e0aac001802d0052006c29e402d8036000c4d4830280430084092401b894a00ccaa6802d055601cc001833106061c5c00d8001009e23341d9858f19b9013e01682ab00060c0c00083df02e2038a00dc033005a0aac00187170606006c039850f0d66013c00080cb04ba014c021822f2baa015437381552765015612e80030cce050403080930592040c978404f8d6623341d995d919c61e02019c3130059006e0168313005a000c15584a5060600cc0b8804900360792019c4a50556000c56a8303006601cc00180092d921bb401489412ba6096c76f40338cb21294052402d800600a432c8f49005a013c0b88157000600cc004404f8cb23d241db4033824a1bb402380f70bfa13d2016c097015d003e02a82b68007000c007801186260902007c00f0482000c00087210192000a007c00302e201dc120800f002219fc249848b00061294120800101ce232c0f38073005a057c09480332ba60eca019c003094a079c03984350512048a016c003216201cc33f84a5005a0044245823b03e25aec2c195c909c25d1a008c4a5005a0312001c241060e01a40198a4b009e56f43c696132c2e09a433f84a900220844333826704c209341aa80e700ca0fe40568645182235d409c8d291aa21ffca4c86190c2a02d405e98330bde17b4424884311061224623800319f90196027961700d2019406240698482013cb0986592cea07040348dcb01f60714037c3c31db101a602796132cea003c6e5406580ee19fc00880ad0916002403480e6809f013c02eced700ed013e04c805d094a232cb1281e7015a050c13382610c8a013c2af95f906f65764671404f80ba021c33f8425015a098432284a503ce039c1fc81430022013cc4080650dde6152032c2610c8a004410880650a0613f409880df0b6201642e995d500d5019600886670ad613fc74b970702723662027c24100ba12940f380e70286362427e8081009d01761c395e30012050cb5d824100ca01bc038805d016e0e92038d05509863dc2032d5e302865aec032806f86763b5cb15406584820c8caf18009028601740438d8909fa1134c40405d828608ec451970903e226b4a6584f909ee013e3be988080831634521401184820cbc02080ad00ba2b2402780e700ba13ac33f8041084a090403280712efa0444a0a80a709e2004202ec67f0082013c212806f0481013e02083f90422013c9f78c7324c1013e0738041015a01c43228261008202b40c482412a220a84058404181ce035c33f80b900120844038808b008213fc27e84f101521acc02784ef016e02441fe8fb100ba4132054c00f0481010606b80b900e2002412082ab00821acc02780c308f6)) (q (ReplayFast.packedGroup 6 0x526440094db0ffa20841218031007613dc11d85d900b60b1401f8025003a3d7c016866f02921a440678f8b1eb60ccc15482e52e12084c00c403f842251cc69487ff293200c401d84f7047617644ef805f1dae13f42ec89df20da464c035866f011e11ec01f405f87f21084518918c80b700841c2821128e634a440094db047607a4018800300b2009400e869d1c4e0274aef861f0c4209c437a86eb034101660018ed71eca02dc84e403f8b520e7a01dc00128e634a440094db0006019c4cc87670cde0b1c833805907ba1aac320403980060fb4645402f8006197a016c0031f1e0b147f1402580065dca00fc0032ed5007600180731f21006e001805305ae0afc7c0401980063e241628fdc802f0fe411b803f0101003e00182d90035000e007801d000608cc1d08671183a0062001c00f003a000c00f8049005258c400b819b0642072cb348ed8803f099c00f8267003a0e541cb836b09da01d200fc0d504c261d431796690b920bc408e80fb00f6091a00ec00f0027028400a400f801e090411d8031002600740168e25003e009400182ef1b9a097c18f83492fea083c26e80391c25007612f801d023a017a016c00307e216d4029804304ba027c05f82dd1eca00243c484252725004e133800f8006090411d8013005a0004007402d8a320bbc0178e250dfe137400f89e31e5d004e001824104760bbcbfc804b01aa026402d400f848208ec07082ef30ea1464043826104ea18a413985fb065e073409585088007000c018800f00260144016830105ae07fa016c02d001e004c028869b006200ec001825f063e0abc276814f002a0d5c077402d802600ec0018e71063e3732009c0310006004c18082d91231004e0018031001e020c05180fb0cca00ec133825f049a004c00b835f275600b2051c3f10602010c68e80978cde008a041c03b00060844738823b03f6020cb3482570411020e0188083012d003e018803b0006054412f824d03ee003a04bc03118e6394a01dc03b005100b601682d9105e31cc04b402d80a61fac639802c812f408c3e69280807700ec11d89ad00ed020e1f880b31ba900b63e692708007025c0418003005a5fe406a80fd01331e9c0da4097800600b4b34833f010604b4a4385bb0b92035412080fd1da20fa403b405ba90e170cbfc820f00b606d2041c03b005a0004043403b848200a2016c00301f600ec016800300f70bbc17880d50516014407e8d851da21e9c08e94c90ee6020c46a8166805b0264001803101aa03f401d94c92f72361400a82990cc604d404280a302b200b41128a1b1a6100ee04c8028800701ec0dc869b024a000c01d82f31c762d3411181211e32073400c403b804e000e03d81250d3608ec0708e2505de382c012801f01b20cfc01d82f3141a2b5422e821904fa000c5c8800880f704dc13086930a1501c602c80e680cf0b74324406185d227ba02bc05705ae27ca02bc07b04b90106b188020806703040e58029048a0db408094c902a9008601480712bfa0184010803316d90086014807100ce0084038403380e201040df80ed1c662dbc3c8803316ce055c073809100ae2402019c06100662d7c03880410ade05a45b2853300c201c47198b6f02ae039c2b3945e80671ba40308071008206fc0768e3316de1e44014980516920c34018815701ce1aac2fb8369097202442b380af00660f944889769097e2d9c48e96cb16c615bcaec8883032a57c2038c06116d2048c05e406185260182010c029065e0082033c7a50271018603080711c6602a2030c02900c2025c19197b90151018601482e500ce0314058831101521bc40539775108a23ec423882d005200c435585cd00c205a4aac80da80cf070c0048067016202a418886d10de2029cbba884511f600c435580f90b9a14cc030816901b5019e3968029065e032c05487a5039a03cc03380af05ca0e3c018837b019a1ab2033c1cd0f4a00a419782e52aaa08b40558067028d032e37880a8818b0cbc06e9709047d02f601480af2bfa15b405e8ba30152291c0e38b82815f02bc062829316ad03165ad80c1abfa00a205ec7a12aa200a205cc2691eb502d6a3789df2831028614782930045027e072805280fb0fc465d4073858a3f9200ac073017a009c03e8015007d01f638b812480af0da4018401581ce1bc401380a11c6601f400a805700e70a4403e4057817229b406b807301be02d40628091037e1e3c04f8057026610cc45a88b7117624143ed887711021fcc060847d090e5b2c11882350ed21ccc37c4015814200a425f8015050102e625c815c814302840e686f11c6601f42b787c32ea2043425484bf0c16032caec8645079a0d5405c8030819701f430584a900620ecc05cc31908ee21a2050c1cd0de238cc06b8073037e02442b3856f2afe1f0cba8878d021a12fc07180b901960282071d5d90c8a28641e696b509d2052ca838223024e0004317407d95fa1bc40118a3315fa38cc5818af5038e2b9494d8639175206140e680e30ade57647a6910d000201f409740e380462bf47198b0314662bd431c8ba9037e03ac3ca8afb119a2402065c6ab006102b60eb9466813710642108dde80f35c1cbaf84210ef901a61f6814480cf608c3ba403380164e940009368806300cc04d803101ea040c03480e3097e002403c806700420ca401140798066) (q (ReplayFast.packedGroup 6 0x72c0038029000200241d095130092002a002c0070025000e00080090006004413383130006001401840038002001c00a8059000613e42948b4d004600a401f800d001d00560088001000e00a400a800315aa546c02d8693001d005603c80308023044c00a4007802e099c0088006802f005c00080030011005e11d80010012001c07e80010482016427c8e6900b6096c010400f8002011428d803a800f00040048031000e0904007801704765b2402f8ed30722001200bc017000f00041208007001e013c040400f80020164004400784820004018800904c2003c11d800300c607c400380790bce13dc734802f03d5001e13082ef30ea001c157869f0055003e000826100121bb407397050099002e040805e8003000407d800b048a003c120800f0002002c0e589f52992049c08580fd052e00cc01a401580ce011a007c00b0652002c8768001064203f407b800f169a00cc020806100f6012c0a6877307fe315a007c00101ee002c876811b03960c8407e805101fe52240da842b050613fc1a28dfb18ae5e5448c87811a361bbc007400180020492003c2ad000e0052000c00100160c8419481cb04de2b540468024801f007405b802c8003002c0078001022d003e018800b04ce0e5c1ca836b134a0c84194832d04de01d400784fd1c2655fc1068b4d18ad003eb8380b700a9002e005800f0482009a007c06d0017003c18380310482002a007c019001e006c191823b027603ec0e2826f1e32234c5da810904c224bc01e806a80370064181800e8033021400f80391d96090404b400f801e10bc064801780ba02fc05d801a801f004c191823b0062010c032815107be569c1d7825f04760f7c00c803700fa10acb828c1f00ee37341d9888f00ae003c02984c7002d0196000804380260c8c11d826704c20254021842b003200bc034806501fa0082032c60303c6255428785230a25010e009823b00ca01bc07e8043004101be009823b04ce01940388371012a098456a954d00dd01c6021806880df0f0409480b92e7a5f640384065847638cc0e684bf00ca00041ef80f10e7d019611d826704c201a45ba837b059e0f641a281b500de10aa012cb912b8e0192010c025004101f618f802080f70264010403384d200ca03bc0c3004100d601a802080e7059401040038006069a014c269005101c60638020800f09a4003403d84d200f2035c089004101a66e5802080cf000c15a40618336008202fc0030809017600191ba80b72504010405980060e2a02bc0031af101560018934809b000c6ba404b92ce0082024cee100410116b2e8020808709a4087403f80065bda01dc27f004100e600191fc806f09cc010402f84a20082016c003211d007e00191fe803b000c7d8401b80063d8200bc003240d00561268020801f000c909400b826a0052002c00301d20b6c03e84210b69000e0058005000603ec4fa801722ba03f40f2825b001e00a2001c005001608cc01180310006007200bc01b001604941308503002e0024215842f2e0a1404341401b800a002c11980230062000c01c866f00d1003e002800302bd002e0738005003605040118031004e00a4001800b00a2003c5dd80010e9e13f413084f32a9a1d6c6e5804d00ee093c4bb8395035214ea005c0e7000a006c0a08027004600c40148003003e0c4c08e811b01f609841268251002626941908a2f097202440058a551a7e01fc1e2401f800a006c01180310006342a00dc0310006089c114801b00a21aba00ec0610cde041200dc2270452007a007c037005e19bc007401984d214e2002c2410062001400c800f8006223c0218051001d0066000801d0032014400280310422199440f947d100a215c001801b0d5e00b401d8339190611e4889403b80064bf416393f0803b000401880050032014400e802d80061ada00ec01900a213fc01880050006112c018801d058e130c889401d800601c4853401b8006127200cc0010062001400f80b7000638b2002c3290422006400e8267062600c40018057000a006a00ec01d062600c400c8003003a084401b802f074613dc024823b04be00b4763954d12ed00de15f819c805f000c97882d722ad00b6018801b1b5e1ffca4c800318a2108401b83a30bce19bc30c80d30dd21cb405286c7054210f46c6948307bd007613380198002007400c80fd00ee08ec0128ed6803b00041088019008a34a44028857006200b40178153003900b611d8019042200c4001809b00ee180c031800900aa013401d826100ba0944139824f1d8e00b4162803f083e05dc0ed864f03a900fe02680030d0653f42288115032d00b6001809b0d2e039a00cc001003213e40258051047617640188211000600b4163803f0322141c831904f0faa19bc06787fd10021ffc13080251042536ca4c8149207e3d6c19982a905ca5c242268d330a0900fe00c85d9006200b416389df09f2012c028823b04220984012805909fe00fa02cc5d91dae02d201fcdaf0ffe526440094db0bb219bc01f84210012023c2d4863f0ae625a479b8425016e438201fd109281e02b410d808b1e6d00b6018801900a200b4025823b004a0162016c0030126064469e8feb0d3a1b2a012c26104e63b1c08e80d08033000410880310076179c11d8261003209d412680c70d2a13f4afc818280330844a398d290ffe) (ReplayFast.packedGroup 0 0x180050396001c01480010012003402895c1009201cc005400d800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33802 : (runProg 6 (evenMask 217) (s33802,get4 s33802 0) p33802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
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
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 51] [30] 0 0 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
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
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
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
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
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
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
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
  intro h8 h24 h48 h68 h72 h76 h82 h86 h88 h90 h102 h106 h108 h116 h118
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33802 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,(R Z6829 u68 68),(R u1 Z3 1)⟩,⟨Z960,(R Z4634 u48 48),(R Z7237 u82 82),Z960⟩,⟨Z1822,Z5602,(R Z7779 u116 116),Z1822⟩,⟨(R u113 Z2635 113),(R (R Z6222 u82 82) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3684,(R Z6907 u82 82),(R u65 Z233 65)⟩,⟨Z1181,Z5154,Z7361,Z1181⟩,⟨Z1977,Z5740,Z1977,Z1977⟩,⟨(R (R Z2909 u88 88) u118 118),Z6507,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z524 15),Z3858,Z7026,(R u15 Z524 15)⟩,⟨Z1390,Z5266,Z7596,Z1390⟩,⟨(R u106 Z2181 106),(R Z5853 u48 48),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6635 u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z718,Z4364,(R Z7132 u108 108),Z718⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5476 u102 102),Z7690,(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u106 Z2393 106),Z6075,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3258 127),(R Z6735 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3553,(R (R Z6846 u68 68) u118 118),(R u65 Z26 65)⟩,⟨Z979,(R Z4712 u48 48),(R Z7253 u82 82),Z979⟩,⟨Z1838,(R Z5647 u48 48),(R Z7801 u118 118),Z1838⟩,⟨(R u49 Z2705 49),Z6260,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3722,Z6965,(R u15 Z317 15)⟩,⟨Z1251,(R Z5183 u48 48),Z7415,Z1251⟩,⟨Z2025,(R (R Z5757 u48 48) u102 102),Z2025,Z2025⟩,⟨(R u113 Z2955 113),(R Z6552 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),Z3880,(R Z7043 u82 82),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨(R u76 Z1426 76),(R Z5303 u48 48),Z7614,(R u76 Z1426 76)⟩,⟨Z2215,(R Z5955 u68 68),Z2215,Z2215⟩,⟨(R u127 Z3162 127),(R Z6667 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4464,(R Z7155 u116 116),(R u79 Z743 79)⟩,⟨(R Z1657 u88 88),(R Z5504 u48 48),Z7714,(R Z1657 u88 88)⟩,⟨(R Z2505 u108 108),Z6111,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3294 127),(R (R Z6752 u68 68) u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,(R (R Z6864 u68 68) u108 108),(R u1 Z43 1)⟩,⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R Z5088 u90 90),(R Z7271 u82 82),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z1897,(R (R Z5676 u48 48) u102 102),(R Z7823 u108 108),Z1897⟩,⟨(R Z2777 u22 22),Z6320,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u8 Z375 8),Z3746,(R Z6990 u118 118),(R u8 Z375 8)⟩,⟨Z1294,Z5221,Z7473,Z1294⟩,⟨Z2062,(R Z5785 u48 48),Z2062,Z2062⟩,⟨(R u106 Z3003 106),Z6579,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z648 79),Z4168,(R Z7077 u108 108),(R u79 Z648 79)⟩,⟨Z1479,(R (R Z5427 u48 48) u90 90),(R Z7640 u116 116),Z1479⟩,⟨Z2300,(R Z5995 u68 68),Z2300,Z2300⟩,⟨Z3203,(R Z6690 u116 116),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z761 15),Z4536,(R Z7180 u82 82),(R u15 Z761 15)⟩,⟨(R u106 Z1752 106),(R Z5534 u90 90),Z7737,(R u106 Z1752 106)⟩,⟨(R u113 Z2530 113),(R Z6158 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3326,(R Z6775 u68 68),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3649,(R (R Z6882 u68 68) u116 116),(R u65 Z129 65)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),Z5128,(R (R (R Z7290 u82 82) u116 116) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z1931,Z5716,(R Z7845 u108 108),Z1931⟩,⟨(R u127 Z2850 127),(R Z6440 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3810,Z7008,(R u65 Z452 65)⟩,⟨Z1310,Z5244,Z7572,Z1310⟩,⟨(R u106 Z2110 106),(R (R Z5812 u48 48) u102 102),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3057 127),Z6604,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z695,Z4246,(R Z7116 u118 118),Z695⟩,⟨Z1510,(R Z5455 u102 102),(R Z7665 u118 118),Z1510⟩,⟨Z2356,(R (R Z6019 u68 68) u116 116),Z2356,Z2356⟩,⟨(R u63 Z3235 63),(R (R Z6714 u68 68) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z886 u22 22),Z4588,(R Z7217 u82 82),(R Z886 u22 22)⟩,⟨Z1791,(R Z5564 u90 90),Z7758,Z1791⟩,⟨(R u49 Z2549 49),(R Z6198 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3413,(R Z6811 u68 68),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3498,(R Z6833 u68 68),(R u1 Z8 1)⟩,⟨Z965,Z4676,(R Z7241 u82 82),Z965⟩,⟨Z1826,Z5606,(R Z7787 u108 108),Z1826⟩,⟨Z2664,(R (R Z6227 u82 82) u118 118),Z2664,Z2664⟩⟩,⟨⟨Z247,Z3690,(R Z6911 u82 82),Z247⟩,⟨(R u24 (R u8 Z1190 8) 24),(R (R Z5161 u48 48) u102 102),(R Z7378 u108 108),(R u24 (R u8 Z1190 8) 24)⟩,⟨Z2002,Z5744,Z2002,Z2002⟩,⟨(R u49 Z2914 49),(R Z6523 u116 116),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3862,(R Z7030 u108 108),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1395,Z5274,Z7601,Z1395⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z5857 u48 48),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6643 u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z722,(R Z4384 u90 90),Z7136,Z722⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5480 u102 102),(R Z7694 u116 116),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6084 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3262 127),(R Z6739 u68 68),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,(R Z6850 u68 68),(R u65 Z30 65)⟩,⟨(R u24 Z983 24),Z4732,(R Z7257 u82 82),(R u24 Z983 24)⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5654 u102 102),Z7807,(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2738 113),(R Z6276 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3727,(R Z6969 u118 118),(R u79 Z341 79)⟩,⟨Z1261,Z5191,Z7428,Z1261⟩,⟨Z2030,Z5763,Z2030,Z2030⟩,⟨Z2965,(R Z6557 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),Z3884,(R Z7047 u82 82),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨(R u76 Z1437 76),(R Z5307 u48 48),Z7619,(R u76 Z1437 76)⟩,⟨(R Z2236 u108 108),(R (R Z5962 u68 68) u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3166 127),Z6672,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4484,(R (R Z7164 u108 108) u116 116),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5508,(R Z7723 u108 108),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2514 49),Z6132,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3298 127),(R (R Z6756 u68 68) u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,(R Z6868 u68 68),(R u65 Z68 65)⟩,⟨(R Z1046 u22 22),Z5099,(R (R Z7275 u82 82) u116 116),(R Z1046 u22 22)⟩,⟨Z1917,Z5693,(R Z7827 u116 116),Z1917⟩,⟨(R u63 Z2814 63),(R Z6340 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3763,Z6994,(R u1 Z414 1)⟩,⟨Z1298,(R Z5225 u90 90),(R (R Z7480 u108 108) u116 116),Z1298⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z5791 u102 102),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨Z3018,Z6587,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z659 79),(R Z4176 u48 48),Z7098,(R u79 Z659 79)⟩,⟨Z1491,Z5432,Z7645,Z1491⟩,⟨Z2326,(R Z6000 u68 68),Z2326,Z2326⟩,⟨Z3215,(R Z6696 u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z788 79),(R Z4540 u48 48),(R (R Z7186 u82 82) u118 118),(R u79 Z788 79)⟩,⟨Z1765,(R Z5539 u90 90),Z7741,Z1765⟩,⟨(R u113 Z2534 113),(R Z6164 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3345,(R Z6780 u68 68),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3663,Z6890,(R Z165 u12 12)⟩,⟨Z1129,(R Z5139 u102 102),Z7323,Z1129⟩,⟨Z1935,(R (R Z5721 u48 48) u102 102),(R (R Z7849 u116 116) u118 118),Z1935⟩,⟨Z2860,Z6447,Z2860,Z2860⟩⟩,⟨⟨Z476,Z3817,Z7012,Z476⟩,⟨Z1363,(R Z5249 u102 102),Z7578,Z1363⟩,⟨(R u106 Z2116 106),(R Z5816 u102 102),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3071,(R Z6612 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z705,Z4318,Z7120,Z705⟩,⟨Z1519,(R Z5460 u48 48),(R Z7671 u118 118),Z1519⟩,⟨(R (R Z2369 u42 42) u48 48),(R Z6026 u68 68),(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨(R u63 Z3241 63),(R Z6721 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z917,(R Z4600 u102 102),(R Z7221 u82 82),Z917⟩,⟨Z1799,(R Z5578 u90 90),(R Z7762 u108 108),Z1799⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R Z6203 u82 82),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3451,(R (R Z6815 u68 68) u116 116),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3517,(R (R Z6837 u68 68) u118 118),(R u1 Z18 1)⟩,⟨Z970,Z4684,(R (R Z7245 u82 82) u116 116),Z970⟩,⟨Z1830,Z5615,(R Z7791 u116 116),Z1830⟩,⟨Z2668,(R Z6232 u82 82),Z2668,Z2668⟩⟩,⟨⟨(R u8 Z262 8),Z3696,(R (R Z6915 u82 82) u118 118),(R u8 Z262 8)⟩,⟨(R u24 (R u8 Z1201 8) 24),Z5167,(R (R Z7389 u108 108) u116 116),(R u24 (R u8 Z1201 8) 24)⟩,⟨Z2009,(R Z5748 u48 48),Z2009,Z2009⟩,⟨(R u49 Z2932 49),Z6536,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3868,(R (R Z7034 u116 116) u118 118),(R u79 Z550 79)⟩,⟨Z1401,(R (R Z5281 u48 48) u102 102),Z7606,Z1401⟩,⟨Z2189,(R Z5864 u48 48),Z2189,Z2189⟩,⟨(R u63 Z3126 63),Z6651,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4408 u48 48) u90 90),(R Z7142 u116 116),(R u15 Z730 15)⟩,⟨(R u24 Z1617 24),Z5486,(R Z7702 u116 116),(R u24 Z1617 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6092 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3266 63),(R (R Z6743 u68 68) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z35,Z3578,(R (R Z6854 u68 68) u118 118),Z35⟩,⟨(R u24 Z987 24),Z5061,(R (R Z7263 u82 82) u118 118),(R u24 Z987 24)⟩,⟨Z1871,Z5660,(R Z7811 u108 108),Z1871⟩,⟨(R u113 Z2745 113),(R Z6284 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3733,Z6974,(R Z349 u72 72)⟩,⟨(R Z1285 u90 90),Z5211,Z7449,(R Z1285 u90 90)⟩,⟨(R u8 Z2037 8),(R Z5775 u48 48),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R Z2988 u42 42),(R Z6562 u118 118),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u15 Z621 15),Z4130,(R Z7052 u82 82),(R u15 Z621 15)⟩,⟨(R Z1442 u90 90),Z5311,(R (R Z7624 u108 108) u116 116),(R Z1442 u90 90)⟩,⟨Z2241,(R Z5968 u68 68),Z2241,Z2241⟩,⟨Z3194,(R (R Z6679 u108 108) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z751 79),Z4504,(R Z7168 u118 118),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5520 u90 90),(R Z7728 u118 118),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2519 49),Z6143,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3317,(R (R (R Z6761 u68 68) u82 82) u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3633,(R (R Z6874 u68 68) u108 108),(R u1 Z90 1)⟩,⟨(R u86 Z1053 86),(R Z5104 u90 90),(R Z7282 u82 82),(R u86 Z1053 86)⟩,⟨(R Z1922 u102 102),(R Z5702 u48 48),(R Z7831 u116 116),(R Z1922 u102 102)⟩,⟨(R u63 Z2826 63),Z6414,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3771,(R Z6998 u116 116),(R u65 Z434 65)⟩,⟨Z1302,(R (R Z5231 u48 48) u90 90),Z7485,Z1302⟩,⟨(R (R Z2082 u72 72) u102 102),(R (R Z5803 u48 48) u102 102),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u63 Z3025 63),(R Z6592 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z677,Z4194,(R Z7102 u108 108),Z677⟩,⟨Z1497,Z5440,(R Z7649 u116 116),Z1497⟩,⟨Z2338,(R Z6008 u68 68),Z2338,Z2338⟩,⟨(R Z3224 u118 118),(R (R Z6703 u116 116) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4552,(R Z7195 u82 82),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1782,(R Z5548 u90 90),(R Z7745 u116 116),Z1782⟩,⟨Z2541,(R Z6174 u82 82),Z2541,Z2541⟩,⟨Z3359,(R Z6787 u68 68),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3670,Z6894,(R u1 Z206 1)⟩,⟨Z1155,Z5145,Z7343,Z1155⟩,⟨Z1939,Z5726,Z1939,Z1939⟩,⟨(R u24 Z2874 24),Z6472,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R Z484 u42 42),Z3830,(R Z7017 u108 108),(R Z484 u42 42)⟩,⟨Z1370,Z5257,(R Z7586 u118 118),Z1370⟩,⟨(R u106 Z2167 106),Z5826,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3086,(R Z6619 u116 116),Z3086,Z3086⟩⟩,⟨⟨Z709,Z4329,Z7124,Z709⟩,⟨(R u86 Z1535 86),(R Z5464 u102 102),(R (R Z7679 u108 108) u116 116),(R u86 Z1535 86)⟩,⟨Z2377,(R Z6035 u82 82),Z2377,Z2377⟩,⟨(R u127 Z3249 127),(R (R Z6726 u68 68) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z936,(R (R Z4608 u48 48) u102 102),(R (R Z7225 u82 82) u118 118),Z936⟩,⟨Z1813,(R Z5584 u90 90),(R Z7767 u116 116),Z1813⟩,⟨(R u49 Z2597 49),(R Z6211 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3456,(R Z6819 u68 68),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3525,(R Z6841 u68 68),(R u65 Z22 65)⟩,⟨Z974,(R Z4696 u48 48),(R Z7249 u82 82),Z974⟩,⟨Z1834,Z5629,(R Z7796 u118 118),Z1834⟩,⟨Z2672,Z6250,Z2672,Z2672⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3703,Z6960,(R (R Z295 u72 72) u102 102)⟩,⟨Z1236,Z5178,Z7394,Z1236⟩,⟨Z2016,Z5752,Z2016,Z2016⟩,⟨(R u113 Z2946 113),Z6543,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3876,(R Z7038 u82 82),(R u79 Z557 79)⟩,⟨Z1409,Z5287,(R Z7610 u118 118),Z1409⟩,⟨Z2199,(R Z5870 u48 48),Z2199,Z2199⟩,⟨(R u127 Z3151 127),Z6660,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4436 u102 102),Z7148,(R u15 Z735 15)⟩,⟨(R Z1653 u88 88),Z5497,Z7708,(R Z1653 u88 88)⟩,⟨(R Z2501 u108 108),(R Z6102 u82 82),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u63 Z3273 63),(R Z6747 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,(R Z6859 u68 68),(R u1 Z39 1)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z5069 u48 48),(R (R Z7267 u82 82) u108 108),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z1892,(R Z5668 u48 48),(R Z7816 u116 116),Z1892⟩,⟨Z2767,Z6292,Z2767,Z2767⟩⟩,⟨⟨(R u8 Z366 8),Z3739,(R Z6980 u118 118),(R u8 Z366 8)⟩,⟨Z1290,Z5216,(R Z7463 u108 108),Z1290⟩,⟨(R u8 Z2046 8),Z5780,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2992,Z6567,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z634 15),Z4148,Z7073,(R u15 Z634 15)⟩,⟨Z1469,(R Z5421 u90 90),Z7629,Z1469⟩,⟨(R (R (R Z2265 u12 12) u42 42) u48 48),(R Z5990 u68 68),(R (R (R Z2265 u12 12) u42 42) u48 48),(R (R (R Z2265 u12 12) u42 42) u48 48)⟩,⟨Z3199,(R Z6686 u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z755 79),Z4516,(R Z7172 u118 118),(R u79 Z755 79)⟩,⟨(R Z1734 u42 42),(R Z5530 u90 90),(R Z7732 u118 118),(R Z1734 u42 42)⟩,⟨(R u113 Z2526 113),(R Z6152 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3322,(R Z6767 u68 68),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z113,Z3641,(R (R Z6878 u68 68) u116 116),Z113⟩,⟨Z1075,(R Z5112 u90 90),(R (R Z7286 u82 82) u108 108),Z1075⟩,⟨Z1927,Z5712,(R (R Z7840 u116 116) u118 118),Z1927⟩,⟨(R u127 Z2841 127),(R Z6432 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3794,Z7003,(R u65 Z446 65)⟩,⟨Z1306,Z5236,Z7568,Z1306⟩,⟨(R Z2105 u42 42),(R (R Z5807 u48 48) u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3049 127),Z6598,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z689,Z4216,Z7106,Z689⟩,⟨Z1503,(R Z5445 u102 102),(R Z7657 u116 116),Z1503⟩,⟨Z2344,(R Z6014 u68 68),Z2344,Z2344⟩,⟨(R Z3229 u118 118),(R Z6708 u116 116),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4574 u48 48),(R (R Z7200 u82 82) u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1786,(R (R Z5556 u90 90) u102 102),(R Z7751 u116 116),Z1786⟩,⟨(R u49 Z2545 49),(R Z6186 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3393,(R Z6792 u68 68),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3677,(R Z6899 u118 118),(R u65 Z225 65)⟩,⟨(R Z1176 u88 88),Z5149,Z7353,(R Z1176 u88 88)⟩,⟨Z1943,Z5730,Z1943,Z1943⟩,⟨Z2880,(R Z6488 u118 118),Z2880,Z2880⟩⟩,⟨⟨(R u76 Z496 76),Z3843,Z7021,(R u76 Z496 76)⟩,⟨Z1381,Z5262,Z7591,Z1381⟩,⟨(R u106 Z2171 106),(R Z5832 u48 48),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3093,(R Z6624 u118 118),Z3093,Z3093⟩⟩,⟨⟨Z714,(R Z4354 u48 48),Z7128,Z714⟩,⟨(R u86 Z1546 86),(R Z5469 u48 48),(R Z7686 u116 116),(R u86 Z1546 86)⟩,⟨Z2384,Z6064,Z2384,Z2384⟩,⟨(R u127 Z3253 127),(R Z6730 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z948,(R Z4619 u102 102),(R Z7232 u82 82),Z948⟩,⟨Z1818,(R Z5589 u102 102),(R Z7774 u118 118),Z1818⟩,⟨(R u49 Z2610 49),(R (R Z6216 u82 82) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3465,(R Z6825 u68 68),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3493,(R Z6830 u68 68),(R u1 Z4 1)⟩,⟨Z961,(R Z4636 u48 48),(R Z7238 u82 82),Z961⟩,⟨Z1823,Z5603,(R Z7780 u118 118),Z1823⟩,⟨(R u113 Z2636 113),(R (R Z6223 u82 82) u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3686,(R Z6908 u82 82),(R u65 Z237 65)⟩,⟨(R u24 Z1187 24),Z5156,Z7366,(R u24 Z1187 24)⟩,⟨Z1978,Z5741,Z1978,Z1978⟩,⟨(R (R Z2910 u88 88) u116 116),Z6512,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u15 Z529 15),Z3859,(R Z7027 u108 108),(R u15 Z529 15)⟩,⟨Z1392,Z5267,Z7597,Z1392⟩,⟨(R u106 Z2182 106),Z5854,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3119 u116 116),(R Z6636 u108 108),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z719,Z4366,Z7133,Z719⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5477 u48 48) u102 102),Z7691,(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2398 u102 102),Z6079,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3259 127),(R Z6736 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3561,(R Z6847 u68 68),(R u65 Z27 65)⟩,⟨Z980,(R Z4716 u48 48),(R (R Z7254 u82 82) u116 116),Z980⟩,⟨Z1843,Z5650,Z7802,Z1843⟩,⟨(R u49 Z2706 49),Z6264,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3724,(R Z6966 u108 108),(R u15 Z318 15)⟩,⟨Z1254,(R Z5187 u48 48),(R Z7421 u118 118),Z1254⟩,⟨Z2027,(R Z5758 u102 102),Z2027,Z2027⟩,⟨(R u113 Z2956 113),Z6554,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z3881,(R Z7044 u82 82),(R (R u76 Z614 76) u108 108)⟩,⟨(R u76 Z1428 76),Z5304,(R Z7615 u116 116),(R u76 Z1428 76)⟩,⟨Z2229,(R Z5957 u68 68),Z2229,Z2229⟩,⟨(R u127 Z3163 127),(R Z6668 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4468,Z7157,(R u79 Z744 79)⟩,⟨Z1659,(R Z5505 u48 48),(R Z7715 u116 116),Z1659⟩,⟨(R u49 Z2509 49),Z6119,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3295 127),(R (R Z6753 u68 68) u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,(R Z6865 u68 68),(R u1 Z44 1)⟩,⟨Z1023,Z5091,(R Z7272 u82 82),Z1023⟩,⟨Z1911,(R Z5677 u102 102),(R (R Z7824 u108 108) u116 116),Z1911⟩,⟨(R Z2778 u22 22),Z6323,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z406,Z3747,Z6991,Z406⟩,⟨Z1295,(R Z5222 u90 90),(R Z7476 u116 116),Z1295⟩,⟨Z2064,Z5786,Z2064,Z2064⟩,⟨(R u106 Z3005 106),(R Z6582 u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z656 79),Z4172,(R Z7080 u118 118),(R u79 Z656 79)⟩,⟨Z1480,(R Z5428 u90 90),Z7642,Z1480⟩,⟨Z2316,(R Z5996 u68 68),Z2316,Z2316⟩,⟨Z3209,(R Z6691 u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u15 (R u8 Z766 8) 15),(R Z4537 u48 48),(R (R Z7183 u82 82) u108 108),(R u15 (R u8 Z766 8) 15)⟩,⟨(R u106 Z1753 106),(R Z5536 u90 90),(R Z7738 u116 116),(R u106 Z1753 106)⟩,⟨(R u113 Z2531 113),(R Z6159 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3327,(R (R Z6776 u68 68) u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3651,(R (R Z6883 u68 68) u118 118),(R u65 Z130 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5135,(R (R Z7291 u82 82) u116 116),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z1932,(R Z5717 u102 102),(R (R (R Z7846 u108 108) u116 116) u118 118),Z1932⟩,⟨(R u127 Z2852 127),(R Z6444 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z455,Z3811,Z7009,Z455⟩,⟨Z1311,Z5245,(R Z7575 u116 116),Z1311⟩,⟨(R u106 Z2112 106),(R (R Z5813 u48 48) u102 102),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3061 127),Z6607,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z697,Z4248,Z7117,Z697⟩,⟨Z1512,Z5456,(R Z7668 u108 108),Z1512⟩,⟨Z2357,(R (R Z6020 u68 68) u116 116),Z2357,Z2357⟩,⟨(R u63 Z3237 63),(R Z6718 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z887 u22 22),(R Z4592 u102 102),(R Z7218 u82 82),(R Z887 u22 22)⟩,⟨Z1796,(R (R Z5573 u48 48) u90 90),(R Z7759 u108 108),Z1796⟩,⟨(R u49 Z2550 49),(R Z6199 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3417,(R Z6812 u68 68),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3500,(R (R Z6834 u68 68) u108 108),(R u1 Z9 1)⟩,⟨Z966,(R Z4678 u48 48),(R Z7242 u82 82),Z966⟩,⟨Z1827,Z5607,(R (R Z7788 u108 108) u116 116),Z1827⟩,⟨Z2665,(R (R Z6228 u82 82) u118 118),Z2665,Z2665⟩⟩,⟨⟨(R u8 Z249 8),Z3691,(R (R Z6912 u82 82) u108 108),(R u8 Z249 8)⟩,⟨(R u24 Z1191 24),(R Z5162 u102 102),(R Z7380 u116 116),(R u24 Z1191 24)⟩,⟨Z2004,Z5745,Z2004,Z2004⟩,⟨(R u49 Z2917 49),(R Z6524 u116 116),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3863,(R Z7031 u116 116),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1396,Z5275,(R Z7602 u116 116),Z1396⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z5858 u48 48),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6644 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z723,(R (R Z4388 u90 90) u102 102),Z7137,Z723⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5482,(R Z7695 u118 118),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6087,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3263 127),(R Z6740 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3574,(R (R Z6851 u68 68) u108 108),(R u65 Z31 65)⟩,⟨Z984,Z5058,(R Z7258 u82 82),Z984⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),Z5655,(R Z7808 u108 108),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨(R u113 Z2739 113),Z6278,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3729,Z6970,(R u79 Z343 79)⟩,⟨Z1274,(R Z5208 u90 90),(R Z7429 u108 108),Z1274⟩,⟨Z2033,(R Z5764 u48 48),Z2033,Z2033⟩,⟨Z2978,(R Z6558 u116 116),Z2978,Z2978⟩⟩,⟨⟨Z618,Z3885,(R (R Z7048 u82 82) u108 108),Z618⟩,⟨Z1438,(R Z5308 u48 48),(R Z7620 u116 116),Z1438⟩,⟨(R Z2237 u108 108),(R (R Z5963 u68 68) u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3175,(R Z6675 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z748 79),Z4492,(R (R Z7165 u108 108) u118 118),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5510 u90 90),(R (R Z7724 u108 108) u116 116),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2515 49),Z6135,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3299 127),(R (R Z6757 u68 68) u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R (R Z6869 u68 68) u108 108),(R u65 Z70 65)⟩,⟨(R Z1048 u22 22),Z5100,(R (R Z7276 u82 82) u118 118),(R Z1048 u22 22)⟩,⟨(R Z1918 u102 102),(R Z5694 u48 48),(R Z7828 u118 118),(R Z1918 u102 102)⟩,⟨(R u63 Z2815 63),Z6346,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3765,Z6995,(R u1 Z415 1)⟩,⟨Z1299,(R (R Z5226 u90 90) u102 102),(R (R Z7481 u108 108) u118 118),Z1299⟩,⟨(R (R Z2079 u72 72) u102 102),(R (R Z5792 u48 48) u102 102),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u63 Z3019 63),Z6588,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4180,Z7099,(R u79 Z660 79)⟩,⟨Z1494,(R Z5434 u102 102),Z7646,Z1494⟩,⟨Z2327,(R Z6003 u68 68),Z2327,Z2327⟩,⟨Z3216,Z6699,Z3216,Z3216⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4542,(R Z7187 u82 82),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1770,(R Z5540 u90 90),Z7742,Z1770⟩,⟨(R u113 Z2537 113),Z6168,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3351,(R Z6783 u68 68),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z194,Z3665,Z6891,Z194⟩,⟨(R u24 Z1130 24),Z5142,Z7331,(R u24 Z1130 24)⟩,⟨Z1936,(R Z5722 u102 102),(R Z7850 u116 116),Z1936⟩,⟨(R u24 Z2863 24),Z6448,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3823,(R Z7013 u116 116),(R (R Z481 u12 12) u42 42)⟩,⟨Z1364,(R Z5254 u48 48),Z7581,Z1364⟩,⟨Z2122,Z5823,Z2122,Z2122⟩,⟨Z3079,Z6615,Z3079,Z3079⟩⟩,⟨⟨Z706,Z4322,Z7121,Z706⟩,⟨(R u86 Z1528 86),Z5461,Z7672,(R u86 Z1528 86)⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z6027 u68 68),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨(R u63 Z3242 63),(R Z6722 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z922,(R Z4602 u102 102),(R (R Z7222 u82 82) u108 108),Z922⟩,⟨Z1800,(R (R Z5581 u48 48) u90 90),(R Z7763 u116 116),Z1800⟩,⟨Z2594,(R Z6204 u82 82),Z2594,Z2594⟩,⟨Z3452,(R (R Z6816 u68 68) u118 118),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3519,(R Z6838 u68 68),(R u65 Z19 65)⟩,⟨(R u24 Z971 24),Z4688,(R (R Z7246 u82 82) u118 118),(R u24 Z971 24)⟩,⟨Z1831,(R (R Z5621 u48 48) u102 102),Z7793,Z1831⟩,⟨Z2669,Z6242,Z2669,Z2669⟩⟩,⟨⟨(R Z272 u22 22),Z3697,(R Z6916 u82 82),(R Z272 u22 22)⟩,⟨(R u24 (R u8 Z1202 8) 24),(R Z5168 u48 48),(R (R Z7390 u108 108) u118 118),(R u24 (R u8 Z1202 8) 24)⟩,⟨Z2010,(R Z5749 u48 48),Z2010,Z2010⟩,⟨Z2935,Z6538,Z2935,Z2935⟩⟩,⟨⟨(R u79 Z551 79),Z3873,(R Z7035 u116 116),(R u79 Z551 79)⟩,⟨Z1403,(R Z5282 u102 102),(R Z7607 u108 108),Z1403⟩,⟨Z2191,(R Z5865 u48 48),Z2191,Z2191⟩,⟨(R u63 Z3127 63),(R Z6655 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4420 u90 90),(R Z7143 u118 118),(R u15 Z731 15)⟩,⟨Z1629,Z5487,Z7704,Z1629⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6095 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3268 63),(R Z6744 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3579,(R Z6855 u68 68),(R u1 Z36 1)⟩,⟨(R u24 Z988 24),Z5062,(R Z7264 u82 82),(R u24 Z988 24)⟩,⟨Z1873,Z5661,(R Z7812 u116 116),Z1873⟩,⟨(R Z2750 u118 118),(R Z6286 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3735,Z6975,(R u24 (R u8 Z356 8) 24)⟩,⟨(R Z1286 u90 90),Z5212,(R Z7450 u116 116),(R Z1286 u90 90)⟩,⟨(R u8 Z2040 8),Z5776,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R Z2989 u42 42),(R Z6563 u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z622 15),Z4132,(R Z7063 u108 108),(R u15 Z622 15)⟩,⟨Z1447,Z5312,(R Z7626 u108 108),Z1447⟩,⟨Z2250,(R Z5970 u68 68),Z2250,Z2250⟩,⟨Z3195,(R (R Z6680 u108 108) u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z752 79),Z4508,Z7169,(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5521 u90 90),Z7729,(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2522 49),Z6147,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3318,(R (R (R Z6762 u68 68) u82 82) u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,(R (R (R Z6875 u68 68) u108 108) u116 116),(R u1 Z91 1)⟩,⟨(R u86 Z1057 86),(R Z5105 u90 90),(R (R Z7283 u82 82) u108 108),(R u86 Z1057 86)⟩,⟨Z1923,(R Z5708 u102 102),(R Z7832 u118 118),Z1923⟩,⟨(R u127 Z2834 127),Z6416,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3773,(R Z6999 u118 118),(R u65 Z437 65)⟩,⟨Z1303,(R Z5232 u90 90),(R (R Z7486 u116 116) u118 118),Z1303⟩,⟨Z2083,(R Z5804 u102 102),Z2083,Z2083⟩,⟨(R u63 Z3035 63),(R Z6594 u118 118),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z682,Z4204,Z7103,Z682⟩,⟨Z1499,Z5441,(R Z7650 u118 118),Z1499⟩,⟨Z2339,(R (R Z6010 u68 68) u108 108),Z2339,Z2339⟩,⟨(R Z3225 u118 118),(R (R Z6704 u116 116) u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4556 u102 102),(R Z7196 u82 82),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1783,(R Z5549 u90 90),(R Z7746 u118 118),Z1783⟩,⟨(R u49 Z2542 49),(R Z6175 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3378,(R (R Z6788 u68 68) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3671,Z6895,(R u1 Z211 1)⟩,⟨Z1167,Z5146,Z7349,Z1167⟩,⟨Z1940,Z5727,Z1940,Z1940⟩,⟨(R u24 Z2875 24),(R Z6475 u108 108),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z3837,Z7018,(R (R Z485 u12 12) u42 42)⟩,⟨Z1371,Z5258,Z7587,Z1371⟩,⟨(R u106 Z2168 106),(R Z5828 u48 48),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3087,(R Z6620 u116 116),Z3087,Z3087⟩⟩,⟨⟨Z711,Z4332,(R Z7125 u116 116),Z711⟩,⟨(R u86 Z1540 86),Z5465,(R (R Z7680 u108 108) u118 118),(R u86 Z1540 86)⟩,⟨Z2378,Z6040,Z2378,Z2378⟩,⟨(R u127 Z3250 127),(R Z6727 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z938,(R Z4611 u102 102),(R Z7226 u82 82),Z938⟩,⟨Z1814,(R Z5585 u90 90),(R Z7768 u118 118),Z1814⟩,⟨(R u49 Z2598 49),(R Z6212 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3458,(R Z6821 u68 68),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3543,(R (R Z6843 u68 68) u108 108),(R u65 Z23 65)⟩,⟨(R u24 Z976 24),Z4704,(R Z7250 u82 82),(R u24 Z976 24)⟩,⟨Z1835,Z5638,(R Z7798 u108 108),Z1835⟩,⟨Z2673,Z6254,Z2673,Z2673⟩⟩,⟨⟨Z300,Z3704,Z6961,Z300⟩,⟨Z1239,(R Z5179 u48 48),(R (R Z7395 u116 116) u118 118),Z1239⟩,⟨Z2019,(R Z5753 u102 102),Z2019,Z2019⟩,⟨(R u113 Z2947 113),Z6547,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 Z594 76),Z3877,(R Z7040 u82 82),(R u76 Z594 76)⟩,⟨Z1412,(R Z5288 u48 48),Z7611,Z1412⟩,⟨Z2210,(R Z5871 u48 48),Z2210,Z2210⟩,⟨(R u127 Z3152 127),(R Z6662 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4448,(R Z7149 u116 116),(R u15 Z737 15)⟩,⟨(R Z1654 u88 88),Z5498,(R Z7709 u116 116),(R Z1654 u88 88)⟩,⟨(R Z2502 u108 108),(R Z6103 u82 82),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3291 127),(R (R Z6748 u68 68) u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3593,(R (R Z6860 u68 68) u116 116),(R u1 Z40 1)⟩,⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),Z5070,(R Z7268 u82 82),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z1893,Z5669,(R Z7817 u118 118),Z1893⟩,⟨Z2774,Z6310,Z2774,Z2774⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z3741,Z6985,(R u24 (R u8 Z369 8) 24)⟩,⟨Z1291,(R Z5218 u48 48),(R Z7465 u116 116),Z1291⟩,⟨(R u8 Z2049 8),Z5781,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u106 Z2994 106),Z6568,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z645 79),Z4152,Z7074,(R u79 Z645 79)⟩,⟨Z1470,(R (R Z5422 u90 90) u102 102),(R (R Z7630 u116 116) u118 118),Z1470⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z5991 u68 68),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3200,(R Z6687 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z757 79),(R Z4520 u102 102),(R Z7175 u82 82),(R u79 Z757 79)⟩,⟨Z1735,(R Z5531 u90 90),Z7733,Z1735⟩,⟨(R u113 Z2527 113),Z6154,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3323,(R Z6768 u68 68),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3642,(R (R Z6879 u68 68) u118 118),(R u65 Z126 65)⟩,⟨(R u86 Z1110 86),(R Z5113 u90 90),(R (R Z7287 u82 82) u116 116),(R u86 Z1110 86)⟩,⟨Z1928,(R Z5713 u48 48),(R Z7841 u116 116),Z1928⟩,⟨(R u127 Z2846 127),Z6435,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3797,(R Z7004 u108 108),(R u65 Z447 65)⟩,⟨Z1307,Z5237,Z7569,Z1307⟩,⟨(R Z2107 u42 42),(R Z5808 u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3050 127),Z6599,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z690,Z4232,Z7107,Z690⟩,⟨Z1504,(R Z5450 u48 48),Z7661,Z1504⟩,⟨Z2345,(R Z6015 u68 68),Z2345,Z2345⟩,⟨(R u63 Z3232 63),(R Z6710 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4576 u48 48),(R Z7201 u82 82),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1787,(R (R Z5557 u90 90) u102 102),(R Z7752 u118 118),Z1787⟩,⟨(R u49 Z2546 49),(R Z6194 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3395,(R Z6808 u68 68),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3680,Z6900,(R u65 Z226 65)⟩,⟨(R Z1177 u88 88),Z5151,(R Z7357 u108 108),(R Z1177 u88 88)⟩,⟨Z1944,Z5731,Z1944,Z1944⟩,⟨(R (R Z2906 u116 116) u118 118),Z6494,(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z3847,(R Z7022 u108 108),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1382,Z5263,(R Z7592 u108 108),Z1382⟩,⟨(R u106 Z2172 106),(R Z5833 u48 48),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3094,Z6627,Z3094,Z3094⟩⟩,⟨⟨Z715,Z4358,Z7129,Z715⟩,⟨(R Z1549 u90 90),Z5470,(R Z7687 u118 118),(R Z1549 u90 90)⟩,⟨(R u106 Z2386 106),Z6067,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3254 127),(R (R Z6731 u68 68) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z949,(R Z4620 u102 102),(R (R Z7233 u82 82) u108 108),Z949⟩,⟨Z1819,Z5598,Z7775,Z1819⟩,⟨(R u113 Z2632 113),(R Z6218 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3467,(R (R Z6826 u68 68) u116 116),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R Z6831 u68 68),(R u1 Z5 1)⟩,⟨Z962,Z4644,(R Z7239 u82 82),Z962⟩,⟨Z1824,(R Z5604 u48 48),(R Z7782 u108 108),Z1824⟩,⟨(R Z2645 u116 116),(R (R Z6224 u82 82) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u65 Z238 65),Z3688,(R Z6909 u82 82),(R u65 Z238 65)⟩,⟨(R u24 (R u8 Z1188 8) 24),(R Z5157 u102 102),(R Z7367 u116 116),(R u24 (R u8 Z1188 8) 24)⟩,⟨Z1999,Z5742,Z1999,Z1999⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z6515 u108 108),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u15 Z530 15),Z3860,(R (R Z7028 u108 108) u116 116),(R u15 Z530 15)⟩,⟨Z1393,(R Z5268 u102 102),Z7599,Z1393⟩,⟨(R (R u106 Z2183 106) u108 108),Z5855,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R Z3120 u108 108),Z6639,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z720,(R Z4372 u90 90),(R Z7134 u116 116),Z720⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5478 u102 102),(R Z7692 u108 108),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2401,Z6080,Z2401,Z2401⟩,⟨(R u127 Z3260 127),(R Z6737 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3563,(R Z6848 u68 68),(R u65 Z28 65)⟩,⟨(R u24 Z981 24),(R Z4720 u48 48),(R (R Z7255 u82 82) u118 118),(R u24 Z981 24)⟩,⟨Z1845,Z5652,(R Z7805 u116 116),Z1845⟩,⟨(R u49 Z2707 49),Z6272,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3725,Z6967,(R u15 Z320 15)⟩,⟨Z1259,(R Z5188 u48 48),Z7422,Z1259⟩,⟨Z2028,(R Z5759 u102 102),Z2028,Z2028⟩,⟨(R u113 Z2958 113),Z6555,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z3882,(R Z7045 u82 82),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1429,Z5305,Z7617,Z1429⟩,⟨Z2230,(R Z5959 u68 68),Z2230,Z2230⟩,⟨(R u127 Z3164 127),Z6670,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4472,(R Z7160 u116 116),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5506,(R Z7716 u118 118),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2510 49),Z6120,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3296 127),(R (R Z6754 u68 68) u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,(R (R Z6866 u68 68) u116 116),(R u1 Z45 1)⟩,⟨(R Z1044 u22 22),(R Z5093 u102 102),(R (R Z7273 u82 82) u108 108),(R Z1044 u22 22)⟩,⟨Z1912,(R Z5679 u102 102),(R (R Z7825 u108 108) u118 118),Z1912⟩,⟨(R Z2779 u22 22),Z6328,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u1 Z408 1),Z3749,Z6992,(R u1 Z408 1)⟩,⟨Z1296,(R Z5223 u90 90),Z7478,Z1296⟩,⟨Z2073,Z5787,Z2073,Z2073⟩,⟨(R u106 Z3008 106),(R Z6583 u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4173 u48 48),Z7096,(R u79 Z657 79)⟩,⟨Z1481,(R Z5429 u90 90),Z7643,Z1481⟩,⟨Z2318,(R Z5998 u68 68),Z2318,Z2318⟩,⟨Z3210,(R Z6692 u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4538 u48 48),(R Z7184 u82 82),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u106 Z1758 106),(R Z5537 u90 90),(R Z7739 u118 118),(R u106 Z1758 106)⟩,⟨(R u113 Z2532 113),(R Z6160 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3328,(R (R Z6777 u68 68) u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3656,(R Z6884 u82 82),(R Z139 u68 68)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),Z5137,(R (R Z7292 u82 82) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z1933,(R Z5719 u102 102),(R (R Z7847 u108 108) u116 116),Z1933⟩,⟨Z2855,Z6445,Z2855,Z2855⟩⟩,⟨⟨Z459,Z3813,Z7010,Z459⟩,⟨Z1341,Z5247,(R Z7576 u118 118),Z1341⟩,⟨(R u106 Z2113 106),(R Z5814 u102 102),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3063 127),Z6608,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z702,Z4252,Z7118,Z702⟩,⟨Z1513,Z5458,Z7669,Z1513⟩,⟨Z2358,(R (R Z6022 u68 68) u118 118),Z2358,Z2358⟩,⟨(R u63 Z3238 63),(R Z6719 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z888,(R Z4597 u102 102),(R Z7219 u82 82),Z888⟩,⟨Z1797,(R Z5574 u90 90),(R (R Z7760 u108 108) u116 116),Z1797⟩,⟨(R u49 Z2551 49),(R Z6200 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3418,(R (R Z6813 u68 68) u108 108),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3501,(R Z6835 u68 68),(R u1 Z12 1)⟩,⟨Z967,(R Z4680 u48 48),(R (R Z7243 u82 82) u108 108),Z967⟩,⟨Z1828,(R Z5613 u48 48),(R (R Z7789 u108 108) u118 118),Z1828⟩,⟨Z2666,(R Z6230 u82 82),Z2666,Z2666⟩⟩,⟨⟨(R u8 Z251 8),Z3692,(R Z6913 u82 82),(R u8 Z251 8)⟩,⟨(R u24 (R u8 Z1192 8) 24),(R Z5164 u102 102),(R Z7381 u118 118),(R u24 (R u8 Z1192 8) 24)⟩,⟨Z2006,Z5746,Z2006,Z2006⟩,⟨(R u49 Z2920 49),Z6534,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3864,(R Z7032 u118 118),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1398,Z5276,Z7604,Z1398⟩,⟨(R u106 Z2187 106),(R Z5859 u48 48),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3124,(R Z6647 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z726 15),(R Z4392 u90 90),(R Z7140 u108 108),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5483,Z7696,(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6090 u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3264,(R Z6741 u68 68),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R Z6852 u68 68),(R u65 Z32 65)⟩,⟨Z985,(R Z5059 u90 90),(R (R Z7260 u82 82) u108 108),Z985⟩,⟨(R (R (R Z1869 u68 68) u108 108) u116 116),Z5657,(R (R Z7809 u108 108) u116 116),(R (R (R Z1869 u68 68) u108 108) u116 116)⟩,⟨(R u113 Z2743 113),Z6280,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3730,Z6972,(R u79 Z344 79)⟩,⟨(R Z1282 u90 90),Z5209,Z7444,(R Z1282 u90 90)⟩,⟨(R u8 Z2034 8),Z5765,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2980,(R Z6559 u116 116),Z2980,Z2980⟩⟩,⟨⟨(R u15 Z619 15),Z3886,(R (R Z7050 u82 82) u116 116),(R u15 Z619 15)⟩,⟨(R u76 Z1439 76),(R Z5309 u48 48),Z7622,(R u76 Z1439 76)⟩,⟨(R Z2238 u108 108),(R (R Z5964 u68 68) u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3177,(R Z6676 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z749 79),Z4496,(R Z7166 u108 108),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5511 u90 90),(R Z7726 u108 108),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2516 49),Z6139,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3300 127),(R (R (R Z6759 u68 68) u82 82) u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3620,(R (R Z6871 u68 68) u116 116),(R (R Z87 u68 68) u82 82)⟩,⟨(R u86 Z1051 86),Z5101,(R Z7277 u82 82),(R u86 Z1051 86)⟩,⟨(R Z1919 u102 102),Z5696,Z7829,(R Z1919 u102 102)⟩,⟨(R u63 Z2823 63),Z6410,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u1 Z424 1),Z3767,(R Z6996 u108 108),(R u1 Z424 1)⟩,⟨Z1300,(R Z5227 u90 90),(R Z7483 u116 116),Z1300⟩,⟨(R (R Z2080 u72 72) u102 102),(R Z5793 u102 102),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u63 Z3023 63),(R Z6590 u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z669,Z4184,Z7100,Z669⟩,⟨Z1495,Z5437,(R Z7647 u108 108),Z1495⟩,⟨Z2329,(R Z6006 u68 68),Z2329,Z2329⟩,⟨Z3219,Z6700,Z3219,Z3219⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4543,(R Z7193 u82 82),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1771,(R Z5541 u90 90),(R Z7743 u108 108),Z1771⟩,⟨(R u113 Z2538 113),(R Z6170 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3352,(R Z6784 u68 68),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3666,Z6892,(R u1 Z200 1)⟩,⟨(R u24 Z1132 24),Z5143,(R Z7338 u108 108),(R u24 Z1132 24)⟩,⟨Z1937,(R Z5723 u102 102),(R Z7851 u118 118),Z1937⟩,⟨Z2871,Z6455,Z2871,Z2871⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z3827,(R Z7014 u118 118),(R (R Z482 u12 12) u42 42)⟩,⟨Z1366,Z5255,(R Z7583 u108 108),Z1366⟩,⟨Z2128,(R Z5824 u48 48),Z2128,Z2128⟩,⟨Z3083,Z6616,Z3083,Z3083⟩⟩,⟨⟨Z707,Z4326,Z7122,Z707⟩,⟨Z1529,Z5462,(R Z7673 u108 108),Z1529⟩,⟨(R (R Z2371 u42 42) u48 48),(R Z6028 u68 68),(R (R Z2371 u42 42) u48 48),(R (R Z2371 u42 42) u48 48)⟩,⟨(R u63 Z3247 63),(R Z6723 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z927,(R Z4604 u102 102),(R Z7223 u82 82),Z927⟩,⟨Z1808,(R (R Z5582 u48 48) u90 90),(R Z7764 u118 118),Z1808⟩,⟨(R u49 Z2595 49),(R Z6207 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3454,(R Z6817 u68 68),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3521,(R Z6839 u68 68),(R u65 Z20 65)⟩,⟨Z972,Z4692,(R Z7247 u82 82),Z972⟩,⟨Z1832,(R Z5622 u102 102),(R (R Z7794 u116 116) u118 118),Z1832⟩,⟨Z2670,Z6244,Z2670,Z2670⟩⟩,⟨⟨(R u86 Z281 86),Z3699,Z6925,(R u86 Z281 86)⟩,⟨(R u24 (R Z1204 u22 22) 24),Z5169,(R Z7392 u116 116),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2013,Z5750,Z2013,Z2013⟩,⟨(R u113 Z2940 113),Z6539,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3874,(R Z7036 u118 118),(R u79 Z555 79)⟩,⟨Z1405,(R Z5283 u102 102),Z7608,Z1405⟩,⟨Z2192,Z5866,Z2192,Z2192⟩,⟨(R u63 Z3128 63),(R Z6656 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4424,Z7144,(R u15 Z732 15)⟩,⟨Z1644,(R Z5495 u48 48),Z7705,Z1644⟩,⟨Z2494,(R Z6096 u118 118),Z2494,Z2494⟩,⟨(R u63 Z3269 63),(R (R Z6745 u68 68) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3585,(R Z6857 u68 68),(R u1 Z37 1)⟩,⟨(R u24 Z989 24),Z5063,(R Z7265 u82 82),(R u24 Z989 24)⟩,⟨Z1880,Z5662,(R Z7813 u118 118),Z1880⟩,⟨Z2755,(R Z6288 u118 118),Z2755,Z2755⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3737,Z6976,(R u24 (R u8 Z359 8) 24)⟩,⟨Z1287,(R Z5213 u102 102),(R Z7458 u116 116),Z1287⟩,⟨Z2042,Z5777,Z2042,Z2042⟩,⟨(R Z2990 u42 42),(R Z6564 u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z630 15),Z4140,(R Z7066 u118 118),(R u15 Z630 15)⟩,⟨Z1465,(R Z5418 u90 90),(R Z7627 u116 116),Z1465⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z5978 u68 68),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨Z3196,(R (R Z6683 u108 108) u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z753 79),Z4512,(R (R Z7170 u116 116) u118 118),(R u79 Z753 79)⟩,⟨Z1712,(R Z5522 u90 90),(R (R Z7730 u116 116) u118 118),Z1712⟩,⟨(R u49 Z2524 49),Z6148,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3319,(R (R Z6763 u68 68) u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3637,(R (R (R Z6876 u68 68) u108 108) u118 118),(R u1 Z92 1)⟩,⟨(R u86 Z1058 86),(R (R Z5106 u90 90) u102 102),(R (R (R Z7284 u82 82) u108 108) u116 116),(R u86 Z1058 86)⟩,⟨Z1925,Z5709,(R (R Z7834 u108 108) u116 116),Z1925⟩,⟨(R u127 Z2837 127),Z6423,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3774,Z7001,(R u65 Z440 65)⟩,⟨Z1304,(R Z5233 u90 90),(R Z7488 u118 118),Z1304⟩,⟨Z2096,(R Z5805 u102 102),Z2096,Z2096⟩,⟨(R u63 Z3037 63),(R Z6595 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z683,Z4208,(R Z7104 u116 116),Z683⟩,⟨Z1500,Z5442,Z7652,Z1500⟩,⟨Z2342,(R (R Z6011 u68 68) u108 108),Z2342,Z2342⟩,⟨(R Z3227 u118 118),(R Z6706 u116 116),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4560,(R (R Z7197 u82 82) u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1784,(R Z5550 u90 90),(R Z7749 u108 108),Z1784⟩,⟨(R u49 Z2543 49),(R Z6182 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3380,(R (R Z6790 u68 68) u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3672,Z6897,(R u1 Z213 1)⟩,⟨Z1168,Z5147,(R Z7350 u116 116),Z1168⟩,⟨Z1941,(R Z5728 u48 48),Z1941,Z1941⟩,⟨(R u24 Z2877 24),(R Z6476 u108 108),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u76 Z486 76),Z3841,(R Z7019 u116 116),(R u76 Z486 76)⟩,⟨Z1375,(R Z5259 u102 102),Z7588,Z1375⟩,⟨(R u106 Z2169 106),Z5829,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3088,(R Z6622 u118 118),Z3088,Z3088⟩⟩,⟨⟨Z712,(R Z4336 u102 102),(R Z7126 u118 118),Z712⟩,⟨(R u86 Z1541 86),Z5467,(R Z7681 u108 108),(R u86 Z1541 86)⟩,⟨(R u106 Z2380 106),Z6062,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3251 127),(R (R Z6728 u68 68) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z939,(R Z4612 u102 102),(R Z7227 u82 82),Z939⟩,⟨Z1815,(R Z5586 u90 90),(R Z7771 u108 108),Z1815⟩,⟨(R u49 Z2607 49),(R (R Z6214 u82 82) u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3460,(R Z6822 u68 68),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3546,(R Z6844 u68 68),(R u65 Z24 65)⟩,⟨(R u24 Z977 24),Z4708,(R Z7251 u82 82),(R u24 Z977 24)⟩,⟨Z1836,(R Z5639 u48 48),Z7799,Z1836⟩,⟨Z2700,Z6255,Z2700,Z2700⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z3706,Z6962,(R u15 (R u8 Z308 8) 15)⟩,⟨Z1242,Z5180,(R Z7396 u116 116),Z1242⟩,⟨Z2022,(R Z5755 u102 102),Z2022,Z2022⟩,⟨(R u113 Z2952 113),Z6548,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z603 76),Z3878,(R Z7041 u82 82),(R u76 Z603 76)⟩,⟨(R Z1415 u12 12),Z5289,Z7612,(R Z1415 u12 12)⟩,⟨Z2212,Z5915,Z2212,Z2212⟩,⟨(R u127 Z3153 127),(R Z6663 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4452,(R Z7150 u118 118),(R u15 Z741 15)⟩,⟨Z1655,Z5500,(R Z7710 u118 118),Z1655⟩,⟨(R Z2503 u108 108),(R Z6104 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3292 127),(R (R Z6749 u68 68) u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3595,(R (R Z6861 u68 68) u118 118),(R u1 Z41 1)⟩,⟨(R (R (R Z1020 u68 68) u82 82) u116 116),Z5071,(R (R Z7269 u82 82) u116 116),(R (R (R Z1020 u68 68) u82 82) u116 116)⟩,⟨Z1894,Z5670,(R Z7818 u108 108),Z1894⟩,⟨(R Z2775 u22 22),Z6311,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u24 (R u8 Z370 8) 24),Z3742,(R Z6987 u108 108),(R u24 (R u8 Z370 8) 24)⟩,⟨Z1292,Z5219,Z7467,Z1292⟩,⟨(R Z2051 u48 48),(R Z5783 u48 48),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u106 Z2997 106),Z6572,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4156 u102 102),Z7075,(R u79 Z646 79)⟩,⟨Z1471,(R Z5423 u90 90),(R Z7631 u116 116),Z1471⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z5992 u68 68),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3201,(R Z6688 u108 108),Z3201,Z3201⟩⟩,⟨⟨Z758,Z4524,(R Z7177 u82 82),Z758⟩,⟨(R Z1736 u42 42),(R Z5532 u90 90),Z7734,(R Z1736 u42 42)⟩,⟨(R u113 Z2528 113),Z6155,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3324,(R Z6769 u68 68),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3644,(R Z6880 u68 68),(R u65 Z127 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5114 u90 90),(R (R Z7288 u82 82) u118 118),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z1929,Z5714,(R (R Z7843 u108 108) u116 116),Z1929⟩,⟨(R u127 Z2847 127),Z6436,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3799,(R Z7006 u116 116),(R u65 Z449 65)⟩,⟨Z1308,(R Z5238 u102 102),Z7570,Z1308⟩,⟨(R Z2108 u42 42),(R Z5809 u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3051 127),Z6600,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z692,(R Z4238 u48 48),(R Z7113 u108 108),Z692⟩,⟨Z1506,Z5451,(R Z7662 u108 108),Z1506⟩,⟨Z2347,(R Z6016 u68 68),Z2347,Z2347⟩,⟨(R u63 Z3233 63),(R Z6711 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4580,(R Z7215 u82 82),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1788,(R (R Z5558 u90 90) u102 102),(R Z7756 u116 116),Z1788⟩,⟨(R u49 Z2547 49),(R Z6195 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3397,(R Z6809 u68 68),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3682,(R Z6904 u82 82),(R u65 Z227 65)⟩,⟨(R Z1179 u88 88),Z5152,Z7358,(R Z1179 u88 88)⟩,⟨Z1948,Z5738,Z1948,Z1948⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z6495,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z3848,(R Z7024 u116 116),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1388,(R Z5264 u48 48),(R Z7594 u116 116),Z1388⟩,⟨(R u106 Z2179 106),(R Z5834 u48 48),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3101,Z6628,Z3101,Z3101⟩⟩,⟨⟨Z716,Z4360,Z7130,Z716⟩,⟨Z1553,Z5471,Z7688,Z1553⟩,⟨(R u106 Z2387 106),Z6068,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3255 127),(R Z6732 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z950,Z4628,(R (R Z7235 u82 82) u116 116),Z950⟩,⟨Z1820,(R Z5599 u102 102),(R Z7777 u108 108),Z1820⟩,⟨(R u113 Z2633 113),(R Z6219 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3488,(R (R Z6827 u68 68) u118 118),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3496,(R Z6832 u68 68),(R u1 Z6 1)⟩,⟨Z964,Z4648,(R Z7240 u82 82),Z964⟩,⟨Z1825,Z5605,(R Z7784 u116 116),Z1825⟩,⟨Z2655,(R (R Z6226 u82 82) u118 118),Z2655,Z2655⟩⟩,⟨⟨(R u65 Z239 65),Z3689,(R Z6910 u82 82),(R u65 Z239 65)⟩,⟨(R u24 Z1189 24),(R Z5159 u102 102),(R Z7374 u116 116),(R u24 Z1189 24)⟩,⟨Z2001,(R Z5743 u48 48),Z2001,Z2001⟩,⟨Z2912,Z6519,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z531 15),Z3861,(R (R Z7029 u108 108) u118 118),(R u15 Z531 15)⟩,⟨Z1394,(R Z5273 u48 48),(R Z7600 u108 108),Z1394⟩,⟨(R (R u106 Z2184 106) u108 108),Z5856,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6640,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z721,(R Z4376 u90 90),(R Z7135 u118 118),Z721⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5479 u102 102),Z7693,(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6083 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3261 127),(R Z6738 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3566,(R Z6849 u68 68),(R u65 Z29 65)⟩,⟨(R u24 Z982 24),Z4721,(R Z7256 u82 82),(R u24 Z982 24)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5653,(R Z7806 u118 118),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u49 Z2719 49),(R Z6274 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3726,(R Z6968 u116 116),(R u79 Z340 79)⟩,⟨Z1260,(R Z5189 u48 48),Z7425,Z1260⟩,⟨Z2029,Z5762,Z2029,Z2029⟩,⟨Z2961,Z6556,Z2961,Z2961⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z3883,(R Z7046 u82 82),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨(R u76 Z1430 76),Z5306,(R Z7618 u108 108),(R u76 Z1430 76)⟩,⟨Z2235,(R Z5960 u68 68),Z2235,Z2235⟩,⟨(R u127 Z3165 127),Z6671,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4476,(R Z7163 u108 108),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5507,Z7717,(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2511 49),Z6131,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3297 127),(R (R Z6755 u68 68) u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,(R (R Z6867 u68 68) u118 118),(R u65 Z66 65)⟩,⟨(R Z1045 u22 22),(R Z5098 u48 48),(R Z7274 u82 82),(R Z1045 u22 22)⟩,⟨Z1913,(R Z5683 u48 48),(R Z7826 u108 108),Z1913⟩,⟨Z2806,(R Z6330 u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z411 1),Z3756,Z6993,(R u1 Z411 1)⟩,⟨Z1297,(R Z5224 u90 90),(R Z7479 u108 108),Z1297⟩,⟨(R Z2077 u102 102),(R Z5790 u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R Z3013 u90 90),(R Z6584 u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4175 u48 48),Z7097,(R u79 Z658 79)⟩,⟨Z1490,(R Z5430 u90 90),Z7644,Z1490⟩,⟨Z2319,(R Z5999 u68 68),Z2319,Z2319⟩,⟨Z3213,(R Z6695 u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z787 79),(R Z4539 u48 48),(R (R Z7185 u82 82) u116 116),(R u79 Z787 79)⟩,⟨(R Z1761 u102 102),(R (R Z5538 u48 48) u90 90),Z7740,(R Z1761 u102 102)⟩,⟨(R u113 Z2533 113),(R Z6163 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3342,(R Z6778 u68 68),Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3661,Z6888,(R u8 Z160 8)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z5138,Z7320,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z1934,(R Z5720 u102 102),(R (R Z7848 u108 108) u118 118),Z1934⟩,⟨Z2859,Z6446,Z2859,Z2859⟩⟩,⟨⟨Z465,Z3814,(R Z7011 u108 108),Z465⟩,⟨Z1355,Z5248,Z7577,Z1355⟩,⟨(R u106 Z2115 106),(R Z5815 u102 102),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3068,(R Z6611 u108 108),Z3068,Z3068⟩⟩,⟨⟨Z703,(R Z4314 u90 90),Z7119,Z703⟩,⟨Z1516,Z5459,(R Z7670 u116 116),Z1516⟩,⟨Z2368,(R (R Z6023 u68 68) u118 118),Z2368,Z2368⟩,⟨(R u63 Z3239 63),(R Z6720 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z889 u22 22),(R Z4598 u102 102),(R Z7220 u82 82),(R Z889 u22 22)⟩,⟨Z1798,(R (R Z5577 u48 48) u90 90),(R (R Z7761 u108 108) u118 118),Z1798⟩,⟨(R u113 Z2575 113),(R Z6202 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3420,(R Z6814 u68 68),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3505,(R (R Z6836 u68 68) u116 116),(R u1 Z15 1)⟩,⟨Z969,Z4682,(R Z7244 u82 82),Z969⟩,⟨Z1829,Z5614,(R Z7790 u108 108),Z1829⟩,⟨Z2667,(R Z6231 u82 82),Z2667,Z2667⟩⟩,⟨⟨Z256,Z3694,(R (R Z6914 u82 82) u116 116),Z256⟩,⟨(R u24 (R u8 Z1199 8) 24),Z5166,(R Z7388 u108 108),(R u24 (R u8 Z1199 8) 24)⟩,⟨Z2007,(R Z5747 u48 48),Z2007,Z2007⟩,⟨(R u49 Z2921 49),Z6535,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3866,Z7033,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1399,(R Z5279 u102 102),Z7605,Z1399⟩,⟨(R (R u106 Z2188 106) u108 108),(R Z5863 u48 48),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u63 Z3125 63),(R Z6648 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4400 u90 90),Z7141,(R u15 Z727 15)⟩,⟨Z1606,(R Z5484 u48 48),(R Z7700 u108 108),Z1606⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6091 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3265 63),(R Z6742 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3577,(R (R Z6853 u68 68) u116 116),(R u65 Z34 65)⟩,⟨Z986,Z5060,(R (R Z7262 u82 82) u116 116),Z986⟩,⟨(R (R (R Z1870 u68 68) u108 108) u116 116),(R Z5659 u48 48),(R (R Z7810 u108 108) u118 118),(R (R (R Z1870 u68 68) u108 108) u116 116)⟩,⟨(R u113 Z2744 113),(R Z6282 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3732,Z6973,(R u79 Z346 79)⟩,⟨(R Z1283 u90 90),Z5210,(R Z7448 u108 108),(R Z1283 u90 90)⟩,⟨Z2036,Z5774,Z2036,Z2036⟩,⟨(R Z2986 u42 42),(R Z6560 u116 116),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z620 15),Z4124,(R (R Z7051 u82 82) u118 118),(R u15 Z620 15)⟩,⟨(R u76 Z1440 76),Z5310,(R Z7623 u108 108),(R u76 Z1440 76)⟩,⟨(R Z2240 u108 108),(R Z5966 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3182,(R (R Z6678 u108 108) u116 116),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z750 79),(R Z4500 u48 48),(R Z7167 u116 116),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5518 u90 90),(R Z7727 u116 116),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2518 49),Z6140,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3316,(R (R Z6760 u68 68) u82 82),Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z88,Z3632,(R Z6873 u68 68),Z88⟩,⟨(R u86 Z1052 86),(R Z5103 u90 90),(R (R Z7280 u82 82) u116 116),(R u86 Z1052 86)⟩,⟨(R Z1920 u102 102),Z5699,(R (R Z7830 u116 116) u118 118),(R Z1920 u102 102)⟩,⟨(R u63 Z2824 63),Z6411,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3769,Z6997,(R u1 Z426 1)⟩,⟨Z1301,(R Z5230 u90 90),(R Z7484 u118 118),Z1301⟩,⟨(R Z2081 u72 72),(R Z5802 u102 102),(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u63 Z3024 63),(R Z6591 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z671,Z4188,Z7101,Z671⟩,⟨Z1496,(R Z5439 u48 48),Z7648,Z1496⟩,⟨Z2330,(R Z6007 u68 68),Z2330,Z2330⟩,⟨Z3222,(R (R Z6702 u116 116) u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z794 79),Z4544,(R Z7194 u82 82),(R u79 Z794 79)⟩,⟨Z1773,(R (R Z5547 u48 48) u90 90),Z7744,Z1773⟩,⟨(R u113 Z2540 113),(R Z6172 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3357,(R Z6785 u68 68),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3668,Z6893,(R u1 Z201 1)⟩,⟨(R u24 Z1136 24),(R Z5144 u48 48),(R Z7340 u116 116),(R u24 Z1136 24)⟩,⟨Z1938,(R Z5724 u102 102),(R (R Z7852 u116 116) u118 118),Z1938⟩,⟨(R u24 Z2872 24),Z6468,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z3829,Z7016,(R (R Z483 u12 12) u42 42)⟩,⟨Z1369,Z5256,(R Z7585 u116 116),Z1369⟩,⟨Z2135,Z5825,Z2135,Z2135⟩,⟨Z3085,(R Z6618 u116 116),Z3085,Z3085⟩⟩,⟨⟨Z708,Z4328,(R Z7123 u108 108),Z708⟩,⟨(R u86 Z1534 86),Z5463,(R Z7678 u108 108),(R u86 Z1534 86)⟩,⟨(R u106 Z2375 106),Z6031,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3248 127),(R Z6724 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z934,(R (R Z4606 u48 48) u102 102),(R (R Z7224 u82 82) u116 116),Z934⟩,⟨Z1812,(R (R Z5583 u48 48) u90 90),(R (R Z7766 u116 116) u118 118),Z1812⟩,⟨(R u49 Z2596 49),(R Z6210 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3455,(R Z6818 u68 68),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R Z6840 u68 68),(R u65 Z21 65)⟩,⟨Z973,(R Z4694 u48 48),(R Z7248 u82 82),Z973⟩,⟨Z1833,(R Z5624 u102 102),(R Z7795 u116 116),Z1833⟩,⟨Z2671,Z6246,Z2671,Z2671⟩⟩,⟨⟨(R u86 Z290 86),Z3701,Z6959,(R u86 Z290 86)⟩,⟨Z1235,Z5171,(R Z7393 u118 118),Z1235⟩,⟨Z2015,Z5751,Z2015,Z2015⟩,⟨(R u113 Z2943 113),Z6540,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3875,(R Z7037 u82 82),(R u79 Z556 79)⟩,⟨Z1407,(R Z5284 u102 102),(R Z7609 u116 116),Z1407⟩,⟨Z2193,(R Z5869 u48 48),Z2193,Z2193⟩,⟨(R u63 Z3140 63),Z6659,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4428,Z7146,(R u15 Z734 15)⟩,⟨Z1645,Z5496,(R Z7707 u108 108),Z1645⟩,⟨Z2495,Z6100,Z2495,Z2495⟩,⟨(R u63 Z3271 63),(R (R Z6746 u68 68) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,(R (R Z6858 u68 68) u108 108),(R u1 Z38 1)⟩,⟨Z990,Z5068,(R Z7266 u82 82),Z990⟩,⟨Z1885,(R Z5663 u102 102),(R (R Z7815 u116 116) u118 118),Z1885⟩,⟨Z2761,Z6290,Z2761,Z2761⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3738,(R Z6977 u108 108),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1289,Z5214,Z7460,Z1289⟩,⟨(R u8 Z2043 8),(R Z5779 u48 48),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R Z2991 u42 42),Z6566,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z632 15),Z4147,Z7067,(R u15 Z632 15)⟩,⟨Z1468,(R Z5420 u90 90),(R Z7628 u118 118),Z1468⟩,⟨(R (R (R Z2264 u12 12) u42 42) u48 48),(R Z5980 u68 68),(R (R (R Z2264 u12 12) u42 42) u48 48),(R (R (R Z2264 u12 12) u42 42) u48 48)⟩,⟨Z3197,(R (R Z6684 u108 108) u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z754 79),Z4515,(R Z7171 u116 116),(R u79 Z754 79)⟩,⟨(R Z1733 u42 42),(R Z5529 u90 90),(R Z7731 u116 116),(R Z1733 u42 42)⟩,⟨(R u113 Z2525 113),(R Z6151 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3320,(R Z6766 u68 68),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,(R (R Z6877 u68 68) u108 108),(R u1 Z104 1)⟩,⟨Z1063,(R (R Z5111 u48 48) u90 90),(R (R (R Z7285 u82 82) u108 108) u118 118),Z1063⟩,⟨Z1926,Z5711,(R Z7837 u116 116),Z1926⟩,⟨(R u127 Z2840 127),(R Z6430 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3793,Z7002,(R u65 Z441 65)⟩,⟨Z1305,(R Z5234 u90 90),Z7567,Z1305⟩,⟨(R Z2104 u42 42),(R Z5806 u102 102),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3045 127),(R Z6596 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z688,Z4212,(R Z7105 u118 118),Z688⟩,⟨Z1501,Z5443,(R Z7655 u108 108),Z1501⟩,⟨Z2343,(R (R Z6012 u68 68) u108 108),Z2343,Z2343⟩,⟨(R Z3228 u118 118),(R Z6707 u116 116),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4572,(R Z7198 u82 82),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1785,(R (R (R Z5555 u48 48) u90 90) u102 102),Z7750,Z1785⟩,⟨(R u49 Z2544 49),(R Z6184 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3392,(R (R Z6791 u68 68) u118 118),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3675,(R Z6898 u116 116),(R u65 Z221 65)⟩,⟨Z1171,(R Z5148 u102 102),Z7352,Z1171⟩,⟨Z1942,Z5729,Z1942,Z1942⟩,⟨(R u24 Z2878 24),(R Z6483 u116 116),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z3842,(R Z7020 u118 118),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1376,Z5260,Z7590,Z1376⟩,⟨(R u106 Z2170 106),Z5831,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3091,(R Z6623 u118 118),Z3091,Z3091⟩⟩,⟨⟨Z713,Z4348,Z7127,Z713⟩,⟨Z1542,Z5468,(R Z7682 u116 116),Z1542⟩,⟨(R u106 Z2381 106),Z6063,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3252 127),(R (R Z6729 u68 68) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z940,(R Z4616 u102 102),(R Z7231 u82 82),Z940⟩,⟨Z1817,Z5587,(R Z7773 u116 116),Z1817⟩,⟨(R u49 Z2609 49),(R (R Z6215 u82 82) u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3462,(R (R Z6824 u68 68) u108 108),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3547,(R (R Z6845 u68 68) u116 116),(R u65 Z25 65)⟩,⟨Z978,(R Z4710 u48 48),(R (R Z7252 u82 82) u108 108),Z978⟩,⟨Z1837,Z5641,(R Z7800 u116 116),Z1837⟩,⟨(R u49 Z2701 49),Z6256,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z3719,Z6964,(R u15 (R u8 Z309 8) 15)⟩,⟨Z1248,Z5182,(R Z7397 u118 118),Z1248⟩,⟨Z2024,(R Z5756 u102 102),Z2024,Z2024⟩,⟨(R u113 Z2953 113),(R Z6551 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z3879,(R Z7042 u82 82),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1425,(R Z5299 u48 48),(R Z7613 u108 108),Z1425⟩,⟨Z2214,(R Z5947 u118 118),Z2214,Z2214⟩,⟨(R u127 Z3154 127),(R Z6664 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4456 u48 48),Z7151,(R u79 Z742 79)⟩,⟨(R Z1656 u88 88),(R Z5503 u48 48),Z7711,(R Z1656 u88 88)⟩,⟨Z2504,Z6106,Z2504,Z2504⟩,⟨(R u127 Z3293 127),(R (R Z6751 u68 68) u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,(R Z6862 u68 68),(R u1 Z42 1)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z5072,(R (R Z7270 u82 82) u118 118),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z1896,Z5671,(R Z7820 u116 116),Z1896⟩,⟨(R Z2776 u22 22),Z6314,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z3745,(R Z6989 u116 116),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1293,Z5220,(R Z7471 u116 116),Z1293⟩,⟨Z2061,(R Z5784 u48 48),Z2061,Z2061⟩,⟨Z3002,Z6578,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z647 79),Z4160,Z7076,(R u79 Z647 79)⟩,⟨Z1478,(R Z5425 u90 90),(R Z7632 u118 118),Z1478⟩,⟨Z2295,(R Z5994 u68 68),Z2295,Z2295⟩,⟨Z3202,(R Z6689 u116 116),Z3202,Z3202⟩⟩,⟨⟨(R u15 (R u8 Z760 8) 15),Z4532,(R Z7178 u82 82),(R u15 (R u8 Z760 8) 15)⟩,⟨(R Z1737 u42 42),(R (R Z5533 u90 90) u102 102),(R Z7736 u108 108),(R Z1737 u42 42)⟩,⟨(R u113 Z2529 113),Z6156,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3325,(R Z6773 u68 68),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3647,(R (R (R Z6881 u68 68) u116 116) u118 118),(R u65 Z128 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z5127,(R Z7289 u82 82),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z1930,Z5715,(R (R Z7844 u108 108) u118 118),Z1930⟩,⟨(R u127 Z2849 127),(R Z6438 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3800,(R Z7007 u118 118),(R u65 Z450 65)⟩,⟨Z1309,(R Z5243 u48 48),Z7571,Z1309⟩,⟨Z2109,(R (R Z5811 u48 48) u102 102),Z2109,Z2109⟩,⟨(R u127 Z3056 127),Z6603,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z694,(R Z4240 u48 48),(R Z7115 u116 116),Z694⟩,⟨Z1507,Z5454,(R Z7664 u116 116),Z1507⟩,⟨Z2348,(R (R Z6018 u68 68) u116 116),Z2348,Z2348⟩,⟨(R u63 Z3234 63),(R Z6713 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z885 u22 22),Z4581,(R Z7216 u82 82),(R Z885 u22 22)⟩,⟨Z1789,(R Z5563 u90 90),(R Z7757 u118 118),Z1789⟩,⟨(R u49 Z2548 49),(R Z6196 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3412,(R Z6810 u68 68),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3683,(R Z6906 u82 82),(R u65 Z232 65)⟩,⟨(R Z1180 u88 88),(R Z5153 u48 48),(R Z7359 u116 116),(R Z1180 u88 88)⟩,⟨Z1950,(R Z5739 u48 48),Z1950,Z1950⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z6504,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z512,Z3854,(R Z7025 u118 118),Z512⟩,⟨Z1389,Z5265,(R Z7595 u118 118),Z1389⟩,⟨(R u106 Z2180 106),Z5835,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3110,Z6631,Z3110,Z3110⟩⟩,⟨⟨Z717,Z4362,Z7131,Z717⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5472,Z7689,(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2390,Z6071,Z2390,Z2390⟩,⟨(R u127 Z3257 127),(R Z6733 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z951,Z4630,(R (R Z7236 u82 82) u118 118),Z951⟩,⟨Z1821,Z5600,Z7778,Z1821⟩,⟨(R u113 Z2634 113),(R Z6220 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3489,(R Z6828 u68 68),Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33802 ok33802)
