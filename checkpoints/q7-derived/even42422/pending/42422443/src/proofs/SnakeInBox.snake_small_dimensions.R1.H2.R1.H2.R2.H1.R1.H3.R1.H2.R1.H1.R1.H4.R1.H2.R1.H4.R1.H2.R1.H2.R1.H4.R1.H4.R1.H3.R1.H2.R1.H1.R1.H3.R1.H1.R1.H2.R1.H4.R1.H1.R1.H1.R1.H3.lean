import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s26217 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342697) (lf 891813886658396216) (lf 57349)) (node (lf 30239724199943) (lf 7822176177757792567324) (lf 30239724199943) (lf 30239724199943)) (node (lf 5436432397) (lf 120959097602056) (lf 5436432397) (lf 5436432397)) (node (lf 7584161873) (lf 666609712007053320) (lf 7584161873) (lf 7584161873))) (node (node (lf 11476770955) (lf 89620667564060) (lf 9003056064037875679324) (lf 11476770955)) (node (lf 8633913991695749628042) (lf 138549740404776) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045651) (lf 909808494965243924) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641238713) (lf 1044942872669356040) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14161436819) (lf 138549404860528) (lf 14161436819) (lf 14161436819)) (node (lf 1089973376620322978) (lf 116560447045686) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133398294557) (lf 860290894329774122) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056889) (lf 8560172032700990390284) (lf 1056889) (lf 1056889))) (node (node (lf 121508719730829) (lf 1008885487811231760) (lf 121508719730829) (lf 121508719730829)) (node (lf 1135011022429847708) (lf 9298113889528636407886) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7047258149) (lf 909834889686761540) (lf 7047258149) (lf 7047258149)) (node (lf 3277113) (lf 7231889378995314442276) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335443) (lf 3375485) (lf 9002893916859104002108) (lf 1335443)) (node (lf 8486322024707295297670) (lf 102265050841116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532684431) (lf 860285394758287372) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224480056519836713138) (lf 882786895388639240) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95118293049483) (lf 13087752250) (lf 95118293049483) (lf 95118293049483)) (node (lf 12684992683) (lf 981877085260431400) (lf 12684992683) (lf 12684992683)) (node (lf 14832804037) (lf 860278799299035172) (lf 14832804037) (lf 14832804037)) (node (lf 16846250203) (lf 6051198665889813790732) (lf 16846250203) (lf 16846250203))) (node (node (lf 116558702747780) (lf 7822122127965194256400) (lf 116558702747780) (lf 116558702747780)) (node (lf 9076653868811560468630) (lf 917576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733455517) (lf 860290894866645042) (lf 121510733455517) (lf 121510733455517)) (node (lf 3211529) (lf 6789140490831622602772) (lf 3211529) (lf 3211529))) (node (node (lf 1564833) (lf 9150566924451595370512) (lf 1564833) (lf 1564833)) (node (lf 1728707) (lf 1008922872280514644) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 1099000917779185732) (lf 16040911015) (lf 16040911015)) (node (lf 3293509) (lf 8560136017098110894116) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221601413) (lf 9663963152) (lf 8560199085085080240196) (lf 13221601413)) (node (lf 57727112224777) (lf 1116978477548503068) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583965257) (lf 122604942393356) (lf 7583965257) (lf 7583965257)) (node (lf 1135043461982863572) (lf 1044925280483049480) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 9731956871) (lf 1116999922186387510) (lf 9731956871) (lf 9731956871)) (node (lf 1071961176664260774) (lf 136350985551916) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16577650887) (lf 90166329475108) (lf 16577650887) (lf 16577650887)) (node (lf 16980549853) (lf 8560027917512914272268) (lf 16980549853) (lf 16980549853))) (node (node (lf 3959660571) (lf 94567664025616) (lf 3959660571) (lf 3959660571)) (node (lf 16644513960) (lf 138555109113976) (lf 16644513960) (lf 16644513960)) (node (lf 1827035) (lf 882810542673657912) (lf 1827035) (lf 1827035)) (node (lf 3391773) (lf 7231970434992514236436) (lf 3391773) (lf 3391773))) (node (node (lf 2214797329) (lf 11543085080) (lf 2214797329) (lf 2214797329)) (node (lf 118211393151111) (lf 115461539487826) (lf 118211393151111) (lf 118211393151111)) (node (lf 136355080093864) (lf 111057050402890) (lf 136355080093864) (lf 136355080093864)) (node (lf 3195219) (lf 828753596270444582) (lf 3195219) (lf 3195219)))) (node (node (node (lf 891803995751956615) (lf 107214597963800) (lf 9003002008747719229510) (lf 891803995751956615)) (node (lf 32438747504683) (lf 95668786282536) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410953392339) (lf 860278798225293332) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577781943) (lf 990889780730806280) (lf 16577781943) (lf 16577781943))) (node (node (lf 10738606222) (lf 1008919577168183374) (lf 10738606222) (lf 10738606222)) (node (lf 925737) (lf 102266258800686) (lf 925737) (lf 925737)) (node (lf 104576584825608357357961242) (lf 1004403883113906214) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056431) (lf 7305739392490930634764) (lf 2056431) (lf 2056431))) (node (node (lf 51129237069845) (lf 100065222246416) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094124077) (lf 116555749425224) (lf 4094124077) (lf 4094124077)) (node (lf 876647) (lf 1004410481660166204) (lf 876647) (lf 876647)) (node (lf 3227943) (lf 990873288056635412) (lf 3227943) (lf 3227943))) (node (node (lf 1400995) (lf 7516782616) (lf 1400995) (lf 1400995)) (node (lf 57729796874249) (lf 122607894986760) (lf 57729796874249) (lf 57729796874249)) (node (lf 2064618) (lf 127558314950736) (lf 2064618) (lf 2064618)) (node (lf 3318163) (lf 990885382684540970) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178869) (lf 909828285167910968) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 756690506821730332) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6241787973) (lf 134153237331976) (lf 6241787973) (lf 6241787973)) (node (lf 7852679219) (lf 846753699786227720) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476885643) (lf 13087604776) (lf 11476885643) (lf 11476885643)) (node (lf 3020251149) (lf 954855485617012776) (lf 3020251149) (lf 3020251149)) (node (lf 64327135158293) (lf 122605479264276) (lf 64327135158293) (lf 64327135158293)) (node (lf 17249018041) (lf 945864778902454280) (lf 17249018041) (lf 17249018041))) (node (node (lf 83418980732527781374738436) (lf 9663873040) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1499191) (lf 136351656640566) (lf 1499191) (lf 1499191)) (node (lf 6510321749) (lf 891817740988891178) (lf 6510321749) (lf 6510321749)) (node (lf 17249050873) (lf 8117477196528920117260) (lf 17249050873) (lf 17249050873))) (node (node (lf 8117414157133615939724) (lf 7896134284241535614992) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564847) (lf 9150548944137946316878) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 122608700489796) (lf 1892455) (lf 1892455)) (node (lf 3277117) (lf 801730898994544676) (lf 3277117) (lf 3277117)))) (node (node (node (lf 872488965) (lf 3506557) (lf 990895278289190972) (lf 872488965)) (node (lf 22542605918217) (lf 123155772080156) (lf 22542605918217) (lf 22542605918217)) (node (lf 1071978770998018190) (lf 860290892316508172) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727597867109) (lf 990873288056143880) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 95118293049477) (lf 14362894422) (lf 95118293049477) (lf 95118293049477)) (node (lf 11611185293) (lf 1116985074618597416) (lf 11611185293) (lf 11611185293)) (node (lf 14295802005) (lf 1004400584444756004) (lf 14295802005) (lf 14295802005)) (node (lf 70926889558077) (lf 7748299120674179547148) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 5838921751) (lf 9150287701274697891856) (lf 5838921751) (lf 5838921751)) (node (lf 8120639543) (lf 13825343566) (lf 8120639543) (lf 8120639543)) (node (lf 139103322218653) (lf 891817741525762098) (lf 139103322218653) (lf 139103322218653)) (node (lf 3195149) (lf 9002749779680795328532) (lf 3195149) (lf 3195149))) (node (node (lf 1564827) (lf 756690501989793816) (lf 1564827) (lf 1564827)) (node (lf 14228693186) (lf 9150566962934502342742) (lf 14228693186) (lf 14228693186)) (node (lf 1908841) (lf 108864469598278) (lf 1908841) (lf 1908841)) (node (lf 3342663) (lf 891802891542118436) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 107212047974416) (lf 8117513256112264724548) (lf 1105927)) (node (lf 57728185999369) (lf 8043708243428550230044) (lf 57728185999369) (lf 57728185999369)) (node (lf 7583965201) (lf 990896930777956364) (lf 7583965201) (lf 7583965201)) (node (lf 138555110105300) (lf 846767993437601800) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 11745222791) (lf 102265521045562) (lf 11745222791) (lf 11745222791)) (node (lf 385069) (lf 837764093523214380) (lf 385069) (lf 385069)) (node (lf 16711868629) (lf 1004418176631062564) (lf 16711868629) (lf 16711868629)) (node (lf 9445872513900345000124) (lf 747674509326467084) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10537361547) (lf 7600833256674315042832) (lf 10537361547) (lf 10537361547)) (node (lf 11584825526706189451290) (lf 963872580610621498) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12987084341976450695248) (lf 1004411580903374904) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3359007) (lf 9002857866071852417044) (lf 3359007) (lf 3359007))) (node (node (lf 6509830161) (lf 589848) (lf 6509830161) (lf 6509830161)) (node (lf 1035941177349128326) (lf 76972189384712) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925227) (lf 990902975072010314) (lf 1925227) (lf 1925227)) (node (lf 3342675) (lf 1044926379995037734) (lf 3342675) (lf 3342675)))) (node (node (node (lf 79790579942186610048679940) (lf 117658683621400) (lf 1098989367538090058) (lf 79790579942186610048679940)) (node (lf 90068884532267570048622626) (lf 783718701655769128) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 133604958691475) (lf 860285395295158292) (lf 133604958691475) (lf 133604958691475)) (node (lf 70926621122665) (lf 101160438923272) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1812111379) (lf 1117005970372755534) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 11677859886) (lf 1466419) (lf 1466419)) (node (lf 138003542139083) (lf 1004410480183771174) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023647) (lf 8117396131735627300876) (lf 2023647) (lf 2023647))) (node (node (lf 33537050976269) (lf 116557896908816) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094009373) (lf 1117010363385823304) (lf 4094009373) (lf 4094009373)) (node (lf 1925351) (lf 1004413780195098684) (lf 1925351) (lf 1925351)) (node (lf 3244331) (lf 8560235087493820203028) (lf 3244331) (lf 3244331))) (node (node (lf 10773348923201055662114) (lf 963883575726948376) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 7181393995) (lf 122608700391432) (lf 7181393995) (lf 7181393995)) (node (lf 2064556) (lf 990907373118521426) (lf 2064556) (lf 2064556)) (node (lf 3473761) (lf 7305757431078695960632) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1098979471933440056) (lf 1335429)) (node (lf 127005338443943) (lf 774704902646890524) (lf 127005338443943) (lf 127005338443943)) (node (lf 1695823) (lf 666609717040283660) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 945832893064773640) (lf 16846332147) (lf 16846332147))) (node (node (lf 24740957888523) (lf 13087653934) (lf 24740957888523) (lf 24740957888523)) (node (lf 4094009381) (lf 1134999473396187176) (lf 4094009381) (lf 4094009381)) (node (lf 64327135043605) (lf 990896931314827284) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615675) (lf 111056043720712) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182981046451145187332) (lf 963849490866044944) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11437512781245968695334) (lf 123157785346106) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 8389369941) (lf 93464864358442) (lf 8389369941) (lf 8389369941)) (node (lf 3162371) (lf 1044912086343876620) (lf 3162371) (lf 3162371))) (node (node (lf 778273) (lf 954842293356625936) (lf 778273) (lf 778273)) (node (lf 1597507) (lf 9298140911126400680014) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 990899682979577924) (lf 7047274535) (lf 7047274535)) (node (lf 3440961) (lf 828752496758816804) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409392645) (lf 3408255) (lf 8560280145480326545468) (lf 1409392645)) (node (lf 31338833174537) (lf 837755297430192156) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436465169) (lf 1004410478438940684) (lf 5436465169) (lf 5436465169)) (node (lf 13724936103172250681428) (lf 765702099425329160) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 774704907278172292) (lf 1597552) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3154468903) (lf 7822203208151649861676) (lf 3154468903) (lf 3154468903)) (node (lf 134704470204565) (lf 882795693293994020) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980599029) (lf 6125057699778824273932) (lf 16980599029) (lf 16980599029))) (node (node (lf 14429642887) (lf 6862945479326081286160) (lf 14429642887) (lf 14429642887)) (node (lf 8120639513) (lf 138552693194836) (lf 8120639513) (lf 8120639513)) (node (lf 1135030266232520860) (lf 105015306485810) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3277077) (lf 7231952420594004721684) (lf 3277077) (lf 3277077))) (node (node (lf 1826967) (lf 11274616856) (lf 1826967) (lf 1826967)) (node (lf 1630279) (lf 1008926170815397978) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 990900782491205702) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342667) (lf 990882084149657636) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2617368583) (lf 981891930814890000) (lf 9003002007648207601732) (lf 2617368583)) (node (lf 128105521160357) (lf 963856089681149980) (lf 128105521160357) (lf 128105521160357)) (node (lf 101553901350691461298454544) (lf 1044912086343999500) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986667575) (lf 828755793682972680) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140957193) (lf 119859854393416) (lf 1140957193) (lf 1140957193)) (node (lf 385041) (lf 94565516771372) (lf 385041) (lf 385041)) (node (lf 15034138836) (lf 1044940127917113380) (lf 15034138836) (lf 15034138836)) (node (lf 974943) (lf 7231889365801174908940) (lf 974943) (lf 974943))) (node (node (lf 14698111123) (lf 9150359758868735950864) (lf 14698111123) (lf 14698111123)) (node (lf 103916399648923) (lf 954876376337989704) (lf 103916399648923) (lf 103916399648923)) (node (lf 12987084341976450596896) (lf 945860937456959544) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3178789) (lf 8560172037099036901396) (lf 3178789) (lf 3178789))) (node (node (lf 15100813457) (lf 917528) (lf 15100813457) (lf 15100813457)) (node (lf 57729259987013) (lf 122605478772744) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925323) (lf 1098989372571549770) (lf 1925323) (lf 1925323)) (node (lf 3490135) (lf 7453331375972059414570) (lf 3490135) (lf 3490135)))) (node (node (node (lf 79791760605869320014209028) (lf 136352529055768) (lf 990907372917112912) (lf 79791760605869320014209028)) (node (lf 96218878664843) (lf 11274879016) (lf 96218878664843) (lf 96218878664843)) (node (lf 133605361344659) (lf 860290892853379092) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905775554793) (lf 882808885621522440) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10134659219) (lf 1117009268907638868) (lf 10134659219) (lf 10134659219)) (node (lf 11289668611578869858322) (lf 819750797209681966) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8191345281055680184474) (lf 1004418176765280294) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1827007) (lf 846753701128798220) (lf 1827007) (lf 1827007))) (node (node (lf 85837127663781805736280084) (lf 136349106503696) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11658900734477227884572) (lf 1135026961187029064) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1990891) (lf 990896933999181884) (lf 1990891) (lf 1990891)) (node (lf 3162419) (lf 9003056024455457079316) (lf 3162419) (lf 3162419))) (node (node (lf 95119098552453) (lf 116555749425176) (lf 95119098552453) (lf 95119098552453)) (node (lf 120410416439435) (lf 111063492804616) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449960527) (lf 1098993765584724050) (lf 7449960527) (lf 7449960527)) (node (lf 3162467) (lf 9002857885863061717048) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335431) (lf 3506553) (lf 9003002001051137835064) (lf 1335431)) (node (lf 6715398561535624495238) (lf 783712101901647900) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100949364644900102929432590) (lf 1004392886252634124) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880243) (lf 738671705165299720) (lf 16577880243) (lf 16577880243))) (node (node (lf 3020136461) (lf 954870335063883822) (lf 3020136461) (lf 3020136461)) (node (lf 11068316684945203691532) (lf 9298113868637915480104) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14295916693) (lf 1044916484390510612) (lf 14295916693) (lf 14295916693)) (node (lf 16980599003) (lf 127550328799240) (lf 16980599003) (lf 16980599003))) (node (node (lf 954848892909928580) (lf 6198808649475800924176) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135801968418983) (lf 13825065032) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709890978005) (lf 1044940128319766570) (lf 123709890978005) (lf 123709890978005)) (node (lf 3285391) (lf 9002956940865608237068) (lf 3285391) (lf 3285391))) (node (node (lf 10551960966120767406094) (lf 963849492611383312) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 680003) (lf 1135020364117442638) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 1044942872669577284) (lf 16577798375) (lf 16577798375)) (node (lf 3547567) (lf 7305757420083579682852) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 107212047581200) (lf 8560181070686570725444) (lf 4630683653)) (node (lf 2751766537) (lf 963856087936204828) (lf 2751766537) (lf 2751766537)) (node (lf 62128917192783) (lf 909832137485139980) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104933028083) (lf 891802890870751240) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5301723147) (lf 107214598111286) (lf 5301723147) (lf 5301723147)) (node (lf 131403384971431) (lf 11543314476) (lf 131403384971431) (lf 131403384971431)) (node (lf 12618104422856248573974) (lf 909832139095752740) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249050869) (lf 7231862344203410636812) (lf 17249050869) (lf 17249050869))) (node (node (lf 18143619751945) (lf 756683909751963664) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416630952) (lf 15033303136) (lf 12416630952) (lf 12416630952)) (node (lf 778331) (lf 1044940128856637490) (lf 778331) (lf 778331)) (node (lf 3424537) (lf 7748461254658811691028) (lf 3424537) (lf 3424537))) (node (node (lf 1318945) (lf 963862685005709336) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 105012756471820) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807456308923179341512744) (lf 1044943972181205062) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211601) (lf 8560235096289913225252) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13355835527) (lf 107212048302096) (lf 990900775847329862) (lf 13355835527)) (node (lf 1044936279962468516) (lf 6420241649148895789096) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 102157552558725185994768402) (lf 1099000914021089292) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130743) (lf 93463857414152) (lf 16712130743) (lf 16712130743))) (node (node (lf 87970662170764) (lf 136350381572168) (lf 87970662170764) (lf 87970662170764)) (node (lf 368657) (lf 954857686519414828) (lf 368657) (lf 368657)) (node (lf 16644833492) (lf 860280998456541222) (lf 16644833492) (lf 16644833492)) (node (lf 2105583) (lf 801717704855011340) (lf 2105583) (lf 2105583))) (node (node (lf 8043618171440365453450) (lf 7822203192758487072784) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 1117005965339246664) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1153045214564941984) (lf 1098983324787834936) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3309861) (lf 9002902902068126203924) (lf 3309861) (lf 3309861))) (node (node (lf 352291) (lf 113254932742168) (lf 352291) (lf 352291)) (node (lf 57729259986953) (lf 105014769303560) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846250187) (lf 120952655151184) (lf 16846250187) (lf 16846250187)) (node (lf 3440987) (lf 882798990822244394) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2885804043) (lf 878301993364799516) (lf 1098999263142838352) (lf 2885804043)) (node (lf 6862972516324592599178) (lf 119858042454056) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8929206032956583854226) (lf 1004410478975811604) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130745) (lf 1044938474622779400) (lf 16712130745) (lf 16712130745))) (node (node (lf 12013723795) (lf 1117012567442522202) (lf 12013723795) (lf 12013723795)) (node (lf 133603213631667) (lf 1008901981559586862) (lf 133603213631667) (lf 133603213631667)) (node (lf 1810525) (lf 1098969576328912934) (lf 1810525) (lf 1810525)) (node (lf 8658067553) (lf 7305793435686459179020) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506840682637) (lf 927820693310603280) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100905906333) (lf 7896161339924160348238) (lf 139100905906333) (lf 139100905906333)) (node (lf 1990819) (lf 1098981670956818492) (lf 1990819) (lf 1990819)) (node (lf 3359031) (lf 8117315080136474017828) (lf 3359031) (lf 3359031))) (node (node (lf 94569074278532) (lf 6420223628153316507676) (lf 94569074278532) (lf 94569074278532)) (node (lf 1053962173196812426) (lf 14965932040) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911055) (lf 1044957723861254236) (lf 16040911055) (lf 16040911055)) (node (lf 3342691) (lf 7748515317645549535288) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 8117459206319666413624) (lf 155653)) (node (lf 56628540203047) (lf 7895963154052764991516) (lf 56628540203047) (lf 56628540203047)) (node (lf 6241738821) (lf 120952655151112) (lf 6241738821) (lf 6241738821)) (node (lf 13577380161132323209296) (lf 738667307118723080) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 13624254603) (lf 107212853608476) (lf 13624254603) (lf 13624254603)) (node (lf 1417261) (lf 9150404808059149271080) (lf 1417261) (lf 1417261)) (node (lf 51132995624981) (lf 1004413777510744084) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712114361) (lf 1098986069003108360) (lf 16712114361) (lf 16712114361))) (node (node (lf 1220629) (lf 1135043458626453624) (lf 1220629) (lf 1220629)) (node (lf 1089971177395601554) (lf 119858981978166) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8389369947) (lf 882810541734133802) (lf 8389369947) (lf 8389369947)) (node (lf 8657969249) (lf 891789697402585100) (lf 8657969249) (lf 8657969249))) (node (node (lf 6936696433977169445004) (lf 79172353982480) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 138551150084252) (lf 8043744299713359953998) (lf 138551150084252) (lf 138551150084252)) (node (lf 7852564549) (lf 909834883244310596) (lf 7852564549) (lf 7852564549)) (node (lf 3359035) (lf 7305676355290286866468) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 3391869) (lf 891816085681651772) (lf 1597587)) (node (lf 1384489) (lf 10469572636) (lf 1384489) (lf 1384489)) (node (lf 1071978770998051014) (lf 1004400582834143244) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007157) (lf 891794094777597960) (lf 2007157) (lf 2007157))) (node (node (lf 86321394720901) (lf 1597512) (lf 86321394720901) (lf 86321394720901)) (node (lf 11611234445) (lf 9298140890235679752232) (lf 11611234445) (lf 11611234445)) (node (lf 16443482325) (lf 1004393987374891044) (lf 16443482325) (lf 16443482325)) (node (lf 16846250171) (lf 6789068428839538032652) (lf 16846250171) (lf 16846250171))) (node (node (lf 1677910023) (lf 7895909104260166680592) (lf 1677910023) (lf 1677910023)) (node (lf 1515577) (lf 16643981384) (lf 1515577) (lf 1515577)) (node (lf 139103053766813) (lf 882810542271004722) (lf 139103053766813) (lf 139103053766813)) (node (lf 3227913) (lf 738671708118220820) (lf 3227913) (lf 3227913))) (node (node (lf 1826977) (lf 1008885488885170192) (lf 1826977) (lf 1826977)) (node (lf 1613893) (lf 1117009263874408532) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 909835989198389318) (lf 16577781959) (lf 16577781959)) (node (lf 3342661) (lf 7305793448880598712356) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074183301) (lf 10939924496) (lf 990899676335702084) (lf 11074183301)) (node (lf 3825541129) (lf 1134992876326420508) (lf 3825541129) (lf 3825541129)) (node (lf 5436416017) (lf 945860934504169484) (lf 5436416017) (lf 5436416017)) (node (lf 138555110105330) (lf 1098968476816801800) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 11745239183) (lf 107214866546746) (lf 11745239183) (lf 11745239183)) (node (lf 1071961176664260750) (lf 138550008840236) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430036119) (lf 122606553006116) (lf 14430036119) (lf 14430036119)) (node (lf 16980549821) (lf 9002749775282748817420) (lf 16980549821) (lf 16980549821))) (node (node (lf 6107144219) (lf 6715389541134645952528) (lf 6107144219) (lf 6107144219)) (node (lf 1531963) (lf 1116992771199664182) (lf 1531963) (lf 1531963)) (node (lf 1827031) (lf 882806688410271800) (lf 1827031) (lf 1827031)) (node (lf 3440925) (lf 7453331363877431509012) (lf 3440925) (lf 3440925))) (node (node (lf 270361) (lf 954857684640038936) (lf 270361) (lf 270361)) (node (lf 127008023044231) (lf 127556167467103) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638249640) (lf 122609103142986) (lf 15638249640) (lf 15638249640)) (node (lf 3227987) (lf 8560118003799113007142) (lf 3227987) (lf 3227987)))) (node (node (node (lf 40133852274697) (lf 10939334680) (lf 945866977925791818) (lf 40133852274697)) (node (lf 32438747488267) (lf 783718698971414568) (lf 32438747488267) (lf 32438747488267)) (node (lf 133605092925651) (lf 1004393986301149204) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577650871) (lf 1098976173398310920) (lf 16577650871) (lf 16577650871))) (node (node (lf 10738606220) (lf 1008919579315667022) (lf 10738606220) (lf 10738606220)) (node (lf 7583637521) (lf 11677532206) (lf 7583637521) (lf 7583637521)) (node (lf 104576584825608357357895706) (lf 860290894061338662) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056415) (lf 7453313345080875483148) (lf 2056415) (lf 2056415))) (node (node (lf 18143888187405) (lf 102264245534736) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094124061) (lf 1117009263874179144) (lf 4094124061) (lf 4094124061)) (node (lf 942183) (lf 891817742196850748) (lf 942183) (lf 942183)) (node (lf 3309863) (lf 1044916484390387732) (lf 3309863) (lf 3309863))) (node (node (lf 1466531) (lf 136347495497752) (lf 1466531) (lf 1466531)) (node (lf 6107553867) (lf 105015977410568) (lf 6107553867) (lf 6107553867)) (node (lf 16913350828) (lf 134153237332048) (lf 16913350828) (lf 16913350828)) (node (lf 3375457) (lf 828760193340211250) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1106053) (lf 3277173) (lf 945857082321141816) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 9150341751067296202780) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436383245) (lf 134148203995144) (lf 5436383245) (lf 5436383245)) (node (lf 8255332403) (lf 882782497342062600) (lf 8255332403) (lf 8255332403))) (node (node (lf 13624369291) (lf 13087637548) (lf 13624369291) (lf 13624369291)) (node (lf 33538124898341) (lf 963862685005971496) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327672045637) (lf 945860935041040404) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712016057) (lf 990900775847247880) (lf 16712016057) (lf 16712016057))) (node (node (lf 10182981046451145187346) (lf 819734300642705424) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 31339772796967) (lf 138550679928886) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389402717) (lf 909832139498405930) (lf 8389402717) (lf 8389402717)) (node (lf 17249050849) (lf 8560199054298754662412) (lf 17249050849) (lf 17249050849))) (node (node (lf 8117414155484147122316) (lf 8265069165716397735952) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 499769) (lf 9298122896727891165262) (lf 499769) (lf 499769)) (node (lf 7449944167) (lf 945863686705791044) (lf 7449944167) (lf 7449944167)) (node (lf 3350935) (lf 6936804524210208047140) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3539325) (lf 1044938474622943292) (lf 1409359877)) (node (lf 57727112241189) (lf 10469900316) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092016033906830) (lf 1004406080392364044) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867093) (lf 1044916484389896200) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 702640716170477700) (lf 14631329882) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12684992653) (lf 1134999473396514856) (lf 12684992653) (lf 12684992653)) (node (lf 16443416725) (lf 860288694903832612) (lf 16443416725) (lf 16443416725)) (node (lf 68727329235005) (lf 8117234002149041668108) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12282159251) (lf 6346436645261274316816) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136281) (lf 123159530176596) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053717661) (lf 1004411580500721714) (lf 139103053717661) (lf 139103053717661)) (node (lf 3244301) (lf 9002758786880050085908) (lf 3244301) (lf 3244301))) (node (node (lf 1826971) (lf 10469212184) (lf 1826971) (lf 1826971)) (node (lf 13222035588) (lf 9298140915524447191126) (lf 13222035588) (lf 13222035588)) (node (lf 66527500755017) (lf 108858027147334) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162443) (lf 909817290051633188) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1006706695) (lf 927831143100301328) (lf 8560235113882099269700) (lf 1006706695)) (node (lf 101716168335525) (lf 927827292662120476) (lf 101716168335525) (lf 101716168335525)) (node (lf 62128917192777) (lf 990868890211549196) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023543) (lf 91264834125832) (lf 2023543) (lf 2023543))) (node (node (lf 13892706439) (lf 113262784528456) (lf 13892706439) (lf 13892706439)) (node (lf 3154485265) (lf 954857684640268332) (lf 3154485265) (lf 3154485265)) (node (lf 16711950551) (lf 990896932388569124) (lf 16711950551) (lf 16711950551)) (node (lf 1056863) (lf 8560036924712169029644) (lf 1056863) (lf 1056863))) (node (node (lf 12550643867) (lf 7822194185559232315408) (lf 12550643867) (lf 12550643867)) (node (lf 11585104750433446281242) (lf 8043735281518988918842) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 12986944728738600452128) (lf 909832140437930040) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3440927) (lf 882786896194338836) (lf 3440927) (lf 3440927))) (node (node (lf 794657) (lf 14227767320) (lf 794657) (lf 794657)) (node (lf 1035945575395639430) (lf 122604941836296) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7181262891) (lf 1004423676739420234) (lf 7181262891) (lf 7181262891)) (node (lf 3359063) (lf 8117513239619590307878) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79791760605864921497911300) (lf 117660831105048) (lf 8117513259410799607882) (lf 79791760605864921497911300)) (node (lf 90068884478223274941366282) (lf 9297942731852075089960) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133605361377491) (lf 1004400583371014164) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306077753) (lf 990893079265738760) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3422724115) (lf 963886881576763476) (lf 3422724115) (lf 3422724115)) (node (lf 32439284424723) (lf 136351119769646) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510733373595) (lf 1004411579695415334) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023615) (lf 8560117989505461846028) (lf 2023615) (lf 2023615))) (node (node (lf 51129237020685) (lf 119856431841296) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389107757) (lf 1135024762163740744) (lf 8389107757) (lf 8389107757)) (node (lf 1990887) (lf 103360469008444) (lf 1990887) (lf 1990887)) (node (lf 3457325) (lf 9002956945263654748180) (lf 3457325) (lf 3457325))) (node (node (lf 88255274378863047984037892) (lf 981897974504865816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829979607051) (lf 108864469516296) (lf 58829979607051) (lf 58829979607051)) (node (lf 1957999) (lf 1044950575089516626) (lf 1957999) (lf 1957999)) (node (lf 3490145) (lf 7453331383668640809016) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 8117513249515194957880) (lf 1597573)) (node (lf 100616656707719) (lf 8264916049926136627228) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535523139655) (lf 1004384090159480844) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662547) (lf 990868890009567240) (lf 16443662547) (lf 16443662547))) (node (node (lf 1946263563) (lf 878304193596047406) (lf 1946263563) (lf 1946263563)) (node (lf 3020201997) (lf 927833889731887144) (lf 3020201997) (lf 3020201997)) (node (lf 14832804051) (lf 990873288258060308) (lf 14832804051) (lf 14832804051)) (node (lf 8255135803) (lf 1098989367538040840) (lf 8255135803) (lf 8255135803))) (node (node (lf 117108525670547) (lf 981863889643962384) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512781245968597014) (lf 12483166266) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 6241820701) (lf 945860936517435434) (lf 6241820701) (lf 6241820701)) (node (lf 3187075) (lf 1098955282677628940) (lf 3187075) (lf 3187075))) (node (node (lf 221207) (lf 9298113855443775946768) (lf 221207) (lf 221207)) (node (lf 565315) (lf 1008919573745631310) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 990899676537126980) (lf 7449927719) (lf 7449927719)) (node (lf 3473729) (lf 8560118002699601379364) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483134469) (lf 3441023) (lf 9003002003250161090620) (lf 2483134469)) (node (lf 57728185999399) (lf 7822257242551085383708) (lf 57728185999399) (lf 57728185999399)) (node (lf 53331750412361) (lf 891817738975625228) (lf 53331750412361) (lf 53331750412361)) (node (lf 13724918087124272316500) (lf 828752495148040200) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 774704907479523460) (lf 16644333688) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7449468967) (lf 8264925065921484406828) (lf 7449468967) (lf 7449468967)) (node (lf 9003002017000365523092) (lf 1004410480049553444) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139105067245757) (lf 6272631652368769122316) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14429905047) (lf 756683907067609104) (lf 14429905047) (lf 14429905047)) (node (lf 66524279021593) (lf 123159664394326) (lf 66524279021593) (lf 66524279021593)) (node (lf 1135028616763703452) (lf 97862910869554) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3293461) (lf 7305739396888977145876) (lf 3293461) (lf 3293461))) (node (node (lf 1564815) (lf 819747494782369816) (lf 1564815) (lf 1564815)) (node (lf 47834058006599) (lf 1117012562409291866) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642281) (lf 990900776048754758) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359055) (lf 1044925280483409956) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4764852231) (lf 1008895936393117712) (lf 909835981749305414) (lf 4764852231)) (node (lf 101166412513444) (lf 1008892085954936860) (lf 101166412513444) (lf 101166412513444)) (node (lf 1728595) (lf 1044957718492545036) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 846770192460890120) (lf 16712130803) (lf 16712130803))) (node (node (lf 44531361882121) (lf 123156241842248) (lf 44531361882121) (lf 44531361882121)) (node (lf 925743) (lf 927836088755142700) (lf 925743) (lf 925743)) (node (lf 136354475983060) (lf 1098983323445657636) (lf 136354475983060) (lf 136354475983060)) (node (lf 14093889000144529899614) (lf 7305676342096147333132) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 12550627467) (lf 95667175669776) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393267) (lf 963883575726948424) (lf 138001394393267) (lf 138001394393267)) (node (lf 17248821469) (lf 1004418177973239864) (lf 17248821469) (lf 17248821469)) (node (lf 3195173) (lf 9002893894868871446548) (lf 3195173) (lf 3195173))) (node (node (lf 123156108116112) (lf 16643981336) (lf 123156108116112) (lf 123156108116112)) (node (lf 40136939708425) (lf 105014366601224) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925291) (lf 1098989367538212938) (lf 1925291) (lf 1925291)) (node (lf 3539287) (lf 846770193803214890) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1138699) (lf 756694358065217564) (lf 1044950569250865232) (lf 1138699)) (node (lf 129204361732267) (lf 113260972589096) (lf 129204361732267) (lf 129204361732267)) (node (lf 8929206034056162730178) (lf 846758100181942292) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130805) (lf 891816085010481160) (lf 16712130805) (lf 16712130805))) (node (node (lf 10403094675) (lf 117660831318102) (lf 10403094675) (lf 10403094675)) (node (lf 11289920813158002606098) (lf 95665028399150) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956933029675162) (lf 990883183862710310) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445859000902036996286) (lf 7748479264659274694668) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85837127663781805736280076) (lf 138548129792016) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103916399599773) (lf 123152819290184) (lf 103916399599773) (lf 103916399599773)) (node (lf 1925315) (lf 990895278490615868) (lf 1925315) (lf 1925315)) (node (lf 3195187) (lf 6789149506826970382372) (lf 3195187) (lf 3195187))) (node (node (lf 94569275629730) (lf 981902372551442456) (lf 94569275629730) (lf 94569275629730)) (node (lf 1053962173398212802) (lf 122609103093768) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449731119) (lf 1099000918718709842) (lf 7449731119) (lf 7449731119)) (node (lf 3195235) (lf 7305793459875714990136) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1204363) (lf 3539321) (lf 7305793462074738245692) (lf 1204363)) (node (lf 8486322024707362447522) (lf 8264925057125391384604) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 131405532717255) (lf 860278797688422412) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315731) (lf 765693303332175880) (lf 16846315731) (lf 16846315731))) (node (node (lf 80999653353768227677749252) (lf 1008901984982138926) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 963862686750916648) (lf 95119232770189) (lf 95119232770189)) (node (lf 134705007206611) (lf 1098983322371915796) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980598971) (lf 134148203872264) (lf 16980598971) (lf 16980598971))) (node (node (lf 116558702747794) (lf 85771570872336) (lf 116558702747794) (lf 116558702747794)) (node (lf 9076653869361651925158) (lf 14227767368) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218715) (lf 1098983323848310826) (lf 139103322218715) (lf 139103322218715)) (node (lf 3293443) (lf 8560280119092047478796) (lf 3293443) (lf 3293443))) (node (node (lf 1319067) (lf 9150548910053085855760) (lf 1319067) (lf 1319067)) (node (lf 1614019) (lf 8043744303011894837332) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 1044957722250641476) (lf 15638257863) (lf 15638257863)) (node (lf 3178821) (lf 7453331372673524531236) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 878287698908119056) (lf 9002902928456405270596) (lf 4630814725)) (node (lf 7046766629) (lf 981870486714122268) (lf 7046766629) (lf 7046766629)) (node (lf 53331750412305) (lf 909804096918732812) (lf 53331750412305) (lf 53331750412305)) (node (lf 136905641320661) (lf 909817289648668680) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5301723143) (lf 927848737836482614) (lf 5301723143) (lf 5301723143)) (node (lf 131403384971407) (lf 116559775957036) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430134471) (lf 909817291058266148) (lf 14430134471) (lf 14430134471)) (node (lf 141304224719037) (lf 738667310071709708) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 31337759285257) (lf 9150341744470226436112) (lf 31337759285257) (lf 31337759285257)) (node (lf 136351858475176) (lf 136354475212896) (lf 136351858475176) (lf 136351858475176)) (node (lf 778327) (lf 1098983324385181746) (lf 778327) (lf 778327)) (node (lf 3490073) (lf 8117396136133673811988) (lf 3490073) (lf 3490073))) (node (node (lf 2214830105) (lf 92366493253656) (lf 2214830105) (lf 2214830105)) (node (lf 98531217785703672605851654) (lf 105015306608690) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751456828358694338600) (lf 1098987173548294214) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3244369) (lf 8560280132286187012132) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208417415) (lf 1116999919636250640) (lf 1044943972181082182) (lf 11208417415)) (node (lf 127555698237606) (lf 94569274638376) (lf 127555698237606) (lf 127555698237606)) (node (lf 102158438002440724053245970) (lf 860277698713649172) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880279) (lf 990885382684229640) (lf 16577880279) (lf 16577880279))) (node (node (lf 87970662170764) (lf 136352529055816) (lf 87970662170764) (lf 87970662170764)) (node (lf 925741) (lf 8265123224305089069100) (lf 925741) (lf 925741)) (node (lf 1794139) (lf 860285396503117862) (lf 1794139) (lf 1794139)) (node (lf 2105567) (lf 7748434228663000907788) (lf 2105567) (lf 2105567))) (node (node (lf 1286173) (lf 8264925050528321617936) (lf 1286173) (lf 1286173)) (node (lf 9224227824150619963546) (lf 963886874261880904) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843877) (lf 1099000916973879352) (lf 843877) (lf 843877)) (node (lf 3326245) (lf 909808493958610964) (lf 3326245) (lf 3326245))) (node (node (lf 417827) (lf 116553870278680) (lf 417827) (lf 417827)) (node (lf 57729796874309) (lf 122606955347976) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846250155) (lf 122610311200848) (lf 16846250155) (lf 16846250155)) (node (lf 3473755) (lf 8560172049193664806954) (lf 3473755) (lf 3473755)))) (node (node (node (lf 5033287691) (lf 927848736091652124) (lf 8560280157574954451026) (lf 5033287691)) (node (lf 8633913991695816810658) (lf 123156577386536) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8929206034056095482002) (lf 891817739512496148) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303956283625) (lf 1098981670956531720) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161207443) (lf 123156241973344) (lf 14161207443) (lf 14161207443)) (node (lf 133602945163411) (lf 9298167915131978907694) (lf 133602945163411) (lf 133602945163411)) (node (lf 6510321755) (lf 1099000915765919782) (lf 6510321755) (lf 6510321755)) (node (lf 1056893) (lf 7453367388276404027404) (lf 1056893) (lf 1056893))) (node (node (lf 103914386137229) (lf 954842291477479440) (lf 103914386137229) (lf 103914386137229)) (node (lf 103916332482716) (lf 8043735292514105196622) (lf 103916332482716) (lf 103916332482716)) (node (lf 1089999768120737954) (lf 891820491177246788) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3424567) (lf 8560036937906308562980) (lf 3424567) (lf 3424567))) (node (node (lf 1368103) (lf 92369446043676) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 115461539381256) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 1098999268176199772) (lf 16040911023) (lf 16040911023)) (node (lf 3178857) (lf 8117450199120411656248) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 155655) (lf 3457393) (lf 8560181064089500958776) (lf 155655)) (node (lf 88858040197222780681601030) (lf 8043537106642709839900) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5033730061) (lf 127556167467016) (lf 5033730061) (lf 5033730061)) (node (lf 1990771) (lf 765688905285599240) (lf 1990771) (lf 1990771))) (node (node (lf 11476787339) (lf 1116999920441557020) (lf 11476787339) (lf 11476787339)) (node (lf 3020251173) (lf 837761894499958824) (lf 3020251173) (lf 3020251173)) (node (lf 64327135158341) (lf 105013293219860) (lf 64327135158341) (lf 64327135158341)) (node (lf 17249018089) (lf 909835981346619400) (lf 17249018089) (lf 17249018089))) (node (node (lf 46731190542357) (lf 702640708586242064) (lf 46731190542357) (lf 46731190542357)) (node (lf 1089973376418857106) (lf 123157516910646) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6241869853) (lf 882798991828877354) (lf 6241869853) (lf 6241869853)) (node (lf 1056881) (lf 8560181039900245147660) (lf 1056881) (lf 1056881))) (node (node (lf 8117288054694580748428) (lf 1116971880478736400) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564859) (lf 8265105228598277226574) (lf 1564859) (lf 1564859)) (node (lf 7852564517) (lf 1004413780731969604) (lf 7852564517) (lf 7852564517)) (node (lf 3506491) (lf 765702101975515172) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 8560181066288524214332) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 116558702215196) (lf 2751782949) (lf 2751782949)) (node (lf 999912930287337614) (lf 860288693293219852) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727597867123) (lf 909808493555515400) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 95117487743109) (lf 13826023502) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915460010125) (lf 1008898683024703528) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832803989) (lf 860280998322323492) (lf 14832803989) (lf 14832803989)) (node (lf 16846119099) (lf 6936642381429482881036) (lf 16846119099) (lf 16846119099))) (node (node (lf 3691192343) (lf 8043483056850111528976) (lf 3691192343) (lf 3691192343)) (node (lf 3825655849) (lf 16912449608) (lf 3825655849) (lf 3825655849)) (node (lf 139103322218709) (lf 882803389875388466) (lf 139103322218709) (lf 139103322218709)) (node (lf 3293449) (lf 8117306064141126238228) (lf 3293449) (lf 3293449))) (node (node (lf 1269911) (lf 1116971880479064080) (lf 1269911) (lf 1269911)) (node (lf 5704851525) (lf 8265123247394833252438) (lf 5704851525) (lf 5704851525)) (node (lf 16577781927) (lf 909835982755938374) (lf 16577781927) (lf 16577781927)) (node (lf 3162439) (lf 882795692287361060) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 13087408144) (lf 1044942872669454404) (lf 13221666949)) (node (lf 7046897705) (lf 7822347314543632957468) (lf 7046897705) (lf 7046897705)) (node (lf 7584096337) (lf 945832893937762316) (lf 7584096337) (lf 7584096337)) (node (lf 136355885498580) (lf 765703198936973320) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 13892722831) (lf 927848738104918074) (lf 13892722831) (lf 13892722831)) (node (lf 1071961176664227982) (lf 7822239236948668891180) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798001593970114710) (lf 945860936114782244) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664395965) (lf 6272640659568023879692) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6107389979) (lf 6862963493724590800912) (lf 6107389979) (lf 6107389979)) (node (lf 33539064487979) (lf 7896134305132256542774) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827023) (lf 1004410481391730744) (lf 1827023) (lf 1827023)) (node (lf 3490077) (lf 846758099175309332) (lf 3490077) (lf 3490077))) (node (node (lf 6509830169) (lf 94565516541976) (lf 6509830169) (lf 6509830169)) (node (lf 1035945575865442498) (lf 134153237332063) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136355080093864) (lf 945866978798223434) (lf 136355080093864) (lf 136355080093864)) (node (lf 3277139) (lf 8560136018197622521894) (lf 3277139) (lf 3277139)))) (node (node (node (lf 40134926016521) (lf 13086818328) (lf 990902974870585418) (lf 40134926016521)) (node (lf 58827831894059) (lf 7822203205952626606120) (lf 58827831894059) (lf 58827831894059)) (node (lf 118211795902611) (lf 860280997248581652) (lf 118211795902611) (lf 118211795902611)) (node (lf 9150697582724241866934) (lf 846777889042399240) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1204243) (lf 113260637323342) (lf 1204243) (lf 1204243)) (node (lf 925713) (lf 116559910174766) (lf 925713) (lf 925713)) (node (lf 121510733439179) (lf 1004406082137194534) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056383) (lf 828739302619283468) (lf 2056383) (lf 2056383))) (node (node (lf 33537319477269) (lf 9664266256) (lf 33537319477269) (lf 33537319477269)) (node (lf 8389107771) (lf 981902372551442504) (lf 8389107771) (lf 8389107771)) (node (lf 942187) (lf 1004411581171810364) (lf 942187) (lf 942187)) (node (lf 3162411) (lf 1098959680724140052) (lf 3162411) (lf 3162411))) (node (node (lf 1351717) (lf 138546787188760) (lf 1351717) (lf 1351717)) (node (lf 7181295691) (lf 107764957872136) (lf 7181295691) (lf 7181295691)) (node (lf 1917100) (lf 134148203995216) (lf 1917100) (lf 1917100)) (node (lf 3408225) (lf 8117513246216660074546) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138821) (lf 3309941) (lf 990893079265935416) (lf 1138821)) (node (lf 100617059377319) (lf 9297915703657241051164) (lf 100617059377319) (lf 100617059377319)) (node (lf 6241787917) (lf 134155384815624) (lf 6241787917) (lf 6241787917)) (node (lf 7718199347) (lf 891789696731021320) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624500363) (lf 94568939651116) (lf 13624500363) (lf 13624500363)) (node (lf 24741897609229) (lf 981877083783888936) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132995510293) (lf 945837291984273428) (lf 51132995510293) (lf 51132995510293)) (node (lf 9445854497302812360888) (lf 1044943972181000200) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10182981044251920580612) (lf 79169669234704) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 30239992635415) (lf 12482838586) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321693) (lf 909820589593149482) (lf 6510321693) (lf 6510321693)) (node (lf 17249018081) (lf 945832893065330700) (lf 17249018081) (lf 17249018081))) (node (node (lf 8117414157133615890572) (lf 7896161305839299887120) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 466977) (lf 8265123242996786741326) (lf 466977) (lf 466977)) (node (lf 7986815079) (lf 945863680263340100) (lf 7986815079) (lf 7986815079)) (node (lf 3375425) (lf 7231952429390097743908) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483101701) (lf 3359103) (lf 1098981670956695612) (lf 2483101701)) (node (lf 2751782921) (lf 136349911810076) (lf 2751782921) (lf 2751782921)) (node (lf 5436465225) (lf 882810539720867852) (lf 5436465225) (lf 5436465225)) (node (lf 112434676557187077582389332) (lf 1098959680723648520) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 774698310208405636) (lf 15033983072) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 846771849111306380) (lf 9298275998224501112872) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121510330671253) (lf 860290893927120932) (lf 121510330671253) (lf 121510330671253)) (node (lf 114852675792889672658288700) (lf 8559955859918876213260) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429642899) (lf 6420223621556246741008) (lf 14429642899) (lf 14429642899)) (node (lf 3825541145) (lf 14227996756) (lf 3825541145) (lf 3825541145)) (node (lf 1135030266232520916) (lf 909832140035276850) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3293453) (lf 8117333085738890510356) (lf 3293453) (lf 3293453))) (node (node (lf 1237135) (lf 85766739034136) (lf 1237135) (lf 1237135)) (node (lf 116561454579844) (lf 1008923971792142422) (lf 116561454579844) (lf 116561454579844)) (node (lf 66527500754985) (lf 945864786217418822) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244363) (lf 8117477209723059650596) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2617319431) (lf 927848735286345744) (lf 9002956971651933814852) (lf 2617319431)) (node (lf 128104447402149) (lf 9298113862040845713436) (lf 128104447402149) (lf 128104447402149)) (node (lf 62127843385361) (lf 1004423672578670604) (lf 62127843385361) (lf 62127843385361)) (node (lf 8121147479) (lf 1044926379994693640) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892968591) (lf 117660831105096) (lf 13892968591) (lf 13892968591)) (node (lf 7583686701) (lf 981879282807144492) (lf 7583686701) (lf 7583686701)) (node (lf 16711950549) (lf 990882084351082532) (lf 16711950549) (lf 16711950549)) (node (lf 1007711) (lf 6789167508031340363788) (lf 1007711) (lf 1007711))) (node (node (lf 14698127515) (lf 8264916043329066860560) (lf 14698127515) (lf 14698127515)) (node (lf 11585104750433446215706) (lf 9298113878533520130106) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 12987084341976450695200) (lf 105015709139000) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490079) (lf 7748515297854340235284) (lf 3490079) (lf 3490079))) (node (node (lf 10805813393) (lf 14630469656) (lf 10805813393) (lf 10805813393)) (node (lf 8486466157489704943750) (lf 105013292728328) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958123) (lf 1044946171204460618) (lf 1958123) (lf 1958123)) (node (lf 3408215) (lf 6936804527508742930474) (lf 3408215) (lf 3408215)))) (node (node (node (lf 79791760605869319544422404) (lf 119859854393368) (lf 8560280153176907939914) (lf 79791760605869319544422404)) (node (lf 90068884532266470469812234) (lf 100066832859176) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 120410953375891) (lf 860288693830090772) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872528070710259515448) (lf 1044936275599491080) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5570207763) (lf 1008922875703066708) (lf 5570207763) (lf 5570207763)) (node (lf 63225878470707) (lf 138550143057966) (lf 63225878470707) (lf 63225878470707)) (node (lf 138003407855819) (lf 1004413778718703654) (lf 138003407855819) (lf 138003407855819)) (node (lf 1958111) (lf 9002839847275296391180) (lf 1958111) (lf 1958111))) (node (node (lf 51131384569877) (lf 123154966773776) (lf 51131384569877) (lf 51131384569877)) (node (lf 8389107741) (lf 1008926169741606984) (lf 8389107741) (lf 8389107741)) (node (lf 1892547) (lf 945860937725395004) (lf 1892547) (lf 1892547)) (node (lf 3244337) (lf 8560280123490093989908) (lf 3244337) (lf 3244337))) (node (node (lf 10773348921001831055364) (lf 113257214492696) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99740291233317385788735498) (lf 108858027065352) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211023) (lf 1044950569250971730) (lf 7584211023) (lf 7584211023)) (node (lf 3514795) (lf 846777890384609336) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 9002956965054864048184) (lf 1138823)) (node (lf 127005875314855) (lf 95667980976156) (lf 127005875314855) (lf 127005875314855)) (node (lf 61028331806791) (lf 860277698176778252) (lf 61028331806791) (lf 61028331806791)) (node (lf 16443662515) (lf 1044912086343319560) (lf 16443662515) (lf 16443662515))) (node (node (lf 1946296333) (lf 107214061240366) (lf 1946296333) (lf 1946296333)) (node (lf 4094009357) (lf 954855487496159272) (lf 4094009357) (lf 4094009357)) (node (lf 14295916741) (lf 1004423673115541524) (lf 14295916741) (lf 14295916741)) (node (lf 16980599027) (lf 115454224498696) (lf 16980599027) (lf 16980599027))) (node (node (lf 117108525670533) (lf 1008885487810838544) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957927) (lf 136351925076026) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718556701) (lf 990896932791222314) (lf 68725718556701) (lf 68725718556701)) (node (lf 3195139) (lf 8117513225325939146764) (lf 3195139) (lf 3195139))) (node (node (lf 778267) (lf 8043744265628499492880) (lf 778267) (lf 778267)) (node (lf 581699) (lf 9298167932724164952142) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 1004423676336767044) (lf 6912794663) (lf 6912794663)) (node (lf 3506497) (lf 9002839860469435924516) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630618117) (lf 3506559) (lf 9003056046445689634876) (lf 4630618117)) (node (lf 57727112241161) (lf 927827290380369948) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843434569) (lf 891789698409218060) (lf 62127843434569) (lf 62127843434569)) (node (lf 13724936101522781798484) (lf 846766893925957640) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5301739535) (lf 16644595832) (lf 5301739535) (lf 5301739535)) (node (lf 25841409253391) (lf 783720900679024684) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761367) (lf 891817740586237988) (lf 1761367) (lf 1761367)) (node (lf 16980599005) (lf 6789140486433576091660) (lf 16980599005) (lf 16980599005))) (node (node (lf 963870385950048390) (lf 7822176171160722800656) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11511308765289750265880) (lf 123159932829786) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1826911) (lf 945860937054306354) (lf 1826911) (lf 1826911)) (node (lf 3326229) (lf 7453313349478921994260) (lf 3326229) (lf 3326229))) (node (node (lf 1826959) (lf 92363808899096) (lf 1826959) (lf 1826959)) (node (lf 56630687883271) (lf 1135030259722092640) (lf 56630687883271) (lf 56630687883271)) (node (lf 62129453998121) (lf 1004423676470984774) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408207) (lf 1098968476817162276) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4765048839) (lf 1008913528579162128) (lf 7748542346939895201862) (lf 4765048839)) (node (lf 1044936279962468516) (lf 1116978477548830748) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 50033618231379) (lf 1098983321835044876) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130791) (lf 882798990016725000) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957261) (lf 123158389325896) (lf 5435957261) (lf 5435957261)) (node (lf 7583686673) (lf 8043735273822407524396) (lf 7583686673) (lf 7583686673)) (node (lf 16644751572) (lf 1098968476817285156) (lf 16644751572) (lf 16644751572)) (node (lf 2105595) (lf 765688907835981836) (lf 2105595) (lf 2105595))) (node (node (lf 14698111115) (lf 6715398548333900709904) (lf 14698111115) (lf 14698111115)) (node (lf 7010609527555859234970) (lf 1008919572671742024) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101304993) (lf 990896933730746424) (lf 15101304993) (lf 15101304993)) (node (lf 3227941) (lf 891794095449096212) (lf 3227941) (lf 3227941))) (node (node (lf 303139) (lf 100060390408216) (lf 303139) (lf 303139)) (node (lf 57729796874311) (lf 122606552645640) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943819) (lf 115461539381328) (lf 16040943819) (lf 16040943819)) (node (lf 3359067) (lf 8560136020396645777450) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2885787659) (lf 878297595318222876) (lf 1098993765584617552) (lf 2885787659)) (node (lf 102816082649227) (lf 116559507521576) (lf 102816082649227) (lf 102816082649227)) (node (lf 8043744303020015894674) (lf 882810540257738772) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130793) (lf 103359462211592) (lf 16712130793) (lf 16712130793))) (node (node (lf 12013707411) (lf 119857707090010) (lf 12013707411) (lf 12013707411)) (node (lf 11289920815357025861650) (lf 8043735274921919152174) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9224371956933029609626) (lf 1004423674323501094) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067577) (lf 8560136003903971360780) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572230797) (lf 819734304535265296) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100906021037) (lf 136347495825480) (lf 139100906021037) (lf 139100906021037)) (node (lf 1925283) (lf 1044940129527726140) (lf 1925283) (lf 1925283)) (node (lf 3227955) (lf 6936723459416915230756) (lf 3227955) (lf 3227955))) (node (node (lf 774711505958748292) (lf 117655261069336) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 981897982089117834) (lf 12818448392) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943823) (lf 1044956072647655516) (lf 16040943823) (lf 16040943823)) (node (lf 3260771) (lf 7453367412465659838520) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1335435) (lf 3187075) (lf 882808886426894396) (lf 1335435)) (node (lf 8486285992611741450374) (lf 9297942725255005323292) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 113813078204559) (lf 1004393985764278284) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315699) (lf 828743699054886920) (lf 16846315699) (lf 16846315699))) (node (node (lf 86321394720907) (lf 107214061568046) (lf 86321394720907) (lf 86321394720907)) (node (lf 11611234469) (lf 9298122875837170237480) (lf 11611234469) (lf 11611234469)) (node (lf 121510330785941) (lf 1098959680724262932) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846315739) (lf 990907372917112840) (lf 16846315739) (lf 16846315739))) (node (node (lf 116558232961156) (lf 6862891436130552741904) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653869361651925142) (lf 14630469704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709890977949) (lf 1098971775352168490) (lf 123709890977949) (lf 123709890977949)) (node (lf 3326211) (lf 9003001976861882023948) (lf 3326211) (lf 3326211))) (node (node (lf 1319063) (lf 9298122862643030704144) (lf 1319063) (lf 1319063)) (node (lf 1630403) (lf 963886876006727764) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 1098986074036666436) (lf 15638257831) (lf 15638257831)) (node (lf 3195205) (lf 846766895268331556) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000375941) (lf 878294295977984016) (lf 909834882237677636) (lf 10000375941)) (node (lf 31338833158153) (lf 1008892084880998428) (lf 31338833158153) (lf 31338833158153)) (node (lf 62127843434513) (lf 1004413776973873164) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104664576213) (lf 90165322481672) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5301985295) (lf 954870335600754742) (lf 5301985295) (lf 5301985295)) (node (lf 131403384938639) (lf 123156845821996) (lf 131403384938639) (lf 131403384938639)) (node (lf 16577650899) (lf 1004413778584485924) (lf 16577650899) (lf 16577650899)) (node (lf 17249050845) (lf 7748371178268217606156) (lf 17249050845) (lf 17249050845))) (node (node (lf 10330428900450345598996) (lf 9297915697060171284496) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16644513974) (lf 138553498501216) (lf 16644513974) (lf 16644513974)) (node (lf 778319) (lf 1098976173398679602) (lf 778319) (lf 778319)) (node (lf 3522841) (lf 8560117993903508357140) (lf 3522841) (lf 3522841))) (node (node (lf 270365) (lf 1116985074618007576) (lf 270365) (lf 270365)) (node (lf 98531217821732469624815622) (lf 105015709261880) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835915945) (lf 1098987168514957382) (lf 136904835915945) (lf 136904835915945)) (node (lf 3342673) (lf 9003001990056021557284) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13355901063) (lf 107214061027352) (lf 1098987168514834502) (lf 13355901063)) (node (lf 127555698237604) (lf 8264916056523206393896) (lf 127555698237604) (lf 127555698237604)) (node (lf 102158438020455122562727954) (lf 738671709124853780) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880247) (lf 1044928579017981960) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731948684) (lf 954876383787122766) (lf 9731948684) (lf 9731948684)) (node (lf 7583670289) (lf 1008900882047959084) (lf 7583670289) (lf 7583670289)) (node (lf 51133398278219) (lf 1004400584578973734) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105535) (lf 6936804511016068513804) (lf 2105535) (lf 2105535))) (node (node (lf 15944730714125) (lf 783705507516235792) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227823600260169882) (lf 981901273039798344) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876645) (lf 882810542942093372) (lf 876645) (lf 876645)) (node (lf 3162407) (lf 9002920916466635718676) (lf 3162407) (lf 3162407))) (node (node (lf 1351843) (lf 117653516124184) (lf 1351843) (lf 1351843)) (node (lf 44535120437257) (lf 105015306240008) (lf 44535120437257) (lf 44535120437257)) (node (lf 15772246187) (lf 127556167467088) (lf 15772246187) (lf 15772246187)) (node (lf 3490139) (lf 891806190077001770) (lf 3490139) (lf 3490139)))) (node (node (node (lf 5033517067) (lf 954870333855924252) (lf 9003002015344788996178) (lf 5033517067)) (node (lf 8633859947400709554314) (lf 11275206696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1744981) (lf 1004411578487455764) (lf 1744981) (lf 1744981)) (node (lf 17249018101) (lf 891820483057057800) (lf 17249018101) (lf 17249018101))) (node (node (lf 12013756563) (lf 1135030262339436640) (lf 12013756563) (lf 12013756563)) (node (lf 133603213598867) (lf 102266795671606) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725987057755) (lf 860285396771553322) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034801) (lf 882782498147827724) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506572181645) (lf 963849490866438160) (lf 121506572181645) (lf 121506572181645)) (node (lf 138551150198956) (lf 8265096221399022469198) (lf 138551150198956) (lf 138551150198956)) (node (lf 7852597349) (lf 891820484734795844) (lf 7852597349) (lf 7852597349)) (node (lf 3506487) (lf 6789167521225479897124) (lf 3506487) (lf 3506487))) (node (node (lf 30239724216359) (lf 756690504137375772) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436432453) (lf 115455096930312) (lf 5436432453) (lf 5436432453)) (node (lf 16040714415) (lf 1098999263142862940) (lf 16040714415) (lf 16040714415)) (node (lf 3211625) (lf 8560172056890246201400) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 155659) (lf 3482023) (lf 9002902921859335503928) (lf 155659)) (node (lf 88859811120685952419553314) (lf 8264898035527627112476) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 6241738765) (lf 127550328922120) (lf 6241738765) (lf 6241738765)) (node (lf 7852679251) (lf 828739301008310280) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624270987) (lf 774711505823563816) (lf 13624270987) (lf 13624270987)) (node (lf 4094009387) (lf 837761897184313384) (lf 4094009387) (lf 4094009387)) (node (lf 46734814781461) (lf 81370236452884) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956185273) (lf 108857020432392) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10182728842672787832836) (lf 774698303697911824) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8929061901273685835922) (lf 12214730806) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605853) (lf 1004410480452206634) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056865) (lf 909804095912099852) (lf 1056865) (lf 1056865))) (node (node (lf 8117414157133615939732) (lf 7822347307946563190800) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564855) (lf 963883577471844430) (lf 1564855) (lf 1564855)) (node (lf 6778560549) (lf 107758515519556) (lf 6778560549) (lf 6778560549)) (node (lf 3522875) (lf 8560054952304818077732) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1089541) (lf 3441021) (lf 909830484191166524) (lf 1089541)) (node (lf 31338833174565) (lf 119857237147676) (lf 31338833174565) (lf 31338833174565)) (node (lf 1071978770998050958) (lf 1004403881369075724) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528306159701) (lf 81369229328392) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 95118293082253) (lf 14228676692) (lf 95118293082253) (lf 95118293082253)) (node (lf 12684992677) (lf 9298167911833444024360) (lf 12684992677) (lf 12684992677)) (node (lf 16443416773) (lf 860285396368900132) (lf 16443416773) (lf 16443416773)) (node (lf 2072701) (lf 666609716033650700) (lf 2072701) (lf 2072701))) (node (node (lf 5838675991) (lf 702640714223419408) (lf 5838675991) (lf 5838675991)) (node (lf 3825655833) (lf 123159127523406) (lf 3825655833) (lf 3825655833)) (node (lf 123709890928797) (lf 1004410480989077554) (lf 123709890928797) (lf 123709890928797)) (node (lf 3326217) (lf 8560027921910960783380) (lf 3326217) (lf 3326217))) (node (node (lf 1269903) (lf 1134986279256981520) (lf 1269903) (lf 1269903)) (node (lf 97926681115941660810297348) (lf 981902374027870294) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 1004413780866187334) (lf 15503777959) (lf 15503777959)) (node (lf 3211591) (lf 8560172045895129923620) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221798021) (lf 878301992559493136) (lf 1098986069003206724) (lf 13221798021)) (node (lf 7046766601) (lf 7896134290838605381660) (lf 7046766601) (lf 7046766601)) (node (lf 6510223377) (lf 1004418175020449804) (lf 6510223377) (lf 6510223377)) (node (lf 138554908754132) (lf 828753594659684360) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 11745222795) (lf 981891933633462330) (lf 11745222795) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 819749697698054188) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101255893) (lf 945846088077295652) (lf 15101255893) (lf 15101255893)) (node (lf 16980353213) (lf 6789149493632830849036) (lf 16980353213) (lf 16980353213))) (node (node (lf 10537361555) (lf 774698305577123856) (lf 10537361555) (lf 10537361555)) (node (lf 32439015923739) (lf 954865381221662778) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843297) (lf 891817741928415288) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 8117414150532183326740) (lf 3522845) (lf 3522845))) (node (node (lf 270353) (lf 12214255640) (lf 270353) (lf 270353)) (node (lf 963883583311200390) (lf 105012755791880) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16644907176) (lf 1004418179181199434) (lf 16644907176) (lf 16644907176)) (node (lf 3293523) (lf 882796791798988838) (lf 3293523) (lf 3293523)))) (node (node (node (lf 40134926082057) (lf 113262784528408) (lf 1044946171204337738) (lf 40134926082057)) (node (lf 90067113590792198824411146) (lf 8264925063722461151272) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 133605361361107) (lf 1004396185324437524) (lf 133605361361107) (lf 133605361361107)) (node (lf 2039929) (lf 882806686598234120) (lf 2039929) (lf 2039929))) (node (node (lf 1543675923) (lf 113262784806990) (lf 1543675923) (lf 1543675923)) (node (lf 11216124825265393434640) (lf 123156980039726) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 138003542139091) (lf 882796792805621798) (lf 138003542139091) (lf 138003542139091)) (node (lf 2023663) (lf 7748461250260765179916) (lf 2023663) (lf 2023663))) (node (node (lf 51129505521685) (lf 113259361976336) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723570860061) (lf 1008923970718318664) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 909830485197799484) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195179) (lf 8117513229723985657876) (lf 3195179) (lf 3195179))) (node (node (lf 10773096719422698307588) (lf 954876376337989656) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5302214667) (lf 107758515421192) (lf 5302214667) (lf 5302214667)) (node (lf 16913350828) (lf 990907379560972370) (lf 16913350828) (lf 16913350828)) (node (lf 3440993) (lf 7231970454783723536440) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204357) (lf 3342709) (lf 1044936275599687736) (lf 1204357)) (node (lf 96218610196615) (lf 94568469331996) (lf 96218610196615) (lf 96218610196615)) (node (lf 6241689613) (lf 860268902083624972) (lf 6241689613) (lf 6241689613)) (node (lf 16577896691) (lf 76971182751752) (lf 16577896691) (lf 16577896691))) (node (node (lf 1155085) (lf 11678277678) (lf 1155085) (lf 1155085)) (node (lf 33538124898317) (lf 92366493515816) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327672045589) (lf 1004418175557320724) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615707) (lf 1098987168514752520) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182981046450943836164) (lf 954842291477086224) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 65424633258023) (lf 116560715481146) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057693) (lf 105014769614890) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304157634784) (lf 990868890010124300) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 270351) (lf 8043735258429244735504) (lf 270351) (lf 270351)) (node (lf 1441222253529727008) (lf 9150566958536455831630) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 7047274567) (lf 1004418178778546244) (lf 7047274567) (lf 7047274567)) (node (lf 3408193) (lf 7305739405685070168100) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 9002956967253887303740) (lf 4630585349)) (node (lf 7046766631) (lf 138548935098396) (lf 7046766631) (lf 7046766631)) (node (lf 7583965263) (lf 882782499154460684) (lf 7583965263) (lf 7583965263)) (node (lf 13724936103172250681444) (lf 747687700647411720) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 774704907479523466) (lf 1335408) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1433647) (lf 95669054717996) (lf 1433647) (lf 1433647)) (node (lf 134705007206549) (lf 882810541331480612) (lf 134705007206549) (lf 134705007206549)) (node (lf 14020102025499227422780) (lf 9002677717688710758412) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12282159239) (lf 92368640737296) (lf 12282159239) (lf 12282159239)) (node (lf 8120639529) (lf 136353669906516) (lf 8120639529) (lf 8120639529)) (node (lf 1008927827197329564) (lf 909824987639660594) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3178773) (lf 9002776801278559600660) (lf 3178773) (lf 3178773))) (node (node (lf 1564823) (lf 1008892084880637976) (lf 1564823) (lf 1564823)) (node (lf 116561454579844) (lf 1135024762163953750) (lf 116561454579844) (lf 116561454579844)) (node (lf 57731273269289) (lf 1004418178912763974) (lf 57731273269289) (lf 57731273269289)) (node (lf 3260747) (lf 945846087204864036) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4764803079) (lf 954870333050617872) (lf 8560280149878373056580) (lf 4764803079)) (node (lf 128105521160359) (lf 8043744272225569259548) (lf 128105521160359) (lf 128105521160359)) (node (lf 62128917192721) (lf 1044940126306500620) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147447) (lf 801734195516096520) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187857) (lf 119857706909768) (lf 1187857) (lf 1187857)) (node (lf 385065) (lf 1008900880974020652) (lf 385065) (lf 385065)) (node (lf 136354475983060) (lf 1004423674189283364) (lf 136354475983060) (lf 136354475983060)) (node (lf 974959) (lf 6936741460621285212172) (lf 974959) (lf 974959))) (node (node (lf 12550627475) (lf 774698308261478416) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648939) (lf 8043744288718243676218) (lf 103916399648939) (lf 103916399648939)) (node (lf 106390194929471084095471648) (lf 101161445752888) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3522847) (lf 8117450179329202356244) (lf 3522847) (lf 3522847))) (node (node (lf 15100813469) (lf 15033171992) (lf 15100813469) (lf 15100813469)) (node (lf 44535120453701) (lf 81370235961352) (lf 44535120453701) (lf 44535120453701)) (node (lf 2056427) (lf 1044957722653294666) (lf 2056427) (lf 2056427)) (node (lf 3424599) (lf 7231970447087142141994) (lf 3424599) (lf 3424599)))) (node (node (node (lf 79791760605869320014209030) (lf 10939662360) (lf 9003056054142271029322) (lf 79791760605869320014209030)) (node (lf 102816082665643) (lf 102265856147496) (lf 102816082665643) (lf 102816082665643)) (node (lf 133605092909203) (lf 1004403881905946644) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872528070710259417144) (lf 1098979471933243400) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5570453523) (lf 116561319690324) (lf 5570453523) (lf 5570453523)) (node (lf 63225878437907) (lf 6863008546213539004462) (lf 63225878437907) (lf 63225878437907)) (node (lf 9224371956933029675210) (lf 122606687223846) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1958079) (lf 7231970430594467725324) (lf 1958079) (lf 1958079))) (node (node (lf 51131384569869) (lf 9664593936) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570745373) (lf 1117012562409111624) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892515) (lf 945859282216828988) (lf 1892515) (lf 1892515)) (node (lf 3326257) (lf 9003001981259928535060) (lf 3326257) (lf 3326257))) (node (node (lf 10773348923200854310916) (lf 981901273039798296) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129207314800843) (lf 122608834625544) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 1098993770618060882) (lf 7584210991) (lf 7584210991)) (node (lf 3539297) (lf 8560136028093227171896) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 8560280143281303289912) (lf 1204359)) (node (lf 100617059360903) (lf 6862972507520915324956) (lf 100617059360903) (lf 100617059360903)) (node (lf 100949364644900102929465358) (lf 738667311078342668) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880275) (lf 1098955282677071880) (lf 16577880275) (lf 16577880275))) (node (node (lf 3020038157) (lf 927848737299611694) (lf 3020038157) (lf 3020038157)) (node (lf 33538124849165) (lf 9150539916047970631720) (lf 33538124849165) (lf 33538124849165)) (node (lf 16443416787) (lf 1044940126843371540) (lf 16443416787) (lf 16443416787)) (node (lf 16980599019) (lf 120952453726216) (lf 16980599019) (lf 16980599019))) (node (node (lf 85771907383428) (lf 79172353589264) (lf 85771907383428) (lf 85771907383428)) (node (lf 101717107859607) (lf 138550948364346) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369885) (lf 990885382885965866) (lf 8389369885) (lf 8389369885)) (node (lf 3219847) (lf 8560235083095773691916) (lf 3219847) (lf 3219847))) (node (node (lf 778263) (lf 8265105194513416765456) (lf 778263) (lf 778263)) (node (lf 614467) (lf 1117005965339525198) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 1044942878508122180) (lf 16040927463) (lf 16040927463)) (node (lf 3522881) (lf 7231970443788607258660) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 1597475) (lf 891820483728162884) (lf 2483200005)) (node (lf 3825541157) (lf 954848888547246108) (lf 3825541157) (lf 3825541157)) (node (lf 44535523123217) (lf 1004411577950584844) (lf 44535523123217) (lf 44535523123217)) (node (lf 13724936103172250566740) (lf 882795691481792520) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 3154239499) (lf 16913031292) (lf 3154239499) (lf 3154239499)) (node (lf 96218744414351) (lf 102266124582956) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104422856248672278) (lf 1004411579561197604) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980598973) (lf 6936714439023520940044) (lf 16980598973) (lf 16980598973))) (node (node (lf 13745439023113) (lf 8043537100045640073232) (lf 13745439023113) (lf 13745439023113)) (node (lf 136901614297257) (lf 14630649946) (lf 136901614297257) (lf 136901614297257)) (node (lf 794719) (lf 990896933328093234) (lf 794719) (lf 794719)) (node (lf 3375385) (lf 828743700665794580) (lf 3375385) (lf 3375385))) (node (node (lf 8191210140627507527822) (lf 927833887449874456) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98531217821735768226848834) (lf 12818571272) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66527500509225) (lf 1044943978019749958) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457359) (lf 8117513238520078680100) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208351879) (lf 89619862257680) (lf 8117477228414757322822) (lf 11208351879)) (node (lf 127554691580068) (lf 1134992876326748188) (lf 127554691580068) (lf 127554691580068)) (node (lf 102158438020456222141603906) (lf 1098955282677751820) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130775) (lf 891806189405683720) (lf 16712130775) (lf 16712130775))) (node (node (lf 5435957257) (lf 13087146056) (lf 5435957257) (lf 5435957257)) (node (lf 368681) (lf 8265096202707324796972) (lf 368681) (lf 368681)) (node (lf 16644833494) (lf 1099000915631702052) (lf 16644833494) (lf 16644833494)) (node (lf 2105591) (lf 8560054939110678544396) (lf 2105591) (lf 2105591))) (node (node (lf 14698373275) (lf 783705504831881232) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 113257214492744) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17248821409) (lf 1044940129259290680) (lf 17248821409) (lf 17248821409)) (node (lf 3260709) (lf 8117459186528457113620) (lf 3260709) (lf 3260709))) (node (node (lf 319523) (lf 1116992771199516696) (lf 319523) (lf 319523)) (node (lf 44535120453641) (lf 122606686879752) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943787) (lf 115455096930384) (lf 16040943787) (lf 16040943787)) (node (lf 3391835) (lf 7305793452179133595690) (lf 3391835) (lf 3391835)))) (node (node (node (lf 5033271307) (lf 13087506460) (lf 1044956066809086032) (lf 5033271307)) (node (lf 129205167055019) (lf 117659019165736) (lf 129205167055019) (lf 129205167055019)) (node (lf 8929188018558074372242) (lf 882786897200971796) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775456441) (lf 990895278289027080) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161191059) (lf 119859854573658) (lf 14161191059) (lf 14161191059)) (node (lf 102816619585683) (lf 954858786031042606) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956382669815962) (lf 1044957720237375526) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067569) (lf 9002857861673805905932) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506840682645) (lf 7896044212248988041232) (lf 121506840682645) (lf 121506840682645)) (node (lf 139100906021021) (lf 138546787516488) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990851) (lf 1098983325056270396) (lf 1990851) (lf 1990851)) (node (lf 3326259) (lf 747687703466000420) (lf 3326259) (lf 3326259))) (node (node (lf 92370051022980) (lf 119854284357656) (lf 92370051022980) (lf 92370051022980)) (node (lf 1053955576127045770) (lf 6375997448) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943791) (lf 1044956066809110620) (lf 16040943791) (lf 16040943791)) (node (lf 3309923) (lf 882806687403638840) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1597579) (lf 3219847) (lf 8560172059089269456956) (lf 1597579)) (node (lf 8486322021408760414342) (lf 100066027552796) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405532717199) (lf 860280996711710732) (lf 131405532717199) (lf 131405532717199)) (node (lf 16309182643) (lf 846758097832804360) (lf 16309182643) (lf 16309182643))) (node (node (lf 95117487743115) (lf 13087719478) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915460059277) (lf 8265123222106065813544) (lf 103915460059277) (lf 103915460059277)) (node (lf 134704470319253) (lf 1099000914557960212) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846315707) (lf 1098999263142838280) (lf 16846315707) (lf 16846315707))) (node (node (lf 954848892909928580) (lf 702640711539064848) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 15033172040) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053766869) (lf 860288695843356722) (lf 139103053766869) (lf 139103053766869)) (node (lf 3178761) (lf 9003056020057410568204) (lf 3178761) (lf 3178761))) (node (node (lf 1319055) (lf 8265123208911926280208) (lf 1319055) (lf 1319055)) (node (lf 1663171) (lf 9150566961834990714964) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 1098986069003329604) (lf 16040911047) (lf 16040911047)) (node (lf 3260741) (lf 8117414159328276348964) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11074117765) (lf 878297594512916496) (lf 8117477227315245695044) (lf 11074117765)) (node (lf 57728185999397) (lf 85769423749148) (lf 57728185999397) (lf 57728185999397)) (node (lf 6510223433) (lf 76972189941772) (lf 6510223433) (lf 6510223433)) (node (lf 139104933028053) (lf 990882084149297160) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9731956875) (lf 100066497790006) (lf 9731956875) (lf 9731956875)) (node (lf 855780147877691534) (lf 11543642156) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430134423) (lf 105014366961700) (lf 14430134423) (lf 14430134423)) (node (lf 17249050813) (lf 8117306059743079727116) (lf 17249050813) (lf 17249050813))) (node (node (lf 10330428900450345598984) (lf 6420241635954756255760) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 136351858475176) (lf 16643981424) (lf 136351858475176) (lf 136351858475176)) (node (lf 1843423) (lf 860290895269298232) (lf 1843423) (lf 1843423)) (node (lf 3375389) (lf 9002839851673342902292) (lf 3375389) (lf 3375389))) (node (node (lf 6509830173) (lf 1134999473395925016) (lf 6509830173) (lf 6509830173)) (node (lf 127008023109831) (lf 107764958093380) (lf 127008023109831) (lf 127008023109831)) (node (lf 16644907238) (lf 1099000917913403462) (lf 16644907238) (lf 16644907238)) (node (lf 3162451) (lf 6936741474914936373286) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13356032135) (lf 1597464) (lf 8117513257211776352326) (lf 13356032135)) (node (lf 1400875) (lf 774711502401011752) (lf 1400875) (lf 1400875)) (node (lf 102158438020456222074355730) (lf 1004392886789505044) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781975) (lf 1098971775351734280) (lf 16577781975) (lf 16577781975))) (node (node (lf 87970662170764) (lf 963883583041880142) (lf 87970662170764) (lf 87970662170764)) (node (lf 335889) (lf 100067235512366) (lf 335889) (lf 335889)) (node (lf 67626072629275) (lf 860288695038050342) (lf 67626072629275) (lf 67626072629275)) (node (lf 2056439) (lf 7231952416195958210572) (lf 2056439) (lf 2056439))) (node (node (lf 33537051025429) (lf 9297942718657935556624) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548349) (lf 1008922871206674504) (lf 1548349) (lf 1548349)) (node (lf 942181) (lf 882808887433527356) (lf 942181) (lf 942181)) (node (lf 3211559) (lf 945837291111841812) (lf 3211559) (lf 3211559))) (node (node (lf 1368227) (lf 119852807815192) (lf 1368227) (lf 1368227)) (node (lf 57729259970569) (lf 105015708942344) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980467885) (lf 127550328922192) (lf 16980467885) (lf 16980467885)) (node (lf 3539291) (lf 8560181056392919564330) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9597722763) (lf 963877533110681628) (lf 9003056058540317540434) (lf 9597722763)) (node (lf 8633913990596238000266) (lf 136350717116456) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51132995625029) (lf 909832138022010900) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114409) (lf 107757508788232) (lf 16712114409) (lf 16712114409))) (node (node (lf 14161240211) (lf 136352529055856) (lf 14161240211) (lf 14161240211)) (node (lf 837769598262853778) (lf 12214403126) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6241869909) (lf 860288695306485802) (lf 6241869909) (lf 6241869909)) (node (lf 8658034785) (lf 8117450174931155845132) (lf 8658034785) (lf 8658034785))) (node (node (lf 121508719730837) (lf 981863889644355600) (lf 121508719730837) (lf 121508719730837)) (node (lf 138551150198940) (lf 954876378217087054) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047258181) (lf 1004411581708681284) (lf 7047258181) (lf 7047258181)) (node (lf 3522871) (lf 6936741473815424745508) (lf 3522871) (lf 3522871))) (node (node (lf 56627600613383) (lf 7600815248872875294748) (lf 56627600613383) (lf 56627600613383)) (node (lf 6241787979) (lf 122609640030216) (lf 6241787979) (lf 6241787979)) (node (lf 1076488969238724782) (lf 1099005865245966440) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3309929) (lf 9002893914660080746552) (lf 3309929) (lf 3309929)))))))
set_option maxRecDepth 524288 in
private def p26217 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd5a090c54102410ebe1cd83aea29b0e148a65155874245520fcc1dd03f144be2e5912ea2030e7c8805103873e440a884c61f221143c61cf90f0a1ef0e7c87b40f3870a03ca84fc523213d42a602290a885830e2416042c787120b1a0fbc1dd03ed07ce0ee81f288571514215427983c209e213ec1e104f909ee0f0827aa2fb0e7c1d744ef8a8213ba1d4c39b07510fee1cf83fa87eb0e7c1fa43f3873e0fca84ec1e3213910962a284248847151421144298a8a10a218dc38706350c7e1c3831e86430e1c1904473874211ca1aec38506b90d561c28354843f077c10f421b83be086a110c1df044109fe0f0827e85ff078c17f430383c60c0a23dc3a108f511d61d084748433077c10c43cb873a0f2a262c54309890c761c3831c860f078c183430183c60c02182c1e306090a060f0828087930e741e443c5873a0f121e3c39d078d0fde1cf83f687f30e7c1fc4479874211e227bc54109ed13ce2a084f289e3150427844f58a8213d284cc39f2131156629f8558879b0e741e651518742454289dc1e1227544ae0ee912a831b078c0c650cf870e433a8bdc04107550c5e0ef8316875b01141d65179827a45de3f38739902e1ce28bac0f7023d45ce01c83a68fa3011408b477d8efa1fb43e8477b902e1dea8b8c26f06a945be10c800b03ed45b6319916b874e1e84406516981d62a0a8b3c4a502354596399880ca2c7055409051618de60af40db43cd80be169c1e6515f8192031c01243a787260e9a8aec5370e0e15328adc6990a461b2223bc3a108ed45660de8363028205c2824c48920911d1e3cc8746a23f0514349845509c10d5e34d83568aa314dc2a84815902e20524d9c32f06620ca44d95051a0a2447c0b6816f1c01447e71481691c25414670f8e0902d639da817cf6f20a2121c83e4a83872600e4086911f074d11de30f847693af2a0c4eb50219e9240bc243902088ef040423b5157807e0aa40594359870a0d62541c32d064e2a0a4ebc9d7064a26f28aac0f708f1454e2a1853f09a545462a0854308e516962d285a10de50bce0ed82f2a29f0e8407b8476a29b1a6c1ac514b874211da8a4c5df0af5451e2c7804f0b7601b48a2c7ff0e4b1f843925143873a166c1e4514183be167410d435b870a0d6a89fc3850d360d6a89ec14b031144ee2ee808d04fd44e60e680a701bd0b161c482c4a26f15fc2dd426783b201d41335135858217de2fd85f70af509b60ec807504d944ce1ef857f074d40fe206840b080240fa898c0d501ae381a584d131064e0cc4584513193a60ca44e3512f83b201f4136512d83ba0a940fc47a18fc21e82895c04703ed44a607680370912432c398810c8e671f8439947c58b0a07543e287bf100620743ab880903da0ccc31941f9807e07e2893c683068144963618642a2471b14890c4a30c91447e3d187358f161cd288ec59d21f5109e29f80c5084d446e06180dea2331bec1c751178eca1d4288ac0e30e5d444e87d87090de544460e890f88cef19dc34386f28ee301f413540e3903a1dc206ec0e3033e0372887c1dd008607da886c0c501b5442e2bd86390bc14426080847a8e431c843ce5107805e00a477e5105804a04ac17d831ca207020c1fa5101829a05241fa50ff834206cc06d50fd8fca1d064128740a1f71a5c34a857aa1f3030c07041f58baa17fa059c1dd03e902be057800d016508760ef821ca1ef020c1fb50f58c7e1702879c14309c542ce2a280cd216543c604183f8a1df17442f250ed8f2a1fae3f687eaa1d718fc364418d8c3e0404181418b8316066c0c650e9892203ac08750e78b0207b2872c22921c707ac870c06b21bf1d4c390c81f0e4143763e5882f0e6d436e12081eaa1b31c4c3cd50d78d8e17a286ac23b050a07aa869c15b021d43460ea828b03dd1c6638c880b0c69433e331813306391eae3d5881d0ea1433624480ed021d432e2c281eea1930e6430380ed08b9431e08787318eae19ee40187308ce319c433d86f2a18b1a9c2ef862f0c0a15ea861c1270c9a430609f866f217f1cec3f68818a17b12ac08d4813824a193c189866f0ef220bc40941218d3213ca08dc121001e046a85dc5bf217319d485bc6850de542d604185d107ee151421486d90dc21b242f047fd873e1ff218bc59d049e0c5c02d821e8ffb177404683f681e71a8c1ab40f181e603c40db475d8ffa1d72859c5fd084d0b0e1c482c2a16315142fe842aa15f151421347a5903a1eaa389c7130f491ff640e87fa875b0e6c1d64765903a1d923e1c7190f891eb62c783ba8e2f1c5c3fe47a78e2e1e9a3b9c7ad10221f0a3afc75f103e1dca258c81f0ebd0eb625883ac857f0e2415f50ad8ebe207c3b350ab8dfa19b2854c4a9214f0e6c1d650a5903a1d721d5c39b07551da64088768a14707740fc50a181ee126408f4131825a04c4012412b825e04ac012509f8d320534279509d81ea0c0a84dc19d034a062284cc149029a0fe284bc19f034e062284ac48b08fe4052849c315067907ae0ea81eaa123077c2b582f90441422e36e86d502960d6242cd08b113a0b4442c498ba11e262c5b984471305262e21f8443085a262a847c441211b11142178b54a1170b4c172883ea113015c02d81b6875f01041d75087807a047a842d085210e00a40168ea0a10f421470c80331c0142160158031006e380a841c1cb071d) (q (ReplayFast.packedGroup 6 0x2ab62d88aaca3cb04cc26251e3838a04fa8f0c64d0cd9477609291dca3bf118426b51dd8dfe45de0e29176a3b7002c00a80b0a3b30e140a581b6a3af14742ac51d58bfa033421451d3810247462e9827ca3930ddc8e4513d82964532294c529039e44f21a4c14b0691473e026820aa21b17f488651cd857e06b419051cb80c604fa8d7c7b70fd1463e07a82fea30b11ec259513ba2be0b1288ec3a1073e13c2886c0cd05894416859913b15d543f600b8116a1cf1b5436c84f51057069c857414182821a4441581728e8f01342c890e68d5b1d1c3564b4184e20b0a59fc14309c12cee0d384f4965f083416082bf0dce06b418f4b2384de2bae06691048293052459f4ac1839a0382078c0f10239202e0e8910c829346148c78149039a202c053911c94ff053428e8188945b03d408e46fb814e03720a4c14915820b6c59f4149967e463c40580a50df628b40a48b3b03a21c2c2ac8525165e429c08d8b2313a622d61d281051e9505268c782d315d60b8453f8705101628b40de850d0a9e43f40a446fb8bd228b45a0836d145a2d0437d8b3e9167069c070480b81ba463a37dc6fb037a463c1698aeb101646bc8888b3a901706f43f78797071e22d445982e105a629fc4058aea8fcb1f5c3f251958ba6179258ad1a1074d0bde10b82f700490d26137913e8293030c1a488b51166023c8d98b15232a09bc37082bf06b6083c0a79190828f051c0a480248f6b1f5c3da51c9829644fa8e3c1470226061a8e2c4ab0239470e07b84990239470632d86f2a37f0f8c2f984168c33186437951bd8086428a8ddc5bb23731c5c3a951b78e221d440f7519384de464c8dac1a7227d46ce0a0836302e546c615180aea35f143c37c854ea35b1b841ad519b82821a441a6511d958243e41648aeaa237174c13d497183961c1c2a84349869244740e78b3f233625c416d82d315822bac053911aa3531fdc3e784b8a23f1c2c88f519b85ca2cfa88ecb3f06922cec8cd911d06f246a288ecb4116762cfc28582e512e2072c381911d06be22d4459854f05b60b4c3f78ac115d61e5c4059118a357072403191778aa245dc09f4349967e0d248d4c2db1581469e56082d912e146960a081730e821f942a551a383da46863ad87a2a1e71a4c1f184e28693463c1a48b3b21e62cfa8cfc0a501b9202e06183231612202c10681f104a544a61c79129027d202e1918b09041a0afc16282710dce04ae095831e86932cfc8cd918f167e202c1ba8b15145a14341a44419817a10621a4c705028206f488e835f0a9e1f8c3f782d30f061e5c575908301860c8c584820d057e0b1412f86e706920ba418d518fa31e2cfa405c80b0705467635284f6a337112c591480b90162cfa8c8c0a5013e0092405ca2d1682464459d850f0df206fc88e835f088a153c3f287ef10161e5c3578691162a0b4c88c82e515d625c413780c3057e08345845199807a02aa8cbc2ab01b90bf634f814f05fa0d728cac0c3232709bc1615191967e43cc8c7c2e512e143ce16990f290571abc3a3c747105546360e880c501c1462e0619138a313053427a51878b4e0f2a06dc1a701b546162208b22a30704140b8473d8e7a1f7a8c0c7950fd615428b8c0c30585447e294911e8ed71dac3c95161a1da153a8a3c083016144d62f683b3083144ce0e88558a2531cec3ca511f839e156288eca7f05c22cfa882c5fd058543ce8888aeaa1d71f0c3cf50e990161aba3a6c7a10e99439e38d874ca1cb160c8b650d58202187c18250d18016005c08f50cb904e1ce409f49d7871245824d9c387220920d61c4913490670f648a34831805a4392409c32b102520be1c29170905b14e488f4825805e44ca411c9b313ad207e0ef911c903b075489447718b961dc240bc53921e51eb61ca87ac902300dc86548078b0a43423f6c1d521cd1f8601c90e88fbb1c2487547998b024352178c1db05e1079e0ea81e684d30764134426b83b209aa1f6c39707d9153e29b854e876f0e541db43bd872a0ef2105c1d70415081e0eb82068413075c104420583ae08120f6c1d503d907a60ea81e883df07540f742f583b60bd222dc39908b50ee61ca83b887770e541dd44578732115a22fc39908bd11661cc845889c714e427144178a7a105a3a5c7990e951e5e3cc87968f0f1e643c3477f8f321dfa39ec7990e7906663f681988e8b1fb43a2478b8fda1f7239dc7ed0e7500263c580088edf1e2c3b7475b8f161d6a393c78b0e4d1dde3c587768e371f8438d472d8fc21cb23e3c7e10f8d201640388048f6f201c3db476b900e1daa3e7c8170f9d202e41288228faf20943eb47f5905e1fd238ec82f0e391f5641787d48f9720bc3e547b3905e1eca3c1c82f0f051de641787789007200c405478990061e223c0c8030f011eee40887ba8edb20443b6472b90221caa3dcc81f0f711fc640e87f08e23207438847bf903a1efa369c8310da51fe641a86d28fef20cc36947f5905a1b4a2b3c7f50acd1fce3f985668fe31fc42b3474f8ff2159a3a6c7f70acd06663a681988e971d3c0cc47498e96066238ec7490331002638e80088e371c6c00447158e2a0022388c711001145fe02284ad214d138629c84e0896f14ec25b44b98a7612e220cc53d083111761cc845c8a9b14dc2a645498a6e15222a5c5370a95458e2a09162a2bb072c8ae4357870a) (ReplayFast.packedGroup 6 0x19ac19e8d469bbb4a5493f8ddd070e2c2419e8d569bbb49fc01d86dd0dd61a34602804f07a64a6c11181ed0eb21c9403580d71bb94a6e1c38338a2d312448b4527f870e49fc94c86672516088c19c528b80764a2c0f65299870e0cf294bc04f00d949fe1e8858f00761b741c386eb0d1a052493f804f048207b43a887530e261c5c1dd85b9085e4a4e5848d4ca4ff30243358bdea2430e2c6ae4da38d8244825f8c037027608f48fc421b8c464a5c01d927f17e2086c02783d31b4648ec6ab823d253207b468c875922360a8c9495299870a08f493d81ed1aea1d64361837d05564a4e3928c4f24f303440354da380760e4c1c38241252607b493c86c10ea6209438b847d244a199c19e86451612184c6aa847f1aa1086e311927f00760e4c9308db704820f7c0f687590f42209423e8da31a1248ec9308387071249ec6b186c30c8e09742b5821aa4f70e141a28b0c9b47446c1519277186610146d14bf1a4c230145f5929717e208fc91d8bde97e30f4493d803b0726075437281a9070e0e240f687510eb21d4c38987a10e2e0e9c912847d0cce192432286c10ad618142b8861304421fc42798049002a0eec1fc83e517e14a5e9308d7b252b365c5f2858f070e090401683d903da1d4c38b85bb0cce2c2419e8d40a527163c12083d903da1d4c38b85bb0cce4a462f085710c85127e07b849f22954a3e0bf817b1996103c60a528d8016005c08e527fa50a498469d927f1a724a341208bdca51b4a3c01d928d03d54a3e1c28283223633f4145920d1a414a361e887590ea61e8438b83a7244a11f433386450c92184c3608d3508fe34da945c7530e2e4892944cb1503d934b61c283870712086410d80171a594a1e027813b00d94a161c2838707124a0e18082ff0ad6005c110527f870a0e1c93f5281870a0e1c6ce922f1a4549fe694922f1b7549f60408280a4f749842c78beaa4f300b43d1875b0fd949de1c2838924eb17740468280a4e700b43f6527180160eaa937c24b221d499e00790a6a4c7199c19e8d1ea4571c443a881ec9a5b15ac18347ad983634b41d487ad075536c62c091bb0fd90d2e1a5912e9a1733441258d5692170ca44854c0181d648aa3d6c47d24c20e141c38389001600340078027008a011c02082190442088c2b4856b0b12167414083070f5a30046db8d0918f632d46948581051a03ac0f587590e66043c0b584a11b6130066428385070e0c1c1c4828108fa342c5e98bd917ba0a3407581e70eb21ccc087816b09423002685c385070e0c1c1c4828124c60fe4685840700ee49bc93383d9094237d2933c1d5009e0e541c28387060e499c3898711077a03b407584b508f634d2937c4a1199549ae3a887590e221ccc049810e8f5b0e141c48281189e30cc5e38c1524d60f6402783f70fda10443a887130f5949b63e38758a4cf1c7c3a8806b012e480a696d2670751342e63f8da31a162fc465c8d2d072a07641468075009e03ac9349202a4d7313c6078c33184230e45e38c15183e0e540ed80eb009e01f43f692698e361d62933c1b30dde498421486dd03420eac02090ff131649962508558a4c71b940d48495094213ca930c3870712497e2d3805f0441497601b813b2455496e2b48015044149662e890f0a4af00540555255962a07ba1dbc58f076d494e27290f0a4a3056c3538380a49f1284853462f8eae200c317524d870a0e1c080861f060d492e2e885e0a4931a9c2f0522d870a0e249165247808e429a88dc3850712446a671c10d19bf0cc43194cd9821a45943194c1b99b2306a650c2d115d1306e66f8ca1070a338c60d82a706f948be30a830099c7337c6508c1b18c349141c281a103520a9c363922e9837337c650924518c206840d4838919c6306c0c18a1505a628aa922c2a903f1306e66f8ca1070a05a41b1836918360aa455b4cdb86c62c5a66cccdf1942010c8518387070a463c66d8cdf194206cc0d08389248a336415382a919c60d1457082d101b2258a922ccdf053a3282921c4af02fa046a920c72b0ea9485e23e83a8a427484c0f64cdfa42e337c91fc387247b1a2c19e523b870e48e6341833ca46f05f484352358d821922919c61324631b04323522f830a0dea517ca2106ca28ba66fccdf03ca095a916c08104f148ae08687310fd948a61ec858f009e0ef2913c037021a1cc40f6522587a2163c89b52238976453a910c4bb243f166c1e5521d8c1a03bc22d4ae395c60b4c590521b81ee047290cc38715ff2bfc19389c8a42f07941298cdea42b07bc909c6332423200c3ab520f870a0e1c17f800f03ed337e66f8387071229b41678adea41b1b0c1be4cdf870e0ce466f477d8efa12e266fd20919bd482e1928a74a4130c9419389b0a40f0d9458652058ef21e328d0d1a103d511be2b583c908dd41ae0f081df058111be23784c48c3b11541f184ff20d5186630e8618968300948af8b40a40700dc0f3520185860b1413982110af547fe2e985e0a3fb193409384b8a3f700b411e858523f301b48fbd0df03d947d60ab86a509e502fe05f80c1004947ce1ba913e862719440948312896f049c32684b6a3e306ec8f7c51702830d9c0a051eda3da091c11c8f92a3db39b411d8e32a3d71f9c3f48815100a1b3e33786cf0c051dfe2a891e70efe1fba8f4c0810161477619591dca3cf0cac092864f0625))) (q (q (ReplayFast.packedGroup 6 0x43407580ed17ba49345fd406d8b0600ec0f687590e4a1ccc03683bd979a12441de406d80da086c1e980ab18f6056c2488110906732bc5f28c750b0a00b409d81ed0eb21ccc3928069019e034461680ad01560a0c0ad881d020e362c075924d1a451cae10c838707121674110801700164504111824d0e5632bc41984a5023920ce2c28be5005a07b43ab88030eb21c9400b80150092002c419884100d2033c4a280aa90831614420894582f64482420c11908fa046424c8d8b0c0e337a419cd910b0a2f9401681ed0eae200c3ac872d002e002c616829301a220cc420809b02b6145c08c86350932181c6c5484180ea01dc68192771b0120ce00b800b05dd1cae1c383890b3a088400b80150092002c8a08223049a49841778583077a00bc31383a7093e1e8c067875b0e5607b40688c148e5702b4055828302f607ac391c38b1959189e1e983dd1b510ef62c18bd317d600ec0f687590f420ef41d3449f805e0e9c390806a87cf2fac1dec3cf17e90bbe23e811c84f30ab42e98280843701b403483d301a230ca10cc387071245041278d41070e0e248a0824f17be0934655803b044649846a383d30b3a08840248587043207ac3ac872500d6035c6a6421985060a1413c8cfe81671eb460d9261070e0e2410d92a10e4602cc14182190c4e088c1258d4117be351c94283930e56163c0278d1f03b6210438983bd096a0bbc2e485690ae21fc411086090c1a005c6ac8d51092e452a177d2611a8e2f7c0278713077a12d40ed8d41005e0e4c1c38389106635641778073002a1c4411080ef0ad6354424f80eb18d90bbe6a38713077610443b281db070a0e2414083e707ee33fc3f88d4b00fa44bc1778710906749846a38bdf009e1c4c1de81db1a8200bc1c98609106631b43f883e7096a076c5ef92611a8e013c6a0802f07260e1c1c48073002a006c110856b0e2203bc6a8849922952106017871f055234e2419c60903b60e4c0758491074e1e6c38987f10e2201cc1f3c38507120a046a38cff0776172c20883f71a9508660ef8387071245bc93087231a5a1cac059928504322f7414e82a717b249ec5f1421981664a1493087231a5a1cac10c8d29053a0a9c684927b1ac50866059928504461c8c6968219254206cc0d088330552036461083e701a22102419cd2d25421c8c11180b30432076c15483e68fff1914333913687cf00bc930872b10660e9c3ff83e69067163c1c3879d0e2e35d21f3c38708fa2514027858f005e0e4c1c38389244a20cc3fd813b0e26303c1dd811d0822039400d80170e2208841f3856907ee30e23ffc58f24c21cac1c387ff1aeb251489b47ff809e00bc3ff872524f134b6059872324c235ec5f2804f07b209243138d2d250a1ffc69187251aea30b401492789aeb0a9414d8d5d24f6340a313c1df070e0e248b74219870e0e2400581f1043102ce39192a124c202cc111824b0c4e35046bd8be5009e0f6469687ff0e4a428c013804300da04ec63a4d2da4c235ec5f283d90b1e092c6a08223254216ec335929e8c4f498439586271a5a428c01792610e5602cc1258223008600fc69c8d7501a2303c9438c329aeb01ac038804f027631ea69ccd47184a013c93c4d2da14609e45ec81b303420e2401f8bc701b20a2468cc94105a22aba395c3d107be2faa313c627004e428a313c27924c202cc111824b0c4e1cac2f485e50d8217446aa84031a951cae39388010e55342e1c38b088e570e1c39589458cce2c22395c0b304460e1c1c491370b12088400590a28c4f1c9c3d183a70dba1bac34681f910020e4c1c281b303420e2406c872b1ab22f7c6a38cff184a163c91281d9051203443138945127e09943a7472b8366068406c872b080a342c6dd8beb1a1219ac14480d112a1342e912866b21de3742395cc3318aa19ac91247238e464a943958d18923b15a42f3472b8166079468590a3180a06cc0d08043007e325c62780d902760a24068890681670e1c1c48219001602ca391d2a11b2e4a9468c81d924c236dc60283d3009e00bc1c981b303420a0c15382a91aea313c06c807501a22474035871f0e461c9c388872b0f46039404d83a702b605a423e8c970086047a48ecc4f180a03446ba8385034206a411182431a5a355c69c926f068a325c0c18169123909e61c28387071209ec92d8278a5434a849518d19254b0a7488d52a3a542365c2c18dff24c236dc60283d3070a4a1469c927b1aea0a9c90652a1a4c215fc2be8d7b17ca0f6494fd29f2542446c68181b30342491461680d905122502950c2a7053a3574681927b25014a7e5f280d119a34914616421b8f5a086c66885810afe32ba668cd970b0e334210dc7ad0436306a94ec2d114b14a562b485e0a4ff15c42f05209a17e04f26d6c5d121ed0f9636086408437086c65783e51b5a1a0c10d8caf24c232d466883d1243232aa6eed20914d936b61c38b091b590f96668838719a60f940a4866b1b5b0cf465543e5a50a329c669860903b6334436e83870dd6199c346833924c232d45e9804f005e0f442c78393044648943fd87ff0e261fc439283bb0b9201ac20883e501a232e487b8c14843749841c38389043637746db8d7b1b760e4c01d927f0cce2fac12083df03da1d643a987a10e2e209489b847d090a12442c48dad18f6088407b800b023949fe93083870292) (ReplayFast.packedGroup 6 0x3052028c1d700f201440044adf95ea331423e838515be332c0c0837f0d8a334c2488c5b01ee421a57ac4852476334a56fc48d18b600f456f4a1f870a0e1c57e8363143d2b7e0bd90a095ab137422e476d81d600e4086911505e51bc636186f0860f0c1c60a43e7840e158c1794307994e01b418583870712251465282b115bd098618383e7182a49341c2838707120bfc8c78301003615c430a8281194a1db413086f185560df2130ccc5195e316c24383850de20e24155837b0302427c66584b324b232e426e8b4b15ea098456a476d870a15c41c48281194a33146578c5b090e01b465682b1070a0e245728ae109660d941b18aed0a56285239ec13b0e790f9e67f830707ce33441c98bfb249a01b495292451886307c242876d184a483c1118251178e313c02688250b220ac43cd8ab1a14a08223b6c3850eda0a9c630837c8edb0e2c614473d87be2a0a1f3ccd3248a3152183c2e9060e161c2c29280860f1cf45fd8c1b0eda0c1c6948c1b17f61cf43b68307181e4934621848701da2ee401d860719be07b465a8ce2860f49340368ab1060e37ac1f38225090e03b45e1803b03da338c3ac8733021a04ec60243e799fe37fa183c06d17a6199c6878225249a342c1f3803b070a0e1c0f687590e660434087815b17ba0c1c30a8c0902761a2c6ac4d0f80760e141c3849119be07b43ac87570e66200c3198605060e03948698bdc9a17121c33f8dee97a749345e98487092233fc6f74bd3807649341c3929919be2f4c0f687590e66342c0ad90cd16123542685c385070e2f7417f4bd399be00ec0f2806d03f60e141c383e703da1d64399810f02b62f74183856b17a52f76007801b01552ac61c28387192e0c045588c6d0d162f662b585be95632ac41c58c70956349341c28387245e322c64d848500da0e24155922d015e31940c082b1050a12cc558476d983600ec5fd924d00da343c113876d191633fc64d84850c0e07b43ab88031a151db60368d0f044e306c01d924d070a0e1c0f68757100643fc69c876d090e2f623b6c06d0076089c0f687590eaa1db43d08bdd074d0f9e07283e697bb01b41138d2d019e01b42b8861517ba378c68d844105620a141734d39892234b43028d0b8c66199c6854d2d870a0e1c1804d0f98362fec39e8cdf1a1d34a667f8c549a1f033c01d924d070e343c6948d2d092234e491e8dea9a7307b43a887bf01da338c303853b08b534b667f8387247a37fa694c03b03ca01b40fd8d57177a35445ef848719c6013424f8d5907a6351c33f859b17a5338e67181ec9a1f325c91f8c6c9a130f7424f4cff870a0e1c9174cdf844a01b260dcbfb0e7a49340368bbf1b1631d401b8c1b19be2f8c671c607091203b41cc806d03ae1d443ac87570f7e1ccc401845b08ba433408686330c6a1934093868f0a0e050c0dd86f50cde430c40c804d0f160664388807b09c5337e3038489006e03b4036822703da32d63ac87570e66200c6714c1b85d24a025fdc385070e463a132c20304ca1fc25f1c22503d92f761c2838924f92f4e12985c4979b12146a8473d870a0e1c8c7873c902f19ac319473d979a49341c283870e7a322c40b8485245e326a40bc03b070a0e1c1c482ff0602006c2b8828118ca205c1d387a30eb61e6240bc3db19091cf65e6803b072601b42c8822b249a075c3f687510eb21d5c39987a110062f4c2488825074e0f6c6ea87bf01da181c866810d0fe2116c22e86330c6a06ec09383e90d1e141440b866b0e7a04fa5e9c385070e2f4c9178c5497a700ec036822b0fda1d643d08bd317ba0e141c3838901020a042b8830097bb49346898487074e0f6c6874bd3807601b411587ed249a0e141c38bd317b348bc6f74bd380da16441c2838701da121c18086050c2a0e4c03681d70ea21efc3f8845d0b96136c92c8dd0979b49346c58399185a01b42c8822b05d2075c1c2838707120bfc8c783012502039400d8c750c0a15c401b848905021fb468187510f7e1fc422e85cb09b649646c04b438562340a4a2c3850712174c93e47ad8b1e0f54391c6010b711c86390802f005230b2390cbe5006a2f1a177c28517b1086e309914a84330c9c4a140b3870a0e2413c406d98360e1c1c487ad01664504126821900da086c39082ef007600bc5e942ef870e0e242ce8221002e002c8a0824d05de334c391928f0956047a419c32706622d0a177c587070e0e248a0822303da1d643d0838707121674110801700160bbc8e28c0885df0e1c1c4859d0442005c0059261106636ec1e982ef074d20ce1c383890b3a088400b800b23891c8610d806d070e0e242ce8221002e002c8e28d9c843701b410c821b0e411cae33f85be8e4336741c3872087cf03b44a2421b870e0e248a0859d0442005c00a80490016088c930872b04361c8464d421b8076161c0f687590e661c943d08833074e0f9c086811101d603b40ad894504362f721f3c13b07cd25161c28387249a0c1c30a8dee9067161c41983a517e120ce1c387211811086e10d8069019e02aa395c387071245041268cd30e4319fc584406d84320e1c1c4859d04420054024800b2282088c12692610e5620cc2c1806d196a2f4c62d83d3005e04ec2489297077b1c841d3406d80da0ef409d8c7b07a64862420c6670c6501b62c1803b03da1d64392873300da033c0348bcd0922)) (q (ReplayFast.packedGroup 6 0x2f8a1a3c587007630846078c2918b6315407581ef0c12098e3a887590eae038c399880305ea1f840b9c3670c6905060fe820308fa01e4130817304c60d1c6108c0f028231521a3c26308fa0a2c3ab88030eb21ccc2c3803b070a0e1c155834706f60df40ad86a7021e03ac69d8d1f1612199c31b42638b0e00ec1c286f104c50c3e2518d3685e311f408780ed092e34d2145c58700762f8a134c47d092e128c6a88d5504cb141457a426380da30846078c2501d60c2c11381ed0ea2038c179860d092e310a0b9c07903fa161c01d820308fa09841318c21181e03ac0a08c5505161cc417841418c1203ac1af8587007601b41328283054207bc60f87510eb21d5c0b9822501c61ccc4018c0105ea1f8431a863303760502132c26900d9098e03c81fd040611f413083470702098c69b84091a61098e1558265061e161c01d806d0712098c68d828505622aba177c38f103619b2131c0eb05560c3c036860904c61d0c11482ef03dd0d1e1558c1b18fe0ff4642433b892634da178c385070e07bc0f6828304460df431f833a851711f41c28387021e056c17841fd840611f403c82611a4630b463a828b03f90bc61bf863f06790a2e075806d055609946ce860904d308941314265870a48320fecd2300da31d4132830b1a8203ac01b8d5d05e22f8c2ae855f128a340c145834524060bd40fe87750ed209a2178cd5d1a4631d4075803708fa0e1c3ac87570e66200c087816d1b22128c6ce833d0b0a1824420426580da08940758037082236741328d5d05e231840f342f181d611f43a8875901c61ccc179810f0c1a05b46c5849b1b21099601b80eb00da0d1c103420380f2098403682650406348c6168c75061e00dc0758d0305e2337c15882068823161430481ed05e60f9e0718750840f0f9c3a881ed0abe156c179875f040d0f9e85280e307cd0bc61788c2d04c2348c036830b1a8210446ce86830d861922208c48f1b220e060c08380868f0c3c5a142f1985a0bc41c48ae485e30c3c176cd03056201b2131c0370b0a1d0c0f6420384ca01e4130806d0076161c1a38c21181e03ac1318c1f04063094185822703da1d4485280e305e6158c302860d0416310c024805518660e141c484bb0796452c2b4801b0501080e101848d0922312462a86c517a5080e1308c2104c6307c075858700760e4c0368385070e0e245808b0f15ca0bb40fe81ed0ea21d6c101426381d6098c0368385070e0e245808b0f195a2b92131c0eb0b0e00ec243848d0922310c6248c550c26098c61286832245098e036830b044e07b43a890a501c61e9417982f10aca158c103820b04c6012402a8c3309760f1c239841109b613941f68c38868f0d1c6048c69091a124469b8ca71a7530261a38cb518da3024246848b08fe325c64d8c91191530261a38cb518da31ec2438491181237ec6fa8de71923184c33f86449813124424380eb196a161c01d839300da075c37781b319be07b43a88ca71bde3024026871100fa37442729253220615c423984bb085131ee0368c91194e326c11284851916161c01d806d03da32e43a885610b1216543d28c7b09760f141e58411002e11d426d84e518fe01f41f64c6d80da08ac2c88cbf18da324465c8ca7193532e62c3803b072601b40eb8609090a07b464587510fe217242e5925318fd31b603685910456161c01d848b193648ec636830b03da1d448528cb8997f01b4115858700760e1c246849103da1d448528381030237ec91c806d0b2235541858cb98562081a1c0c385070132d61878c65091a124468a8ca71a350d1e15583468e870e143ac87570e66200c08792510c690d1e1c48ae505922aea187c29f2459050628b86f5028105ce30480eb0ea21d643ab80e30e66200c17982f50fc2043431a863306160c3c1a381bb0a2e1bd40b9866f102a1d0a656c2630401306e2e885e70d8e306c64242018b0e00ec1c981d703fa08049154af581de2bd2653c38503021b141bf4af58c1a1172132c07904c22bd46ae8c290076161c6908c7117c61d441c989451a020994243848d092235b46b892331aed099603681d7070a0e1c1c48b01161e2b94176826495eb01e413081a103522bd46168c21181e060c01d858718b607bc3a887590e66329a101c06d03ae0e141c48202994f03ac0368a1f061630946538cad06c60e4c03681d7070a0e2457082010e2201cc0594203840608043a787110b9201cc1404cad870e1f8491c8c54994f0e14652cab706c6283a62dc2830516446c60f4af584c22bd462d4c6185060a2c9168d0298b70984691806d070a0e244a28d03060f0d141834c4f85060a2c9168cfc983710246484c1585aa08225f1cbe300d92bd657a838507122c3c572836106c62aec51280a716970b444b44af595ea31a42488d3b090e34d4309848d246234da57acaf51696121c248848d128a346c68992331a293016341864497a71a0c3244bc78d1616fa5a5c94518c92bd61a28385074a2c3240dc797103501e61c28079195a09846538c15128a32941a2806d07120c1e1588ae080f309846538caf060e32ac60a838500f2316c56fc17b07030aac1bd4079982a2b7c57a880d1696334c304807907012d2e1c286f095eb30541c2873315ea1bc46694af5870a1f8403c815b06f50e062c183850c6a1a9c1c081811996102465f40798556) (ReplayFast.packedGroup 6 0x2f2a305c3a1221109b613682230ace08ec60c4567854e07ca136c60b056a15fc2b385650f361e8c3ce826d214a038c39a87270eb61c5c62682e90d22304c3578c270de21c6c0f68c188e3707cc1258bcb183a164402687158b72305403546f185060a9c0f58c188d5f199c3358c590d86449432486050c26185423e8c47184603b4179832b02191aa633384d68d4b30dc1e68c1c8d231294199460b807600e460c8c130b270a9c8de45678aca09b4626833308fa12941d38039182515962a08545069717441f943338a7e1504363852c85d315fc2a18545244a30dc1e68c1d0b2216ec15ac3df179509b6201840f187907fe25c83d90cdd0666352815706b5058e15580ae8247182c34882f481b7017c8c340918336036a004c047075200242508e3f081a38f2029c31521220c0a004c26d0c0e0ea423e802703aa16140ff809107760ad41748009051a20443a887590eae1d943df87331006117486686350c6605740b586f50d1e1abc41488210f161e0c1a584e28013009c0ff826d0b0a0ea423e80910776075430383990012204440e87510eb21d5c3df87331006117422d90cd0c6a18cc29c812702c605740b586f50d1e1934357882710521f3c3c584b909c601dc38d80530331002615a802703fe09b41d4847d012200243038041008a0034141856502461ccc86686f104fe0d3c2509050824716144068122856b009c0ff826d0b0a0ea423e80910012181c00682b505060a34199856585061614303816b021e179c39986a7101a18d2199c47d06661bc413f834305ea038c4048122856b009c2c2847d077607543038811103a1d443ac8757214a038c3df87331006117422d90cd0c6a18cc29c812702c605740b5868f0dea193419982f505e60cac861813f0e6e1de43c187cb0e3a1fd4189919b09720ad42c9822b076b0154104433389423982048c1ff04da16140048607075211f40228027001a0a4c0f787510f7e117426d83f91c4a137404841ff8752011407684a11c52103471341238c6a1a9c2f34009875201142e8800901da38942038091894238a2004c3a904da1744303847d008e0114013800b0012386471281d50b0a01dc09187510121048e2b485c907321efc3f8871108b612d41da875e812307bc14685d31c3500261d485d1008e15941368585075200240ed85c90c0e11f401383990526204440e87510eb21d5c07187bf0fe21ccc40182f308b6433431a8633065602440b186f50b1e430a004c47d008e009c3d0881b0b0a0eec091875b0012204414685d31ca5048e40d8585008e1e842b485c90c0e11f401383990f92203c3a7845b0c66199c048858f076a49ac40881ed051a088c2e285d31cb902460058569096a0f2c2e88e85080e1c52004c0271036161423e83bb008e1e842e4860707321cd43ad90cd021a20440f6816302d60a340488009024607fc2b388030f8618d4319845d0d1e1bd419990cb0d5d07fe1118569001607fc3e286a90ba6393c1878e448d5339ac3548e508f8b181c23e802700161f1422d84b5076a0f2c38a481b808e17442b247a183aa07642e98e308acb38ec20385648e2b128474546f18942396a2b2c4a11c7d09b63d08e93008e390c0228e2d01da0ea423e8027001e003422985d107f2136c40d87650f7e117457a85650abe181473183bb1cf61c543788e5f04da0d0c182481b8752011471680ed004e1cbc23e881b021d1e861d484070f41206e0b587a189423a7a378c283051a397c2e986f087770a5c1dd4789821e11743bac7bf0e5d1d7e1e58e228e870a5c0f747158ba60a8435491f504fd1bc61a7827e8d531b1c208454b82d24332294c69909dd10462e982a10bcd0f9e32f857a877705a486381ee870317441fb43718bba0fe21a3c4d90cae134219dc58f07b2013c1dd430f862a087a186c591239d0c1e2c783d90b750bc6258871484d30c5418142658f921cd408642638cc64792101c03b03dd08061bb852883fb03bc17a83e703dd05ce01e811f0283006c05840e7844a07aa05bc07904c2080c23e81fd0076161c0a080b701ce30846078c2918b603ac0f787510eb2038c399810f02da0d8c62482f50936183462140e782e6161c01d847d01ce31c45f180eb0ea21d643df8733021e11f424b84a31ada09946b840e782e6161c01d847d00da0e1c5f187510eb21efc39980e706160804075810f247209a2100c06d070a0e2418341738b0e00ec6348d2117c61d6439982f102da0c3a073c385034206a41c38172816f161c01d847d070a06840d48387068e02dc6908c4f1a762f8c3ac87570e661e844018789074e039c0b9ca1f15fa061c29583651615039e6908c6908fa039c1008d35219a181c0b942019a4231a41868d2118d211f4088838706ca0802073cd2118d211f41c281a103522adc13180e7067604445108371064e061c29380a70d522c444b1843f23550cee63480ed1a6a0c360b6833a84c70e1c087810d06da080619392630c6d02de2c3803b08fa01b41c2838904c6326c6bb8bc501d62f8c3ac87330f42043c1d3815b02da05940af8a1f1bf60c341b18ae106da080458b80b70a4a1d2c58887ef087e152a131c06d070a0e241318c71060f25141838c6484c718242c3803b00da0e1c075826317c61d443ab80e310060bcc319830b0cce0cf469f426381d618242c3803b04c6)))) (q (q (ReplayFast.packedGroup 6 0x16ac400858f0b22050c2c6858b0ab6158c2c485430a8a45b433485ad06220f14675431180720e9c3cf88030c6a45b419185430a6a15141e6824b18021fdc3bd8c091a560c4418a8a6c981300e41d3879b01c603ac17991e71505300612585410d1e29e22d5c55b0ac616aa2d7c58f0b22050c2ad85630b52312430588010ebe1e6401d8827168612142d5c5ab22da0e9c2d691a28b57156c2b185ab0b5e484a5ebd21103d91f466b283cd19c91ea669583cd19b9050e2c8858f069e14fc2a187a90f061a940a1802b104e03b43e848278a86151467883cd1b5d050e2d481430c151ea62c7814318121ea4413802b17dd209e0a18c090b1e16441a787a91a5603ac29f85430d4a1f46268813b0b1e16442ad856308fa1cf40868bd30e66129c406881716851ea62c486e38a8615141e246a58a8615145f783cd17ad050e29f8543028612ac26841438b521b6c29f85430dd2050a1a7c5430a8a35241e68ce084db150c2a286a4823b182c07a83330dda06d43d48315213a463c2b5826d069e0b0c110800b022e04740bd84a90ef109b63058315231e03d419986e3034606ac1ad8827188609b461881890fa1209e151882723a51c7e852871e8f53182c07a84110dc61b6c0d587a9183600f408b817d02f61b2460082a306b649fc1824c018c1603d460d84111802304a60dc60b066609b439b8c30982703d437186db035600f408b817d02f60d6c36483050ae2179a600c60b01ea0ccc0d181ab0ba6474c13d827d18860d3c0068c2695fb00ec9444827810200f407a81e3062a42742bb8025041e0ce2400c5430a8a306a208c60b18920ccc2a08411183249641d68827197a32cc2018cce8fe7020413e47a98dda06d416247998d061e622ddc7270f511046305830d0fe62bf43338581075a2f4c11d85bb10021d6c0f48291050a35842088d0695fb1fcc333860b06660c342a0826d24b208ec01d858103da1d4c38b85bb1802209c2018afc962f01348fc47f38c161e6629f85430956133a3bcc26d1861182e6248333061a304c62f87f30c1616043f9917b18f200ec3bc87a30eb631643cc8c668ef3150492c8c83074e100c23e877919291fce58b917b18f1182e64f860b0a820ccc609925919060e5c1868c4918be16040ea8c091912316c3f987170e47160411d872298b3174c62c4c5b8a820ccc6099259190617242e58c6718b30a8c2f24c558a82151404183fa98934914624460b8a8615043038609191e182c6354c4f82fa14fc2a084a50a5d30de61b8c4902fa14fc2a08c4f0a5d314e0da81a301c1313e2528c36989330dc1998c431825311e0bf811a988709b461cd17f186130de1998c37248a304a61bcc37248a313261bcc37080649148548c30986f15949228c3c9867125c378449b89361bc2615c66722a5047e00d811e9853181c3194831809a20c2613c189022d0cce2b2833295eb00cc2c08293047607aa199caf5066630962528366984716440268235041130862c090da983f183418582f2983716442c78c1599460f3465b4c0f8942208215ac5430a8a0ad2199caf50666320a58bc3df17a10cce04781a303562c5c0c18c0f09420cca58bcb17181f101463c4b178a7e1504250852e95eb2c5c57a4c098a8615142c8858f18c60f3463e4841892a210258bcb1717c712a41b34b17962e103c5f14c018a8615142c8858f19da0f346d34be3880e36125e9c5430a8a16442c78bc599d20f346bf4b438a86151467d83cd1b7d2c5e6e58367095210146ca4b0b808a429a57ec5430a8a16442c78cf5079a36d257acc95080e320a55bc581006607ba50fc4dd15e91f7e30a87d981ea0c12208c6c30821080e2c382028d23181c34890cc861b0c346cd85651b9e0ff46f0430d9bc21f64629840106191f662a085452206373c1ff8df90f97010492747878a7e150c3a4c4a109a1138623e83678a7e0bd62a184d082871a3426b41298a82433431a812382b61f2a028c6090e6a160c1c987e101d618d431981bb0286048c17a82f30a0e13841b381250fb21f7c3bd87870e96479c028919a817314fc2a185350a8215145d28b8d025212dc05c87cf0e911be625291528a9b049c0e286f922f215324b1c6a90c651d7e24c875e928b12542a085431083499c23a48298d06454a3bcc53f0a821de2413c6c10a7e1504257852c904314fc0d181ab0a8214bc1998182903b12841d4481b8c2a0c123e5c6a70a611f1602383aa817715042a283f5001a429a05cc0b901761c423d0c8150cdd1e0e2a185410c151d3e2a185410a8a0f141e38569002a0fea39bc0450952047238dc53f0a86135a348d1650c690c362b28dce85d345ec06c42b5a4e20f1a136cc53056a15fc1368c2b0d221cdc60980390e360e9c3cd87a30f3a429439a875b0e2e0ba433391530e9e0c3462c84a3189a05b4087430d8cce19ac0f68c2718320d0419e824b061230741868bca8e9f150c2a080e501da03ac6238c230c3e11ea39bcc530e9e1cdc136853f034606ac2a0811b03121de6360852c8e6f1d3c3af8c4718a61a4415a857f0a7e150c62c8737090a0e9c3ce871705d2134e33384d28ebf150c2a086ae8e9f314c1368c2b056a15fc23e84a5095612646268c59188e1aac3038737074e1c6638c879e8e6f00bc5e5471b88fa12442438c59188e1bc630991508d5f03dc23a4691848e) (q (ReplayFast.packedGroup 6 0x287e0618ac093a705f40b949b3805e0f7c3cec04d18461c7c0354727839a036238ac04d0f361e8c3ce90a50e4e1c5c38a496385aa16e2348c4890d2107f630681fc8e7b15fc39e4945a0d62d02482c5f724010bde0f182f6910f15dc4d948178afa205a435c48314d90eee01983ba90d3092492e48418afe4a2a2d5c5970b5516b62c085ac904f00dc0f641618afe05822a5c0310a9502f605e91be904b05148794213886a44d2097c12f042520460168c2090031264911434986ea0d223fbc1cf23ad1dc60e78a7e87270e4c41241d983b21dc23f0c1d510211f4638390828f330a8c8e9477d820630da05dc0bb19ed1d7e14882851fa51bc616482cf110d09168f68237048a3902371c4e507f11a962cb85990de518b6137819880ff020403f82c28b5f15b42df446f80ba0f1a096c017025a11ba2d5c5cd0af516362cf83c88a5b01640db44e1887e110c22089a28427084c18f44d38b1a134c29683d909c1134e2c684d31cfe0f54740458d8b5614b42c684e08b57134c73e458d8a5a0f8481b44e189c24112296c3dd07be0f4c82d44e187c20f5c81c44d389a63a641e88e8689a70f6c1e78e8c88a7186418244138a8a03140db4411838604f21e6c1df073a169c87d434f90d221ac2bd433f837a071c0e1890486270d8c51443118bea15ea179c5590336067c27a86e1215d09fe040827e856b074406f426d837a46ca0b3c6ff23c105861e8917282531854321411d806e431c0f640bb80a216a409483330c1630743af8cf1023a058405d8ce907a210420b0ccfb090a120467487cb19e904762d481290c160ccc60e8c4919461d7c678858103aa01441ca814302ce33ec303826d056a33a41e8816122da0e9c333879b0df21efc3f88cf50b923154676811d143e337215ac4a9075d09b60b38cfb0b5204a43058c491946160402886db0dd21a346709153047e19ac254928b19d1059e2d481290c163124651858100a21e64670823f02ce33a41e881612511059e2d481290c1612ac19983af183904a60b38cfb0252138402880bb19d20f442d481610afe0e9c3ce871703621ba48a986670d064894670831f0446482c58041678252138402880bb19d20f442d481610afe0e9c3cf880302ce33c429f85430c0e09b435384d30c5909b605d8ce9025214fc2a0852d04da33d2094c4e100a202ec67483d10b5205842bf83a70f3e200c3d1873502ce33c415a8cf5094633ec303853f02510ad605d8ce904db100c13640bb8176128467a8cef07fe09b62b28cec81771384028854519de0f5405d8ced08262d420b3c4e100a216a44a28ce90afe05841e8894519d2150c2a083a12212337429f8167092e33ec30486a922d9059e4a28ce90a8614fc26786f122a2199c67d860522d9058601c803b1892328a084c1d51022445c3b840eb84de47ca071c02b250d01462d586e300a215fc3288047214e01442be8b430afe1df2028c6a50b5216ac3718c4900a2038c09d834f056a16ba071c36700a2125441384a1073604245a1858d08fa1a942d485ab0dc6312401586db0dd244ac071824b069e1a3433589d281c7011c0758ceb19ea038c3a7872f19da1efc56a410980a2129c1b340e381d604240b6816b21461f44152826c80a316ac37180510a8a150c1e68651248a1594136840519d902e6363838280a319441c9836708fa1a94412879f10061e8c3cd83df0b5216ac3718c4901d600ac3fb80511b6a124c41380b906222a0c675839306ce11f435288250f3a1c5c1ef85a90b561b8c624814302760d3c125831510020cfa05cc393104a1e6c3df80e307be1cf45418137062501465a1873501c619441c9847d01d6040c2a185350a8213e425983a108a644242c6831103b61f848b68a830c6a0bcc0b0816700a2143c05c47f799d619441c9836708fa1a94412879d0e2e1e8c39a879b0b5216ac3718c490056050c24b882709461fdc6da884102760d3c12581f7001a258c19f83150621258e3df85410a8a076c3068a1f0fe2369c2e483fa908303ac084816d02d61f44896826c9003199c12391368fef1a941ef81430cce1a0c89b8249069d1b8e2a18545182916ae1b386e3104e16ac5a186070d4a00b412085810a7e150c23e81ed0eae200c4b145ab8d4a09042d485ab0c1613840f284ab0f32097453a45ab89c21a9412080eb24ba16ac1a7477d894e1942371c6e318662d0a371c5430a820e8488483110dc61df423e849108ea499c328477d8d4a09049398757100618242c0853f0a86258a371c5a90ebe182a328c5430a8a2f12189c60d05e6116c18986510ef903ae07680eb0dc6209c30f83108fa3150c2a287d08f5309042c0925d000a2fc2371c5430a820394076847b104d16362a185410c0e182441391090621162624486328623150c2a287a88287163c2c885a906222f4c352814317c6182a0a1c58f0b221fdc5a1831117a616342c5855b0ac6150c29a85410056050c40085ad0ea21d643ab87bf0e66200c2c48841104d1626076848908b6043422e86330c6a049c334868f2351050e2c8858f02860c445e985890dc616be2d78cea94db05b435586908fef0c445e98143094e20a22d7c24b225516b612081ec8623163c2c885af062211f4248848716861bc441343118286163c2c88311168616ae341871a8623163c2c8831107be1a92188c5af0072) (ReplayFast.packedGroup 6 0x39be80f83dd205539ae0268e629b6f0ae46db4e63805a43840f641f5883607d2564c03909224392080c61f0201292e0df91a4946311042168a4a942328441b483631591284650883611461347e26c8d1f09ad398669483db07aa3fca438d08f16e5218643088709cbf3d9c2428f4e9cb7131426b486186622182728c3a51741393e1e98f049c973f3c7298e4587ba3f4a4d7c1cb038606f44d7446589b2119426b48c181ee1882438c8c110e1390e20290089c7f12849234e3b9dca03447344aed85a22bb2712c1e103ba0ab2105c0550415386e25284d892ab14548c1447988f2255270cc5cd0bc1343e0e48d0e95e30aa412e4469994211a223cc2e515e111a623489528203040423c4dff9cde0f4c7ff4dfb82920cc44844df9a08e41741e98e9a92eb193c19487a092ab25544ba497392e60db448d4dd583361562578c2d115e12556169895492a737544a94ca185ca32826eac2d312dd257e4af82d3134d2bce1728af29b6b0db43d049a39b6a260a4adc95b05ca37524adc95b134537561688af89b6b0b4c4ab495b85a6256a69bc011003a02aa671c00b24ad2bce1688af299a31b843738d3690c30ca443048c1864e23025bbc0c522712b9e37786ed01f23342529c705071d1e76380838e88d303746a588b30fae0aa42e686ef14a6358c209825703a2135c26c846916ee2b9a234c1df0bf217343ce839d07820c446da8dd508d246425bbc8b30dde1f5c6a582a90b9a294c20981d11ac6097419181b905561b843cc835b014e17ac6718b1316ee10fc5f14ce395c6112c671814895f70b4c57d4df5818a10923d0c7010f41369e060806088d31b8437384691b4d37be0278deb805a438a635c70118d5379e01690e103cd378e2cf83c48f3b1b9c262879d07420c42443c12f110d37860a4833110bd37560f1857b05f646423ebc19d0fad0c4e1898b109ba30cc44e44a538bfe358c2d082569437294c1698a1a962728ac1b18b129b6b1bbc37086ed0db236d26e7c5d507ed2b9e59c82d315cd36ee02c83c89b6f175c13e4db58b4a0882459c19b11651d7e3af8f9d050e3e126d4c1a706b930060ce8c0083ff0cc40ff4da78c7a18826cec64d024e366e904866e9a8f041453a479d9a8e13123bfc1c51a1e1f9c40a86ff024a1dfc3ce91dc9b2307840ef81e32399362e36186469af7392c11c8f769aef17342ff4d758b2e170a6b6c019079131fe36085e683ff049c32681c30e020db488c8c7f0f221f3c40a81fe8da714f441286930da504f60dd813d071d359608281c306da145488c813d8f221e5439c874502791f5e0d680e08327077c0f1831a827b064c09e46d38fae1b4a6b1c5970b7d352e2e685e4862317e418844df89be105a68ac1c11a292d0685f84108f3b1e745a04d4788c6136269dc1e103be1fa2362c6c50c9134e6326866e848b091412191ec85b30b2416c47b58016088216cc2d912ad02f641287b5017934de27b81a5098934d61b58331223134b616b82c914c534ae11d82251c9934a6807900107a23fda4e0c33113813486076811c9a3f12542624d1b848e08b411c8f7a9a33148c8c44d1580c612e2689d2090cd9343e37f85509257343c49582d7059e24fa495cd0f12560b244964d0f85be0b6494e4d0b94560414596479d8f3a306a684c20d04a9341e02792290b7601aa680cf110cd63c4a67fce0f1e220f7c77e4cfd8896338a67dc1cd082512e609384b919ef437409f450f8a1e0db45f84cf5a23e17a225cc127097133c66788247047638f2678cfb304723a62677c1cb19a51f4638391610fa112e61d9864d097133b60e2877e99d71c0c2a84ce98a3613d255ac257041a0cf412e4a5f98c2346252cca5f18e229641678ab498c70b6c6314ce59c7a3e941ef8fb299c716c46694ce1a3ee01a266fc58f1b613376327832b0cdd334e38186030aa1334607e81b6999f0b4c5574ccb9946095a662d1df09b12ace1698ab2997f0ac40ec4c13982607aa65ec02d10220f6402790e0997304fc85f866c826704cc18f4cb59c0a3b4c1ec8ed6995b0f7c4a34ca7807607b2558cab10ea110de4b784371651304e6098750876b16541da4ca3841a0cf264bcff71cd20f4c8004c95837a0db488c4c5b86823ff252fcc7114b2297a0c9c19302e12b56266811a929f316c56a8a5f05be253a645c4b509ad322626c84d709261312642c70118fd242e0a4890b06562582641c49106161db6304876c98c30b6c6304c7f838644a2632c2db18c9316e16d8c5a98f70b6c63d4b7796ee2dcc51f850f17e131c616d8c7098f70b245794c7185ae0b24534421d80be0872636ce2f045e39023aec59118461d742dc4c278e02070c6134c6b83861e82619ce3d18663e92634c05d09860f2a633c2d912dd319616c898298c70b245744c6185b20b244ae4c5b85b20b5c49c479d80561e7262ccebb01a238f262ac6ff038a1542610cf8d184238ca621c12522ed30de856820898670f4c7d44c27a3ce48141c74c2187a63e3a60ec0d71a111e861c787a10f21306e8bc8550982b0b944834a5985a60b8452c4be383962f8a609c76503b130261728940980306b406c4bf1a2ba43b43e84be38e0e46043e84bd3a28a01aa5e2c20d063d2d0e20980c30bfd2d06327866e95ab0b94170892a8fd3030c15f46038fd220143014a7f8d16171a536c2b90bfd))) (q (q (ReplayFast.packedGroup 6 0x17942e990d71ace15f44068dc501e6124422840f38afa20346e280f30f8e0e9c3cd84930e2611dc1db84bb1b4903ce1af8d0d1a5e03cc1a28493168d203666a87c7807600e465d91bd19011ef68778c3a8edf1f1c4064729a28e020c87b80710159172e61d8dc91b8a11467408c8087db14f429c807d0b960fb2173cdfd21e60b9c9228c2e85cf14e429b82e718ee1144394876f16da100404c840d1b0628f46c985d10a46179a3b7c76f0ba210046c1476f8e52179c88f85390132103451d851b1b251ca629c8537159a2b3c200840d1b06364c2e8851b0bcd1146018853d0a6e0a0c14e82a71a0a357c30080d500ea05a4228872901350b9e29e85370086164c6af91bd05060a74682860101aa11443de876f03ee088c17382b10716339c9378d42a1e737f46588be70b5a32c4120802d03fa15f43a887590ea61c4c3928717076e35f48798d8d0976036c6738591009a16e4224806aa1e71d6439287510f7e14e429d860708be001406b806aa1d7033c22850dd8ad217926fec3db07c22ff45f34df18c0e32743df8809102d2ff61d5917b07522f24004849517f9374e25d8de88f7714f429b80d70f7620423aac53d0a6e180411d829108a21d540f449d3807a274a6b7c2ab1ace494c6b74dbd9902494c6464d9f8a722d726bcc49d22a9335624283a721d6327629c853b0c0e115a62bc3e117cd302e3f0916718ed1e7e0be916682ef05dc8ba41fd83fa35e46cf41fd83fa0f7460541fd83fa327429c853b1af2367c01c840b08120ff462b8dfd1ba617449298df101da121c22c87c30f3e0e9c2c3924519a935e61d4917b0942315c2068dfc876f14f429d83b69a7b08fc4134d1da1d6307629c853b01da11620fec1fd1b3e30745854cf98662344a60ec1fd0952367a0fecc1d19aa161c60590f303fa36f4027840b08120ff462b8dfd1ba600f40be8083047243724e9c17b228d07f660e8cd51816274c67c805f073a077c01d8587081610241fe8c571bfa374c01e817d010649648a3802509ca0a0c15582a301ea37c46bc8d1d03fa34f23ddc4510eab1eec3aa4c1d8816315c021840907fa37f46e982a902fa451a4e9c58721e608a402680d7183a20c423e82830526102462b89d31bf943ce1ee90a91b3d43b614e91d0a1c70a541a282b104cd039e2c380e6a1c300a403550dd805a02c40558283019e438a86dc04721451f460e587d0a11318e41884371811a0dc2033c05f00cd3f6e32b868c9faf42241104e559fae3f6c1ec8e549283434c4a080991235434e04a8097141d432e53890c7925e018c4d840678b4e0f22032c06700ca2422861c619060142b659290ad163542fe2c29214a16b48440f750ad8c5605221fbc7fd211e0fda30bc61b0c2e1bca850c65b0de6186c262509f87021ff4847c0c70585183e308860f0de51b1634086c4a10f1a6c1ae4977933a0d944bb50838caa194c2bd507f841a2cbc14e8254952b07048e545518e060724227855088e31b1c0c2401d803a0fe2038c0c5158101be23884f6800301c4000806e94d3030c15a492d925a29a4168893895132a545444de3878a378c837c5a30de5401e35285be95e7416c2e349a395e6268a6ffcdff200d254e6508952925b0b94169892ca0bb036c16285fd1bc52aa617288b0927724ec1728aa8a09f16c453e473183be0b1a21bc4370e62259421a89668e63113421e8b18886f10dc59044dda0de420426e907e820f00dc0f68731020d412e8278483209530266048abea0b7094c828c59d0b7d2b46632894705ca2b4281ccabb06c22c3a80ac5b10cdd35b62b78d6c98cf0b6c63350058ad636ea54bc3c5079601648574a95952e16c454a41118b9e178a085c1110006042a7e2c59b0b853c1e0ea8229009a3a7e93481e69d1b093c53f4e618b2e1caa694c39d1e0d2a16542836313f92be657c8e8c94db34a47308ffd079e40122ebc5d714d93a060be8e9e99d31c2c74045f38d3233a220cc5f3083104b632d812c8b5b00b42d64d198d323462099c663026508762d3821c9f870ddc89e4fc1873e42d25a1c6ef01222d0c06f4f078b3e15ea47bd00f1f8208ac7c8445591e623dc22a88ee8bab17541f94ba188822e825c9c441087e10b45c94a3588063c1a518ca3114693ea601d92549f37160c01c849122d618da57bc2cf05c22bda394c7b90e5128d651a842f147d2be616782e115f1180e38186030a9d29b62d08a6c9f270e942d883e320813dee2c083d9009e398a09ec1050279385670383df1dbd383670683d11c293dce2db85b5174507f61a281fc9a573e5c2028f9a9a37458c1c04c6d9a3634ac6364f3994ca0b4c54a4b158406161c01d8b149c9b3cc479f84851e71391e0768487150538be7b98e471c8238bc1198e329c8f391c11f82271c99391e7238e6c9ee73dcc1248231047a3dea7b9cfa91ee608d47c94fa9848208a47e14e478456391a7bac591045636c27a7c02f21c926ce11a89b29e0b3c14248848720293c167ff84891ff139ae1148e6a9da7182431a4e9f807a12748ba4141801e0502749c6070c6939267498e791c6a08ac7244e939d263e8411a8f749d2708a41208fc49d1b2a941698a669d171f5c45980e1082636ea743c43f088223ea742cff71cd20f7c8074e818a4a156273ecf5107ba38aa737ce6f1cf239c41ed8e749cdf39bc1f083df2039) (ReplayFast.packedGroup 6 0x276c19886e301ae46344bd404780422e9c23684c7099630d41d4839f01e607f429e85390a6a2ee402385570c56032c4ef89d913ca218c1f7870b0d32196c2ac8d6303421bca065c331176d011e0fe8021174e11b426383a917720e7c2208443074a364c63b8481081a363402384bb01ee174492c87e1007a3f0487b846b018a215c0654557898e0ea4265853d0a722dbc5ac83ef0aae156438585e08aaf14f42658b590a722dbc1f788d90a6a06842ab81cf159a29045fe8485091637a2236cba7004207f429b846d08121034023808322f617441c0889b097647542f282ab1f8203144ad489b8ba236342408c9d0f7e20242f282ab0552357c3de8cb08fc30aac4e947bd8b0a12043558e92808f30bc1d585d10752009c023847d092a305c2f28c450b0a0a0c64e926d03dd11b601081fd08da42a41d58c930752011c23e8495199a37a42e88c9d0f9217943ad82830fc111b601081fd1b26160c2058c4b08da4914666803b19aa0f74601446d8ba207f42c18021174e37a46e9846d1b6600f41e785e5192612443de446d8ba243dc92c839f0a6e12ec236846b23aa032c3cc81df1136345c1588cf2986b03cc6fb8409081a36648be8c50982337dc2048d98974f13ac5e180f30a7630445d38b5b099a2da44ee83310dc6035c8c6897c974f2f0c010853b0882110c5d3913313312e9e29c853b0e162d1c5d34c11978600840fe847d07522ee41f8c47d0a7214ec26a870d0ab244cc0e78c1116ca25f451c83f1012a144c62591991925304629d8443074a248c5fec5131b252f0e29e853b16a614ec29e8441170d262629d85370a7a2e14386913316a6110c4c44acd873e13b42358acc977312442478d92976f1b440c881970d96366a4c7c4c70a7220345cf89ef16ba0cc43718063231a263a5d6cdb9079e366215acdf70916123c6cc8b0b1931008601085390a7613ac15a8ba596ca2e862208ba689d714ec29b84ea856b0ad4010853d0a7614641d48ba116f22d4c1d28d7d07ae2f9a5d0c51b168f0fbc2f0499d933a18ac4cd43e796b6110c4c642b5804214ec29b82b507ce13ae5b383f388822eb21f3c4eb09d2139401080f303fa14d428c85550aa60ea41f3841d08360fcc63481b7177e32040178bb687e714d42cd85a317861bca1f3c535078a378c2cd8bc2856b008429c853b16ca110c4ca85d10a7614e429e8b83083a14dc5d290f10569008607985390a6a14dc2e8802107ce2e841f983f9001a021c1d58d99177e2ee42148b470aaa2ec25dcc5390a6a14dc36c86e1200e132c5d8cb6d08822ec25d0c021171b17445c64b919ac616fc5bdc59b08510f9e01085d116f60f9c5c6c08b07f12dee29b80210aaa2d7e29c8b348dc71b440c881970d96430225fc6e7083613121f3c0210ba20fcc1f384bb097e06cc3778428897f0f9c25f85d10a6a06dc04386e287cf00842e881fd0a7214d41f384a521e20fcc5d0848508162d745dc83cf186a2d1e261841d036d0f9e0fe80210ba20f9a406c53d0a7214dc5c684c716f50f9e87883f9010e2e8420585830a6a30445dc8039036e335426183cf186900862e880f303fa139427484eb101a160c5c883f1168e131c2aa85530a36132c28e8b5f1bda30ec0798ded17860e7c29a802117fa04c40db841d083e131485083e697fb07f42c180f3004e2ff25afc39f03fa14d462e8b5f004e401c640c58317822edc1ee8cd496bf008432d81310232131407a859b16bd31761d185350816401c5dc80b70552179a5a3c5d1168e147c2f04c3b993200e45feccd517930f746034b4797220fc40fe80f30ba2203427484e5147a12442428c8d1bda2f045a38ba1881631125a3c5350a6e00f45aa8b46972307f42e8880d09ca14f429b90f70816311424285e10a3e146c5be4b5f8c4215ea566c6a50af5203627480f30a6a20746cc8bbf101a154c2659006804300440108118823f003408f480d959a07f407984e5101a20746c6848918ee2efc6cc84e90ba20e7c29a853707e22d545678b4696ab3a1c4694b47873e196c09884c50b36106c85b85be959f2efc0798d9903fa14d40088027008632c42c285e10bca1af414190070d4a199c85a90c4959b14f429b8b9316a920364068a3d0a3e492a32dc5990cb615ea51ec537133f2e845af480d89d203cc29a84c70aa6132c1d48d99177e401a3e3cb8f0c562e423ddcb6d0f73110c4cf47558976124c27286e30ae211ca0bbc5390a762d92079c17701e5032e18884230852020c06580248b9717442bd4177a42e07f40bb83ab008e0ea42508495180633346f485ad24da32720bbc3ab03fa01040bb8c9d081a3114173c495075105de023804117fa1f243ad85ad081a305a079cdfd05ce07f42be80f307fa172c205840902ee0aa404187b90f7a12442be83fd0b960aa404187b90ba20a0c3dd92531ade36f4663803d02fa02ac06787548f77333430087bb18051ef615482830f7a3ea466647bd8552174414192531f52331a3dcc57d0a7a14dc2428cd5193a009c01d80390f82333462e87b902fa180487580aa82ef0ff42e585d10afa312c0bb8c4519aa00bc5e4417789ca1b8c006801b010e022c5dc85350926367c23a8491097e30440bb81b68b97172c2058c3a8b971024141857d011e0aa465d803b19aa2c54228c4910b9503ce0fe840b08120ff43de90ef1b92)) (q (ReplayFast.packedGroup 6 0x108430783e487df0fcc5e48d98862300740cf847d00420c44265855907ab146c3244311803a0c441df84bd062200741df86570dbe06cc29a80210c1e069c23e83e509e50efe06281b3035a14d437983d5073a0efc29b846b08d90f5626284ed08450c4600e80c5035a00843738421098a0e8430983d509960c421eac6e7003a06b421084c50042184c1d0841f018a069c23e83110be61902188c537062100761ea801d03fa154c28a83ef08491456010801d0a2a12ec26085cb08361b0434e45cb8d32008429a86f30d8206a42794515803a2d1c28a43ef87de0e7c010853716aa442a2a9c47d07aa136228ace19215d0f56265847d00420f5432444f799720f8463544278a2a1ab44aa43d5884e008423e801d0752132c3fb86230da206440cb86cb0a36155c2ac91330336048425d842907aa13dc2248a3f09d6278227bc91f121a13ae0828cf8884f11f400e83a9099613ac213851b0ab244cc0cd8121097610a41ea8b7508922612213c4cb084d13ae2658557084f11f409fc649004100760fe813f003a42bc21285f5073a14e420e844111ea15ea20ec5391639007623e813f03fa0ea429c801d119e0f020fec5f9077e10a200ec1fd07aa10a41df801c87ab106c6b18bad07b60f546be43f387b6315a00ec42909820fcc23e813f03fa008429a841d0de617641cf801c883b06841f2855887e711f426c81fd8a7214dc0fe413f8a7214dc1f9813f03fb132c59a413f8a722c7409f853908822eca09fc6cb032e064429c86d100422c7430986230a6a04fc0fe860f0836098c20e8d13088227da20ec9cd06562c0a0fec6130c2a181429c853b00da2f045dd80ef08be48ec3e48bbd0eee307a09fc53900422c7430a857108fa136409f90f1101607f209fc10308fa14e4082813f06460cac8678b02827f008431186d10a7206440cb86cb0cda206439d813f152a0f841ee841d124a43c4405441d839e15641d490f1213236646a186c503050fce29c90b3215e2c7423e80211cc20fcc1d4842687e7008430986150c0a0f6c90b8d831a4a0fcc2008c2e87e714e429d879922f6360c6c68d0501de117c3b983ec87830e7c2e542f3834e107427b401d803a15ea0fec4431225055622189a0808f03143dc40218a6e008402380f38a722ec2065c423084a1b9c0d684c48043154c0108047019603cc1d0853709d62d5417940f38a7614dc8578423018a12ec4cb844316cd032e1f98553008e008429b84eb01960e7407990af0d42069c47e869909ed03ce2a98021008e13ac06583c1073a14dc37085f509ee05540a880f311a62dcc01284491302467c2f240f38882008437084f702a205542a985f5008e13ac06583c1073a1a74079847d03fa14dc47d8025075239445678d8d091231da188c46b06211bbe29d853716651b8e21184250dc22cea34ec4ef09e21b84415462b8b3613122a9c047056b14f429b8b2682af055c8ce40f3808e008429e853b0a6e154c31580f3170a2df45ca84610a3e14a2079c2b5008e14dc4cf84c90042011c31585530a6e136466280f3215e108c0d3839d09e21a8428f88fc81e718ac0238cc509b2008407985350db21b8437784ef200e1284213462b808e13d22a9c0470a7214dc1f98b3489eb14dc5af43f3808e14f429b8b270042011c15a853707e642bc21180c5073a1a84235c8d30886214a1f9c6a71c310bce2358310856b14ec29b804716ce14ec29b83f2808f008429d804705e613342a98451056a2d6c2208b9c88a3155c29d8b6b08822eba15ac2f30e1a154c3fb84cd008e008407981fd0a7a14ec228819b033a067c2aa84f509e20ad436f86e108ee1a2c857831d13d2291c5a283271ac91146023853b08a2277422089f488a30bcc3868559008e154c3fb84510a7628e42208a5088a30bcc2668553075207f438687f7004204148b3845118ed154e02385528aaf1c2c34e44279b9a0ff46cc42f3808e008429e853b05e6154c28d85190aae2de41f38e19084d155e37181fd0c56155a371c53d0a762e245b48e190886109c4cd455783fa14f429d8b6b1716110c70c84271339154e29c853b16ca14ec29c8ba085e7011c29c853b174a00842a990e705e5154e5e18047808e132c26383a90aa61c2c2ab469d8a3637542f94557804207f42ab84518812121420583fd08a1155e01080f30a6a36645df8d8307fe364c35a90068aa7131c1d480470996008407981fd0a7a155c34e86d90aa60ad42df859b084611041d28b990a22364a350c423215e12ec1df81a708da13da34ec557098e0ea402384cb004203cc0fe853d0a720e946cc8d8308020ffc6178d931ac61a74299817d18ee12246c684bb08461f1a34ec4c707522efc29a87f70d3a179c0b986a118ee1bcc24484bd1b191a7614182a9054632c468283ed0f56302a2abc1fd0996131c85640cb99a2108a023c4cb098e03cc02380ca88db1a74350857a808f011c26584c701e61b4429e8191131e146c28e846d0dc6279c5c0855714891b8e01084c70996011c079898f08da147428d86d10322110c70c8427121e264c4908557866236d2236c4411745011e07984c70996032c1d480f30a7a11042218b7f01ee3042010c0f300422e9c23684c7099630d402385570197032c5b145578a7a11042218b7f01ef03dc899899081ef1b644c885bf018a2dea065c53d16a2) (ReplayFast.packedGroup 6 0x1af435a86f2897f12fc7fe45f385a2298a2eccf65090e41d22e5ca7d05a629822b0c5cd0b9e1bca28ac5870a2914062b0850112dd1586170855d85ca24ba2adcd0b13a1155e2e685d322e1154e8868dcf0ffa0b022a8cb07064e27422a7c6390af5145601d85148a6b2ce4223896e8a2b46841d3450185be29f227bc93b05c20b7c4d244f5a21a1ff2279c36d145d13b639191b915e913ae65f8fd889d30b3c16f895888a315c422844e385c20b3c16f895c897f403c2058eea82bf057c074810e8963161c57e44718d821782235c12719ee47f2230c0c30589084e05a8213235e1542228c2731069109e2ec84e907f110861b88aeb07e908161588204883f193480a441d8ae2191a20bc2e512d10fce1208cbc875b0eb40aa43f1870a2b7a1e0c5432381063e1f18693028a20941e087db031e1edc20b43ef8c0e03b466c43e78b0a1d0a1eac0ed0776157c3c443c18a9e1f942714235846208d433743bfa48a03721bec56b0c8d0d167828e4c863b16040f443118ba20fe2183c5bd0af50bce1788edf1dca0ff477142f185e23fdc2008ff485e3102c72142ef8ade16fa176c03303de490404d42eb8aea178215ac5730bc10a062b485be84d7078439842098cb20c72103c701024e2d0469c420585e208220aac38902aa081488d8d0305da0a1c557420582aa0d7c0d081a90712081414e82a91a060bb461682071a462fec63a818302d22852103cc2d06be01b41c281a103520e1c1c4834521c62bbc3b3830b09623504103910f18ea060c0b48a16840f01b41288be51846365a102c155070a0e2410282ed0ba60a8c1408c2d195e00cc03682250506079c3ac872d040e09ac0ad81178036003408b426b995e00cc1c4838505da49d46c08077013603445f2420787120e1417692751b0201dc1418c7502d20b4404d4205995e0a0c0aa8385071209ac68192750ba60a8c6c08281185a0e5c03b8c2d0066006c036822505d6348c15a81e7040e1d4400290a504090bae1c2838705fd0ad6616838507122b84036803305d63c1c5f2426b86be0e141c4825f055a023c1308d23068a2b820aac06d1aba09ac68182ed17ca013411682b505060aac1538c2d0e42055465742b59aba09ac68182b5050a0bbc65742b59aba09ac17682b485df0e140d081a90b260df41bd924508e10ad61c48aae84d70a8488d41c78386071c48a41fd8a86151407b4197832e07f48bd8d9483fb15140cb854103fa440c6e541fd87fa376a0cbcc4d0aca372c2008dda832b16145eb8e92832303b4244860708b9055603a81550aba156c61b826a82ab07ac0aa87510ac21d9413541778b02090440891b9060d055655881ea827f05340e7851d030d03ce2808b3e810718ec2bd4047871217ec3794021839a029c0c4401d8a761b2c0cb81910a7214f436880210c46007407980471706203426589eb171e020c2758a48810714f4023801d0a7203cc29d8b830996131c041802081ef166c1e2404781e6011c2638194808f05540bb80f30042011c041d11f0c91011e0aa80f3003a008409f870b0aae44cc08d83a90d860e0404180f7008e28c42898c9302d2312a09fc15502ee04fa0cac01d178505de079801d099626220aac0f3003a008429e853b0a320ea40aa84cb0cfe0fbc5a9415581e6146c28c813e81ef007429e8b510886261a079c01d0569011e6b98d5f091a31ca00ec021003a19f402386b90c85011e00e80f30e161c3401086230c2a03dc02384c70c91011e368853903221b2c29d8bab1752055402382ee82ab14e429d835f06da0d94527908b169d03ce29b80f301ef05dc00e86d50db2008430980f702aa19f426c4177803a1b5436c80210c2603dc0aa870d0e1619220aac0210c7a492a07bc42305e642ba00ec02102aa128c07b801d1479055607b84f502aa05dc34e84bb0dc505de0aa80f702ee069c20f83bf0dbe12f4279417782aa03dc010853703fa05dc3088b55078105de29a802102aa06540fe80f7003a14dc1e0817711d9065630984f3034a06a425f860e82ef055429a846109e606940d484bf0de6130421441558dde03de01080f70946055400e853b02ee46344c641778a7600740aa80cf07cd055607b8021094600740bb853909962e7c5ae89ef0042188c3688191032e1b2c0aa898e82ef132c07b83d50041055619883e1197103de00e913302aa131c265817712f60ea422080f707dd05de0aa84c7003a110c2248b6082ab44cc00e80210c461b4429c8191032e1b2c29d8155132a27cc5cd8177099a018c1888ba882ab15640cd9133003a05540ca4311866232e20cac0210c461b440c881970d9614ec4c68911099a125c4be899b024247d4198897709ed05562ac819b003a44cc0e781550a760f9c04a844300420644365853b092e04848fa8b6b23de2d220aac53b1246110c51c40478a7214ec19889f2803b0074377801d008e1fdc0aa801d004211f41d484d50cfe0fba0aac02108fa0ea431186cd032a0644365853b14722774082815508a22dac28d83f082ab0db42134047803a14e429d8b650a72007429d8ba0803b14e400e80c50622011c1f984cb02aa2dba1f9c5390a6e1eea023c5370a720c441f98b6d062200741f985390a6e011a1f9c47d07520fcc188841d08422f9c1e78bec88430f741eb8d7c87e700740cf85590cce06cc23e80210a6a))))) (q (q (q (ReplayFast.packedGroup 6 0xd542ed87f2817b3bc4814816b1e8902ae271892c804705a41ea401f803e39c41ec901e803f0f4c1e88e788027217c05e88ad114603cc00f84cb0156008c009851d114a032c4544023803e133445340138046007c2668013023221dc07980ab114622c41cd88a5086a22d2079c8b105ca211205ec0f310be151c0b388b10e0602f41ce83a122ee310c093872081e7228c2a3816701e505c62c183a682cf059c458817111a9059e458844b089a059c42a40f3817a007c1cd839d09a61a2c07983d31fed05c63b3839081e702f41cd839d1fe60f7480040bd90be007c07983230aee008c18280bd0dc60cb4444820d11220b4c4584167873a0e7c21a844b1bea238a0abcfdb09a1051637086c8827b0f7c7ef40f3864e227c5548845015622941ce83a104c6228c45483a1073e055c065c3b311560e741cf83e3085a414a05ec327113d02d632c831e803f007c45840ab873e0e746fa401f83920ad405e86cb003e231c06580bd03820e6c1cf82d3112610ac2d788c31f26231200fc641003e47241518200803f0b4c17286cb019602d42bb839b073e0e8400f80ab10a220fc215884d07c610bc81e90630c8a121483440ab819602d40e8918d01be030c09e401f81e619041518357003e004c055918d05c2032c05a8577004604f43f48303041a222209ec2d300460e6c0098875112e10bc44a8119116a2172079c57306ea1792065c0b5114d02f615a80bd0d96072205ec8ab03921c2c05a801f00260e741cf911f017a1564899819f01561094065887d10f620ec27f83e308624192065c0b50a0a032c42788dd012a10c478740cb86c614140e085770ae615b40a280cb069e059c43340cb8e020cc409e40bd81e6032c27c81c9223e22ac3498539038202d41ce839f074202f421587011106239c0a283e3104a23cc22a878b0c9a415483184150ff102f6065889d019613e405e88aa828b0d8c0de81c10e0205141ce83a104c621841c787950e8a1e2c0b88825020a219a05ec39d073e21646fa88e7017a10b446b40f3819602d447740cb89f222ac0e080b5073a0e7c37e80cb04da03cc2f585ed08462372136c1c1016a0e741d082b281e70e741cf86d311ba10ac6fa889905aa213a065c1c10dfa13e40e4911f11561a4c29c839d073e0e84079869d04da1fe4369878b10f620b4065887e84db0e741cf85eb0bda108c43d42359dfa08d478640f3838213e445581450d2602d42bb81bd06c609b436383e501e61e143ca834d0f3a097c17282e110b20c8c194883d165e211a079c3630d260e6c1d080f284db0e741cf8df506c606f427c88ab03820cac047826d0e7e1d043ea878f104a20b43ce83290b150cae0e481d103821bf4455853f065503ce3a2878b22b203cc081848920410cae1cf839d1bea13e42b9856d05a6300406f8b430366030c2fc88970c9617b436942b38c9a193c31141c18382072605a84d8838302d44788577003e0e6c00983a111fe07043668903223e22140e4885b0156112404a8f0d1dfa0f9411ac4851e25072636689030d9623e447f80b511e20e6c1ce839f1bea23a421783e3207a0e9446d41c191fe02d4478801f00260ad438586cb223e44cc47c88850156216c27f809508923c3a0b3c39f07421872092c70b0a4a44ca05ac149073a0e842198263083e22b40e0816705660e7c2d780cb016a0cec06786ff0566049462a854909f621b2092c39b073a134c3f187b30fce205437f88651172232c092832b0c9e33b466e91dd097208d4015877f1a0e106205ac6ff0a6e0e6c1ce898b09fa1ab426987e30392219446b88d11172232c3d981250c9e17b405a871d09be1fd227ecc551a1e20e225cc1c51835111e2bf81610b1e1d32219c4d7083f070426388cd0b5e1a821c8c44710910cee19d876711ad0cee219844b11cd07060e0885e8567147c33741c19916059c385852511460704899884483830704452842b11220b544584167916e217c0a486f5106e195c23e857700460e741d083310386107c45685370a1e17c443b87e70fde1fac25c87390f9e1dec40a87971156446434784fd06be0d94450814b02ce22a41318303113e20bc32791e711220acc3fc41678a6e1bd41c8864d024e059c2a684b71a721fe48f186290c4a0cea20fc14906621bd42bb8643098e228c45481ff10ee148439d8819083e22c232bc5770c863784445814910be070c69a87910f2a1ce43f585f1115a148443b84c7114607fc454452187360e8429384b3098e040c29088a88be3457427e850f115612e443b4521824e104225cc5210cad070603181c1066212e22c5c39d074222ec13188de867700ac2c580ed219a1cbc38987bf0fe2116c2f8833b23f91a462be86908d3b0e741d0864d0c9e1a723b3c39d073e10e46fa88ca8e8706fc398c4390bda180a391c1ab0de51c8644f826311511bbe2c38ca68dc7196418d445f8a7614e422f460f83aa00cc03b91b689e713cc307421f849a087a2cac58703d5127e2c1849e8417165410546d187a63c0a366c6a705691b2e28d866e8d8b1b9c16046ad90921a861cd839d09a51a7643c826310fd19be1cf83a10a51063e27d818e8a3b147432b442b8bfa0e741cf80cd085519b683d84871ed9195e0a6911c8c8315cc2f2463b819a42c2311c8bd04c623aa308c3af16160612307ccdb145d17ee19781488bf3) (q (ReplayFast.packedGroup 6 0x1f2c5f4804917aa02ec377823b00e506c630e81970922121c606849b17fd068e0d1861d032e1f2c05d80490c860c340a18d89198600ec1ef8241096236c423e8c2a83571874627819680fb18740cb8cb30afe0f7c7238cc909361e0c66b807d1951068e29f854518a6262a091c1231d2502ee5f0861d032e14fc2a184d1094602ea0b0c02d04522c5a03ec58322d1012602a804900fa0d9c5f080bb9ab618740cb86db0a7e150c3748493094a135c6a98c6f0942199c34686071a8a07f456483d31a9101f60b0824300aa1ba402486db0e361a340fe83670cce02ec30e8197094a1284337849300fa11f42a18545137226dc4da86cb076631f46d78d7f0b060fba05dc3670c3a065c25284a10cde124c0b0847d00aa012429f854302761a4c6248c79191e07f430380bb18f9058602a80490db61ba40b0868d0e35058629f854309ae0154606861d032e0d9c2498bff0c0e12840fe8bef094a19bc23e86670c960faa05dc3d30d52439203ec05500921bb40da86db0dd202ec346824d058a01f205dc61d032e0d9c24984a108fa015402481b10dd20524584831f049a0c34624866b181a36846f980ed0e7901f6629895280ab14fc2a186ff09a1012630e81970092128c414804986ce06ac1288c49049602ec0d1830d0afe00e40a1847d02c230340d181ab04a20c342bf824b0176088c6248039028611f40b083a3036a1bb416283230c3a065c2a1854509262ffc07680550c9e2fbc1e3874f009200545f990ed00fa2f6a02ac60701da15fc01c814302c20e9c02a8a8315921e6c3d187bf0e6a176c86681bb08d5068e11781a280fb0e5c0eb807d0409068e9228be9036a068c2a0854501b230c4068834b12d6259c1f18d84835729fc624830d0cae18740cb85410a8a0d2c2b391571c7e19bc3bc81ab08ba11f4249853107261e8c39a86f10a8a15041a58169021e03b42028dc68a6310145f9445d8cae455c1fdc61d1042065a0d5c1a30356060c186866f0ef235840b4861d032e14fc2a088210a62128c24986a71b421a446c743eb97d24394606422f8c3a38fc0cb4161845e1be2039c6430619015602a81d701da050c1ca85410a8a0584223879b0e2a17243df871108ba01cc1f583fb17e5133e30e8197094214fc2a1868b099d1bfe30e84a3032d1be61ef871507251bc62028d688da7034449f46478946191a366c00b21f91b2e6068da107a636fa356c61d0df2065a349cd5b0d26327a350c02d047a065234ec24d221d1a4e09d8c0c8cdf19bc01c802f17a119be63c802b17d1087e2ce821e8cb716742e146578b5e1df2327c3d907a22fa2325c64b1b120f4c5fc464b879e0f5c5f446438a7e150c34584d68c83161476946298c0e18246648783195116d62d885b51415189689584b28c4715c42f2461d8aca18743118dc322f6103461e4051809a013c02846239b0a10246e1461d8806101c1ff8d8922f6310230dc6070c12363c3c18d268bef0e1429f870b0d36153a2f8c51b226517b628587d08bbb04ec1f745db81da121c22d452d8796134a13ec05d0a59023604685dd04f9175602780d717a61eb21fcc5d10b360eac005800d07920f2c1fc841b0aee11b437985bf0e12492a2d7c251221d1176076845c8adf15bc2ce859b00c200922d5c6e70db21a322cac1d51d3d162e1bc818a8a9f167c83740138026153a2bdc013227511460098450860f004c18340838026020a2bcc013229111b6009846c8aef004c32d41478026051a2bac013210504ae009812a8ae7004c844456d802616aa2a6c013128902fe00980be8a93004c4824547802617da17bc01305ed14ce00991908a4f004c41a45218026207a28ec0132225143e009910a89fb004c87d4131802604c2012c0130049138e009857a88431ff421085d5211d11ee30d84e708f508ae763822b1dd5137e0d4872289730dd48c940e78076039a1a7c579069d115601d859487cf00cc1f3444f8b0234f20e3c4a7075105460e581c680df0544037444d8de2063a21ec01d190d10ee00e8d86887300745fb4435803a377a219c01d1bb110ae00e8d32883f00746a74419803a344220ac01d19810f5600e8c3e874300746e0439f803a375a1cec01d1bc90e6e00e8daa8723004c157818f22bd0d565c98870869f1974443434d866232121a1c2411ef50cee1938c26818b0314857432b8a460082182c56f0b850ace0c782d3115d09b693485ac84d7063c168884283bb00746b5418f911e07740c78d3b05660c1421d8856831f223c0c78d3b1085063e0ee888f06560b941a1870704d60c1419d835f06ca0d8c1368901110238948358dad0bd634640c788f4867741ac3738d91117e2f8c193886e8657223c17281e303be078483582bf0dc236a4464430584d623920eec1dd111e23ec69d82e510a50ad6843837a85670774447826b056a0acc42942b583ba223c135844f087a2382159c439109509b64468361119109ae06685fd04d507760f081df111e0afc835819f0db215640ee852505d5077644781df03c241ac36c82bf033e15640ee851b05d507764478d3b03be078483586d9057e067c13685591a6e14cc0ee857503c2179436382ac84db447c17542638aea1792100ceb705123dfa0e4c28505263b3a0e0c4450fa106f634c86c882cf073c29381848233161c1ee8e6a81e712ec06d40cb86b2) (ReplayFast.packedGroup 6 0xbde6808ee485bb42bc03384d285b7385477542cd9fce3fac1fe8fec84f70a1c14a8ec51dae381413d8ed084ef09dc778427b85ba0b3413d42999ca60a24704427f8cb21a3213bc0d501a239d20dcc1190bc5052e0a58287052a3b320d1c2db0aa1052e76e82891f99021626480da80ff01fc0428283232a03e66a582c081970dac59840b18dbe1b54346407f80fe167404283890506352c08880e8815b441457582770bc90236672808d1c6e0f847d3408d87b60f74720407f811a45ec04780cb010a0a0c6a5807f1c6a3e747d08e6f01ae091c3008983151e030c8b8911101c2097412f8b7303720c8c14c87070ed60e3a03fc08d22f6032c14185e900fe02bc88f8ad109c2339203fc08d050602146a5807f015a45ec05180b109a61482058c8b3050617a40468d4b010a45c42ab827f229a01fc056800f0712019c859925901e60c6409040ad815a287c058405781860e24051814b1f86068c17b8057026203e218cc2ed0d7a0c640d5452185b6148229fcd4b058914861b48a3e8593174c164408d8196023216ec27b05ba26ca165d02507be39ca164c2910bc50a4e311814104d10a461c482b90b3a0722142c2db14f908068118e7507a640720e4c5bf023315d40a140cb8196037e2e982830bc9032e1428291010a2bac0e4917b1f9e36b47e883fd1fa502262ab85e4810b02140448c7b0232080414380cb0f3245ec718852107a6037c7c14201810a022463d81191c6a032c3cc917b0a420f4c7cc80df8b362f1a065c119011b0a0c8ca8200810b0464042879922f614840478079059602341438f871c6215fc1ef802f1a5a095c08c82871c62091c04482830ebe22cc2ea8f830b4e497c7458315039a032c508408d823202143cc917b0a4214fc63d408585960464149811905060804046829523a2021406f8ebb039a153c1b482c91431153e1ed845d1d710236141811904024744006808c8403080414382951d650b2e16582d88a7f3e841ef8e3485970464165879922f61d7c29083db1f420a1c7c345219f2e0a1c7c042cb82320a4c16582951d760f8470142cb9f3a0f8471a42939f420a54760427b809a1644123802f0afe09ea08ccc61019e0a4c1428291011203743cc917b1f9e0b2c1278e531f7e04643af42cb8522318406e8799050a153a149c2930f320a4c14282910ac10a4e14882931dea3bc406e829105260b641f08e0884f71d742dc82cb17a5023675b808d075634aa044c5210f32037414185210a7e0974129859d056647442e98015011209ec27190910d3e0d62290c5210aca3dfc1448eb722f63e5c71a8c7b07ba3e722b2c521050a07248bd8fcf1ca6391463d45619faa45ec7e7875f07b631ea2a7c75f1a5a45ec7e783dd1ca515161418543a1ba16fa290c38b0a41150614185e88a7f0a0c49545218a420a4414382951efa1e6475a453181ea0092290cf8b050a0a4c7e687991db914764b48909020a246a267cccf157d11b623684ee81f303e409a44af816a0c7c256c5990b7d12762c288268937255c1678932835706ac181446b97264234590415382a6053c012445da2f60372229c44b12e109d62cd8c6880b709d40a991ad0585015e02d805700f910a60d39101213217d421443fb87be090425843f9893a1aba1f7c6070bb50fae018816b21990ece2579236872f0e5c1d98f6b09163d321d9c47f09023d4a1cbce5f1edd09f629085e0822314840884049809209f21b3c0490a9d0cce02483f8861b012486142f580921582176c0490bf103c602480f084db012485c40478092011a117c04908a50816024900683fb012430b41b78092378a0dac0491fad06c602486a48357012430c41a3809247620cbc04913ad058602485a482bb012433b414380921472091c0490ce103a602490ba81770124379407d809206da039c0e902ba043a02ac29705d901462b585c28093015430e81970a7e150c3a4861d032e30940288be9009230342c280730c3a065c29f854317a2134426b81b10926199c5ff86070c66203c3ad82370ddd01460248073064618740cb86db0a7e150c374802d047a0154028836708fa128424984d70cce1a340fe86cb0b0a484c30d860707a636ba028c53f05ea01540398049047a18740cb847d094a12842588c791b4204ec0398049047a11f4258861d032e16148fd8161000a01440279227061a19440fe84ad18f901260248bd500e618740cb871b017604ec3c38667196601f418681fd0cfe32dc66b83d30c522b2205dc04918be0124081833303563062039c049024602ec659807318320ccc08181a2817701cc024812318322f5405d871b0cce1a2c341830d0666335c1ef862909223d3a091c0bb024606d438d802d0cce1a2c186814304820f7c6d841b580e602ec30e8197036a08141998c390c15081634584cf0d5a31e20dac123005a0754039861d032e15042a281030696068c6188d85072e01dc0da84a3092636846c7858501da0814186805104d908162a28541069636141cb81fd1afe013c149860e836b01cc08183fa834718746078196824701cc30e81970346040c0918c0f17d1048e03981231795068e03983331795048e202856517e501ce024861d032e14fc2a087cb03462f545f48587007606ac5e881b106ce128c2498c0d17fe03b403987590eae1ccc4018123021d01ce0d1861d032e))) (q (q (ReplayFast.packedGroup 6 0x241a3a0c93d06ca24c239fc3cf1d1d06166e8814881f3061479880f91e7d1cf6043807c86d70dac540408ba27e0664045473b8c7a138a39ac0a9014204aa2f9c6e30649126e24d85f288e707f423945f38be624ca378c237048638f2192c3251bb9025e04c80971241199649982e5151d04ce033813288df44c471d413382660f1423785a3063d0b1e2fe80cd058d18de05d83670cc918c631b855f0c61127e027849e865b403c73482411f210c961968325138d080622482008d472c441b28b3c8c33481c592457f8d460db41b18b4c87ff0ffc30c857f0de117e620585f88e471ae435882d68e43178438782f48aff103c51a443f887e2ce2232c08914b10f062bf85e8872f0f041cb848f08c91c6e35881610a1d1c565f18a7a8e0f29d41708b2c8e071bac36e868c859f0b3c2e546ff8b0246ec0f546fd80fe08ec28a45b7829216dc53885b3164116de2db904e859f0b8416743218e121a3217dc2fb06411be66a5917114b111d627284748de741a42028f128de33bf4203903c8d5311042168b28859f0b3c5744643a08a1aa4833441d883a17822fdc5fb0c8626c2376c2b302851ba6220842d15251b6e2b485e08d971c2416546b385ea1782357c7090d910b5e1c382d68d5b40a478781691ec11aa62028f108ad315a42e1446d95ee3ce2233c46708d91a961698a6a8d4728cc1b28a4c8d3f06840c145b58b6a29542db8a08858b151c16246938d3609e22bfc6b90afd1696143812a86c312242d2427d86c23292039c5cf04f900c601880728af741ac2bd42078662081a2a4c6910a91149e348852680b7031c02d45f18e1617c2073c07f01cd1a4669d826a82c307ec0b046898dfa47aa011c037004513a6274893505a2299233bcff71e6e1244808449b85be126a29fcf9d047640aa1ffc3ff0a7d11962418465209919c673482391f21064e7c885151fed04ae0c9812a8cdf0a7412e466186960bca32fc9cf064e2c1230cc53f0c3119764fe836d152113b62c784ec8caf053c299465185fe04b418046199e1e41942029042878340bc1e09049072d04c6511836d1649018609884bb00c114fe30c903f0a7d193e74b904307be41da325c9c10291190e198814885b70b6c05d46299a322b6a1facae705fd022e04583f486a702740518024845f0d4c117461d8c3a18a47d0823d1cf118a611f82491c6918767f78f8b0482399215ac2b50705186e1eb8fa282c301b40b04619a08640fc77f46179f3e39dc12090308c1f13ec2868a048bbb142c2ee436186c20da4510406f804a0e04037460b9d6e3e742068f9e8bf30ff478543ff881a0ffc2048efa875f0ebc05b45f58a1a142450045e7953e141450345e398da29c22eec517140d08ae1158eb4869b049c1a645db805a33822eace850baa0f841ee8ffc8bab399c1ed8e6c8b4b00ac2ee4545a2860f1400584c9214d11360588fdb036d0ca68678b08862f20cc4f1832913a90606511850d163d02e60c080b880ff01fc63342c9835a0c5c16240df8a8a094a03fc5a500fe0a0c22680df018635d416282c922e1169603f8c708acb1acc10245458b3a06d203fc54521fe037c03f82830aca19d4342857f85ea17922b2c5bf123a1afc35b82048a8b159406f82830a8a1a2c12981fb022201b46a5826c8acb44b403f45458a8a037a2b0c2b904a5155e34f86a3060d0d7634f835c8a7f0ff47844135802a04d2257c7b504ad037e06f8c6285af0a1c05d4285895e38341ef8e4e81bf037c16b82848a433aec2588efc895f3be478083d91c151196246839687830e5c248902e85b70f0432f84e285b3242415dc32712c1055e0ab84d885330d1c25984bd09ad0a5600985aa8373125c60241ab8e123f6a0c2c185091a123c7ff41859ff6124480c40f989163cea06fc283037201fc2c98389225a428c00780df01f2352c59782c3034e067c0d590d7030903e606f81b90506092c07c428986ce0f220d5c37b07061afc0d59086850f198432e84e28373095c108825d05062ad46a582af031e0e240dc827b8b9e052a09ac01b02690806222896c83471adc35f80ba829719e434480ba815b08040568e73079e39c2056c3d707ba406a03fc07f015a0a0c0f940ad815a1594141807f21b6428c00690ed02960a24056856504f5052e2b280ad00fe0a0c851800d21da068c128814a834702b403f828321460034876856521b6068c290829908ca0f7c13dc0dd05b1068e056807f0506428c00690ed0aca436c14382951c0a3b4476b83df04f6092c0a5c38b029502b6056807f0506428c005824d221a450c16d82bb21b6022456881a30ac102b616d807f0506428c12d821100160aec86d857f003e02b41e442db80fe094414182bb21b602247378c6485770b6c03f82832146002c126910d22860aec14a856521b602245688557034714fc0d684af03450b6e15d807f05060a542b290db0afe0e2c16d42bb80fe0a0c851800b0496094414a82870aca15fc2d2910d0b1a32d415d853e8b4b01fc141824b232a0b022bfc28301122b422b2d24500fd0a2614c85211c960f741448ef08ac339947f383d31fd1155e7038edf07a63b82070c1a1036603822a7c0e103663a2a290ceef05123f3a232cef505123f5209ece5508ca04f472b446587a20f4c72e438f8bce1a54271431988ca396a165c5750d19007e00f82cb2035) (ReplayFast.packedGroup 6 0xb403440f38f1e497a037c0f30d16014c079806f050216fc6b1859b0b32085c0d185e081e7014c03782a10a7d01be037868b01e605bc03740f380de03cc53f421782aa085c1e783dd17d503ce0798952842f05543138bf481e701bc127868b221a0e242ef85bf1ac6166416082ed07ee0a8c1ff406f80de254a064caed12bd01be037805309a6032406384cb019b0cf4106821704ad03263db80c7a0ba032406683c680df254c280805300de09bc13882a3053a031c1c486831cde134c12b82fb056e0ae406d80f30d460b740a584c909c2109c09885090c59031e4a980c700a601bc14e82a300de09bc73784e119e233fc66584f70e82034474c85b10ef60d9454340c780a601bc14e84d306820e2412b82b9079a031a2d3cf4b1ec60f7c713453f92a601be3c784d280a7014c345816f00a629fc029868b0a7e01bc38580531ac616fc2cc913301c20bb22d0c4c7230914fe029826b049e01bc34585bf1ac615ac2cc89a3058b1c2c1c482c505da13d60cf855880df014c03785e10d160a021a4c22d044a38f20b7c2810bc105760b6816f1d4d01be0378a7f00a501be029824f00de05741a482ab05660fd42df859b0b321f5c6d383190a65118e35886b904090fd634086870b7a1e1a1a4c0dd00dd0576029806f0d6a1af4070868b040901be0ae806f0692268a0aec06f00a629fc127868b1ac6057415182c1134505763458251049e0de415683f50b7e16641ff86b50d7a011c4d1406f80a601bc1c2869b08c6171c6ba815c88c701bc1ba8053049e268c13791b5057d01be191817700dd0fd627a9274861b2c4c3018312857b4a0c18682bd07e906d60da825687230e4415f44178f1e08721b8ce2901a23aaa1b1c9f105ca243a029c05315c50d5659285171445014e02991110fa90b7e33282df05c2260a18acaeb06e218ea17dc3890bbe095c156820d03c20cf210bc29d05f5069e15180dc80a7014c15180dd034d07860f08211057204620d3c9a300a60a741378217082e069c18a83550992036c8ea87e086ab0c8c1b141a7882e085c02983890ba60a8c14e82a103c215d434181a705720d5417685a723aa17b220bc21700a609bc1c4829d05420a0c111825704220ae41aa861906460d8c23e87b50f090d8e30c8b1f0f1214245f843558ba6078408c4315a21a1f8210bc34100a60a746654145828a095a0e0c257066e497a098c4171659031e0a58ca280a7031c0988052834f31b43324131814e1f52029c053064604c4037cb21163e06040e04053818e0aa40d3806f018e085c1aa831500a64a0c45991f2828b0d040a284d8842f0aac10b819b227e05da1aac2ab06ae05da0d3c2570bc5014e6718bdd00a6069a10bd0f90fa905de5868363144501be0378ae2828b177c19e84d721260a1c10a85790e76118c33c406f818e14fc052809f0bbe0aac15982a905060c8c57587e922e21b9c2d0806f0e7605143c784f90fae3224333817717e20d52037c2b30a8e085c107820d247201ba10bc2b30a8e0d0419c8683042e01ba29fc0c705560aa414189a3055e2bac4c58dad0a7e3e747e98e752056409c01685811825031e06e80c681ab2bec5da40c79346031c34180d5246a1924322861315d61ee41ff40c7818e0d7c4d1832315d6262c5f18b1e8f7712ec23b46c5a4fe1f62297c0d112c9031e15680d504d6268c57586c50a0207c41258527057e0b0406380c9030649fc037c695028a01bc297478f95d6019c2939005057d1b16021926f0fc519e62bc84fd0c4117b60a28521a13e0ffa0b0c20d04ad03560b080d513460d7c1918aeb13162c942f68b1e82c3035415685e11c32173c4d1838902960bea06ac26b0bbe035431e86b10d721cec0b085271345035633c8521054e268c06a84b98a56162a0d3c6c512c90356135896501aa1b148f984b9034e151c15f87bb04960ce2362c2e51625148633c847d05060ab436383790a422bac4d145218fc2262c11187c70fa2288c0b585208cf319e4021926f0fc6268a33cc49904d60ab435b86bf06ea1b1433c89a304d62bac02387e10af20cdc8c786208d8b0ab435b85df06820cf412b8287042a0c543c74183834e067c0c142fb86820cf40f8824b0d8a0bea3f1c2c10a4e0afc37386e1072203d446047e18cca262c6784087810e0e0217dc527057e06b417d83908fb70e1427947d592ca0b945904177a05639d47ce817720451f467a585151e451f2e1598021022a051a3e4c41b06951f1e82185151f611eee17c8356828b1b640a245e78c1e179a3dccd1b06951ede26583408f6b2c8422489648f671ad417683670bfd1eb622084431271047e1a5811f07011dc62cc82ec823f1dc408f47ab8b0a18bc0f747a3a0821004780478f8c4215e23c5c1b10b811e265b082e512f51e1e15984fd0d911e1680e85151f391e0e0b48f1a8eff1b546ea477d83fa453a3bdcaad15551de62898511141918b68389079090a410a080c1010c5a43523bbc0351d751b7e36f86e70dd60b6a29ac36709c5080610085348ee70e041ff476b94de0d8c4fd44e9874a13a23b3cff7090a402a3afc94d012a284a13bc4ab0c89035613b80d501ae382230dc75f0c3638da3afc3cf07ba38e23aec66b0afa0d823a7c4c10c6d1d3626583c68e931d242428e95079e3a223a4c73f1d351d161e78e2286d70dac52d42198432)) (q (ReplayFast.packedGroup 6 0x177c159825b02ae061c2ea84d31bf61e3c6504187830a05d6237896481f7011c13d805304ba03ea0abc7090e361b2a07dc6fb04f6011c02985df056603ec38486cb0d62142405540fb8bf612fa028d11f04f6011c02985df0a5611c435e8156808f01441bc82b3223e177c07d86c10d721ac40ba820104f6014c0c185bf1ac608142cc80470e46137c0d0838500da35340c387df1a620c2c23c41838c720c1a0bac0a7212e44e207dc6fb04f6014c07d80a9223e0de402881750b1604540c1813d0b7d060e2de84d882eb014407d81f10152447c1bc82010bbe0acc29585230d6a1af40ba85970b7a06c416b929282eb0ea435e86b50bbe0acc35385bf0af2199c30284d102f2070416d40fb82ea0de402885bd027a0acc2ef85750d4e447c1d5805301f6199c183860502f20bb4384915b030607060e08952832f3e447fb8197202107061418223040207042fe834b07160bca0e0d02d1f3a40740cbc5830381060e126829d12a60afc3f1818282f30e244a9417581f601446b18bd90b7e16644a9837907121524176909681f70a8c07d85bf1ac61674160895281f70a8c8e483790756014c15480a10bbe014415987090b7a0c1c2ba84fd027a0d3c295817502fa05e41d7895304a6083c15e8197004a03ec33c405180a2029c1518d750cb60b04055405186f2014429584b9212e426c08a81130a021f2c00a856f0b8243d409e40518b8e15dc13d82b30e12177c2ba832b0b86014419b81b10d32131219bc33702a90cae87f83790566177c2ba832b0aee0144262c3790566447c2bc856d22aa166c17684d1213613122bbc3790aee0c140c5457783521a7a13dc3a922f609ea274c5850c5e07b224dc5f30bf510fe2a88cd30cbd0f3e2c281c0870716142c38ffe853f0a7c1c142ef85de0a042df85770c550efe201900886f7174c15087870bc10d0e01981ea866f0e24274849a85fb09f452140099d3a002470941cb8396070c4e7427d8a2e140c51d408181021a2c13e80dc8527166c68f427d81020a042f28257a2f6014a0dac07f15662b720b0c6f723e1052e220842d15a50506220843e8103037404080a7143e133a040c3bf079e052c19b808105fa476c0a0816121ba06d20b0c4cf1166095c10886230606453413e91050685052e17e83bf02c20cf2040c081077e0bf414982568103167c1e782fd06f61a6c459908701020efc12b8db70295167e17e83cf077e22cc12b837b067a424c843820d0f310f3e17e85e882c305842674343819e0f242358342836b074488881b485fb117402941f58b3e07d2162c2c5079d0a7e14f82fc875f023c92283ae8ad3122c7b043058b8e15a41828d750db615d417641b5916606d21a4c3491af5133e03f84ce8acb0d9c1e54087810e0bca257c6c1095d0ade15b8b2c83d32a247b981e881bf037c12e426584ca43221a1cf9d205639d41a19022851f17fc3764285979a356209ec2b309fa1aba00fc01f027a0a3c142454f87a63d521dec02f0779153603f8ab8897f171c2db84be8a8b160c38c453f957e2af42258ab8828b05145148505166914d617a85348a633c6c70982411d7d13d627a86428a371bc43384509802615d402344fb8bba28342868aa686eb0dd40a444f784663eca08cc5df023113d62fc87a2865b0cb427a8e99047e38f227ac249047a3eca20ec6c1083912be2ef86bd0595123e30d8c3284ef19fc13b408b8ffa022a195c14d065508be36a822e88a31a44228429183c614c2030c00b00c102760ef829080af027402b44898b361512226c7030899111e35d8564872b0e54223422f8dc208ba0c4c4990f75051e0a38188890704540898024817b02f43564467a12a3ffa04ac0951295109e4a682e515b9108e35e86b50e9e0bb2180d0091fee10147724135884604d418840fd86060c0407e913e837b1c2c28d81bc884b01fc6044423971a1cf4188441383261d9c80843f78dae1b7a1fac76b0e290dd619889aa861f497c12c42ff9c1e002474a42dd8b6241da164c423084a1b6427a427ba15212e20a2c4fb0a1a289a084c0530212051415380cd04f602ac19b929507561a2c257427b8712042406685e11c3209ea084c0cd00a60ea426689530402014c1d5800f001a033413585df0aea0ea40a286b70d8e0dd41bc870905420a9c16e8283055e2bac023838109c60424233868b092a33c433c82ff066e179a162c30f091e12047af4145828a0b14029414580a61f148bd82c900a603343848787075600340a2850107ea084412b42c9903a014a162c5e10ba61f148bd82ac82bb246c286896c819b03342e38053019a09ac12782810b7e17842b5859b0b32254c6b182c9058a347a066c341019a254a05ec15d01790f3e187907109123d82084d0651f623f8483c81091ec10c3e7b29075090641e217ec2fd06fd0bee107854c85bb42a4029421d801e09a42b5830e83d32d842d98b62838318bc0f441458d261b22037c5810775014e029868b00de03740298e8d056603843eb82810b7e358c2f0859b0b320bb46d3853306321c2c899405380de037415182a900a6134c3c781450382087463685ca828b014c03784d301c2051494a854f03a2135c2608720828b014c03780dd0546134c3c785df028a03843eb88b303a21c2c2a784132266168c3d9414581ba0d0415982a902890ade1698ae4842f) (ReplayFast.packedGroup 6 0xd6e036863686af01b41e041a380da068a16dc06d05b50cce0368446851301b4144404980da012217dc06d06cd0bd6036833285db01b417a42e980da0bb2078c06d01e107f603681fc836f01b40db41b180da06c20a1c06d0285048e0368122817701b405d407d80da01f2171ca75165a0b8c4b440fd81fa0d5a161c54722e10a4e17086a484db01b413641b9801a006c0dc426f86621e72130c63904c1025e0618691012d04ae597820d0256118212ac0670656134a0dcc2fb0af506ce30981b8835f069c8d841a1849607da0bdc0f5076505e60e3806a829f0f4c6f7410b8c0205ea074cd4b15a245c457140e19c3e03848bd8ea5075212847a3840d1e890386074924501c103a60858f4100fe3d141ee840901ae3d1c4a3806d1a96119486e85e9075e1ad4074410b9e8203841518f4507ba0ff47a18dad15d62b8a070cf411d4a102c7a2409784de0b0c15f820f0dc2009432b835a812b15b42d5405b812e02545074025856609bc02d835b055a053c0f88025041e0e4205bc4d315c501e609d816b021501b603c81b3034205e405b82e900d902de03c86dd03424992036c38901c2297c0bc80b700f201b40fd84a7035e042412a41af81c202dc03c806d03f606bc37582530d160a4c2df40e1871203840554179875201e205bc7c500f305e40478079248a02da0bcd0ff02f10fc6309880087b712ec07b421b8976086a185c5bb0615099625d82648137034404d42c7807e0a6c8f44265892611d400d8754845f1dec5484229845205b40b58ef484531e0c81841a981da09920b4c16d02d23c720cbc54502e1060e2d38e7d0b4e0f84114417582ea0f742a741758e8a389a0a9c5691e9502ce0d48f23005638f2043c153010e05d408480530d0245ec1d58463001a02ca0bac153030645ec0ba41838bbe060c1518ae304e202742a982f28307021c0a98ae305be088c0c1856b0b3a149a0c1c5df0d4e0acc14185bf09c6199c28786050f6a065a043c29d06560aa43e2805315c60b1c04382be82a7069c0a9832b0fd22b8a0a9c047034e0ab48bd8053014a08bc129818315c6083c0a9422f8cb635d42308ae2830705dc0d385df0d4e0acc1418ae30fd245c41958e8d0cb6358c2b68e651f16060c3338605005a1eac7f841e1a44e00142ed4019802a006202bc1cd00ad054e159815283bf1b9411740b9855602e2030c38903c1006600c806080af077c02b41478566051a19cc44908622d5a15bc1a705590ad62eb825a854b020419c42918982031a07dc0fb15010a2e82d825c850b42442718215060503561fb80d4834f069c8ca42618186152208bc117052108a671583db1c4106a601680371c4d05ee06e898280d73d940358f7103523d4c1458601164101ae0d48f5302f63ca401d858700fe0ad40f587590e4a326c7168f650516035c418806b07fa3cac0278f5d056616747ac924b0ba20a1420d81c8838311944a7417ba48a06a40bd80531c5a01fc7a98eaf01a2070412880dd195a3dc20e0c1a9038205ee1528f3f03523d4c2028f5d02f643ba0d4c261035245ec7b280dd09c106a615b8e2d0f8a3ca411483a90756002c0d4804f1eb2166c1e583ad899216fa114c2b71c5a088c114865b1e5506a6716917b1d5e0eb43e28f291bce0a0c14681a8875b034c7b24387899a171a130c2b7075600348bd8eaf0752326c40e84cd1ede16fc6b18599252a068c0de831104c10ade71682b722f63aba15bcf7101a2023c7b280dd07c218044c142b5844638b4116824704863cac7b88f3f040b167410242a5a48a3aba145c3dd1c590a162058dad1d5d09862038f5c83534654797417b854e0e2c7a44155801241ec1ec905e81cf358c2df8771252903562ba84d68193032423390188193032480984851ff5032684a84811ff101e6064811b094a023c85480d500f205ec07382a90dba1b9436485e88193068406486dd02a9035606a8387067a032436e81a1099a046c0aac17d0ab103561f881e5011e42a4130815501ce01b40fd803d05161d5c40191c301aa094c24d40d5871235641428d3f1aa20adc3de84a51aa903263cf83f101ce032436e86e50d920e242f48953014e35c436e86e50d921f6a064c6dd01ce1b943648389019206a40da80d5014e145c50d41a987121b7407386e50d92032403f850b0a1a06a40538ac2835328741698a568193256c28580c882f7023c8548261054a05ea073c0e7055246f2073c1a9070e0c940d4929b056a355c655806d17be039c1d642b5835219fc2e341a9a47601b40fd825282f748b40d4817b05690ae688f8628825709c415c86e70ac207c4095446f818e4752227c5151c663e3c24f8f94882f41dc74b8fb107f6410a1d7c08104b90e3e2c1863482a7054c89f43859a8e27ea0abc1570bc10de63038588866f173c1c7432b849a196a000c241089e04ec000431f8b0a00b411e81ec8003437c000427b805609040ca422580fe035c13d40e78b22039c3a987170ea242942c3822500fe0f7c611896310610c2e02783d321c10af632c832084f70f5c6f542058d1617120e0c05303e5061e12881f681f70db44fd40a98e6a426c18f40a188d62ddc100405184f6011c02985df05661bec02880a901420aa4151825d0382169419285d505bd014637d827b008e03ec0c38051221e162a0e0c41709a60b7a0c3c29d00a6)))) (q (q (q (ReplayFast.packedGroup 6 0x4a62258cea822708e41218f20820b044c08289ac817f02fc1ee873e82470cbc19889be822b07348e382b306a6062c08a8146820b04144e44113820a288a083c927134e260c48b81ff133103ce2fe82b50f1d036608d81cd01b103be2e182a900e5039622885a481871b0c09440c18a2e190205fd04720760f5c7414037806e12743ac87330ea21efc0ca81910a0e4332051c4c106b50006000871c813700043a5401d803a0144212407181621aba00ec0dd034e2b0405180a700e2098c05f80c1035a00741d591430df2352c04d85bd0cea050a04dc1cd223e136418c852b238e044c1998298806b43742df833704d9007656080c100e2029c00e90dd079100768bd80a709a603a2000c001035e00d4001c59b0e550006001839b0872048c04d8415086a107c079843b07be000400e839f08fe1bf200ec0f3087600d41f881b3087a03942468868800310d421c80f308760f7c09184150b02026c20f801d065a058401a80ef073e0fc40d9843d01ca04ec0008107019e030a077c199087a05ec377926d01dd06ce24b821a8137026c21c8123006a105421a868304820f7c0d9843d03320e7c3098497096212341f28432836710e421a83df024610540b0803507e21bf4921839f08fe10ca0d7c003073506ae2e887288333121c68e8392824749140b040cb8196048c159856c81970bac94a80ca8247108c3588122819715b42df80cb09c5030e0ad8bdc800710e401a8003073e125c0618c910869030e079843b01861c4c3fd83d3006a000c1cf84970c26163c3ff8035049206cc20f400382c245ec21d800308fe121c0cc81ab01dd066621e817b82c200d4215817b0865000e001879b0e260662001c0350a7214ec0d58c1d08b2115c001855f0c0a0e9c1e883d3179e09dc60341ab8f821e9c0ccc0c3087105861ea809b006a0584360840524960e820b0c09b0746058204dc035038e10ea014c07f0052026a0c7c6c10c8d04ae14b8ab681df1834077845e81e7071c01a40cb8b9e048a05cc4a503fa0e446bc84bd09ce02ea01ac0cb006a02e41ea83a1080a10ea065c0b9006a0f541d08407103a10ca01ad0ef073a00d414183a907561f1423e8027082a16140f787510f7e327424a839e806b02e41ce80f300a60f5421d8583080a0e8401a843502c2032c1cf8c9d0c0e1efc40486330cce039a065c0b9083e10ec1ea816104ca0e6c0958438806b03cc05c83d508760e7420283a1006a014c20f80cb073605846f88265073d05c633a868505d905861ea8433081e10ea079c0b9073a03cc21d412d8b0a08dc1a140f381e6122c219412b8486034418580c281e70f5424280dd073e14e41d28405074213944bf80d10871032e1e8817121b20eda05cc0b905520a0c065853701e645ec20c84150876080c3a887a507da0e842e88dad24b22bac4ad82ab037a1782079c0b905520a0c0658537083210540798435087208e401681e70ea21e941f683a11b5a2bac8c6807315f103ce05c82a9082a0aac0ee80cb0832029c141853704760c743a887a507da0e8492c8199062617c427940b9819614dc07985e9017236b492c8aeb0be206d205cd17b074210ec1ce80b9091612142488433073e3a0421e40b9819610641f687af0f86200c3d8875b073a17a435380f3193a0e7c201843301723a040ee843d007218c44038667082a039c8ab8081086a19ac20f40f3819617a40798dad15d6297a079c07f015e14e429b82b8819701fc15181a70a6e109c1518cf5035d030e29e853b009e0f4c1dc40a5864a08242fd409d8e122bac139910d013a0b2a04fc04f044901ce11181a7050645ec155809f014a014c15982530b3a01cc2df8667019603cc061867f04da025470c86050d4e021c61083cf1bfd032e2ce85bf0566014c1a7856d04d9030e2ce85bf0cce01cc8bd80530566069c14180f30cfe09b404a8e190c0a1a9c57f8551091e0f3c2208df880db096c236404980920f1a02bcb2d05c229d406e8ae500da287c88889af00ae030c106807f15b22b5c0658a530f2a1fac2298aca8187020406182bf058e0cea078c12d1395032e56283271385015e152903901e2015c0658aba80af030c02b872681e328941b48aba80db2b940c7812b01860584106806d06be025c8c5857f01e229a415b824d09b2134413081aa81e30d7c04b918b0afe444426c834704c203c4190412b95ca030c89c812a825b0c9c580412b95ca0fac0c7812b01ba03c606185490ae2083c29980f1013a2bac096911109a103c6047829f012e2cb407889ca82570ebc57283eb0256092c2318261088d118e2d58461834e45c2223c0c324fe15221f5cae5054b030c0b0c1a7057d04ae57284d9054a04ac19e81610677030c2308561057d04ae040812a854b4914534416183f6272c0a4833b160103c65128b3102c22c3a06cc0f1007a0362146c1a715d508fe14681d8846718d42be85851f763b0479383eb1f71089e11388f6845708cc1154227854a089c11f8fc8854b13dc7bb42338466089c11f8eca84673b041198eb080db01b4152443180da33ea1d7c06d075d108e036846281cf01b4073408180da02020e4c06d0391106e0368564860b01b4182428f80da0a3a06fc06d01bd0fde0368534823301b408c413580da04d21e0c06d08450ece036878a872301b43be438980da11ca1b3c06d0d65) (ReplayFast.packedGroup 6 0xe435e86b50d8201bc00486b50d7a00e436386c1008e352c174808721ba01bc40e81a7248a428c00580cb0182198c0c2864b0836007a065cb0915fe3f6c29640878d6a1af4037825c808f1ad435e806f00720acc2ef84af008e0ba45848075a0fe11a2037c1b100ea034c6a54047850e2c2201cc039034e011c043806f056612bc2ef86c10d4e20740658525094a124c06a84d705d212d457182b3058617f4302846b0199032e0438051008e046c0478105163500e6043881d008e01bc36382b3095e177c35e86b50d8200e429281bd09aa0b6c16f8ae315e217f43304039810e207403782b3095e177c02386c10d4e080406a8e1b20223fdc174808f0cee2b8c2a380390c0a065a043c0470a9901be35e86b5036216fc02386c704da021c6a540478d7a1ad4023806f019503361a2808f20223fdc805838f0ede0fba065c81d0ba9011e1598047095e032c0664047820e352c06b86bd0d6a06c402380d3023601ec04741078d6a09b206bc81d0a56147c29286bd0d6a06c415986c1099209b404a862301a6080464b87c9243e338c18040d381de0372066c6c106420d1c25085d4819714941d480cb0baa1ad46a5826c8197032c29283a90d8e447c36081bd09961c242d582bd0aaa0e2409a80cd068a05cc17940cd959628dc1b482cc81971b0435a82b30c46025413640c18bd219641ab82bc80e318fc03840bf81962f6431c927e807f00fc0d540a181420b4c4f8409fa3aa0ce403f844f1cce3e347f98383013d02ce03f81928143015c1b1409b841a254a03dc51d05ca156a03bc0bf1bf101d6136806f836216fa032c065218d015607a8736809700141d440319dd23b9c77680371d69001625084a922f60004002803102ce10a404882c9086d00c6002807f014214fa002c00522f603743e28201099a171c14085bf0b3a094c06685e4800b128424a80050062012c9258121033633a2025c4f10efe13ba002c0050063117410040058942131c2668005024a13343e2807f0942129c00083ab001a0c44164803104ba03340a58ad08063070416f86e902120912002c7c522f6001422184410062202c08389a4806300c4518400580022b8c002831508420ce4025840120da415c2768fac809745ec0858f1a806311042168b87172e27b40ff8b9880472c7458c8023144500a65948a2b166e008e1f1850520c900262fd82bd0649001e00b914a800b001428282fc800b09f45b84001a2f620741d483ab0016000400480050756002c000800700131afc35b841b051213040d185fd01ba254a003d2950bc20f2c26082ec800b4a541e584c709921c3a000c001075600343e290a9210a0ea423e817905ce071c00280070012008c2c287bd0d5621ac40781950eb60f9c70082411d59008e035816901da043c33d8757005200c4011812b09b60c4426e40319c2e090478f4029a4061fb414b8f1e8013071c3e290a902f200041738005000e0ea423e80e101da002477b90351cf605ac2c082410239002623e81790f8a00dc111861d1c92036c2648340800f0024003860a80133b0c2068fb4800f42140038f271d4215f420680b2800f21ac2be8ec1081a3eca002c399075600343e29085075211f400480051d7e3e7c7928fbd1f76152c07686070afa1cbc3df819108b6136c25a831101b63eb47bc807707d205ea002d085076200140708617206640c4076849d032a181c2c287510eae489c3df88030322116c1bc868f23fa19a487487cc800b001403590811e3a03b40374005a10a0ec42c2800701da00141dd867b1e361d5c2d640078b0a062c8428eab1eda0a5c1f382410ea206543b2800706ca00a4796807504ce0b4402a40298d4e069c1b88972800f0db40ca40058c0e0e6407690cd0a96057c086822902ca14c409b85ad04f61d441b787bf217e064422d84db23fa0c443e98f0900f6026a000c2e7000e3c548548f67038e41f43e28fb7075211f41d5800902f241ec2d687590e6600c43ab88030e4a09042be800f20e2034c1f081e10f5243847358139026e404c002804b1f960474000878d192a3edc11986410c0a09a47f24007875211f40bc90a905ce1f140e380071e323aa475e8f171c2215f42d682410eb21d5c3a9873310061c5c78683e10052030477986ab02da08cc08e8563000a16e42248e6281830b9c1d483ab001e002c0608edb03be0d540c086bf098e106a060c2e7075211f43e28ebd02f23c5c0e38f191c22288c2d6875710060302014cf0d1c223aa40ad811d000a035c73140078f8a42a41d4847d02f20b9c20690731f5e3a547af8581048205ac2d6811d0eb2001c396802882f305e41d440b381663c8c4358f9c80f7012c03d859482f7075c3a341798b360eac2df800b0992487a0a3c0db04a5044e0a48a7114ee26c45398d15125d023e79b808f1d46044c8bd8f30811f38740898f31011e1f14790408f82263cc4047858502f1023e11c81471e7a023c06e826b02263cc404f84011e660bd479a414782263cc42d48146822706b40bd811300fe0662089c113055206b62058ea282270a0c70e83dd07463c84089851508160ff42048ea31e6a3cec2e8925308e20d120ccce1d07ba3c841d183fd08123cd479d85d124a631fc1a28b1482f7102c751803f07fa3cd415481aa82c31ae405d41479e7a3cdc1f080d7048e1f1422e825d1265)) (q (ReplayFast.packedGroup 6 0x4e35c86b1036e0bec159802b098213641768012805704cc15980710d7218f431f86b1013600ac0514071803e037c26b80f700e1037e00f80670266069c26484c309762c2417780df0ad60f0c07e8115020a096c08180430c49041612d81f7020738bc23583f481bf00741e4801f0d9a0004259409b8d7218f435882b307ed01be0d0800b043900ae2e68d288043018c00e80210aba29f2010c06300560084031850b154a150452e82d32316299a010c02100de037c117851103d101be27c8063039a01bc04d814881bf018c0e684f901371c342ac406f804201bc288870680df008427c80631532048c27f8aa3029a2a4433381cd074a171c3088c5a8043018c010802b955607048c582928043018c266814909f2056c281806f01360cc408184c7029a008406f87910e721f3c40a810515162a3c093864d069a12dc8558411005643343ba8190820b037c3c887cf0b622a6c1a683d923f9040e0888a8c80df29e42668149098e053401089b10dea037c198806f0f221e4c5458a9b102a201422086ce80430d7c010836a80df19340e18331040e1e84081835f027d018e031851713f5018e03184fb00de283455589bf0e0a06ec08284cd02921934091822f0f4205b46ce406f80c61de450085171531018e0318a7b0e1613e4899806e822316c4550406f80de144c53a82df00de13e428281110f5a33a4266819b0b8e048424b8495093206f40c1816302d633fa088c93705ca2a82037c06309f2281c037811b13520e1450089fd074a1c2c89983a91232110c7a5406f80c6281c092891905ca2822031c4f90a1a183c2fa89a9038a1a64504844500c627f409487ef0f2e0444384863f0fba0d7c03781170d1a0c8c5294117838a2824094811110e61b9c32a81190381044650481490b6a0cc43444063941211144fe8919141226a40318111099216d42e38e988223246416a89f91406084c23789fe806f120401b410f80fe04b2083c4430671037e0e1826e808301040aa40d986f64652064cdad023d02ce1158a74813f19ac27a409d813a3db47a8847f1ed10276825848d0cd902668698951013224a204dc9bb137a16c44da40958d9a009408b4091853a1e3a043c04f23f5020e1ec87a880c33f1c1059036808b492c1ff403d83a601f201dc70d04fd0096030803d01ba1404012804304a609742ce81710b7d009601d803d0086002c006800f00220094129825d0b3a16fc04d82ad0122011401383070c0a0254041881b04ba094c2ce85bf0cce08341118ae306fe1a9c08386c707fe07d40434083804a010c129825d0b3a16fc005800d001e004401e803b01360c1c04a8605055a199c048820d0446011401390cf0236036c571837f01061a9c0434095841a0044007800b050a02541ae409b841a0a842e982790aae0a141ac8095834a0822012c04301360094145833d004b00940488ad4804b0094030c03b008a014a012c0430136097482d809b0086097400582530b3a0884111803b00fe011401e801100c22c8c2ab8067004a037404a898b08fa054404e8c97032502762d485510cbe334c2f5826c80c300f403080dd0401018604d804304ba024400582530b3a08841578223007601fc022803d001a018412f82ad15d61e3c1af80dd013a316404f80d11dfa3c0c1e98a23161a2c7c0c08a4a813f383c73f84550ea21d9411f83811d2102762d4896d12de246c4b3815d0e850186021809b04ba002c129859d0442088c03f8045007a01843c78f851fb23b5472c8fdd0b0e03440a740618076026c021825d0016094c2ce822100c247fa04dc501007a0372048c03b0086011401e8011001a002c241801d0136027415b8c01012203648c58431039a05fc571805301be0c9438386db14da0f1c6dd84bb013d026e06480b30076011402980430136094a064c0b3003a00ec0218045007a0adc600837300a6097457986c5041102ce01d850123160b3a04ec09d0a01027e1be80c8813b0044006800b0906025400e803b008600f48ff82ac812b00ec02280530542002c021825d04a616741108aeb007600f41568095008a38646238520812b007404a811a80c309cc030409580860974129859d0b7e11f4353800b00860974129859d0442088c01d8045004e0044333863f09fa02748a1809f010e09b43028094813f2bfc04f80b28217022426741078cb2050a01dc425007602040e0403b807a037402181c104ba094c6a5803b0382010c12e825314be083408381fb0b52469c3808813021500ee088826c8067043c01d80331df9043e3bb8fa4812f0d7c04b8176821b014c00f410780fe041c4a1410b80fe30544e2410785ca2b1a082c4c7153903862c786fe81af18546c5403f855200fa06ac66b19bd034e6788349040a146a066c59b0b7d032e251841c81831ac40b040ad803e00e400e833f00ea1b1c15986bd0d6a2c2405685df095e16a40d881c90bd6011c29280c0815b007c2124075803e01d42ef85d3165e297a03ac2b30d7a1ad416b80750ada138c10a825a80eb1b1c1598287025e007c2f286b50d7a0b5c00e833f0d821a9c0658525040202b43658074815b15ac2f584f90b52039c33384c9103a459c24983cb0c420be418680e1203a40b40568f9a81971b1c00f8039003a030608d807b07160382043c48f09d201da023caff0aa2197c225843e803f) (ReplayFast.packedGroup 6 0x7c0148088803f133c00f802d007e46340a0403f805a1aa400f402d8faa069c3ea8ae301122bac014d11108d6007a010c05100ed007e06e82a9232e008400f8ae300e600a200fc02122f6007c247859b01dd008600f8f9d014e33c4010917b011900864598ae3012e012200fc0410472465c02080cf0506007c016802120560fcc81181a722f61e3c7378ae2804300841829028805b0794016401f83ca007c016c0190059007e1418041014e22cc024802103ca00648bd800d0b0e03ec00f864f1f8a00fa024cae3150a03ac32e40418032465c734838b1ce900fe0678fb1029e416201ec59b075a03da000c1c7000100c60db804901fe11ea016c07304b9009e33a8366802342a4006400f801a1f1411180d2801b003c006802700323fdc3c782a10021009e01f8952801f009c007803f0155009e0138e7f044600fc1358019017e411c0188fa504a62bcc016859d0cce1a1433a82ed09c6181492484e8804f02dc007c019004e00fc7fb800f248a3bf473f82430095003e7fb802723aa0abc81b803f04d6003403f822303e201041268fc708a2003c73f804d076a1d8c3b087250ed2013c14d90f70079013e01f8efd220e034415d80688083003401382a91dfa134c01f852f1cfd009e00c80271fee00341558010805335d4151865b0581009e00c8efd1f4a3fdc11b80410292009c26985a9017e411c0878751214a0e2c1c6897520a20182013c0271f4a3fdc11b8efd007e00a473f402780823e947fb80331dfa40dc01384d31a120c5a013c237055e00fc03f802703d61d4485283b51f8e083473f80d1121501067d28ff7046e00cc77e82af206e00fc03f86670082015c01381eb0ea21d648528725076a3f1c1068e7f009e034415d821680af3e947fb82371dfa00fc73f804b81a224ba013c585004d010681b904509a6038201fc019006200fc006825d00e6037201fc00d01ba029c0188fa51cfe08e403190430556043407d901c8063003400c82a71fee00461c5901c801b352c00680110062069c06e80e9007e031412a4031802239fc01881c1001a00647fb807f14be083410c403181a207e477e4011806200440e0403782161092018d1951fb20704006824d1f4a093c7fb8e7f00621d443b2807f157e43bc81e82d303b100c618f8027817e411a006c1c1001a0064129400da32a39fc7e38d4b1fb20b0415881f900fe3bf406e86d2800b009490d4001809600048bd83a90756125417f4001800242a48bd801907520b9c40e83ab0f8a11f4002800d004e3ed47d78f911d763c8c7d8813b080e06a47d584db0621000600c81e500020ea4002851a80030b9c00083a88023006412e400183ca0064000802104ba0004002847d005a42a48bd80190756004400a828303ce1d6439980310082023c01b900a808301047538f5f080e1a847ad86a72495010601b80791e1900c60358f1300f24042000c4a1000a0064806907120f2181c2c284a1000a11f400086a1063e1a9c3ab88030c66199c0b79076800300b4854800122f600642d482410b02016c17383a908fa128402c83ab0082015c3038031063e484440b403183ca023c01880931a41016e12085a903ca006412e802080b34064830808300d5015e0208057011e3d5c1ec80d480af075424e80570ea10106020901301aa417a02bc39901da1d74388804f2005014e105871f01c501462488174807b40f42758fc680570844886401980320ea401584a7003300640298424806b07540ed8f888057006408484248033020400c81c1224e0422014c0d11265008e01b8f0c80330704029912b232e095c15b40178d2e1a5418380b0802b352c01a401380fe2afa007cb2f04e20392001c01d001e1c2435b82fb00060f2c00590a70e121adc17d800300260052001c4cb0005005613587090d6e0bec36385ab1fb61a3408c816301b60f2c329800b002e43448a5825b21460e5c02d80b2801f1c2435b82fb0d8e11f4264800f01b61334009825b0402159c1138021082d004e06d826d0b86352c1538252801f1c2426486b705f649c41e5400387520d1c08d86c70006068c26885fd09760e5c5a58ae4800704cc6b680030e12113424483db0cea09d407b859b22860bb414784e30992132c6dd84fd0b860abc310928d015a194409e839706ee0d4402b803c800704cc00980cd00ce00541e383c90b1a168c0d18003037a447c2fb800f098e12ec000811b072e1184036400f82662c241e4856b019a019c00c825b03ee443c0f9912b001e0a742d080f90f1e11b200cce2f04b229c43b580651cc9005606680670266096c4118023002a000c4c58567065a00a200ac019002900a64c590cb1cd1008e00a8067034e1afc35b81b705f613040d187e91aed0066066806704b6159c71781331046004c88f85b700c6405a00ac13300ce0334005825b1046016402e8017002a004c001870b223e06f4364869b02b201f40e88019078607dc71781128033000c09980130e161e1a003c4bb078a0f1c2b580068007136426b80cd003204cc0098149003a00ac001898b0976000405787b91282340418040198266004c26c802b1316135c25d80510f7214a40a4814500460b740144013807202b4411400380261ae4358828900160bec6dd81b70d82007403382b30982000c00c83ab01360304176825b21a20a542db809d05c5))) (q (q (ReplayFast.packedGroup 6 0x134060400d803202b2005c0190071001e23482ce800b012c000924b2165000600086a9003e2c82000c03700020a84002801900160a2c027400580020054002800d099a132c23b800700ae207485482c4801b030c06b84cd0029000601b800122f60a8c003c02d00160064025878f0056325a000c02d0022001c05e818b0016006400080bf065a09744fd4001800a003400780010965003e0028019092a063409980150042325a006c02314562894162810105aa2852003c005000e18540c74007903a003400c8007002a133428c814901ce0d2c00e4007903a00340088057000e003a008c0050022129401240118032006c255800500aa004400a84cd02921264013801d0f720112013c01b000a006400a84cd01ea0e1c2df8bd9095a00fc18180a90129006e0128004801700dc15392450036002a010c4cd06e9002e00580190f8a003420282f10716409a00dc037002a0a9c002924b0702022c1a581bd0036206a002c027248a005400c800b005e02fc195802d00020034019803109961b8c07b8c9700a203c40688021000a1d22018c02f000200b400c80cd006100ce00a802f000200b400c84cd007a00c601d8c96805f00040138019005a013c12a825a804f00040138015003200cc01784a5188e459c0be84d500160ca406482f0805f0004019800d004e00bc01a8015003200ec01890111fc600e40478677098e18249258e1901ce4a542f08a97201e17241ca90008067009c019803b80322c240c2813309a616fc256859d063500ce0068019201a103c0058dad077d00c600c84d5065219dc02b4027805e005438684cd004e15640e780010061001e00380208063046c02b805f02a601aa013c07f103a00542aa84cd005e0064265870d00624a3408d874d223e1fdc1fc80270076134c1968aff082500c640e802d00ae00340078031004100be0658015005e02fc00c867d0ab2067410481c7008200640528aff09a6019c12c402f802a00bc6d180330083006480680bf201e3e442ac81cf217a071c047800d091a0fec734402f805e00ce3859290805f006419480bf2522000435881b709a60612015c0190096013c129820d0aa20b94028401d8de6027c1794015805617a40158019003a013c00a862300b2150c021807f1a9600b40058abf141e014c03090d30a1a06fc2d88cfd0e6241dc2f7803300ea0f048ea8040802b00640278047002a00ae016804b0002013c017805b0b7e358c073859d00560b040dc82a30ee5016e000804f0032134c337878e805f00bc027402180420032012c025145900be02d86750d0a00bc1b3405b8032011e12d802d00b20004269800d010a0e9402b402f8032177c027802f00ba096a017c02d00b2000400683a5009e00642ef87090b5216f405f805b0bd600bc05680d9005a012c0e585eb0b5200642fe803d192e2cbc023402f965a33bc595401f820e10bc01740178566005a001c01f0005018600f809880bf007c03d405d8566055a02dc2b30391016600f820080af007c0984053803e1d7a028c01f05b1013e00f8500809b0acc2b9404b803e254a024c01f1bf5010e00f80ae8083007c49f4033803e2522017c01f12f1008e00f891a802b098c00a400f8bb212142488f5e8017002c00c8ee48017010c007800b1d76161c1d180330092088c01181ed0ea61c5c3ab8781064601040178f1105ee489419a8f0306120c3a021ce0f001e002c75d8587074600cc024822300463c4c0f6875710060c8c01780431e06012c02884bb028d012e007800b1d76008c789802f00863c0c33380cc8093010406e80aa8047003c1d180bf0045010e1e980868083010c020800f074600bc01680c7099212ec0508235017e33fa020c041008700b4781800f07a6383a020c041001e0e8c01685c719fd010603f800f00163aec2c383a30066088c0f587510f7e00b414880c7096a130c25d8019178a33fc786800f074602fc5ec8f13046a0fbc90e8ea7213a3b62005c00f0746008c0058ec90082383c128802f045a26c2005c00f008216bc75380bf1e2612440c3800b005e012c10f8ed906121db2020c0bf1e2601240218ea71dca003c70780411e1a090c0268f0300be4882024c049017e3c4a024cec900863a9c772800f009e0c2470780491e06166c13a80b50b7d013e7648e0f001e00bc77280431d4e320c76c8041031a3c32026c4910b060f4c1de80e280833b940218ea7001e160c01783611c8e199c020404984620f4c02940438d3a02fc06e804280830334368402f805e00641988ee4805f383c02480191dca04ec753804d1e22383c75d8ee5047a003c1fd88411e0600bc787848b08fe0104789402f9e22003c1d18cff1c1e3aec772823d005e3dd476488411e060fec02780cb0469013e15988010ae2055c0a4404d9d763b9411e800f0b0e02fc789831f0eae200c0a486850cea013476c805103123c0c1e984b10916013c78740519e26003c1d18f0d046a30a2027c1e30d0a187c2b680b8809b02fc789823d001e00bc30484e90d4e0d9a024c0190091012e125806e8093383c0248ee48087010c212829d0fc6254a024c13b1d4e164c1c58ef0804733fc016400f80923bf400787c51d75003e78980111d4e3bf41d4800f1dfa128424a80231e1d01260e38efc80830fc4786403f8ad6085484e402989a600b200fc01f051a) (ReplayFast.packedGroup 2 0x1e00c8015000a004c385801f04b6036c1e684c1017603cc003401b802e00b400d80190f8a00a400e825b003f070404882ce803b005406d84cb0091006e00c87c50ba9005e00c825d009d004e00b82e50025005e025801105422bac000400986460022008c019009e003c3848017001a1b22007c6730002)) (q (ReplayFast.packedGroup 1 0x640008007001e004400191d50095001e38580090ab2067c0008b91000d002636386b50196002c006801107660022003c017005a006c00387c509a5) (ReplayFast.packedGroup 0 0x15000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26217 : (runProg 6 (evenMask 217) (s26217,get4 s26217 0) p26217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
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
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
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
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h38 h68 h76 h88 h90 h96 h100 h102 h104 h108 h114 h118 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s26217 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3800,(R Z7653 u104 104),(R u1 Z3 1)⟩,⟨Z934,Z5066,Z934,Z934⟩,⟨(R u38 Z1928 38),(R Z6014 u68 68),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u24 Z2878 24),(R Z6713 u68 68),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4178 u120 120),Z7850,(R u65 Z226 65)⟩,⟨Z1075,(R (R Z5234 u26 26) u90 90),Z1075,Z1075⟩,⟨Z2142,Z6139,Z2142,Z2142⟩,⟨Z3112,(R Z6845 u68 68),Z3112,Z3112⟩⟩,⟨⟨(R u65 Z452 65),(R Z4726 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1283 u90 90),(R (R Z5514 u26 26) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2355,Z6306,Z2355,Z2355⟩,⟨(R u63 (R u32 Z3271 32) 63),Z6998,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z717,(R Z4864 u100 100),Z717,Z717⟩,⟨(R Z1550 u96 96),Z5822,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2545 49),Z6538,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3585,Z7192,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,Z7696,(R u65 Z31 65)⟩,⟨Z969,(R (R Z5103 u26 26) u90 90),Z969,Z969⟩,⟨Z2022,Z6050,Z2022,Z2022⟩,⟨Z2961,(R Z6738 u68 68),Z2961,Z2961⟩⟩,⟨⟨Z281,(R (R Z4376 u26 26) u90 90),Z281,Z281⟩,⟨(R u118 Z1111 118),(R Z5304 u120 120),(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨(R u108 Z2173 108),Z6170,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3164 127),Z6884,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4761,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1393,(R (R (R (R Z5548 u26 26) u90 90) u100 100) u120 120),Z1393,Z1393⟩,⟨Z2381,Z6406,Z2381,Z2381⟩,⟨Z3352,Z7041,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z745 79),Z4896,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5847 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),Z6568,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3639,Z7245,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3993 u26 26) u90 90),Z7745,(R u65 Z68 65)⟩,⟨Z986,(R Z5155 u100 100),Z986,Z986⟩,⟨(R u38 Z2042 38),(R Z6076 u104 104),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R Z3012 u114 114),(R Z6761 u68 68),(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R u79 Z331 79),Z4464,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1177 u88 88),(R (R Z5338 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2223 108),(R Z6207 u104 104),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u118 Z3220 118),Z6914,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4785 u26 26) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5586 u26 26) u90 90),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6454,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3452,Z7118,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4938 u26 26) u76 76) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1809,Z5931,Z1809,Z1809⟩,⟨(R (R Z2695 u114 114) u120 120),(R Z6603 u104 104),(R (R Z2695 u114 114) u120 120),(R (R Z2695 u114 114) u120 120)⟩,⟨Z3699,(R Z7336 u104 104),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4072 u76 76),Z7793,(R Z139 u68 68)⟩,⟨Z1025,(R (R Z5208 u26 26) u90 90),Z1025,Z1025⟩,⟨Z2110,Z6106,Z2110,Z2110⟩,⟨(R u127 Z3062 127),(R Z6814 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z4634,(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R (R Z5419 u26 26) u90 90),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2318,Z6248,Z2318,Z2318⟩,⟨(R u127 Z3254 127),Z6973,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z678,(R (R Z4813 u26 26) u90 90),Z678,Z678⟩,⟨(R u32 Z1502 32),(R (R Z5771 u100 100) u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 Z2514 49),Z6496,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3501,(R Z7154 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5018 u76 76) u100 100) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1837,(R Z5984 u68 68),Z1837,Z1837⟩,⟨(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u120 120),(R Z6644 u104 104),(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u120 120),(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u120 120)⟩,⟨Z3756,(R Z7470 u104 104),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3842,(R Z7660 u104 104),(R u1 Z18 1)⟩,⟨Z940,(R Z5070 u120 120),Z940,Z940⟩,⟨(R u38 Z1935 38),(R Z6026 u68 68),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u49 Z2921 49),(R Z6720 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4200 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1079 24),(R Z5270 u100 100),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2146,(R Z6144 u104 104),Z2146,Z2146⟩,⟨(R u108 Z3116 108),(R Z6850 u68 68),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z481,(R (R (R Z4737 u26 26) u76 76) u90 90),Z481,Z481⟩,⟨Z1341,(R (R Z5519 u26 26) u90 90),Z1341,Z1341⟩,⟨(R u38 Z2359 38),Z6314,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3291 127),Z7012,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z721,Z4877,Z721,Z721⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5826,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2594,(R Z6544 u104 104),Z2594,Z2594⟩,⟨Z3602,(R Z7220 u104 104),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,(R Z7714 u104 104),(R u1 Z36 1)⟩,⟨Z973,(R (R Z5111 u26 26) u90 90),Z973,Z973⟩,⟨(R Z2028 u104 104),Z6058,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2976,(R Z6744 u68 68),Z2976,Z2976⟩⟩,⟨⟨Z290,(R (R Z4400 u26 26) u90 90),Z290,Z290⟩,⟨(R u118 Z1121 118),(R Z5310 u120 120),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R u108 Z2177 108),Z6184,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3190,Z6895,Z3190,Z3190⟩⟩,⟨⟨(R u15 Z531 15),Z4766,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u32 Z1401 32),(R (R (R Z5563 u26 26) u90 90) u120 120),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2390,Z6414,Z2390,Z2390⟩,⟨Z3373,Z7052,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z749 79),(R Z4904 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),Z5855,(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨Z2647,(R Z6574 u104 104),Z2647,Z2647⟩,⟨Z3651,(R Z7258 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,(R Z4012 u100 100),Z7755,Z88⟩,⟨Z990,Z5167,Z990,Z990⟩,⟨(R u38 Z2046 38),Z6086,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R (R Z3017 u90 90) u114 114),(R Z6768 u68 68),(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4502 u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u32 (R u24 Z1184 24) 32),(R Z5353 u100 100),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨(R u108 Z2271 108),Z6212,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3226,(R Z6925 u104 104),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z646 79),Z4791,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1468 u31 31),(R Z5666 u100 100),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R Z2475 u44 44),Z6460,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3460,Z7127,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R (R Z4969 u26 26) u76 76) u90 90) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1814 u100 100),(R Z5955 u68 68),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2700,Z6615,Z2700,Z2700⟩,⟨Z3706,(R Z7380 u104 104),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z162,(R Z4098 u76 76),(R Z7802 u104 104),Z162⟩,⟨Z1045,(R Z5219 u120 120),Z1045,Z1045⟩,⟨Z2119,Z6118,Z2119,Z2119⟩,⟨Z3082,(R (R Z6822 u68 68) u104 104),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z411 1),Z4644,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1235,(R (R (R Z5428 u26 26) u90 90) u120 120),Z1235,Z1235⟩,⟨Z2329,Z6256,Z2329,Z2329⟩,⟨(R u127 Z3258 127),Z6978,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z688,(R (R Z4819 u26 26) u90 90),Z688,Z688⟩,⟨(R u32 Z1514 32),(R Z5777 u100 100),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2530 113),Z6504,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3521,Z7160,Z3521,Z3521⟩⟩,⟨⟨(R Z886 u26 26),(R Z5030 u76 76),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u38 Z1879 38),(R Z5992 u68 68),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R u118 (R (R Z2805 u102 102) u114 114) 118) u120 120),Z6659,(R (R u118 (R (R Z2805 u102 102) u114 114) 118) u120 120),(R (R u118 (R (R Z2805 u102 102) u114 114) 118) u120 120)⟩,⟨Z3761,Z7634,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R Z7672 u104 104),(R u65 Z22 65)⟩,⟨Z950,(R Z5078 u100 100),Z950,Z950⟩,⟨Z1977,Z6031,Z1977,Z1977⟩,⟨(R u113 Z2943 113),(R Z6725 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z255,(R (R Z4316 u26 26) u90 90),Z255,Z255⟩,⟨(R u24 Z1087 24),(R Z5276 u100 100),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2156,Z6154,Z2156,Z2156⟩,⟨(R u63 Z3128 63),(R (R Z6856 u68 68) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4745 u76 76),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1363 u31 31),(R (R Z5528 u26 26) u90 90),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u38 Z2365 38),(R Z6323 u104 104),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3317,(R Z7019 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z730 15),(R Z4886 u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1659,Z5831,Z1659,Z1659⟩,⟨(R u49 Z2598 49),Z6554,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3616,(R Z7231 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,Z7727,(R u1 Z40 1)⟩,⟨Z978,(R Z5128 u100 100),Z978,Z978⟩,⟨(R u38 Z2034 38),Z6064,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R Z2988 u26 26),(R Z6749 u68 68),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4412 u26 26) u90 90) u120 120),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u24 Z1130 24),Z5320,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2182,Z6195,Z2182,Z2182⟩,⟨(R u118 Z3208 118),Z6901,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u79 Z556 79),Z4772,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u32 Z1413 32),(R (R Z5571 u26 26) u90 90),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2398 u102 102),(R Z6422 u104 104),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3417,Z7108,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4923 u26 26) u76 76) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1765,(R Z5863 u120 120),Z1765,Z1765⟩,⟨Z2664,Z6586,Z2664,Z2664⟩,⟨Z3670,(R Z7274 u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4032,Z7765,(R u1 Z100 1)⟩,⟨Z1011,(R Z5180 u120 120),Z1011,Z1011⟩,⟨Z2055,Z6091,Z2055,Z2055⟩,⟨(R u63 Z3037 63),(R Z6781 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4572 u100 100),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u32 (R u24 Z1190 24) 32),(R (R Z5379 u100 100) u120 120),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6222,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u63 Z3242 63),Z6936,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4797,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1479,(R Z5761 u100 100),Z1479,Z1479⟩,⟨(R Z2479 u44 44),Z6470,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3488,Z7134,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z793 79),(R (R (R (R Z4976 u26 26) u76 76) u90 90) u120 120),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1821,(R Z5960 u68 68),Z1821,Z1821⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6626,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3722,Z7436,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z167,(R Z4116 u76 76),(R Z7819 u104 104),Z167⟩,⟨Z1052,(R (R (R Z5225 u26 26) u90 90) u100 100),Z1052,Z1052⟩,⟨Z2128,Z6126,Z2128,Z2128⟩,⟨Z3099,(R Z6829 u68 68),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z434 65),Z4668,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1256 u26 26),(R Z5440 u120 120),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2343,Z6272,Z2343,Z2343⟩,⟨(R u127 Z3262 127),(R Z6985 u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z694,(R (R Z4824 u26 26) u90 90),Z694,Z694⟩,⟨(R Z1525 u26 26),(R Z5782 u100 100),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2534 113),Z6518,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3553,Z7171,Z3553,Z3553⟩⟩,⟨⟨Z902,(R (R Z5039 u76 76) u120 120),Z902,Z902⟩,⟨Z1912,(R Z5998 u68 68),Z1912,Z1912⟩,⟨(R u63 Z2820 63),Z6671,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3765,Z7642,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3863,Z7684,(R u65 Z26 65)⟩,⟨Z964,(R Z5092 u100 100),Z964,Z964⟩,⟨Z2002,Z6036,Z2002,Z2002⟩,⟨(R u113 Z2953 113),(R Z6731 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u38 Z267 38),Z4344,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1101 u54 54),Z5297,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u108 Z2166 108),Z6159,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3153 127),(R (R Z6866 u68 68) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4751,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1382,(R (R (R Z5543 u26 26) u90 90) u100 100),Z1382,Z1382⟩,⟨Z2375,Z6338,Z2375,Z2375⟩,⟨Z3324,Z7026,Z3324,Z3324⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4891 u120 120),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5836 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2622 113),Z6559,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3620,Z7239,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3976 u76 76),Z7738,(R u1 Z44 1)⟩,⟨(R u24 Z982 24),(R Z5151 u100 100),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2038,Z6070,Z2038,Z2038⟩,⟨Z2992,(R Z6755 u68 68),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z315 15),(R Z4432 u100 100),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1168,(R (R (R Z5330 u26 26) u90 90) u100 100),Z1168,Z1168⟩,⟨(R Z2214 u44 44),Z6202,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u118 Z3214 118),Z6907,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z576,(R Z4781 u120 120),Z576,Z576⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z5581 u26 26) u90 90) u120 120),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6438,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3434,Z7112,Z3434,Z3434⟩⟩,⟨⟨Z758,(R Z4931 u76 76),Z758,Z758⟩,⟨Z1787,Z5879,Z1787,Z1787⟩,⟨Z2670,Z6591,Z2670,Z2670⟩,⟨Z3690,Z7280,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4040 u120 120),(R Z7778 u104 104),(R u65 Z127 65)⟩,⟨(R Z1020 u68 68),Z5193,(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨Z2105,Z6100,Z2105,Z2105⟩,⟨(R u127 Z3051 127),(R (R Z6786 u68 68) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4582 u100 100),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u32 (R u24 Z1196 24) 32),(R Z5400 u120 120),(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6234,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u127 Z3250 127),(R Z6964 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z669,Z4806,Z669,Z669⟩,⟨Z1496,(R Z5766 u100 100),Z1496,Z1496⟩,⟨(R Z2504 u104 104),Z6490,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3495,Z7144,Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5013 u76 76) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1828,(R Z5970 u68 68),Z1828,Z1828⟩,⟨(R u113 Z2743 113),(R Z6639 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3737,(R Z7446 u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4140,(R Z7829 u104 104),(R u1 Z206 1)⟩,⟨Z1070,(R (R Z5230 u26 26) u90 90),Z1070,Z1070⟩,⟨Z2134,Z6132,Z2134,Z2134⟩,⟨(R u108 Z3107 108),(R Z6836 u68 68),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z446 65),Z4704,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1274,(R Z5503 u120 120),Z1274,Z1274⟩,⟨Z2348,Z6291,Z2348,Z2348⟩,⟨(R u63 Z3267 63),Z6992,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z712,(R Z4860 u100 100),Z712,Z712⟩,⟨Z1546,Z5817,Z1546,Z1546⟩,⟨(R u113 Z2538 113),Z6531,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3572,Z7184,Z3572,Z3572⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z5058,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R Z1922 u102 102),(R (R Z6004 u68 68) u104 104),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2849 127),Z6692,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3774,Z7646,Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,Z7656,(R u1 Z5 1)⟩,⟨Z935,Z5067,Z935,Z935⟩,⟨(R u38 Z1929 38),(R Z6015 u68 68),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2880 u54 54),(R Z6714 u68 68),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4180 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1076,Z5245,Z1076,Z1076⟩,⟨Z2143,Z6140,Z2143,Z2143⟩,⟨(R u108 Z3113 108),(R Z6847 u68 68),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z459,Z4732,Z459,Z459⟩,⟨(R Z1285 u90 90),(R (R Z5516 u26 26) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u38 Z2356 38),Z6310,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3272 63),(R Z7002 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z718,(R (R Z4865 u100 100) u120 120),Z718,Z718⟩,⟨(R (R Z1552 u90 90) u96 96),Z5823,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2549 49),Z6539,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3589,Z7193,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R Z7698 u104 104),(R u65 Z32 65)⟩,⟨Z970,(R (R (R Z5105 u26 26) u90 90) u100 100),Z970,Z970⟩,⟨(R Z2024 u104 104),Z6052,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2965,(R Z6739 u68 68),Z2965,Z2965⟩⟩,⟨⟨Z284,(R (R (R Z4384 u26 26) u90 90) u100 100),Z284,Z284⟩,⟨(R u118 Z1112 118),Z5306,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R u108 Z2174 108),Z6172,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3165 127),Z6889,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4762,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1394,(R (R (R Z5549 u26 26) u90 90) u100 100),Z1394,Z1394⟩,⟨Z2384,Z6410,Z2384,Z2384⟩,⟨Z3353,(R Z7046 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z746 79),(R Z4898 u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1712,(R Z5850 u120 120),Z1712,Z1712⟩,⟨(R u113 Z2634 113),Z6570,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3641,Z7248,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3994 u26 26) u90 90),(R Z7750 u104 104),(R u65 Z69 65)⟩,⟨(R u24 Z987 24),(R Z5156 u100 100),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u38 Z2043 38),Z6078,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R (R Z3013 u90 90) u114 114),(R Z6763 u68 68),(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4476 u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1179 u88 88),(R (R Z5339 u26 26) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2224 108),(R Z6208 u104 104),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u118 Z3221 118),Z6916,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u15 Z622 15),Z4786,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1447,(R Z5615 u100 100),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6455,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3454,Z7120,Z3454,Z3454⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4945 u76 76),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1811,Z5943,Z1811,Z1811⟩,⟨(R (R (R Z2696 u100 100) u114 114) u120 120),(R Z6604 u104 104),(R (R (R Z2696 u100 100) u114 114) u120 120),(R (R (R Z2696 u100 100) u114 114) u120 120)⟩,⟨Z3701,Z7340,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4082 u76 76) u100 100),(R Z7797 u104 104),Z159⟩,⟨Z1037,(R Z5212 u100 100),Z1037,Z1037⟩,⟨Z2112,Z6108,Z2112,Z2112⟩,⟨(R u127 Z3063 127),(R Z6817 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),Z4636,(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨(R u24 Z1201 24),(R (R (R Z5421 u26 26) u90 90) u100 100),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2319,Z6250,Z2319,Z2319⟩,⟨(R u127 Z3255 127),Z6974,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z682,(R (R Z4814 u26 26) u90 90),Z682,Z682⟩,⟨(R u32 Z1503 32),(R Z5772 u100 100),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2515 49),Z6498,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3505,(R Z7155 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5019 u76 76) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1873 38),(R Z5986 u68 68),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R u118 (R Z2801 u114 114) 118) u120 120),(R Z6650 u104 104),(R (R u118 (R Z2801 u114 114) 118) u120 120),(R (R u118 (R Z2801 u114 114) 118) u120 120)⟩,⟨Z3758,(R Z7571 u104 104),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3847,(R Z7667 u104 104),(R u65 Z19 65)⟩,⟨Z941,Z5071,Z941,Z941⟩,⟨(R u38 Z1937 38),(R Z6027 u68 68),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u49 Z2930 49),(R Z6721 u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4260 u26 26) u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1081,(R Z5271 u100 100),Z1081,Z1081⟩,⟨Z2153,Z6146,Z2153,Z2153⟩,⟨(R u108 Z3117 108),(R Z6852 u68 68),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4738 u76 76),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1343,(R (R Z5520 u26 26) u90 90),Z1343,Z1343⟩,⟨(R u38 Z2362 38),Z6318,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3293 127),Z7013,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z722,Z4879,Z722,Z722⟩,⟨(R u32 (R u24 Z1617 24) 32),Z5827,(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u49 Z2595 49),Z6546,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3613,Z7227,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,(R Z7715 u104 104),(R u1 Z37 1)⟩,⟨Z974,(R (R (R Z5112 u26 26) u90 90) u120 120),Z974,Z974⟩,⟨Z2029,Z6060,Z2029,Z2029⟩,⟨Z2977,(R Z6745 u68 68),Z2977,Z2977⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4404 u26 26) u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u118 Z1122 118),(R Z5311 u120 120),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨(R u108 Z2178 108),Z6186,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3196,Z6897,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z550 79),Z4768,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1404,(R (R Z5568 u26 26) u90 90),Z1404,Z1404⟩,⟨Z2393,Z6416,Z2393,Z2393⟩,⟨Z3375,Z7067,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4907 u26 26) u76 76) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z5856,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨Z2655,(R Z6575 u104 104),Z2655,Z2655⟩,⟨Z3661,(R Z7265 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4018,Z7756,(R u1 Z89 1)⟩,⟨Z998,(R Z5169 u120 120),Z998,Z998⟩,⟨Z2047,Z6087,Z2047,Z2047⟩,⟨Z3018,(R (R Z6772 u68 68) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z344 79),(R Z4560 u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 Z1185 24),(R Z5375 u100 100),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u108 Z2274 108),Z6218,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3235 63),Z6929,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4792,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1470 u31 31),Z5688,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2476 u44 44),Z6462,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3463,(R Z7130 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R (R Z4972 u26 26) u76 76) u90 90),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z1815 u100 100),(R Z5956 u68 68),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2719 49),Z6616,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3716,Z7384,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z164,(R Z4100 u76 76),Z7804,Z164⟩,⟨Z1046,Z5221,Z1046,Z1046⟩,⟨Z2121,Z6120,Z2121,Z2121⟩,⟨Z3086,(R Z6825 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z414 1),Z4652,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1247,(R (R Z5429 u26 26) u90 90),Z1247,Z1247⟩,⟨Z2330,Z6260,Z2330,Z2330⟩,⟨(R u127 Z3259 127),Z6979,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z689,(R (R Z4821 u26 26) u90 90),Z689,Z689⟩,⟨(R u32 Z1515 32),(R Z5778 u100 100),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2531 113),(R Z6507 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3531,Z7162,Z3531,Z3531⟩⟩,⟨⟨Z887,(R Z5031 u76 76),Z887,Z887⟩,⟨Z1891,(R Z5994 u68 68),Z1891,Z1891⟩,⟨Z2806,Z6662,Z2806,Z2806⟩,⟨Z3762,Z7635,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,Z7674,(R u65 Z23 65)⟩,⟨Z951,Z5084,Z951,Z951⟩,⟨Z1978,Z6032,Z1978,Z1978⟩,⟨(R u113 Z2946 113),(R Z6727 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u38 Z256 38),Z4324,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u24 Z1088 24),(R Z5289 u120 120),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u108 Z2163 108),Z6155,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u63 Z3140 63),(R Z6862 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z492,(R Z4746 u76 76),Z492,Z492⟩,⟨(R Z1366 u31 31),(R (R (R Z5529 u26 26) u90 90) u120 120),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u38 Z2366 38),Z6326,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3318,(R Z7021 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z731 15),Z4888,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5832 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2607 49),Z6555,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3617,Z7235,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,Z7729,(R u1 Z41 1)⟩,⟨Z979,Z5131,Z979,Z979⟩,⟨Z2035,Z6066,Z2035,Z2035⟩,⟨(R Z2989 u26 26),(R Z6752 u68 68),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4414 u26 26) u90 90),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u24 Z1136 24),Z5323,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2187,Z6196,Z2187,Z2187⟩,⟨Z3210,Z6902,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z557 79),(R Z4774 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1414,(R (R Z5573 u26 26) u90 90),Z1414,Z1414⟩,⟨(R Z2399 u102 102),(R Z6423 u104 104),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3418,Z7109,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z754 79),(R Z4924 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1770,(R Z5866 u120 120),Z1770,Z1770⟩,⟨Z2665,Z6587,Z2665,Z2665⟩,⟨Z3680,(R Z7275 u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4034,(R Z7769 u104 104),(R u1 Z101 1)⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z5187 u120 120),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2083,Z6092,Z2083,Z2083⟩,⟨(R u127 Z3045 127),(R Z6782 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z366,(R Z4574 u100 100),Z366,Z366⟩,⟨(R u32 (R u24 Z1191 24) 32),(R Z5394 u120 120),(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6230,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z6937,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4799 u26 26) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1480,(R Z5762 u100 100),Z1480,Z1480⟩,⟨(R u108 Z2492 108),Z6472,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3489,Z7136,Z3489,Z3489⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R (R Z4977 u26 26) u76 76) u90 90),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1822,(R Z5962 u68 68),Z1822,Z1822⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6627,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3724,(R Z7437 u104 104),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z194,Z4122,(R Z7820 u104 104),Z194⟩,⟨Z1053,(R (R Z5227 u26 26) u90 90),Z1053,Z1053⟩,⟨Z2130,Z6127,Z2130,Z2130⟩,⟨(R u108 Z3100 108),(R Z6830 u68 68),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4684 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1259 u26 26),(R (R Z5470 u100 100) u120 120),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2344,Z6279,Z2344,Z2344⟩,⟨(R u127 Z3263 127),Z6986,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z695,(R (R Z4825 u26 26) u90 90),Z695,Z695⟩,⟨Z1534,(R (R Z5783 u100 100) u120 120),Z1534,Z1534⟩,⟨(R u113 Z2535 113),Z6519,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3555,Z7176,Z3555,Z3555⟩⟩,⟨⟨(R (R Z912 u90 90) u114 114),(R Z5042 u76 76),(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,⟨(R Z1918 u102 102),(R Z6000 u68 68),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2826 63),Z6672,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3767,Z7643,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3864,Z7688,(R u65 Z28 65)⟩,⟨Z965,Z5098,Z965,Z965⟩,⟨Z2015,Z6038,Z2015,Z2015⟩,⟨(R u113 Z2955 113),(R Z6733 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z268,Z4354,Z268,Z268⟩,⟨Z1108,(R Z5300 u120 120),Z1108,Z1108⟩,⟨Z2168,Z6166,Z2168,Z2168⟩,⟨(R u127 Z3154 127),(R (R Z6868 u68 68) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4754 u26 26) u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1389,(R (R (R Z5544 u26 26) u90 90) u100 100),Z1389,Z1389⟩,⟨Z2377,Z6346,Z2377,Z2377⟩,⟨Z3325,Z7031,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z742 79),Z4892,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5838,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2623 113),Z6560,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3632,Z7240,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3980,Z7740,(R u1 Z45 1)⟩,⟨(R u24 Z983 24),(R Z5152 u100 100),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2039,Z6071,Z2039,Z2039⟩,⟨Z2994,(R Z6756 u68 68),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z318 15),Z4440,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1171,(R (R Z5333 u26 26) u90 90),Z1171,Z1171⟩,⟨(R u108 Z2217 108),Z6203,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3216,(R Z6910 u104 104),Z3216,Z3216⟩⟩,⟨⟨Z579,Z4782,Z579,Z579⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5582 u26 26) u90 90),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6446,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3437,Z7114,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4934 u76 76) u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1788,Z5903,Z1788,Z1788⟩,⟨Z2671,Z6598,Z2671,Z2671⟩,⟨Z3691,Z7287,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4044,(R Z7779 u104 104),(R u65 Z128 65)⟩,⟨(R (R Z1021 u68 68) u88 88),(R (R Z5194 u26 26) u90 90),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2107,Z6102,Z2107,Z2107⟩,⟨(R u127 Z3056 127),(R Z6789 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4584 u100 100),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u32 (R u24 Z1197 24) 32),Z5408,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2295,Z6242,Z2295,Z2295⟩,⟨(R u127 Z3251 127),Z6965,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z671,Z4809,Z671,Z671⟩,⟨Z1497,(R Z5768 u100 100),Z1497,Z1497⟩,⟨(R u49 Z2509 49),Z6492,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3496,(R Z7145 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5014 u76 76) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1830,(R Z5972 u68 68),Z1830,Z1830⟩,⟨(R u113 Z2744 113),(R Z6640 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3738,Z7450,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4160,Z7837,(R u1 Z207 1)⟩,⟨Z1071,(R (R Z5231 u26 26) u90 90),Z1071,Z1071⟩,⟨Z2135,Z6134,Z2135,Z2135⟩,⟨Z3108,(R Z6838 u68 68),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z447 65),(R Z4710 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1277,Z5505,Z1277,Z1277⟩,⟨(R u38 Z2350 38),Z6292,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z6993,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z714,(R Z4861 u100 100),Z714,Z714⟩,⟨(R (R Z1547 u90 90) u96 96),Z5818,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R (R u113 Z2540 113) u114 114),Z6534,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3575,Z7185,Z3575,Z3575⟩⟩,⟨⟨Z917,(R (R Z5059 u26 26) u90 90),Z917,Z917⟩,⟨Z1923,(R Z6006 u68 68),Z1923,Z1923⟩,⟨(R u127 Z2850 127),Z6698,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3793,Z7648,Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3829,Z7657,(R u1 Z9 1)⟩,⟨Z938,Z5068,Z938,Z938⟩,⟨(R u38 Z1931 38),(R Z6018 u68 68),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2912,(R Z6716 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z232 65),Z4184,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1077 24),(R Z5248 u100 100),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2144,(R Z6142 u104 104),Z2144,Z2144⟩,⟨(R u108 Z3114 108),(R Z6848 u68 68),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z472,(R Z4733 u76 76),Z472,Z472⟩,⟨(R Z1286 u90 90),(R (R Z5517 u26 26) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u38 Z2357 38),Z6311,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7006,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z719,(R Z4866 u100 100),Z719,Z719⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5824,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2550 49),Z6540,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3595,(R Z7195 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,Z7702,(R u65 Z34 65)⟩,⟨(R u24 Z971 24),(R (R Z5108 u26 26) u90 90),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R Z2025 u104 104),Z6054,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2966,(R Z6740 u68 68),Z2966,Z2966⟩⟩,⟨⟨Z285,(R (R Z4392 u26 26) u90 90),Z285,Z285⟩,⟨Z1119,(R Z5307 u120 120),Z1119,Z1119⟩,⟨(R u108 Z2175 108),Z6174,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3166 127),Z6890,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4763,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u32 Z1399 32),(R (R (R Z5550 u26 26) u90 90) u100 100),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2386,Z6411,Z2386,Z2386⟩,⟨Z3357,Z7049,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z747 79),(R Z4901 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1723 38),Z5853,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2635 113),Z6571,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3642,(R Z7250 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3996 u26 26) u90 90),(R Z7751 u104 104),(R u65 Z70 65)⟩,⟨(R u24 Z988 24),Z5165,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u38 Z2044 38),Z6079,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R Z3015 u90 90) u114 114),(R Z6764 u68 68),(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨(R u79 Z335 79),Z4484,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1180 u88 88),Z5345,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2241,Z6210,Z2241,Z2241⟩,⟨Z3222,Z6917,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z634 15),Z4787,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1452,Z5626,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6456,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3456,(R Z7121 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4949 u76 76) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1812 u100 100),Z5951,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2697 u100 100) u114 114),Z6607,(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩,⟨Z3703,Z7350,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4084 u76 76) u100 100),(R Z7799 u104 104),Z160⟩,⟨Z1038,Z5215,Z1038,Z1038⟩,⟨Z2113,Z6110,Z2113,Z2113⟩,⟨Z3068,(R Z6818 u68 68),Z3068,Z3068⟩⟩,⟨⟨Z406,(R Z4638 u120 120),Z406,Z406⟩,⟨(R u32 (R u24 Z1202 24) 32),(R (R Z5424 u26 26) u90 90),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2326,Z6252,Z2326,Z2326⟩,⟨(R u127 Z3256 127),(R Z6975 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z683,(R (R (R Z4816 u26 26) u90 90) u100 100),Z683,Z683⟩,⟨(R u32 Z1504 32),(R Z5774 u100 100),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2518 49),Z6500,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3517,(R Z7157 u104 104),Z3517,Z3517⟩⟩,⟨⟨Z864,(R (R Z5020 u76 76) u100 100),Z864,Z864⟩,⟨(R u38 Z1874 38),(R Z5990 u68 68),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R (R u118 (R (R Z2802 u102 102) u114 114) 118) u120 120),(R Z6651 u104 104),(R (R u118 (R (R Z2802 u102 102) u114 114) 118) u120 120),(R (R u118 (R (R Z2802 u102 102) u114 114) 118) u120 120)⟩,⟨Z3759,Z7619,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3848,(R Z7669 u104 104),(R u65 Z20 65)⟩,⟨Z948,Z5072,Z948,Z948⟩,⟨(R u38 Z1939 38),(R Z6028 u68 68),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u49 Z2932 49),(R Z6722 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4302 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1082,(R Z5272 u100 100),Z1082,Z1082⟩,⟨Z2154,Z6147,Z2154,Z2154⟩,⟨Z3119,(R Z6853 u68 68),Z3119,Z3119⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4741 u76 76) u100 100),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1355,(R (R (R Z5522 u26 26) u90 90) u100 100),Z1355,Z1355⟩,⟨(R u38 Z2363 38),Z6319,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3296 127),(R Z7016 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z723,Z4883,Z723,Z723⟩,⟨(R u32 (R u24 Z1623 24) 32),Z5828,(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,⟨(R u49 Z2596 49),Z6547,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3614,Z7228,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,(R Z7717 u104 104),(R u1 Z38 1)⟩,⟨(R u24 Z976 24),(R (R Z5113 u26 26) u90 90),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u38 Z2031 38),Z6062,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2986,(R Z6747 u68 68),Z2986,Z2986⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4408 u26 26) u90 90),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1123 u88 88),Z5312,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2180,Z6190,Z2180,Z2180⟩,⟨Z3200,Z6898,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z551 79),Z4769,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u32 Z1411 32),(R (R (R Z5569 u26 26) u90 90) u120 120),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R Z2395 u102 102),Z6418,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3378,Z7078,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4911 u76 76) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5857 u120 120),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2656,Z6578,Z2656,Z2656⟩,⟨Z3665,Z7268,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4020,Z7758,(R u1 Z91 1)⟩,⟨Z1000,Z5177,Z1000,Z1000⟩,⟨Z2049,Z6088,Z2049,Z2049⟩,⟨(R u63 Z3024 63),(R Z6776 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4568 u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 Z1186 24),(R Z5377 u100 100),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u108 Z2280 108),Z6219,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u63 Z3239 63),Z6934,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4795,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1471 u31 31),Z5692,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2477 u44 44),(R Z6466 u104 104),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3465,Z7131,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z786 79),(R (R (R Z4974 u26 26) u76 76) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1817,(R Z5958 u68 68),Z1817,Z1817⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6619,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3718,Z7423,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z165,(R Z4104 u76 76),Z7812,Z165⟩,⟨Z1048,(R (R Z5222 u26 26) u90 90),Z1048,Z1048⟩,⟨Z2122,Z6122,Z2122,Z2122⟩,⟨(R Z3094 u44 44),(R Z6826 u68 68),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z415 1),Z4658,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1248,(R (R Z5430 u26 26) u90 90),Z1248,Z1248⟩,⟨Z2338,Z6264,Z2338,Z2338⟩,⟨(R u127 Z3260 127),Z6981,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z690,(R (R Z4822 u26 26) u90 90),Z690,Z690⟩,⟨(R u32 Z1516 32),(R Z5779 u100 100),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2532 113),Z6510,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3547,Z7167,Z3547,Z3547⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z5033 u76 76) u120 120),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1897,(R Z5995 u68 68),Z1897,Z1897⟩,⟨(R u63 Z2814 63),Z6663,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3763,(R Z7636 u104 104),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,Z7677,(R u65 Z24 65)⟩,⟨Z952,(R (R Z5088 u26 26) u90 90),Z952,Z952⟩,⟨Z1983,Z6034,Z1983,Z1983⟩,⟨(R u113 Z2947 113),(R Z6728 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4332 u100 100),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u24 Z1090 24),(R Z5295 u120 120),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u108 Z2164 108),Z6156,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3151 127),(R (R Z6863 u68 68) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z503,(R Z4747 u76 76),Z503,Z503⟩,⟨Z1369,(R (R Z5530 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2367,Z6334,Z2367,Z2367⟩,⟨Z3319,Z7023,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z734 15),Z4889,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5834,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2610 49),Z6556,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3618,Z7237,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,Z7731,(R u1 Z42 1)⟩,⟨Z980,(R Z5149 u100 100),Z980,Z980⟩,⟨Z2036,Z6067,Z2036,Z2036⟩,⟨(R Z2990 u26 26),(R Z6753 u68 68),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4416 u26 26) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1141,(R Z5324 u120 120),Z1141,Z1141⟩,⟨Z2189,Z6198,Z2189,Z2189⟩,⟨(R u118 Z3211 118),Z6905,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R Z562 u76 76),Z4777,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1418 u26 26),(R (R Z5577 u26 26) u90 90),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2401,Z6426,Z2401,Z2401⟩,⟨Z3420,Z7110,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4927 u76 76) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1785,(R Z5870 u120 120),Z1785,Z1785⟩,⟨Z2666,Z6588,Z2666,Z2666⟩,⟨Z3682,(R Z7277 u104 104),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4036,Z7770,(R u1 Z104 1)⟩,⟨(R Z1018 u88 88),(R Z5190 u120 120),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2084,Z6098,Z2084,Z2084⟩,⟨(R u127 Z3049 127),(R Z6783 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4576 u100 100),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 Z1192 24),Z5398,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6231,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u127 Z3248 127),(R Z6939 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4800,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1494,(R Z5764 u100 100),Z1494,Z1494⟩,⟨(R u108 Z2493 108),Z6478,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3491,(R Z7138 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4981 u76 76) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1824,(R Z5964 u68 68),Z1824,Z1824⟩,⟨(R u113 Z2738 113),(R Z6630 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3733,Z7441,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4132,(R Z7822 u104 104),(R u1 Z200 1)⟩,⟨Z1063,(R (R Z5228 u26 26) u90 90),Z1063,Z1063⟩,⟨Z2131,Z6130,Z2131,Z2131⟩,⟨(R u108 Z3105 108),(R (R Z6832 u68 68) u104 104),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4698 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1260 u26 26),Z5489,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2345,Z6280,Z2345,Z2345⟩,⟨(R u63 Z3265 63),Z6989,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z706,(R Z4835 u120 120),Z706,Z706⟩,⟨Z1535,(R (R Z5786 u100 100) u120 120),Z1535,Z1535⟩,⟨(R u113 Z2536 113),Z6522,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3557,Z7177,Z3557,Z3557⟩⟩,⟨⟨(R Z913 u114 114),(R (R Z5044 u76 76) u120 120),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1919 u102 102),(R (R Z6002 u68 68) u104 104),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2846 127),Z6690,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3771,Z7644,Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3866,(R Z7690 u104 104),(R u65 Z29 65)⟩,⟨Z966,Z5101,Z966,Z966⟩,⟨Z2016,Z6040,Z2016,Z2016⟩,⟨(R u113 Z2956 113),(R Z6736 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z275,(R Z4360 u120 120),Z275,Z275⟩,⟨(R u118 Z1109 118),Z5302,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2169,Z6167,Z2169,Z2169⟩,⟨(R u127 Z3162 127),(R Z6870 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4756,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1390,(R (R (R Z5546 u26 26) u90 90) u100 100),Z1390,Z1390⟩,⟨Z2378,Z6347,Z2378,Z2378⟩,⟨Z3327,Z7033,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z743 79),Z4893,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5840 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2624 113),Z6566,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3633,(R Z7241 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3984,(R Z7741 u104 104),(R u65 Z66 65)⟩,⟨Z984,(R Z5153 u100 100),Z984,Z984⟩,⟨Z2040,Z6072,Z2040,Z2040⟩,⟨Z2997,(R (R Z6757 u68 68) u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z320 15),Z4444,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1174,(R (R Z5336 u26 26) u90 90),Z1174,Z1174⟩,⟨(R u108 Z2218 108),Z6204,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u118 Z3217 118),Z6911,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R Z588 u44 44),Z4783,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5583 u26 26) u90 90),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6447,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3439,Z7115,Z3439,Z3439⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4935 u76 76),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1789,Z5907,Z1789,Z1789⟩,⟨Z2682,Z6599,Z2682,Z2682⟩,⟨Z3696,Z7289,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4064 u76 76),(R Z7781 u104 104),(R u65 Z129 65)⟩,⟨(R (R Z1022 u68 68) u88 88),Z5204,(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z2108,Z6103,Z2108,Z2108⟩,⟨(R u127 Z3057 127),(R Z6790 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z4624,(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨(R u24 Z1198 24),(R Z5412 u120 120),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2300,Z6244,Z2300,Z2300⟩,⟨(R u127 Z3252 127),Z6971,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z676,(R Z4810 u120 120),Z676,Z676⟩,⟨Z1499,(R Z5769 u100 100),Z1499,Z1499⟩,⟨(R u49 Z2510 49),Z6494,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3498,Z7151,Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5015 u76 76) u100 100),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1831,(R Z5978 u68 68),Z1831,Z1831⟩,⟨(R u113 Z2745 113),(R Z6642 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3739,(R Z7454 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4164,Z7839,(R u1 Z213 1)⟩,⟨Z1072,(R (R (R Z5232 u26 26) u90 90) u120 120),Z1072,Z1072⟩,⟨Z2136,Z6136,Z2136,Z2136⟩,⟨(R u108 Z3109 108),(R Z6839 u68 68),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u65 Z449 65),Z4718,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1280,(R (R Z5509 u26 26) u90 90),Z1280,Z1280⟩,⟨Z2351,Z6298,Z2351,Z2351⟩,⟨(R u63 Z3269 63),(R Z6994 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z715,(R Z4862 u100 100),Z715,Z715⟩,⟨(R (R Z1548 u90 90) u96 96),Z5819,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2543 49),Z6535,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3578,Z7190,Z3578,Z3578⟩⟩,⟨⟨Z922,(R Z5063 u100 100),Z922,Z922⟩,⟨(R u38 Z1925 38),(R Z6007 u68 68),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z2852 127),Z6699,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3794,Z7649,Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3830,Z7659,(R u1 Z12 1)⟩,⟨Z939,Z5069,Z939,Z939⟩,⟨(R u38 Z1933 38),(R Z6019 u68 68),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u49 Z2920 49),(R Z6719 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4190,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1078 24),(R Z5255 u120 120),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2145,(R Z6143 u104 104),Z2145,Z2145⟩,⟨Z3115,(R (R Z6849 u68 68) u104 104),Z3115,Z3115⟩⟩,⟨⟨(R Z480 u26 26),(R Z4735 u76 76),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1287,(R (R (R Z5518 u26 26) u90 90) u120 120),Z1287,Z1287⟩,⟨Z2358,Z6312,Z2358,Z2358⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7009 u104 104),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z720,Z4876,Z720,Z720⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5825 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2551 49),(R Z6543 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3596,Z7199,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z35,Z3876,(R Z7705 u104 104),Z35⟩,⟨Z972,(R (R Z5110 u26 26) u90 90),Z972,Z972⟩,⟨(R Z2027 u104 104),Z6056,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2968,(R (R Z6741 u68 68) u104 104),Z2968,Z2968⟩⟩,⟨⟨Z287,(R (R Z4396 u26 26) u90 90),Z287,Z287⟩,⟨(R u118 Z1120 118),Z5309,(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨(R u108 Z2176 108),Z6182,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3177,(R Z6894 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z519 15),(R Z4765 u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u32 Z1400 32),(R (R Z5562 u26 26) u90 90),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2387,Z6412,Z2387,Z2387⟩,⟨Z3359,Z7050,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z748 79),(R Z4902 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1736,(R Z5854 u120 120),Z1736,Z1736⟩,⟨(R u113 Z2636 113),Z6572,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3644,Z7254,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4000,(R Z7753 u104 104),(R u65 Z71 65)⟩,⟨(R u24 Z989 24),Z5166,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u38 Z2045 38),Z6080,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R (R Z3016 u90 90) u114 114),(R Z6767 u68 68),(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨(R u79 Z340 79),Z4496,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1181,(R Z5349 u120 120),Z1181,Z1181⟩,⟨(R u108 Z2269 108),Z6211,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u118 Z3223 118),Z6920,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4789 u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1464,(R Z5665 u100 100),Z1464,Z1464⟩,⟨Z2454,Z6458,Z2454,Z2454⟩,⟨Z3458,Z7124,Z3458,Z3458⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1813 u100 100),(R Z5954 u68 68),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R (R Z2699 u100 100) u114 114) u120 120),Z6608,(R (R (R Z2699 u100 100) u114 114) u120 120),(R (R (R Z2699 u100 100) u114 114) u120 120)⟩,⟨Z3704,(R Z7355 u104 104),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z161,(R Z4092 u76 76),(R Z7800 u104 104),Z161⟩,⟨Z1044,Z5218,Z1044,Z1044⟩,⟨Z2115,Z6112,Z2115,Z2115⟩,⟨Z3071,(R Z6819 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z408 1),(R Z4640 u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 Z1205 24),(R (R Z5427 u26 26) u90 90),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2327,Z6255,Z2327,Z2327⟩,⟨(R u127 Z3257 127),Z6976,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z684,(R (R Z4818 u26 26) u90 90),Z684,Z684⟩,⟨Z1510,(R Z5775 u100 100),Z1510,Z1510⟩,⟨(R u49 Z2524 49),Z6503,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3519,Z7159,Z3519,Z3519⟩⟩,⟨⟨(R Z885 u26 26),(R Z5029 u76 76),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u38 Z1875 38),(R Z5991 u68 68),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u118 (R (R Z2804 u102 102) u114 114) 118),Z6658,(R u118 (R (R Z2804 u102 102) u114 114) 118),(R u118 (R (R Z2804 u102 102) u114 114) 118)⟩,⟨Z3760,Z7633,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3849,(R Z7670 u104 104),(R u65 Z21 65)⟩,⟨Z949,(R (R Z5074 u26 26) u90 90),Z949,Z949⟩,⟨(R u38 Z1942 38),Z6030,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2940 113),(R (R Z6724 u68 68) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z247,(R (R Z4314 u26 26) u90 90),Z247,Z247⟩,⟨Z1084,(R (R Z5274 u100 100) u120 120),Z1084,Z1084⟩,⟨Z2155,Z6148,Z2155,Z2155⟩,⟨(R u63 Z3127 63),(R Z6855 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4744 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1356,(R (R Z5525 u26 26) u90 90),Z1356,Z1356⟩,⟨Z2364,(R Z6322 u104 104),Z2364,Z2364⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z7018 u104 104),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u15 Z728 15),Z4884,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5830,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u49 Z2597 49),Z6548,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3615,Z7229,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,Z7722,(R u1 Z39 1)⟩,⟨(R u24 Z977 24),(R (R Z5114 u26 26) u90 90),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u38 Z2033 38),Z6063,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R Z2987 u26 26),(R Z6748 u68 68),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z297 u102 102),(R (R (R Z4410 u26 26) u90 90) u120 120),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1129,(R (R Z5313 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2181,Z6194,Z2181,Z2181⟩,⟨(R Z3201 u54 54),Z6900,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4770 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u32 Z1412 32),(R (R Z5570 u26 26) u90 90),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2396 u102 102),Z6419,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3412,Z7081,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z752 79),(R Z4917 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5861 u120 120),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2657,Z6580,Z2657,Z2657⟩,⟨Z3666,(R Z7272 u104 104),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4024,Z7763,(R u1 Z92 1)⟩,⟨Z1005,Z5178,Z1005,Z1005⟩,⟨Z2050,Z6090,Z2050,Z2050⟩,⟨(R u63 Z3025 63),(R Z6780 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z353,(R Z4570 u100 100),Z353,Z353⟩,⟨(R u32 (R u24 Z1187 24) 32),(R Z5378 u100 100),(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6220,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u63 Z3241 63),Z6935,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4796 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1478,Z5693,Z1478,Z1478⟩,⟨Z2478,(R Z6467 u104 104),Z2478,Z2478⟩,⟨Z3467,Z7133,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z788 79),(R (R (R Z4975 u26 26) u76 76) u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1819,(R Z5959 u68 68),Z1819,Z1819⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6620,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3719,Z7434,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4110 u76 76) u120 120),Z7816,Z166⟩,⟨Z1051,(R (R Z5223 u26 26) u90 90),Z1051,Z1051⟩,⟨Z2125,Z6124,Z2125,Z2125⟩,⟨(R Z3096 u44 44),(R Z6828 u68 68),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4664 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1254,Z5431,Z1254,Z1254⟩,⟨Z2342,(R Z6268 u104 104),Z2342,Z2342⟩,⟨(R u127 Z3261 127),Z6982,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z691,(R (R (R Z4823 u26 26) u90 90) u120 120),Z691,Z691⟩,⟨Z1520,(R Z5781 u100 100),Z1520,Z1520⟩,⟨(R u113 Z2533 113),Z6511,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3551,Z7169,Z3551,Z3551⟩⟩,⟨⟨(R Z889 u26 26),(R Z5037 u76 76),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1911,(R Z5996 u68 68),Z1911,Z1911⟩,⟨(R u63 Z2815 63),Z6670,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3764,Z7640,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,Z7682,(R u65 Z25 65)⟩,⟨Z960,Z5090,Z960,Z960⟩,⟨Z2001,Z6035,Z2001,Z2001⟩,⟨(R u113 Z2952 113),(R Z6730 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u38 Z263 38),Z4340,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1093,Z5296,Z1093,Z1093⟩,⟨(R u108 Z2165 108),Z6158,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3152 127),(R (R Z6865 u68 68) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4748 u76 76) u120 120),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1375,(R (R Z5531 u26 26) u90 90),Z1375,Z1375⟩,⟨(R u38 Z2368 38),Z6335,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3320,Z7024,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z737 15),Z4890,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5835 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2621 113),Z6558,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3619,Z7238,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3918 u26 26) u90 90),(R Z7734 u104 104),(R u1 Z43 1)⟩,⟨(R u24 Z981 24),(R Z5150 u100 100),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2037,Z6068,Z2037,Z2037⟩,⟨(R Z2991 u26 26),(R Z6754 u68 68),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4420 u26 26) u90 90),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1167,(R (R Z5328 u26 26) u90 90),Z1167,Z1167⟩,⟨(R Z2212 u44 44),Z6200,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u118 Z3212 118),Z6906,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z567,Z4779,Z567,Z567⟩,⟨Z1429,(R (R (R Z5578 u26 26) u90 90) u120 120),Z1429,Z1429⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6434,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3432,(R Z7111 u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z757 79),(R Z4929 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1786,(R Z5875 u68 68),Z1786,Z1786⟩,⟨Z2667,Z6590,Z2667,Z2667⟩,⟨Z3684,Z7279,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4038 u120 120),Z7772,(R u65 Z126 65)⟩,⟨(R (R Z1019 u68 68) u88 88),(R Z5191 u120 120),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2104,Z6099,Z2104,Z2104⟩,⟨(R u127 Z3050 127),(R Z6784 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4580 u100 100) u120 120),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u32 (R u24 Z1193 24) 32),Z5399,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6232,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u127 Z3249 127),Z6943,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4803 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1495,(R (R Z5765 u100 100) u120 120),Z1495,Z1495⟩,⟨(R u108 Z2499 108),Z6482,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3493,Z7141,Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4989 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1825,(R Z5968 u68 68),Z1825,Z1825⟩,⟨(R u113 Z2739 113),(R Z6631 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3735,Z7444,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4136 u26 26) u90 90),(R Z7827 u104 104),(R u1 Z201 1)⟩,⟨Z1064,(R (R Z5229 u26 26) u90 90),Z1064,Z1064⟩,⟨Z2133,Z6131,Z2133,Z2133⟩,⟨Z3106,(R Z6835 u68 68),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z441 65),(R Z4700 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1273,(R Z5491 u120 120),Z1273,Z1273⟩,⟨Z2347,Z6284,Z2347,Z2347⟩,⟨(R u63 Z3266 63),Z6991,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z710,Z4843,Z710,Z710⟩,⟨Z1536,(R (R Z5787 u100 100) u120 120),Z1536,Z1536⟩,⟨(R u113 Z2537 113),Z6530,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3561,(R Z7181 u104 104),Z3561,Z3561⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R (R Z5048 u76 76) u120 120),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R Z1920 u102 102),(R (R Z6003 u68 68) u104 104),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2847 127),Z6691,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3773,(R Z7645 u104 104),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3868,Z7694,(R u65 Z30 65)⟩,⟨Z967,(R (R Z5102 u26 26) u90 90),Z967,Z967⟩,⟨Z2019,Z6042,Z2019,Z2019⟩,⟨(R u113 Z2958 113),(R Z6737 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z276,(R (R Z4372 u26 26) u90 90),Z276,Z276⟩,⟨Z1110,Z5303,Z1110,Z1110⟩,⟨Z2172,Z6168,Z2172,Z2172⟩,⟨(R u127 Z3163 127),(R Z6880 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4758 u100 100),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1392,(R (R (R Z5547 u26 26) u90 90) u100 100),Z1392,Z1392⟩,⟨Z2380,Z6402,Z2380,Z2380⟩,⟨Z3351,Z7035,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z744 79),Z4894,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5845,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),Z6567,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3637,Z7244,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3992,Z7744,(R u65 Z67 65)⟩,⟨Z985,(R (R Z5154 u100 100) u120 120),Z985,Z985⟩,⟨(R u38 Z2041 38),(R Z6075 u104 104),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3003,(R Z6760 u68 68),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z328 79),(R Z4458 u120 120),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1176 u88 88),(R (R (R Z5337 u26 26) u90 90) u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2219 108),(R Z6206 u104 104),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u118 Z3218 118),Z6913,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R Z590 u44 44),Z4784,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R (R Z5584 u26 26) u90 90) u120 120),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6450,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3451,Z7117,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z762 15),(R Z4936 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1808,Z5915,Z1808,Z1808⟩,⟨(R (R (R Z2694 u100 100) u114 114) u120 120),Z6600,(R (R (R Z2694 u100 100) u114 114) u120 120),(R (R (R Z2694 u100 100) u114 114) u120 120)⟩,⟨Z3697,Z7296,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4068 u26 26) u76 76) u90 90),Z7783,(R u65 Z130 65)⟩,⟨Z1023,(R Z5205 u120 120),Z1023,Z1023⟩,⟨Z2109,Z6104,Z2109,Z2109⟩,⟨(R u127 Z3061 127),(R Z6792 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4628,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u32 (R u24 Z1199 24) 32),(R (R Z5418 u26 26) u90 90),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2315,Z6246,Z2315,Z2315⟩,⟨(R u127 Z3253 127),Z6972,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z677,Z4812,Z677,Z677⟩,⟨Z1500,(R Z5770 u100 100),Z1500,Z1500⟩,⟨(R u49 Z2511 49),Z6495,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3500,(R Z7152 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5016 u76 76) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1834,(R Z5982 u68 68),Z1834,Z1834⟩,⟨(R u118 Z2788 118),(R Z6643 u104 104),(R u118 Z2788 118),(R u118 Z2788 118)⟩,⟨Z3741,Z7458,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4168,Z7841,(R u65 Z221 65)⟩,⟨Z1074,(R (R Z5233 u26 26) u90 90),Z1074,Z1074⟩,⟨Z2141,Z6138,Z2141,Z2141⟩,⟨(R u108 Z3111 108),(R (R Z6841 u68 68) u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4724 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1282 u90 90),(R (R (R Z5511 u26 26) u90 90) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u38 Z2353 38),Z6302,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3270 63),Z6997,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z716,(R Z4863 u100 100),Z716,Z716⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5820 u120 120),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2544 49),Z6536,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3579,Z7191,Z3579,Z3579⟩⟩,⟨⟨Z927,Z5065,Z927,Z927⟩,⟨(R u38 Z1926 38),(R Z6008 u68 68),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R Z2855 u120 120),Z6706,(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z3799,Z7651,Z3799,Z3799⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26217 ok26217)
