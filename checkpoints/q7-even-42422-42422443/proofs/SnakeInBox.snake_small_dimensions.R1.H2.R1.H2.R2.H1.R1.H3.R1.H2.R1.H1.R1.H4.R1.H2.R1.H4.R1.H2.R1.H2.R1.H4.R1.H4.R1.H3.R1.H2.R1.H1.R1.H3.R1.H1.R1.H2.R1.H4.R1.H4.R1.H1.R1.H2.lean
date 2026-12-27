import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s20596 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819747494782369816) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 122607492284454) (lf 22542605918217) (lf 22542605918217)) (node (lf 2031828) (lf 891813885987192880) (lf 2031828) (lf 2031828)) (lf 1056893)) (node (node (lf 92918464454789) (lf 6863008542915004121128) (lf 92918464454789) (lf 92918464454789)) (node (lf 7583703057) (lf 1004411581708681284) (lf 7583703057) (lf 7583703057)) (lf 16443547813) (lf 3195187)) (node (node (lf 10134659219) (lf 136353267253326) (lf 10134659219) (lf 10134659219)) (node (lf 1548349) (lf 9002812823478508863496) (lf 1548349) (lf 1548349)) (lf 16040911055) (lf 3309941)) (node (node (lf 10805813397) (lf 105012756086796) (lf 10805813397) (lf 10805813397)) (node (lf 1053962173196812426) (lf 90163175014436) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 13872528070710259515448) (lf 927848737299611694))) (node (node (node (lf 1597579) (lf 16912449560) (lf 1597579) (lf 1597579)) (node (lf 57727649128457) (lf 860288695306485802) (lf 57727649128457) (lf 57727649128457)) (node (lf 1826911) (lf 1099005860212703280) (lf 1826911) (lf 1826911)) (lf 3326211)) (node (node (lf 13624369291) (lf 963862685677174824) (lf 13624369291) (lf 13624369291)) (node (lf 1089973376418857106) (lf 1044946177043005514) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 62129453998121) (lf 3178821)) (node (node (lf 85771907383428) (lf 1135007169977778230) (lf 85771907383428) (lf 85771907383428)) (node (lf 1441222253261226016) (lf 8560181037701221892104) (lf 1441222253261226016) (lf 1441222253261226016)) (lf 1990771) (lf 1597475)) (node (node (lf 1269903) (lf 1099000914021089292) (lf 1269903) (lf 1269903)) (node (lf 16107815056) (lf 7453313358275015016484) (lf 16107815056) (lf 16107815056)) (lf 17249018041) (lf 16107462768))) (node (node (node (lf 11074084997) (lf 10469572636) (lf 11074084997) (lf 11074084997)) (node (lf 10994736874783047434250) (lf 115461539381296) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 942183) (lf 9002893914660080746552) (lf 942183) (lf 942183)) (lf 3375385)) (node (node (lf 5301985295) (lf 8855256906177794457646) (lf 5301985295) (lf 5301985295)) (node (lf 3825655849) (lf 666607514862911496) (lf 3825655849) (lf 3825655849)) (lf 1117024664621449384) (lf 3162451)) (node (node (lf 18143619751945) (lf 134153237332063) (lf 18143619751945) (lf 18143619751945)) (node (lf 125357547602052) (lf 846753699786522636) (lf 125357547602052) (lf 125357547602052)) (lf 68727597867109) (lf 1597464)) (node (node (lf 6509830169) (lf 1004410478975811604) (lf 6509830169) (lf 6509830169)) (node (lf 8929206034056095482002) (lf 115454224236582) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2072701) (lf 138551552344160))) (node (node (node (lf 13355835527) (lf 7822203205952626606120) (lf 13355835527) (lf 13355835527)) (node (lf 103365502861452) (lf 891817741928415288) (lf 103365502861452) (lf 103365502861452)) (node (lf 1597603) (lf 8560235113882099269700) (lf 1597603) (lf 1597603)) (lf 3309861)) (node (node (lf 10035244966473436856328) (lf 12482838586) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 1531963) (lf 909801896485896200) (lf 1531963) (lf 1531963)) (lf 2072817) (lf 3195235)) (node (node (lf 14698127515) (lf 1004410478170505224) (lf 14698127515) (lf 14698127515)) (node (lf 57729259986953) (lf 81367081992212) (lf 57729259986953) (lf 57729259986953)) (lf 2023543) (lf 13087604776)) (node (node (lf 10773348921001831055364) (lf 860288694903832612) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14295802005) (lf 1044950569250865190) (lf 14295802005) (lf 14295802005)) (lf 2105591) (lf 102264245534736)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116985074618007576) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128487) (lf 107764957872166) (lf 57727649128487) (lf 57727649128487)) (node (lf 16846119123) (lf 909830483788398640) (lf 16846119123) (lf 16846119123)) (lf 8657969249)) (node (node (lf 92368171745412) (lf 9150404808059149271080) (lf 92368171745412) (lf 92368171745412)) (node (lf 63225878470707) (lf 1004418178778546244) (lf 63225878470707) (lf 63225878470707)) (lf 7047274567) (lf 3506487)) (node (node (lf 12013723795) (lf 136353804124246) (lf 12013723795) (lf 12013723795)) (node (lf 8389107741) (lf 7453313342881852227592) (lf 8389107741) (lf 8389107741)) (lf 1974385) (lf 3449251)) (node (node (lf 6936696433977169445004) (lf 1004403881369075724) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1695823) (lf 1044925280483065892) (lf 1695823) (lf 1695823)) (lf 136905775554745) (lf 12215148598))) (node (node (node (lf 872488965) (lf 1135039055815114776) (lf 872488965) (lf 872488965)) (node (lf 128104447385737) (lf 909832139498405930) (lf 128104447385737) (lf 128104447385737)) (node (lf 778319) (lf 9002893911361545863218) (lf 778319) (lf 778319)) (lf 3293449)) (node (node (lf 1140957195) (lf 9150666016837537234984) (lf 1140957195) (lf 1140957195)) (node (lf 30239992635415) (lf 1044950575089516626) (lf 30239992635415) (lf 30239992635415)) (lf 108807456308923179341512744) (lf 3342661)) (node (node (lf 116558702747780) (lf 138546787385416) (lf 116558702747780) (lf 116558702747780)) (node (lf 614467) (lf 7231790286609372577804) (lf 614467) (lf 614467)) (lf 7986896947) (lf 878297594512916496)) (node (node (lf 1564823) (lf 122605478920212) (lf 1564823) (lf 1564823)) (node (lf 102158438002440724053245970) (lf 7305793448880598712356) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 8389615707) (lf 16912769148))) (node (node (node (lf 11074183301) (lf 136349911810076) (lf 11074183301) (lf 11074183301)) (node (lf 12550758539) (lf 134155384815664) (lf 12550758539) (lf 12550758539)) (node (lf 1925349) (lf 9002920936257845018680) (lf 1925349) (lf 1925349)) (lf 3391773)) (node (node (lf 13892722831) (lf 1080959575597514798) (lf 13892722831) (lf 13892722831)) (node (lf 3825541145) (lf 8559955857719852957704) (lf 3825541145) (lf 3825541145)) (lf 1958123) (lf 3359067)) (node (node (lf 10330428896601853558792) (lf 1004384089891045384) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 47833655336967) (lf 7748434228663000907788) (lf 47833655336967) (lf 47833655336967)) (lf 13724936101522781798484) (lf 117658683621400)) (node (node (lf 10805813393) (lf 945860935041040404) (lf 10805813393) (lf 10805813393)) (node (lf 64327135158293) (lf 882806686598234150) (lf 64327135158293) (lf 64327135158293)) (lf 16980598973) (lf 85771570872336))) (node (node (node (lf 13745036271623) (lf 9150368779262130241576) (lf 13745036271623) (lf 13745036271623)) (node (lf 11142328842871013457934) (lf 1004418177973239864) (lf 11142328842871013457934) (lf 11142328842871013457934)) (lf 7047258149) (lf 3227943)) (node (node (lf 88520417976457) (lf 136351925076026) (lf 88520417976457) (lf 88520417976457)) (node (lf 11585104750433446215706) (lf 7305676339897124077576) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 7584211051) (lf 3211625)) (node (node (lf 14698111115) (lf 1004418174752014344) (lf 14698111115) (lf 14698111115)) (node (lf 1477237857281671176) (lf 1098959680723795988) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 16712130803) (lf 107213658587176)) (node (node (lf 15369314469) (lf 891817740586237988) (lf 15369314469) (lf 15369314469)) (node (lf 12618104422856248573974) (lf 9002812842170206535722) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2056439) (lf 117657408552976)))) (node (node (node (node (lf 1335429) (lf 12214255640) (lf 1335429) (lf 1335429)) (node (lf 31339370061861) (lf 115461539381286) (lf 31339370061861) (lf 31339370061861)) (node (lf 9224371956382669815962) (lf 945863679390810160) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17249050865)) (node (node (lf 2885787659) (lf 1080956277062434856) (lf 2885787659) (lf 2885787659)) (node (lf 11289920815357025861650) (lf 1099000917779185732) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 16577798375) (lf 3522875)) (node (node (lf 14161436819) (lf 16643981408) (lf 14161436819) (lf 14161436819)) (node (lf 16980091037) (lf 7231970428395444469768) (lf 16980091037) (lf 16980091037)) (lf 1657395039200722992) (lf 3391869)) (node (node (lf 188431) (lf 891817738975625228) (lf 188431) (lf 188431)) (node (lf 16040714443) (lf 9002776810074652622884) (lf 16040714443) (lf 16040714443)) (lf 141303956283625) (lf 1597512))) (node (node (node (lf 1409392645) (lf 756690505747988508) (lf 1409392645) (lf 1409392645)) (node (lf 127554691563656) (lf 1098983323848310826) (lf 127554691563656) (lf 127554691563656)) (node (lf 193522637217886) (lf 9002920932959310135346) (lf 193522637217886) (lf 193522637217886)) (lf 3293453)) (node (node (lf 9731940485) (lf 116559910174766) (lf 9731940485) (lf 9731940485)) (node (lf 101717107957911) (lf 1099005867393450088) (lf 101717107957911) (lf 101717107957911)) (lf 136904835915945) (lf 3457353)) (node (node (lf 5838921751) (lf 1135026961187078234) (lf 5838921751) (lf 5838921751)) (node (lf 1663171) (lf 6936714439023520940044) (lf 1663171) (lf 1663171)) (lf 16846332147) (lf 107212047974416)) (node (node (lf 8191210140627507527822) (lf 122605479002132) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 133605361361107) (lf 8560199067492894195748) (lf 133605361361107) (lf 133605361361107)) (lf 16980599003) (lf 1116999922186387510))) (node (node (node (lf 2617319431) (lf 85768350007324) (lf 2617319431) (lf 2617319431)) (node (lf 1400997) (lf 1004410480989077554) (lf 1400997) (lf 1400997)) (node (lf 1925351) (lf 8560181066288524214332) (lf 1925351) (lf 1925351)) (lf 3359007)) (node (node (lf 13892968591) (lf 12214403126) (lf 13892968591) (lf 13892968591)) (node (lf 11511308765289750265880) (lf 6789140484234552836104) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 16040943819) (lf 3375457)) (node (node (lf 1946378251) (lf 860280996443275272) (lf 1946378251) (lf 1946378251)) (node (lf 118211393151111) (lf 9002839847275296391180) (lf 118211393151111) (lf 118211393151111)) (lf 139104933028069) (lf 136352529055768)) (node (node (lf 352291) (lf 1098983322371915796) (lf 352291) (lf 352291)) (node (lf 16443416787) (lf 891820483057057830) (lf 16443416787) (lf 16443416787)) (lf 16980549821) (lf 756683907067609104))) (node (node (node (lf 22541666230281) (lf 113260972589096) (lf 22541666230281) (lf 22541666230281)) (node (lf 1071961176664260750) (lf 882810542942093372) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1908965) (lf 3244331)) (node (node (lf 720655664502898824) (lf 14362001480) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 138001260109995) (lf 846751500763267080) (lf 138001260109995) (lf 138001260109995)) (lf 7449960527) (lf 3285391)) (node (node (lf 33537051025429) (lf 1099000913752653832) (lf 33537051025429) (lf 33537051025429)) (node (lf 5302214667) (lf 909808493555744788) (lf 5302214667) (lf 5302214667)) (lf 16577880279) (lf 92369916264488)) (node (node (lf 56628540203047) (lf 945860936114782244) (lf 56628540203047) (lf 56628540203047)) (node (lf 14430036119) (lf 8560172049193664806954) (lf 14430036119) (lf 14430036119)) (lf 2023647) (lf 136349106503696)))) (node (node (node (node (lf 1335431) (lf 14630469656) (lf 1335431) (lf 1335431)) (node (lf 57728185999397) (lf 134153237332006) (lf 57728185999397) (lf 57728185999397)) (node (lf 16913219796) (lf 1044946171204288560) (lf 16913219796) (lf 16913219796)) (lf 3187075)) (node (node (lf 11476770955) (lf 927833888658145320) (lf 11476770955) (lf 11476770955)) (node (lf 133603213598867) (lf 1044957722384859206) (lf 133603213598867) (lf 133603213598867)) (lf 1108016365787996358) (lf 3440961)) (node (node (lf 10182981046450943836164) (lf 138555109113976) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564847) (lf 7748515291257270468616) (lf 1564847) (lf 1564847)) (lf 1974511) (lf 3359103)) (node (node (lf 1319055) (lf 1004418175020449804) (lf 1319055) (lf 1319055)) (node (lf 16174932113) (lf 909817289648767012) (lf 16174932113) (lf 16174932113)) (lf 136905641238713) (lf 14631067738))) (node (node (node (lf 4630683653) (lf 783712103512260636) (lf 4630683653) (lf 4630683653)) (node (lf 32438747488267) (lf 107764957872176) (lf 32438747488267) (lf 32438747488267)) (node (lf 843877) (lf 8560136028093227171896) (lf 843877) (lf 843877)) (lf 3178773)) (node (node (lf 1171471) (lf 131953073193006) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925142) (lf 6936606350433440595976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1117024664621465828) (lf 3440975)) (node (node (lf 14429642887) (lf 12818571312) (lf 14429642887) (lf 14429642887)) (node (lf 6778593349) (lf 909804095509151756) (lf 6778593349) (lf 6778593349)) (lf 16846315699) (lf 1080971122617221136)) (node (node (lf 270365) (lf 1004403881905946644) (lf 270365) (lf 270365)) (node (lf 8929206034056162730178) (lf 103358119936038) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16846250203) (lf 131954482479176))) (node (node (node (lf 4765048839) (lf 6715398561528040243240) (lf 4765048839) (lf 4765048839)) (node (lf 12684927117) (lf 1098983324385181746) (lf 12684927117) (lf 12684927117)) (node (lf 1990891) (lf 7748524331441874059332) (lf 1990891) (lf 1990891)) (lf 3178789)) (node (node (lf 26940249612301) (lf 12214599734) (lf 26940249612301) (lf 26940249612301)) (node (lf 16644513974) (lf 74770012225544) (lf 16644513974) (lf 16644513974)) (lf 15772246187) (lf 3490145)) (node (node (lf 6107127819) (lf 860288693024784392) (lf 6107127819) (lf 6107127819)) (node (lf 1035941177349128326) (lf 7305793435686459179020) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1135043461982863572) (lf 13087506460)) (node (node (lf 1466531) (lf 860280998322323492) (lf 1466531) (lf 1466531)) (node (lf 2007253) (lf 1098986069003108390) (lf 2007253) (lf 2007253)) (lf 1007727) (lf 95667175669776))) (node (node (node (lf 79790579942186610048679940) (lf 11275075624) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7583703087) (lf 945860937725395004) (lf 7583703087) (lf 7583703087)) (lf 2007269) (lf 3506479)) (node (node (lf 3422724115) (lf 16643981384) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150620029098) (lf 1044909887320358920) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16175194319) (lf 3506545)) (node (node (lf 10478020867438799962132) (lf 1004392886252634124) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 99740291233317385788735498) (lf 7305793440084505690132) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16577650871) (lf 11678277678)) (node (node (lf 88859811120682653817520134) (lf 1099000915631702052) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16644751572) (lf 846774590507466800) (lf 16644751572) (lf 16644751572)) (lf 9445859000902036996286) (lf 10469212184))))) (node (node (node (node (node (lf 286725) (lf 92363808899096) (lf 286725) (lf 286725)) (node (lf 57727112241189) (lf 105015708942374) (lf 57727112241189) (lf 57727112241189)) (node (lf 1794139) (lf 909828284765110320) (lf 1794139) (lf 1794139)) (lf 8658034801)) (node (node (lf 756683911430455428) (lf 819747495990444072) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11216124826914795094032) (lf 909834889686761540) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 15369543845) (lf 3227955)) (node (node (lf 10403094675) (lf 14227865684) (lf 10403094675) (lf 10403094675)) (node (lf 4094124061) (lf 6936804508817045258248) (lf 4094124061) (lf 4094124061)) (lf 16040911023) (lf 3342709)) (node (node (lf 12684894365) (lf 122604942131212) (lf 12684894365) (lf 12684894365)) (node (lf 8634058124478159274122) (lf 828752495148056612) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 13872528070710259417144) (lf 981891932828155950))) (node (node (node (lf 1597587) (lf 100060390408216) (lf 1597587) (lf 1597587)) (node (lf 57728185999369) (lf 860290894329774122) (lf 57728185999369) (lf 57728185999369)) (node (lf 794719) (lf 9002839868166017318962) (lf 794719) (lf 794719)) (lf 3350935)) (node (node (lf 13624500363) (lf 1080956277062631464) (lf 13624500363) (lf 13624500363)) (node (lf 8929061901273685835922) (lf 1044946171204460618) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 66527500509225) (lf 3195205)) (node (node (lf 116558702747794) (lf 9150666024534118629430) (lf 116558702747794) (lf 116558702747794)) (node (lf 1597507) (lf 9002956938666584981512) (lf 1597507) (lf 1597507)) (lf 7986913395) (lf 13086818339)) (node (node (lf 1564827) (lf 860277698713649172) (lf 1564827) (lf 1564827)) (node (lf 1966224) (lf 8560118002699601379364) (lf 1966224) (lf 1966224)) (lf 16712016057) (lf 16107724912))) (node (node (node (lf 13221568645) (lf 116558702215196) (lf 13221568645) (lf 13221568645)) (node (lf 10994736881380117200906) (lf 122609640030256) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 942187) (lf 7748524324844804292664) (lf 942187) (lf 942187)) (lf 3424537)) (node (node (lf 9731956875) (lf 95663954657326) (lf 9731956875) (lf 9731956875)) (node (lf 3825655833) (lf 7231790284410349322248) (lf 3825655833) (lf 3825655833)) (lf 1925227) (lf 3277139)) (node (node (lf 31338296188949) (lf 860264503768612872) (lf 31338296188949) (lf 31338296188949)) (node (lf 1026937276495052932) (lf 882782497342357516) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 112434676557187077582389332) (lf 107214597963800)) (node (node (lf 270353) (lf 1004411578487455764) (lf 270353) (lf 270353)) (node (lf 1744981) (lf 127550328537126) (lf 1744981) (lf 1744981)) (lf 1711438235534573684) (lf 1117024662070427760))) (node (node (node (lf 13355901063) (lf 7895990182247599030312) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 1004411580903374904) (lf 1433647) (lf 1433647)) (node (lf 8929278100447367282850) (lf 9003056050843736145988) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326245)) (node (node (lf 79724190736521) (lf 116560715481146) (lf 79724190736521) (lf 79724190736521)) (node (lf 33539064487979) (lf 1044909887320277000) (lf 33539064487979) (lf 33539064487979)) (lf 2072805) (lf 3309923)) (node (node (lf 12550627475) (lf 1004411577682149384) (lf 12550627475) (lf 12550627475)) (node (lf 57729259970569) (lf 882786895388786708) (lf 57729259970569) (lf 57729259970569)) (lf 8121147479) (lf 878301994170105896)) (node (node (lf 10773348921001831055364) (lf 860290893927120932) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 16443416725) (lf 1098993765584617510) (lf 16443416725) (lf 16443416725)) (lf 2105583) (lf 9664266256)))) (node (node (node (node (lf 1106053) (lf 11677319192) (lf 1106053) (lf 1106053)) (node (lf 31338833174537) (lf 122608700391462) (lf 31338833174537) (lf 31338833174537)) (node (lf 16846119115) (lf 1044938474622779440) (lf 16846119115) (lf 16846119115)) (lf 1056881)) (node (node (lf 92368641532038) (lf 7822257249148155150376) (lf 92368641532038) (lf 92368641532038)) (node (lf 11289668611578869858322) (lf 1044942878508122180) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 7047274535) (lf 3522871)) (node (node (lf 14161207443) (lf 131956025983066) (lf 14161207443) (lf 14161207443)) (node (lf 12685107357) (lf 7748461248061741924360) (lf 12685107357) (lf 12685107357)) (lf 70926084153393) (lf 3506553)) (node (node (lf 270359) (lf 860290892316508172) (lf 270359) (lf 270359)) (node (lf 12322920488879339945998) (lf 7231889378995314442276) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16712130793) (lf 13087719478))) (node (node (node (lf 1409359877) (lf 6420223628153316507676) (lf 1409359877) (lf 1409359877)) (node (lf 128105521160329) (lf 909820589593149482) (lf 128105521160329) (lf 128105521160329)) (node (lf 1827035) (lf 8560181060790966075442) (lf 1827035) (lf 1827035)) (lf 3326217)) (node (node (lf 1946296333) (lf 100067235512366) (lf 1946296333) (lf 1946296333)) (node (lf 65424633258023) (lf 1044957723190165586) (lf 65424633258023) (lf 65424633258023)) (lf 108807751456828358694338600) (lf 3162439)) (node (node (lf 1237015) (lf 981897974907617358) (lf 1237015) (lf 1237015)) (node (lf 680003) (lf 738667307253137420) (lf 680003) (lf 680003)) (lf 8255332403) (lf 10939924496)) (node (node (lf 1826967) (lf 860280997248581652) (lf 1826967) (lf 1826967)) (node (lf 102158438020455122562727954) (lf 8560172045895129923620) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 8389615675) (lf 16913031292))) (node (node (node (lf 13221666949) (lf 138548935098396) (lf 13221666949) (lf 13221666949)) (node (lf 15772115115) (lf 860288695843356722) (lf 15772115115) (lf 15772115115)) (node (lf 1990885) (lf 7305793462074738245692) (lf 1990885) (lf 1990885)) (lf 3440925)) (node (node (lf 11745222795) (lf 1116988373153349678) (lf 11745222795) (lf 11745222795)) (node (lf 8120639529) (lf 9002677715489687502856) (lf 8120639529) (lf 8120639529)) (lf 2056427) (lf 3490139)) (node (node (lf 10330428900450345598984) (lf 1004392885984198664) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 98531217785703672605851654) (lf 9002812825677532119052) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 13724936103172250566740) (lf 117660831105048)) (node (node (lf 10805805200) (lf 1004418175557320724) (lf 10805805200) (lf 10805805200)) (node (lf 64327135043605) (lf 891813885987192870) (lf 64327135043605) (lf 64327135043605)) (lf 2105597) (lf 6420223621556246741008))) (node (node (node (lf 22541666164743) (lf 9297942731852075089960) (lf 22541666164743) (lf 22541666164743)) (node (lf 11142328842871013425166) (lf 1044940129259290680) (lf 11142328842871013425166) (lf 11142328842871013425166)) (lf 7852564549) (lf 3326247)) (node (node (lf 9731940489) (lf 138550948364346) (lf 9731940489) (lf 9731940489)) (node (lf 138001394393267) (lf 8560054936911655288840) (lf 138001394393267) (lf 138001394393267)) (lf 7584211047) (lf 3260777)) (node (node (lf 14698373275) (lf 1044940126038065160) (lf 14698373275) (lf 14698373275)) (node (lf 1663051) (lf 7453250299084138692628) (lf 1663051) (lf 1663051)) (lf 16712130791) (lf 927848736896958504)) (node (node (lf 1026913085091496068) (lf 1004411579561197604) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14430134471) (lf 7231952432688632627242) (lf 14430134471) (lf 14430134471)) (lf 2056431) (lf 119856431841296)))) (node (node (node (node (lf 1597573) (lf 12482723864) (lf 1597573) (lf 1597573)) (node (lf 26940786647049) (lf 122609640030246) (lf 26940786647049) (lf 26940786647049)) (node (lf 16980336853) (lf 1044942872669356080) (lf 16980336853) (lf 16980336853)) (lf 17249018097)) (node (node (lf 5033271307) (lf 1116985074618269736) (lf 5033271307) (lf 5033271307)) (node (lf 102816619585683) (lf 1004413780866187334) (lf 102816619585683) (lf 102816619585683)) (lf 15638257863) (lf 3350935)) (node (node (lf 1220629) (lf 16912449632) (lf 1220629) (lf 1220629)) (node (lf 138551150198940) (lf 7305757404690416893960) (lf 138551150198940) (lf 138551150198940)) (lf 13577380161132323209264) (lf 3416479)) (node (node (lf 10551960966120767406094) (lf 1004411577950584844) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 16040714439) (lf 828752495148138532) (lf 16040714439) (lf 16040714439)) (lf 17249018101) (lf 13825064995))) (node (node (node (lf 2483134469) (lf 8855193845887406506012) (lf 2483134469) (lf 2483134469)) (node (lf 127555698237576) (lf 105015306240048) (lf 127555698237576) (lf 127555698237576)) (node (lf 1585337444088922144) (lf 9003056040948131495986) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3375377)) (node (node (lf 10537279629) (lf 117659421818926) (lf 10537279629) (lf 10537279629)) (node (lf 135802102669491) (lf 630578717172793352) (lf 135802102669491) (lf 135802102669491)) (lf 136905372803301) (lf 3162443)) (node (node (lf 12282159251) (lf 1117024657037197408) (lf 12282159251) (lf 12282159251)) (node (lf 1728707) (lf 7231862344203410636812) (lf 1728707) (lf 1728707)) (lf 16443662547) (lf 927848735286345744)) (node (node (lf 1318945) (lf 860285395295158292) (lf 1318945) (lf 1318945)) (node (lf 120410953375891) (lf 9003056033251550101540) (lf 120410953375891) (lf 120410953375891)) (lf 16980598971) (lf 113262784528456))) (node (node (node (lf 4764803079) (lf 927827291588378652) (lf 4764803079) (lf 4764803079)) (node (lf 12684976269) (lf 945860937054306354) (lf 12684976269) (lf 12684976269)) (node (lf 1990887) (lf 8560199080687033729084) (lf 1990887) (lf 1990887)) (lf 3440927)) (node (node (lf 1187857) (lf 113261912113206) (lf 1187857) (lf 1187857)) (node (lf 136901614297257) (lf 7231862342004387381256) (lf 136901614297257) (lf 136901614297257)) (lf 16040943787) (lf 3408225)) (node (node (lf 3959660571) (lf 1004396184519131144) (lf 3959660571) (lf 3959660571)) (node (lf 127007486173319) (lf 7231970430594467725324) (lf 127007486173319) (lf 127007486173319)) (lf 139104933028053) (lf 756694358065217564)) (node (node (lf 417827) (lf 1099000914557960212) (lf 417827) (lf 417827)) (node (lf 14295916693) (lf 909834881834975270) (lf 14295916693) (lf 14295916693)) (lf 16980549821) (lf 756683908678221840))) (node (node (node (lf 40133852274697) (lf 116559507521576) (lf 40133852274697) (lf 40133852274697)) (node (lf 130854635823246) (lf 1004410481660166204) (lf 130854635823246) (lf 130854635823246)) (lf 16443580645) (lf 3309867)) (node (node (lf 1204243) (lf 14630469704) (lf 1204243) (lf 1204243)) (node (lf 138001260109979) (lf 882780298319101960) (lf 138001260109979) (lf 138001260109979)) (lf 7449731119) (lf 3375473)) (node (node (lf 18143888187405) (lf 860268902083624972) (lf 18143888187405) (lf 18143888187405)) (node (lf 7181393995) (lf 945837291111579668) (lf 7181393995) (lf 7181393995)) (lf 16577880247) (lf 107213658783784)) (node (node (lf 88858040197222780681601030) (lf 1004418176631062564) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16577650839) (lf 8560181056392919564330) (lf 16577650839) (lf 16577650839)) (lf 2023615) (lf 138548129792016)))) (node (node (node (node (lf 1597575) (lf 786456) (lf 1597575) (lf 1597575)) (node (lf 57727112224777) (lf 134155384815654) (lf 57727112224777) (lf 57727112224777)) (node (lf 14631469212) (lf 1098989367538040880) (lf 14631469212) (lf 14631469212)) (lf 3195139)) (node (node (lf 13624254603) (lf 954855486422417448) (lf 13624254603) (lf 13624254603)) (node (lf 837769598262853778) (lf 1099000917913403462) (lf 837769598262853778) (lf 837769598262853778)) (lf 1908841) (lf 3506497)) (node (node (lf 10182981046451145187332) (lf 8855274924974350483510) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 4094107697) (lf 8560172030501967134728) (lf 4094107697) (lf 4094107697)) (lf 17248952553) (lf 3383707)) (node (node (lf 1564833) (lf 1044940126306500620) (lf 1564833) (lf 1564833)) (node (lf 1966286) (lf 1044925280483147812) (lf 1966286) (lf 1966286)) (lf 16712114361) (lf 14631329882))) (node (node (node (lf 4630814725) (lf 8855220867485170778140) (lf 4630814725) (lf 4630814725)) (node (lf 58827831894059) (lf 122608700391472) (lf 58827831894059) (lf 58827831894059)) (node (lf 876645) (lf 7305793459875714990136) (lf 876645) (lf 876645)) (lf 3277077)) (node (node (lf 3154255887) (lf 136351119769646) (lf 3154255887) (lf 3154255887)) (node (lf 1107989974287310998) (lf 7231754255613330292744) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 1080992019110461608) (lf 3457359)) (node (node (lf 14429905047) (lf 105015709261880) (lf 14429905047) (lf 14429905047)) (node (lf 97926681115941660810297348) (lf 1044912086343532556) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16309182643) (lf 107213658325016)) (node (node (lf 6509830173) (lf 860290892853379092) (lf 6509830173) (lf 6509830173)) (node (lf 8043744303020015894674) (lf 107756703318054) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16846250171) (lf 113262784675918))) (node (node (node (lf 9597689991) (lf 6862972514117985091624) (lf 9597689991) (lf 9597689991)) (node (lf 1548453) (lf 860290895269298232) (lf 1548453) (lf 1548453)) (node (lf 1925315) (lf 8560181070686570725444) (lf 1925315) (lf 1925315)) (lf 3195173)) (node (node (lf 10035172900632860393480) (lf 131953610063926) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 136351858475176) (lf 828737101985267720) (lf 136351858475176) (lf 136351858475176)) (lf 1974507) (lf 3514795)) (node (node (lf 10537361555) (lf 1004403881100640264) (lf 10537361555) (lf 10537361555)) (node (lf 1035945575395639430) (lf 8560172032700990390284) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1117027414004498644) (lf 783718705078321192)) (node (node (lf 1351717) (lf 105014366699556) (lf 1351717) (lf 1351717)) (node (lf 1745045) (lf 1044943972181000230) (lf 1745045) (lf 1745045)) (lf 974959) (lf 6715398548333900709904))) (node (node (node (lf 79791760605864921497911300) (lf 131952670539816) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 62125695688721) (lf 1044940129527726140) (lf 62125695688721) (lf 62125695688721)) (lf 1876165) (lf 3211569)) (node (node (lf 5570207763) (lf 16912449608) (lf 5570207763) (lf 5570207763)) (node (lf 9224227824150620029082) (lf 1098953083654111240) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16175194287) (lf 3539313)) (node (node (lf 10478020867438799962124) (lf 105012756004876) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1053962173398212802) (lf 8560172037099036901396) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 2039929) (lf 13087653934)) (node (node (lf 1384489) (lf 105014769303590) (lf 1384489) (lf 1384489)) (node (lf 1753300) (lf 1098976173398310960) (lf 1753300) (lf 1753300)) (lf 8658067577) (lf 85768349646872))))) (node (node (node (node (node (lf 155655) (lf 92365419511832) (lf 155655) (lf 155655)) (node (lf 31339370061863) (lf 122607894986790) (lf 31339370061863) (lf 31339370061863)) (node (lf 12765696389844702937114) (lf 1044936275599491120) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 8658034785)) (node (node (lf 79174032212100) (lf 819747497601056808) (lf 79174032212100) (lf 79174032212100)) (node (lf 1466419) (lf 1004413780731969604) (lf 1466419) (lf 1466419)) (lf 1892455) (lf 3326259)) (node (node (lf 12013707411) (lf 131955623329876) (lf 12013707411) (lf 12013707411)) (node (lf 8389107771) (lf 7231952413996934955016) (lf 8389107771) (lf 8389107771)) (lf 16040714415) (lf 3252619)) (node (node (lf 10537312397) (lf 860285394758287372) (lf 10537312397) (lf 10537312397)) (node (lf 5033730061) (lf 882795691481808932) (lf 5033730061) (lf 5033730061)) (lf 136905775554793) (lf 107214061436974))) (node (node (node (lf 7158066364012550996100) (lf 1116992771199516696) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716168319113) (lf 882810541734133802) (lf 101716168319113) (lf 101716168319113)) (node (lf 778331) (lf 9002857882564526833714) (lf 778331) (lf 778331)) (lf 3482023)) (node (node (lf 7453250302387237781643) (lf 1116985074618466344) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1499191) (lf 1044957722653294666) (lf 1499191) (lf 1499191)) (lf 108807751488355205487820872) (lf 3260741)) (node (node (lf 116558232961156) (lf 116554675683400) (lf 116558232961156) (lf 116558232961156)) (node (lf 565315) (lf 6051198665889813790732) (lf 565315) (lf 565315)) (lf 7852679251) (lf 107212047581200)) (node (node (lf 1826971) (lf 1004392886789505044) (lf 1826971) (lf 1826971)) (node (lf 63227757748243) (lf 7231970443788607258660) (lf 63227757748243) (lf 63227757748243)) (lf 9445854497302812360888) (lf 16644333688))) (node (node (node (lf 11074117765) (lf 10469769244) (lf 11074117765) (lf 11074117765)) (node (lf 12550791339) (lf 127556167467056) (lf 12550791339) (lf 12550791339)) (node (lf 106994141370981130044981282) (lf 8560181064089500958776) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490073)) (node (node (lf 9731956871) (lf 1080959575597318190) (lf 9731956871) (lf 9731956871)) (node (lf 8120639543) (lf 7305577260705321746440) (lf 8120639543) (lf 8120639543)) (lf 7449960491) (lf 3359063)) (node (node (lf 31337759285257) (lf 1004379691844468744) (lf 31337759285257) (lf 31337759285257)) (node (lf 1630279) (lf 1044912086343614476) (lf 1630279) (lf 1630279)) (lf 13724936103172250681444) (lf 13086818328)) (node (node (lf 6509830161) (lf 909832138022010900) (lf 6509830161) (lf 6509830161)) (node (lf 64327135158341) (lf 134148203610150) (lf 64327135158341) (lf 64327135158341)) (lf 1711438235534573628) (lf 756683904919994384))) (node (node (node (lf 891795199122014343) (lf 783718700582027304) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 26941189349415) (lf 909832140437930040) (lf 26941189349415) (lf 26941189349415)) (node (lf 7852597349) (lf 8560199086184591867974) (lf 7852597349) (lf 7852597349)) (lf 3162407)) (node (node (lf 9731956877) (lf 12483035194) (lf 9731956877) (lf 9731956877)) (node (lf 32439015923739) (lf 765686706665242632) (lf 32439015923739) (lf 32439015923739)) (lf 138554573144292) (lf 3342691)) (node (node (lf 14698111123) (lf 1004413776705437704) (lf 14698111123) (lf 14698111123)) (node (lf 1477220814650114056) (lf 945837291111497748) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 8121147447) (lf 837761900606865448)) (node (node (lf 1315106069256880132) (lf 882810541331480612) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1761367) (lf 1099005860212703270) (lf 1761367) (lf 1761367)) (lf 2105567) (lf 113259361976336)))) (node (node (node (node (lf 1138821) (lf 1080959575597105176) (lf 1138821) (lf 1138821)) (node (lf 57728185999399) (lf 122608834625574) (lf 57728185999399) (lf 57728185999399)) (node (lf 14698504347) (lf 1098981670956531760) (lf 14698504347) (lf 14698504347)) (lf 1056865)) (node (node (lf 92368641532036) (lf 927833887450136616) (lf 92368641532036) (lf 92368641532036)) (node (lf 11289920815357227327522) (lf 1044957722250641476) (lf 11289920815357227327522) (lf 11289920815357227327522)) (lf 6912794663) (lf 3211577)) (node (node (lf 12013756563) (lf 136354072559706) (lf 12013756563) (lf 12013756563)) (node (lf 16980091067) (lf 8560117987306438590472) (lf 16980091067) (lf 16980091067)) (lf 1657395039200723048) (lf 3187075)) (node (node (lf 221207) (lf 882810539720867852) (lf 221207) (lf 221207)) (node (lf 12322920488879339913230) (lf 7453250307880231714852) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 136905775456441) (lf 12483584058))) (node (node (node (lf 2483101701) (lf 92369446043676) (lf 2483101701) (lf 2483101701)) (node (lf 101166412497032) (lf 945860936517435434) (lf 101166412497032) (lf 101166412497032)) (node (lf 1827031) (lf 9002902918560800620594) (lf 1827031) (lf 1827031)) (lf 3195149)) (node (node (lf 9887580933094851559428) (lf 102266258800686) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11437512781245968695318) (lf 1098993770618060882) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 136905372803303) (lf 3375433)) (node (node (lf 3691192343) (lf 1135020364117311566) (lf 3691192343) (lf 3691192343)) (node (lf 1614019) (lf 738667307924226060) (lf 1614019) (lf 1614019)) (lf 7718199347) (lf 13087408144)) (node (node (lf 1564815) (lf 1004396185324437524) (lf 1564815) (lf 1564815)) (node (lf 120410953392339) (lf 9002893903664964468772) (lf 120410953392339) (lf 120410953392339)) (lf 16980599027) (lf 107214598111286))) (node (node (node (lf 13221798021) (lf 819740900531290140) (lf 13221798021) (lf 13221798021)) (node (lf 8633913991695749628042) (lf 860290894866645042) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1876163) (lf 8560172059089269456956) (lf 1876163) (lf 1876163)) (lf 3490077)) (node (node (lf 11745222791) (lf 1135002771931267118) (lf 11745222791) (lf 11745222791)) (node (lf 8120639513) (lf 738665108229881864) (lf 8120639513) (lf 8120639513)) (lf 1925323) (lf 3539291)) (node (node (lf 10330428900450345582600) (lf 105012487569416) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 98531217821732469624815622) (lf 7231952416195958210572) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 139104933028083) (lf 13087014936)) (node (node (lf 303139) (lf 1044940126843371540) (lf 303139) (lf 303139)) (node (lf 1745107) (lf 1044936275599491110) (lf 1745107) (lf 1745107)) (lf 17249050813) (lf 92368640737296))) (node (node (node (lf 13745036271621) (lf 100066832859176) (lf 13745036271621) (lf 13745036271621)) (node (lf 104465350082702) (lf 1098983324787834936) (lf 104465350082702) (lf 104465350082702)) (lf 7852564517) (lf 3162411)) (node (node (lf 10805715085) (lf 13825065032) (lf 10805715085) (lf 10805715085)) (node (lf 138001394393243) (lf 801715503818473480) (lf 138001394393243) (lf 138001394393243)) (lf 7584211023) (lf 3309929)) (node (node (lf 1286173) (lf 1044957718224109576) (lf 1286173) (lf 1286173)) (node (lf 6107553867) (lf 846758097833033748) (lf 6107553867) (lf 6107553867)) (lf 16712130775) (lf 954870334661230632)) (node (node (lf 30239724216359) (lf 909832139095752740) (lf 30239724216359) (lf 30239724216359)) (node (lf 14430134423) (lf 7305793452179133595690) (lf 14430134423) (lf 14430134423)) (lf 2056383) (lf 9664462864)))) (node (node (node (node (lf 1138823) (lf 589848) (lf 1138823) (lf 1138823)) (node (lf 57727649128485) (lf 127556167467046) (lf 57727649128485) (lf 57727649128485)) (node (lf 14698586269) (lf 1098986069003108400) (lf 14698586269) (lf 14698586269)) (lf 141304157634800)) (node (node (lf 5033287691) (lf 1134999473396187176) (lf 5033287691) (lf 5033287691)) (node (lf 133603213631667) (lf 945864786217418822) (lf 133603213631667) (lf 133603213631667)) (lf 16040911047) (lf 3375425)) (node (node (lf 46731190542357) (lf 136355548954736) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564859) (lf 7453331357280361742344) (lf 1564859) (lf 1564859)) (lf 1657395039200673840) (lf 3506557)) (node (node (lf 1319067) (lf 909832137485139980) (lf 1319067) (lf 1319067)) (node (lf 13893165199) (lf 846766893926055972) (lf 13893165199) (lf 13893165199)) (lf 141303956283577) (lf 13826023502))) (node (node (node (lf 4630618117) (lf 95667980976156) (lf 4630618117) (lf 4630618117)) (node (lf 1044936279962452104) (lf 105015708942384) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1585337444088922144) (lf 7231970454783723536440) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3457297)) (node (node (lf 10537246853) (lf 119858445107246) (lf 10537246853) (lf 10537246853)) (node (lf 855785096552530070) (lf 630578717843881992) (lf 855785096552530070) (lf 855785096552530070)) (lf 136904835899561) (lf 3391821)) (node (node (lf 14429642899) (lf 105012756471820) (lf 14429642899) (lf 14429642899)) (node (lf 1613893) (lf 8560027917512914272268) (lf 1613893) (lf 1613893)) (lf 16443662515) (lf 963877532305375248)) (node (node (lf 2214830105) (lf 1004400583371014164) (lf 2214830105) (lf 2214830105)) (node (lf 133605092909203) (lf 909820588183601190) (lf 133605092909203) (lf 133605092909203)) (lf 16846315739) (lf 117660831105096))) (node (node (node (lf 2617368583) (lf 981870487116922908) (lf 2617368583) (lf 2617368583)) (node (lf 1548459) (lf 1044940128856637490) (lf 1548459) (lf 1548459)) (node (lf 1892547) (lf 9002920938456868274236) (lf 1892547) (lf 1892547)) (lf 3490079)) (node (node (lf 26939175854089) (lf 116560447045686) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416630952) (lf 7305649318299359805448) (lf 12416630952) (lf 12416630952)) (lf 16846250187) (lf 3440993)) (node (node (lf 6107144219) (lf 105012487651336) (lf 6107144219) (lf 6107144219)) (node (lf 1035945575865442498) (lf 8560136003903971360780) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 136905641205973) (lf 878294296783290396)) (node (node (lf 1351843) (lf 105014366617636) (lf 1351843) (lf 1351843)) (node (lf 16443416787) (lf 945863679390810150) (lf 16443416787) (lf 16443416787)) (lf 2072765) (lf 8855193839290336739344))) (node (node (node (lf 40134926016521) (lf 117659019165736) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719401) (lf 909832140706365500) (lf 3288719401) (lf 3288719401)) (lf 15638241477) (lf 3359023)) (node (node (lf 1543675923) (lf 786504) (lf 1543675923) (lf 1543675923)) (node (lf 138001260044443) (lf 891787497708060680) (lf 138001260044443) (lf 138001260044443)) (lf 16175194347) (lf 3457393)) (node (node (lf 33537319477269) (lf 1004384090159480844) (lf 33537319477269) (lf 33537319477269)) (node (lf 6107521035) (lf 1044916484390125588) (lf 6107521035) (lf 6107521035)) (lf 16577781975) (lf 1080956280485314600)) (node (node (lf 88859811120685952419553314) (lf 1044940127917113380) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 9076798001593970114710) (lf 8560199070791429079082) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1958111) (lf 8855256889685120040976)))) (node (node (node (node (lf 1204363) (lf 16107044888) (lf 1204363) (lf 1204363)) (node (lf 31339370061833) (lf 105014769352746) (lf 31339370061833) (lf 31339370061833)) (node (lf 16913219740) (lf 1044950569250865200) (lf 16913219740) (lf 16913219740)) (lf 3219847)) (node (node (lf 11476787339) (lf 8855392010868080934952) (lf 11476787339) (lf 11476787339)) (node (lf 1089973376620322978) (lf 945866985240674378) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 66528037642313) (lf 3522881)) (node (node (lf 117108525670547) (lf 100062001168438) (lf 117108525670547) (lf 117108525670547)) (node (lf 1441222253529727008) (lf 9002893888271801679880) (lf 1441222253529727008) (lf 1441222253529727008)) (lf 1974505) (lf 3408255)) (node (node (lf 1826977) (lf 1044957718492545036) (lf 1826977) (lf 1826977)) (node (lf 1687696) (lf 9002812838871671652388) (lf 1687696) (lf 1687696)) (lf 17249018089) (lf 1335392))) (node (node (node (lf 9463472261) (lf 100066027552796) (lf 9463472261) (lf 9463472261)) (node (lf 10994520702000933650442) (lf 108864469516336) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 942181) (lf 7748515317645549535288) (lf 942181) (lf 942181)) (lf 3293461)) (node (node (lf 5301739535) (lf 138550143057966) (lf 5301739535) (lf 5301739535)) (node (lf 1107989974220161174) (lf 7305541231908302716936) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1117020816129425576) (lf 3490127)) (node (node (lf 963870385950048390) (lf 107764958093380) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 125358554259650) (lf 7453250294686092181516) (lf 125358554259650) (lf 125358554259650)) (lf 9224480056519836713138) (lf 107214061027352)) (node (node (lf 2214797329) (lf 1004406080929234964) (lf 2214797329) (lf 2214797329)) (node (lf 8929188018558074372242) (lf 108856349163558) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16846119099) (lf 981902379597906006))) (node (node (node (lf 10134560903) (lf 783718698971414568) (lf 10134560903) (lf 10134560903)) (node (lf 1351821) (lf 882810542673657912) (lf 1351821) (lf 1351821)) (node (lf 1925283) (lf 9002902928456405270596) (lf 1925283) (lf 1925283)) (lf 3227941)) (node (node (lf 10035244966473436872716) (lf 136351656640566) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 136351858475176) (lf 846751500763185160) (lf 136351858475176) (lf 136351858475176)) (lf 2072811) (lf 3539297)) (node (node (lf 10537361547) (lf 860290892048072712) (lf 10537361547) (lf 10537361547)) (node (lf 57729259987013) (lf 8560181039900245147660) (lf 57729259987013) (lf 57729259987013)) (lf 1135041812513980628) (lf 878297596123529256)) (node (node (lf 1315073083908046852) (lf 860285396368900132) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 14295802005) (lf 1044946171204288550) (lf 14295802005) (lf 14295802005)) (lf 14093889000144529899614) (lf 8855220860888101011472))) (node (node (node (lf 79791760605869319544422404) (lf 136350717116456) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288670225) (lf 1098983325056270396) (lf 3288670225) (lf 3288670225)) (lf 1876133) (lf 3244337)) (node (node (lf 5570256915) (lf 119860592590926) (lf 5570256915) (lf 5570256915)) (node (lf 9224227824150619963546) (lf 7305712368694143107080) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16040943823) (lf 3178869)) (node (node (lf 10537361557) (lf 122604942049292) (lf 10537361557) (lf 10537361557)) (node (lf 981897982089117834) (lf 8560181044298291658772) (lf 981897982089117834) (lf 981897982089117834)) (lf 70926621122665) (lf 878301994572759086)) (node (node (lf 26940786663461) (lf 12818186278) (lf 26940786663461) (lf 26940786663461)) (node (lf 16644751572) (lf 846777889042399280) (lf 16644751572) (lf 16644751572)) (lf 8658067569) (lf 783718697226534936))))) (node (node (node (node (node (lf 155659) (lf 1080956277062172696) (lf 155659) (lf 155659)) (node (lf 26940786663433) (lf 105015977410598) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698569931) (lf 882808885621522480) (lf 14698569931) (lf 14698569931)) (lf 1056889)) (node (node (lf 756683911430455428) (lf 8855256902879259574312) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 32439284424723) (lf 945863686705791044) (lf 32439284424723) (lf 32439284424723)) (lf 7449944167) (lf 3424567)) (node (node (lf 14161191059) (lf 14362083414) (lf 14161191059) (lf 14161191059)) (node (lf 68723570860061) (lf 7305739390291907379208) (lf 68723570860061) (lf 68723570860061)) (lf 8855513644349823500462) (lf 3424633)) (node (node (lf 12684861589) (lf 860288693293219852) (lf 12684861589) (lf 12684861589)) (node (lf 22280749124) (lf 909817289648685092) (lf 22280749124) (lf 22280749124)) (lf 16712130805) (lf 1080971124630487086))) (node (node (node (lf 1089541) (lf 6443040792) (lf 1089541) (lf 1089541)) (node (lf 128105521160357) (lf 1004410480452206634) (lf 128105521160357) (lf 128105521160357)) (node (lf 778327) (lf 7748515314347014651954) (lf 778327) (lf 778327)) (lf 3211529)) (node (node (lf 1155085) (lf 1134999473396383784) (lf 1155085) (lf 1155085)) (node (lf 31339772796967) (lf 1098989372571549770) (lf 31339772796967) (lf 31339772796967)) (lf 108807751488355205487820840) (lf 3293509)) (node (node (lf 954848892909928580) (lf 131948912312392) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 581699) (lf 666609713886167052) (lf 581699) (lf 581699)) (lf 7852679219) (lf 878294295977984016)) (node (node (lf 1237135) (lf 105013292875796) (lf 1237135) (lf 1237135)) (node (lf 102158438020456222141603906) (lf 7453331372673524531236) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 2056315) (lf 16644595832))) (node (node (node (lf 13221601413) (lf 131951865233436) (lf 13221601413) (lf 13221601413)) (node (lf 11745452171) (lf 134153237332016) (lf 11745452171) (lf 11745452171)) (node (lf 1892581) (lf 9002902921859335503928) (lf 1892581) (lf 1892581)) (lf 3522841)) (node (node (lf 11745239183) (lf 8855392014166615818286) (lf 11745239183) (lf 11745239183)) (node (lf 66524279136281) (lf 7748299118475156291592) (lf 66524279136281) (lf 66524279136281)) (lf 7181262891) (lf 3424599)) (node (node (lf 10330428900450345598996) (lf 860268901815189512) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 47834058006599) (lf 1098955282677366796) (lf 47834058006599) (lf 47834058006599)) (lf 13724918087124272316500) (lf 113262784528408)) (node (node (lf 794657) (lf 1004413777510744084) (lf 794657) (lf 794657)) (node (lf 46734814781461) (lf 1098976173398310950) (lf 46734814781461) (lf 46734814781461)) (lf 2072827) (lf 79171279847440))) (node (node (node (lf 1122313) (lf 8855220874082240544808) (lf 1122313) (lf 1122313)) (node (lf 61026184060967) (lf 945860937456959544) (lf 61026184060967) (lf 61026184060967)) (lf 7047258181) (lf 3211559)) (node (node (lf 9731956873) (lf 131953878499386) (lf 9731956873) (lf 9731956873)) (node (lf 11584825526706189451290) (lf 7231889363602151653384) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1957999) (lf 3178857)) (node (node (lf 12550627467) (lf 945860934235734024) (lf 12550627467) (lf 12550627467)) (node (lf 1477237857281687560) (lf 1044916484390043668) (lf 1477237857281687560) (lf 1477237857281687560)) (lf 7986667575) (lf 878304193193394216)) (node (node (lf 11342749829) (lf 1004410480049553444) (lf 11342749829) (lf 11342749829)) (node (lf 12618104422856248672278) (lf 882798990016774186) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2105535) (lf 116557896908816)))) (node (node (node (node (lf 1204357) (lf 1135002771930857496) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 122609103093798) (lf 57727112241161) (lf 57727112241161)) (node (lf 16846119067) (lf 891820483057057840) (lf 16846119067) (lf 16846119067)) (lf 17249050873)) (node (node (lf 1138699) (lf 92365419773992) (lf 1138699) (lf 1138699)) (node (lf 11289920813158002606098) (lf 1098986074036666436) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 16040927463) (lf 3359035)) (node (node (lf 14161240211) (lf 16107044960) (lf 14161240211) (lf 14161240211)) (node (lf 139100906021021) (lf 9002839845076273135624) (lf 139100906021021) (lf 139100906021021)) (lf 1657386792662138928) (lf 3219847)) (node (node (lf 221199) (lf 1004410478438940684) (lf 221199) (lf 221199)) (node (lf 13893198023) (lf 7748398213060121411620) (lf 13893198023) (lf 13893198023)) (lf 16712130745) (lf 13087752250))) (node (node (node (lf 4630585349) (lf 6715371533333206204444) (lf 4630585349) (lf 4630585349)) (node (lf 127555698237604) (lf 1044940128319766570) (lf 127555698237604) (lf 127555698237604)) (node (lf 1827023) (lf 7748542335944778924082) (lf 1827023) (lf 1827023)) (lf 3244301)) (node (node (lf 9731940491) (lf 11677532206) (lf 9731940491) (lf 9731940491)) (node (lf 11437512781245968597014) (lf 1099005865245966440) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 132506789404841) (lf 3424585)) (node (node (lf 5838675991) (lf 1135023662652194900) (lf 5838675991) (lf 5838675991)) (node (lf 1630403) (lf 6789140486433576091660) (lf 1630403) (lf 1630403)) (lf 16577896691) (lf 878301992559493136)) (node (node (lf 1826959) (lf 105013292957716) (lf 1826959) (lf 1826959)) (node (lf 133605092925651) (lf 8560181053094384680996) (lf 133605092925651) (lf 133605092925651)) (lf 16980599019) (lf 107214598307894))) (node (node (node (lf 1105927) (lf 8855256896282189807644) (lf 1105927) (lf 1105927)) (node (lf 11476967565) (lf 882810542271004722) (lf 11476967565) (lf 11476967565)) (node (lf 1876131) (lf 9002893916859104002108) (lf 1876131) (lf 1876131)) (lf 3522845)) (node (node (lf 13892706439) (lf 102266795671606) (lf 13892706439) (lf 13892706439)) (node (lf 66524279021593) (lf 738665108900970504) (lf 66524279021593) (lf 66524279021593)) (lf 1925291) (lf 3318163)) (node (node (lf 1269787) (lf 122604673613832) (lf 1269787) (lf 1269787)) (node (lf 127008023109831) (lf 8560117989505461846028) (lf 127008023109831) (lf 127008023109831)) (lf 136905641320661) (lf 131954482479128)) (node (node (lf 319523) (lf 1044957719029415956) (lf 319523) (lf 319523)) (node (lf 14295916741) (lf 1044938474622779430) (lf 14295916741) (lf 14295916741)) (lf 2072821) (lf 6715371526736136437776))) (node (node (node (lf 22541666164741) (lf 11274879016) (lf 22541666164741) (lf 22541666164741)) (node (lf 130854635823274) (lf 1099000916973879352) (lf 130854635823274) (lf 130854635823274)) (lf 6778560549) (lf 3195179)) (node (node (lf 10805715081) (lf 14227767368) (lf 10805715081) (lf 10805715081)) (node (lf 102816351084699) (lf 828737101985349640) (lf 102816351084699) (lf 102816351084699)) (lf 7584210991) (lf 3342697)) (node (node (lf 15944730714125) (lf 1098983321566609416) (lf 15944730714125) (lf 15944730714125)) (node (lf 7181295691) (lf 882786895388868628) (lf 7181295691) (lf 7181295691)) (lf 16712130743) (lf 963877533915988008)) (node (node (lf 30239724199943) (lf 1004413778584485924) (lf 30239724199943) (lf 30239724199943)) (node (lf 16577650887) (lf 7453367404769078444074) (lf 16577650887) (lf 16577650887)) (lf 2023663) (lf 131951059927056)))) (node (node (node (node (lf 1204359) (lf 14227767320) (lf 1204359) (lf 1204359)) (node (lf 31338833158153) (lf 127558314950694) (lf 31338833158153) (lf 31338833158153)) (node (lf 16980287645) (lf 1044943972181000240) (lf 16980287645) (lf 16980287645)) (lf 3162371)) (node (node (lf 5033517067) (lf 7822347321140702724136) (lf 5033517067) (lf 5033517067)) (node (lf 133602945163411) (lf 1004418178912763974) (lf 133602945163411) (lf 133602945163411)) (lf 16577781959) (lf 3408193)) (node (node (lf 10182981044251920580612) (lf 138554572243056) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1564855) (lf 8560136001704948105224) (lf 1564855) (lf 1564855)) (lf 16175194345) (lf 3539325)) (node (node (lf 1319063) (lf 945860934504169484) (lf 1319063) (lf 1319063)) (node (lf 8781650092016033906830) (lf 882795691481890852) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16712114409) (lf 14362894422))) (node (node (node (lf 2483200005) (lf 6862972507520915324956) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 105015977410608) (lf 1400875) (lf 1400875)) (node (lf 1585337444088922144) (lf 7305757431078695960632) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3490065)) (node (node (lf 702640716170477700) (lf 11677728814) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1107989974287311026) (lf 6789032397843495747592) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 136905372803241) (lf 3359055)) (node (node (lf 12282159239) (lf 105013293342740) (lf 12282159239) (lf 12282159239)) (node (lf 5704851525) (lf 76969035481100) (lf 5704851525) (lf 5704851525)) (lf 16577880243) (lf 107212048171024)) (node (node (lf 2214830097) (lf 860288693830090772) (lf 2214830097) (lf 2214830097)) (node (lf 133605361344659) (lf 101158828245030) (lf 133605361344659) (lf 133605361344659)) (lf 16846315707) (lf 13087014984))) (node (node (node (lf 2617434119) (lf 95668786282536) (lf 2617434119) (lf 2617434119)) (node (lf 1400973) (lf 1044957721042681906) (lf 1400973) (lf 1400973)) (node (lf 1892515) (lf 7453376426261984362564) (lf 1892515) (lf 1892515)) (lf 3522847)) (node (node (lf 26939175837705) (lf 119858981978166) (lf 26939175837705) (lf 26939175837705)) (node (lf 136351858475176) (lf 8560027915313891016712) (lf 136351858475176) (lf 136351858475176)) (lf 16846250155) (lf 3473761)) (node (node (lf 6107127827) (lf 122604673695752) (lf 6107127827) (lf 6107127827)) (node (lf 963883583311200390) (lf 9002857861673805905932) (lf 963883583311200390) (lf 963883583311200390)) (lf 1135043461982863588) (lf 10940022812)) (node (node (lf 1400995) (lf 122606552662052) (lf 1400995) (lf 1400995)) (node (lf 1745093) (lf 1044942872669356070) (lf 1745093) (lf 1745093)) (lf 1056879) (lf 9150341744470226436112))) (node (node (node (lf 40134926082057) (lf 119858042454056) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719377) (lf 1004413780195098684) (lf 3288719377) (lf 3288719377)) (lf 15638241445) (lf 3440943)) (node (node (lf 1812111379) (lf 16107044936) (lf 1812111379) (lf 1812111379)) (node (lf 7010609527555859234970) (lf 909801896485978120) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16175194343) (lf 3482023)) (node (node (lf 33537050976269) (lf 860277698176778252) (lf 33537050976269) (lf 33537050976269)) (node (lf 58829979607051) (lf 1098959680723877908) (lf 58829979607051) (lf 58829979607051)) (lf 16577781943) (lf 1080971124227833896)) (node (node (lf 88859811084653856798556166) (lf 1098983323445657636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16711868629) (lf 9002920928561263624234) (lf 16711868629) (lf 16711868629)) (lf 1958079) (lf 1134986279256850448)))) (node (node (node (node (lf 1335435) (lf 16643981336) (lf 1335435) (lf 1335435)) (node (lf 57728186064937) (lf 860285396771553322) (lf 57728186064937) (lf 57728186064937)) (node (lf 16913170588) (lf 1098993765584617520) (lf 16913170588) (lf 16913170588)) (lf 3293443)) (node (node (lf 11476885643) (lf 9298113868637915480104) (lf 11476885643) (lf 11476885643)) (node (lf 1089971177395601554) (lf 1004418179181199434) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 66528037642281) (lf 3547567)) (node (node (lf 117108525670533) (lf 1116992771199664182) (lf 117108525670533) (lf 117108525670533)) (node (lf 1441222253529661472) (lf 7453376393276635529224) (lf 1441222253529661472) (lf 1441222253529661472)) (lf 2105585) (lf 3506559)) (node (node (lf 1269911) (lf 1098983321835044876) (lf 1269911) (lf 1269911)) (node (lf 16107815056) (lf 7231952429390097743908) (lf 16107815056) (lf 16107815056)) (lf 141303956185273) (lf 1597536))) (node (node (node (lf 10000343173) (lf 102265050841116) (lf 10000343173) (lf 10000343173)) (node (lf 10994736881380318601250) (lf 111063492804656) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 876647) (lf 8560172056890246201400) (lf 876647) (lf 876647)) (lf 3326229)) (node (node (lf 3154239499) (lf 6863008546213539004462) (lf 3154239499) (lf 3154239499)) (node (lf 1515577) (lf 8559919828922833928200) (lf 1515577) (lf 1515577)) (lf 1117024664621465768) (lf 3539279)) (node (node (lf 13745439023113) (lf 127556167467103) (lf 13745439023113) (lf 13745439023113)) (node (lf 116561454579844) (lf 828739301008605196) (lf 116561454579844) (lf 116561454579844)) (lf 68727597867123) (lf 1335320)) (node (node (lf 270361) (lf 882810540257738772) (lf 270361) (lf 270361)) (node (lf 8929206032956583854226) (lf 111055640854566) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 9298289549712696230074) (lf 117660831187030))) (node (node (node (lf 13355786375) (lf 7600842277067709333544) (lf 13355786375) (lf 13355786375)) (node (lf 1548429) (lf 1004410481391730744) (lf 1548429) (lf 1548429)) (node (lf 1990851) (lf 8560199085085080240196) (lf 1990851) (lf 1990851)) (lf 3260709)) (node (node (lf 10035244966473436872712) (lf 138550679928886) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 16644513960) (lf 882780298319020040) (lf 16644513960) (lf 16644513960)) (lf 1974501) (lf 3162467)) (node (node (lf 12550643867) (lf 882810539452432392) (lf 12550643867) (lf 12550643867)) (node (lf 40136939708425) (lf 7231862348601457147924) (lf 40136939708425) (lf 40136939708425)) (lf 1135043461982748884) (lf 11275624488)) (node (node (lf 1315106069458231330) (lf 1004400584444756004) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 16443416725) (lf 1098989367538040870) (lf 16443416725) (lf 16443416725)) (lf 2105595) (lf 100065222246416))) (node (node (node (lf 92918464454791) (lf 138549740404776) (lf 92918464454791) (lf 92918464454791)) (node (lf 7583703081) (lf 891820491177246788) (lf 7583703081) (lf 7583703081)) (lf 16443547845) (lf 3162419)) (node (node (lf 5570453523) (lf 13825212494) (lf 5570453523) (lf 5570453523)) (node (lf 9224227823600260169882) (lf 8560090965708674318344) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16040943791) (lf 3277173)) (node (node (lf 12684861595) (lf 860280996711710732) (lf 12684861595) (lf 12684861595)) (node (lf 1053955576127045770) (lf 8560199058696801173524) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 66528306077753) (lf 107214061240366)) (node (node (lf 31338833174565) (lf 105015306240038) (lf 31338833174565) (lf 31338833174565)) (node (lf 2031830) (lf 882806686598234160) (lf 2031830) (lf 2031830)) (lf 8658067553) (lf 11274616856))))))
set_option maxRecDepth 524288 in
private def p20596 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11a464e41d383a60a2a0eec1cd03b908fe0e8823e84870744121424183a209021bcc32906f11a7e0e18c6c869b0c9c1a641f9839e07e20fac1cf03e907de0e781f683e7073c0f941df839a077a148c1d305210a360e9828c87530cac1d4434b864e0d2a1d3c32b074d10162128404871710a41c546538d3e194a34ec69f0d391a4634f86908d171a7c34546478d3e191a0c9c6db0325193636d864c8d7b1b6c35e46938db61b2a31bc6db0c6d191636d864480131a4c00446638d26198a315c6930c551a1634986848c3f1b3c30f46318d9e18c237ac6f70de91aee37b86ba8d631bdc35846c78e121b1a357c7090d5d1bc638987108d6b1c4c35a46e18e361b82310c71b0c411b2638d86c88d6f1c6c35b468f8e361a3a372c6f10dfd19f6382867c8c5f1c14317468d8e1e1a3233dc70f0cf51b7e38686de8c2f1c3430b46c18e1a1b022eec71d0bb91b8e38f85dc8dc31c642ee44458dc2111236fc6df0889195e37284448cab1b8c22241938caa064a329c6570325194632981928c4319440c940098c42002230fc61f0011186e30d80088c2f185c00443e7884e0f9a1f4c42707d10e36214838c87570cac1d54431884610c2686c1c716c9307e18a8c1e86870cb41a1488983ae2222672c31519c932d63068cb48d87131c361409b8662026a33ac53b0ce932ee1988cba9937017c64d4c9183b23242660c3311981048e18c8122990b011c63b4c7d88ea31f2025c04b190909be18c826e83d707540f54397885e0e5a19fc32d067d0cf6196833c87070cc41c1437b86620dea635c1d918d50ade18b82b685770c5c15d42bd862e0af21dcc33307710bfe18a82fe85f30c5417c42f7862a0bda14dc1d905350a7e0ec829e87830ccc1e043bb86660eea1adc32f06b50fd621683f4856b0c5c15a42b9862e0ae2151c1d905450a760ec829c85430764150424d83ae09321acc32f06b10d56197835486af0cbc1ab437f86620dfa1c0c33107010efe19983be882310ac2084ce78666339a685c481198518f60ea863c995f07646574c97862e325a640c047190134260a38d078daa190e38486429a0b00e419d46878e121a1a681c24505ed34060af818899ff151c67ec33b0d4e1c025b4c0f910492d8e5b18b6899f70f6c0464cf9859e1c025eac0cd0196009219dc32506752d96211860d0865208e41188030586220a411c2c910452d8e5b18b6507962f525b1c3c9078a2d8a67bc319018e048a630c3cb0792318267ac0c3036133ce23884bc8c9f1a7c3274cf1838e33b260fc5b305f110de21184368687010c1a144f589ee13d423148018daa1c1e38487068ecf0b2c16682c510011d563aa8773183e1d9a677cb17157e05dc5644c1f860633b2412c3250072045c667833a901320944044b6996d22f8c1e38bd896ef30545bb83c7183d33b6211860d086632e418f48898662136423142fb862a0bea412c2c905862222404c82505822022675c0130036020a674c42d07f9339e215842d07710a3e0e9828e877b0ccc08383bc99cb16cc17d4ce386660ef2411c2c1104533862448053095601f466fc6ed0c531b3c3144cdd865e124c1ac42fd862a0bf266dc3150b660bf2139c31904e5140e23384aa847b0744048823c89ff09bc28184ff08c533661b184670675237666c82c3059a237266cc81f058a204266bc0490241335611082071675334e5dd820f18251b0e0e8809704851a9e36786a68c7b120c02681ea859f1b3c31e41e388da073436186c10de21c3432f86fd03c60b3c2a34cd18ba60f642ac4ccf8d5218fe349863e999b114422985be999713bc3124cc98c020c72663c67f0c71167e2d6860f0bf116362c6859f0bf1331604b82408cff1c3433f4cc383aa01240f5467582220f02313c6270d450df60128c6f052e0ae204dc09b06f9192638d86748b5f1c4c32445ad8b5e16b42314cc181360dfa65fc4d506fe0dec00f85b508c532f60aa84049977026c1c044358846071c65a843519731a6c36cc6db0db132de1608cb5838e0c82659c3150b7613d42fc4cb188560c542de85f8995f14ec088829e995b0f2c07c8118995711a40f14ca98402329e634807b194b196c313c70f0c4d328e07580b6994316cc2fc46c58d8a1c6c3204c9f843631a264ec21518d1326e226844706b132660b6811883cb07340f24c978af204ec15c41e1806a074423781e0992b03ac0424c938a36145c2fc4c918a7216f41504c8f879203ec08c4c8d88da0792645c1190c77197c378863a991316142c885f8990f04bc2b1814b0b061ba632286db0e1504a61ef808c824713ec139408d8252003c091408b811a002c04546b389721aae2c5859d0bf1040e19884d901460dfa080c103020206c2332c6e90cc909c618c82708cd710bc28283968c47188c33546198e1a1aca001c6190d5500060018001091607da374c70d0dcd19b6386866c8c3b18743744c85865a0f7419f4341865a120c1a046678cce1c3c3404c838e1e199a640c32d08ea0d02136c31904d931fe333870f0cdd31f61ee8c7b865a0d0a63cc70d0cc931de19683408ce31c143384c75891612aa093c10707a6049a639c6d70c6b1bdc31a4c71826a04e40124c6f826e04cc0124c6d817609dc06f46258dae189437a851098d7041414f455f80fe020401245598abe112c2ac4c69839a0782633c1c70639) (ReplayFast.packedGroup 6 0x35d613a89fc9ae712040f54d718b561b826b7c30511c135b62298359076b0ed41fa45378a7214da6b5c03703b911fe23f8c849abb03046ae4d698ac604bc1f448f9838a02f447c84369acf00b410b846d194b01f46528c689acb030c06280249a37346c1904d63861a336a6afc1c5086d0abe2b38131055d356e097856307cd305e60b835f1825353e10b8b9a8e2f0c1c38b4d4b9a96353c5d182131809353e110821b1725352e5778b0d042a2b426a3c6d50dae1c1c37a85830bb61432345c4371a821a2c36e415b858e056a6a0c2c7025a15941574d3d82760fd269dc5a9117534e60e0814a9a4b158c2c0415b825a3312087c15b0311042e087810b0361348e1d683fe9a23010c0444d0f801a00540444cc58c0a32de0e08d4092330c540af81b09093057c17e468982622122260c15f19c902d637080b4897f12fc22384c08bb304c42b381930d120ab206fc5d901bd245623c8556922301440fc487d8a0a21f2486c1bb0ecd242601f8084920304cc15a48f987161aee35d86d691d3041414d48bb8bfe32da43ec0d104e521262b382ac8d73351c35c46bf8ca61afa327c64f02f51c5e0a985ab0e2e05ea222c61d0889207e137826d0bde069c15d47a781a233123d2c10102491a3e18a8d5a8527092414944358d8e1b52174cd3d067502ae05584351222071c30684370dba1a7417488bb19c223a440f88f90c1a1e9c3d28c671a1e34ec43e42e9815610d4488860d038e0ba421b86d10d6e0e6448080c11abe243420a840085d302ac21a8911038e183442484370da21a3c48488bb09f6031c670827111d208dc0a9830305d216ac6914909815610d4488860d038e10dc36986f1109224241848d2292131384488860d1232242468842938526009247cc3051a451fc60ad815d0abd10d648a80ab086a09e445d80c70736141413945af82a616ba21ac911038e02ac48a89110c121e9c3d28435199622ec69d887d0592207a379c15b02ba00922ebc6090bad16be1838d4e85cf04b40a540b58de61442055cd631a462444055860d0fe2070c2d78277117610dc36e869d0da61bc447c80b512220b9c3d387a51a7223a46a58d249a7318341828c67073a034469c48f992220b9c3d387a511f2359447448f99a4a066447c4d658c1a16ac18285c49ac716bc3f88281122934a630083051a5133b608383d3024923e60af8711048a34940c4810504c201245ea45af87461fc40e188f9117624446768d2309f60c142d74d618ae217e247cc7f1038602ec488860d086e1b5c31a80df11f21fc26afc36d1abb13cc1c54d5b8b6e0bec29bc5370bf1356627982689aaf12ac30e865a9a4b057c6924d5580be02126a9c5bb05f9332e3048ccb086d34ae30b865903c916be69588e8836f1b5435783668157212448887f1015606dc1d1860d086e1b5c31a8d53117616bc691c4e1123116be36985af036e0b9c1848d2302f623a40a78155048a24342de82fc9aa702ec13b80dc9a4b09146928d518bd60bf26a7c5ab05d10b9e1738d4f0602244430681c7086e1b4c37882e7061634426a7c311123132ae2bc82bc8d2f32ac34b4d4d8d621b5a6a5c0d10739352615d81a70245351e36383e89a8b01cc06f47158b8a1c5436c84309a8707140398d41886e341c0a54d3f85762372023c047067d34f633186a881c301cc07085d998e610da173c5d909c20b9c4884d3b818e0afc69c808103ce08b2322c31d0c8a052a69cc2bf11ba09b413982470bde32fe63782ba85cf32fc48a85d9061a23a417388489a3b03041c642e78c16054c0dc8301086e33b436886dd04f21a3c34e88bb18ce031c15f88dd04da09cc11b85ef05ce0a1415b4cbf922a0c043f888490502347434d8637037232fc47cc8f900e6207a697c5bd082117662ec89151a5e0c4c6708909117534de26f84629a6302c4057802492130e6447c89011092246448881bb0bfe10dc36886b709e603041c5838d06d60db41a3890d121216f40b58411075a107a697c5d9122a212448c89110bfe06ec18087f1062602ac6988d2e9a6b159c09883e89a47054c0dd86d30b5e02ac0bd45d99092246448885ff03760c0421b86d30dae1bc437a85c50bb216ac28888e91a420a0445d8d230fe134ce063826c9a6309dc05d8d289a5f22ec696c4fb1a5709141374d29863e346c06e4d2189de09e46904d27818e349612282709a47031c122826c9a43347468985108e2f1714327c64f0e2d344647485ab0b891b3623d833c8c8f16a420245d79a22144228ac6470d99143e28a85d70a1d34760dc8d1c9a3f06ec6764d1d8c160c7a68dc6370d35346634d86d9086d345e02081ea99b3031c66c4d1589da0d1c1c64d138d3a1bea688cd03086d1916322869a9a1f0b246334d038db21be2670c0c7048a336627d8270998b14141384cbf8156038265ec4f304d5177637885dc996f10dc2e286f10da532b61078b9a99571bc42e24ca98d361b646864c9d8b52171232ac6a70ca9323602d805d036131b60c986e2901311ac67f47678bfe10da38fc3c516dd1c7627d826e8d231a4436e471b822214ec150437d862e0df227fc31909fd1c661b08ce08e2700b465444338c0a10ca388c3151a051c3e0178cd88e1b1d9c4044709898e3312382c42519791bfe01b8c8c8def073465546db8c1a32da367c331197d1b2e01c8cac8517)) (q (ReplayFast.packedGroup 6 0xc5c14e49ff868600ec0ff8c690cbe1b9432c86c10222265c07d83c71946267c29283a90a8e0f9449dc57b07fd1a4e2028c9501321a4c49d49599946267a49dc0d30076044418b8a1113fe24ec4ac83cb1baa28245544dd598d2196436080fb012a149421383a892b3328c18b8a09155d24ee01d81db068629ac49d8a6712b20f1c04a80510c4e29b41af847314c2165c249851493ff284401d8111062a0c5c6ea893b14ce02544ff8a6c9bab00ec0888ca31baa24fc5548aaf012b02546344a11939a28444db4dd58456368618b82dd8b460b726aac4711b75328e18a831713fd321e18a831713fe291a385ca4112720252349c34303fa07ec18b82d51469101664a809902220d0c49e8a87137e00dc6518d55012a31a40c9c1fd1471025629283c901f60cac1a181cf0cb2198432f86c1059e1b941d483ab191e045c2a385490ac604bc2d48155036a17ec2c18c870e16014434981930c2e02542024d558a4a0f2401b80fb068607fc63489a78cc2197c16786e5134d01e6028814500f1328e1428da2992b0c5418b88e8847707c411d86de952b07f40ff8a3492cf0c5418c8da08a2b08b425e4099862a0c5c4748dd502220c5418b8099139225cc28a83c512cd145601d83250686080c28a89470e1e1aa433186f692cf27fc4e84515862a0c5c14d8017007a325204ccdd500760c941a1848b040604440e786f70cb2198432f82cf0d4e1b9404c83cb0e1e0cec1ae8ca30a2a259c54a8705807a03ac6aa45158d8203ec2928c8f022e1b7c1d483ab0a8e15240da812f06e616a4382857f0a2a052a651c6c10686073c4cb8943132203ec292805f0dbe0ea41d583e506e60d5c1c7899481330c5418b809913fe267a04cc03b0686080c37b86610d4e0b3c6eb8ca3062a0c5c18c8099049a116414e4ca3864a044418a8317145a28c407d83c70a6a046438782a302da2544007801d1945375e01d834304061bdc0888315062e375c4ff8aac9baf0d0c2458315062e03ec1e38dd705393766075896e9baf148429a83250686073c32c86c10dbe0eac263840314322a9a6eac111150e0cac4c683430916080c14281cf062a0c5c18c829b11d20a746d180f3003a26fc2908459006e0f2412686f7144a196436086df0756131c2018a191505374e1c7839e9ba3099451c4dcf862a0c642678da0947b0d7451e4cdf80f6337c2544dcd9b9a00bc014898c9b9b257c01a89429b9712242544dc9862a0c646de4dc781f60c5418b8111054614d45564dc58af6151a6e1c091012628946ce8a829b83276c06b89768c4f00bc19d862700f536fe28e83a29b7b0984267824c9b77147425c4db98cda090a6dbc31711b936d612e898c9b6736cc234846713c936ce545846f13e936c622884e48dd31ba40a34daf8a1212a2660c4cd198135e66bc886c9b5b0c5c16a4b6987962da26d5c31705b136a62bf80aa9b4f00dc0a282171949155e22c85569b4b02440564d77862e35da174c2e918d1368e18a8317151e27fc5274da1813209326cfc0eb0745367618a83191b371364051824c9b3300b437b4d97801631da63dc00f18f536462bd82d91495363e30b865918d1361e228837e9aaf11a46ab86f69b0703e46c74d758c3e1982657c037028a363a50cc4cd1975281e0428015016d280e1f589fd80be0d6a2a2c65f0dca1512088c315062e044429d82a293f7133427249d588ea36024d3c117059a151a1a1c9fb068525ee13b88b886870d0c4ea825b13fa0d0c4ea825d12f6269c18a819b0346281c0c48177107d27fe29a829c93fb0d0c4ea825b0686275412e89a70336068c18c8a0713fe062441a84e113fa09e442349ff868627540bb825d12f523ae18188ea93f70c5c18a88e913fe0d0c4ea8d75035a066c18c8a1913f6096c12e8a0713fa0b8c456831b04ee280c3f0822501e128661a1825113a9285600e81248c5f18bc32e494d9b0631a21a1c343129a284618b8a098b460b624a6c343195e27fc6ba81fb062e28542348d91141200ec37b86610cbe1a9c3728d9706c6253416c857b0b362864293854707960f0c1e289a7142200fc6c34d97862a0c5c19d88d111c20f0c1448d9514320f2c4d3808d05b2061c2bd8a071ade15126cac3171b27166c16c484b8a66173c2ae483f907e0c144254d919aea076c1188043808611ec63b4d8f822e18ec37b4d8d8af60b626c5c3610912014c1a64d89806e045c31d8c688a070d742448502877b0fac1de4d7f915e09e447b434394060c5c46e83430b2e35fa6c3c107024935fe0ed822f1ae931f646882c310290d0e18b8a0311ba179c2f98a190b4a35fc4d38343004e00ec63e8a088687280c50c831711ba179c2f985a51afe269c6ba8caf13fe149c236857b03f631a432f86e50a8e0f0c6c38343007e282409283c5020e28426c3c1db045a35d26bfc31711ba35d425a8caf13fe149c236857b03f600dc634865f0dca151c1e183cb067a2822657cd7503f60c5418b829d195e23a429a8a11134e28641e4803708da31a432f86e51afe15ec16c88dd140536160f28d838a8e1b9432f4d7d862a0c5c14e829b0896003c0f54d779aee0b5a6bacd7d062e0c644368d75115536060218c769aff0c5418b829d0a4214d42a38a189afb0c5c16a8d79140535ee1608872868711d41a14d7985820b0c3ff4d778bce0c5c2f982d50b49) (q (ReplayFast.packedGroup 6 0x197c16786e5022e0a144678417060a237a08bca4d13660f0c08b89b301f60f345294117862e046408b8309058636442a540bf88de00ec1e18343062a0c6408d89d114fa250407c81e50cc20b3c08c816d02ea05c414282a9060622b40f780bf0ca6239436e8b6482370d0c18a831903e226ec6e789ab05c6046c45641f18a4e11bc01d8343062e03e40f884bd0cb2197c33f86e5051e151c153857b05b2296a0f8c0f90a4e11bc01d81f103c908fe237803b130a25cc4c5899f01f2079429381f18cb2198432f867f059e1b9414886cb060e15220bdc19301c20f0c07e807903e208fc12f898512e605ec4cf423f88de00ec12f8343130a25cc4c380f9054e07fc63486590cfe0a3c29683d1132d07c607e819308de00ec07083c300f2097c4c2897301f205ec4cf81f10c7607920bdc52701f20c04237803b068609540f2897f13021964330865f02f607f433f82cf0dca360c14886cb0a92151c0da82aa83e30f0c18a8317023205b40f8419381c203f403c898d04be064a0f8c3130aa60b620c9ca4f068626fc0c982a714ba03e401b8a7103e2079421d843d1b9e28941718d6b052207b43418671047d07c652783c3062e197c37283d9151e0b6423685271b89064e1a1819301f200dc1bc8a8f03ba03e432c867f051e14b41ea8a8681c303840f8823886f311b42938c69051e19fc32c4095812a1964634843d08720a3c33381f4812b31e433f80948473097c4c641f181c203f403c8343007611bc12f898512e603e411c897f03e2261c15381ff18d2196463c867f051e1104290852d03f2265c027805913220c5418c83eb06b6338c2288289803a09320f8c1f10796267c2e9851483e301e44c2823912fe03e4237803b064a0d0c18a83170632235447188b1051207b463486590cc607c211cc0f904720de21dcc6210d290de61a18315062e0c6446a88e30ab622c211cc0f908de00ec1e383cb132e267c2998239130e0b962cd8cd084730d0c15381ff18d2196463c867f0c320a3c0e98443088207d40fc8239009e01644c883eb06ae0ee41c48403080e0de44ca42ab8bf61c5a0bdc52701f21964330865f0cfe0b3c372828f05221b2c08b85490a8e0a9c15582e5036a17ec0bd85830e0e192a2adc23903df11bc01d8325039e07b40f78d8e8477174c18940e181fa01e40708a71131600ec2378a4d137612f432c83251b9e288c11d83c7079629e42ad8a7c84770d0c0e78315062e0c6446a88e311620a2411d44bd868631a40fe8a3681c303f403c819b034603844c6898512e6062401d846f03ca196433082cf097907c61a181cf062a0c640f844bd81f20d0c14282a7130e12f418183250686073c18a8319115a07bc30b808f1b9107c60f881ef0cae185c261808f049912f618b86cb1b26267a070c0fd00f2038403c8a4f06860c5418c8dcf144a0b8c6e888ac854709ec0fb411b84ca26ba070c315054603844d988e305c612f2070c46f00760c5418c88e311620c0c0f288430cc202cc16786a70fce240c08d833b04ee070c30680e085470a8c4d983cb14b20f1c2ad8a528bb311e42ae42a3854612f41e383cb1b9e28c4516855b88f2212a2acc59b0ab514562cd8558897b373c4d542a385c60c5419b88e081fb0c5415189e300f227744bb8dcf13b20b8c1a1831901fa22b2202c2910d0a195a1d3c69d06410a8e12f8976850b0c5418b88cf060620f204cc1c31a5102560fa8441051d01e603c809512ee044418a8317053623a414e801d04be0c5422c8319049a27644f889e513460f1c1a189e3013203f613289da81330c5418c88b1115a0c1418188bd082e20d204acca300f202546da832502220d0c128825d132e25fc1e28099130e35f40fd8225044e250c4cd898100a21c3c24582650d42035663c81f68133096c4c5831b130102564fb825d133d01e6142807908de11b46d1407981323254202807901aa25642028c95013201e406a89730222265c1e380fb126a00ec29280fd18d2269c04a40fd868607f44c040d582220d0c06a80fd15520a8c1d381fd14890e9e1e380fb127e00ec63480950cc20b3c08b8119028a05b425e896a8547328c55740fd868603f42bd85d9054607f464342a3822214546e3803b062a0c5c6348661059e045c08c816d074e12f4151853512de05142d18a6c8bb300ec0888315062e0f2c2ec8c690cc2197c16786e50a8e148415180f319320e9a2ecc03b0686073c0fe81ff0e161bfa28ac3c70b2e2ab207ec11101fa0f1c1e58ca3155903f601d8111062e36ac07e851518d2198416785d902da323c46e8a668bb30c5418b83a70535145607e803b03b60c5418b8dc718d21984167811902da0e9c15184530896145425ec03d140d0e9e007801d016d03f654a834281ab0c5418b89cd053a04444e48693136e328c4e88525078a0a142d189af08b2259c4d5844b08a626dc49b803b0686073c0fe826518d2196432e866d18f21b0433e8709138a32ec25c84bd0806142411583ab074e0a0c4a3800501fa070c06a85d903e51a4e12f89bb063626ba03cc4050076325408883430d2607fc03c89c9194627441e2852518d2197c3728dd480f30d0c34981ff080a00ec634865f0dca27fc6eb83430076034c0ff8c690cc218a403c8a109b8f03cc6e34a11942214d46ec4dd7879628442908dd58a8e15ec6db4a11862a) (ReplayFast.packedGroup 6 0x15666bd88d48a87192c4c581db132e282c1ae849b0906119c19d86a50dca1564509842d0a4a194c2e086850a85194e325842b0831192e4c581db132e282c1ae849b0906119c19d86a50dca1aa431f855914260f6450d8525130515664c581db0936259c505846709060d744b38a0b085a10ac1998675140215641e88a1b0a4e24ec67f455992ce282c21683f90ca6339c2bd8a1b0a4233fa241c039007627444eb43c1890215620edc1db13ae0f0424189a714190f060ed89d71416097430c897d070a283a0edc98912b2284c0ed8a1b0a4a1a4c4a7802d043611a421683c318d2197c372864a83b71a4c4a7821b09360f041b9898b03b60f7c23f823510e50f064c58693129e086c1e08caf0d7e28124acc95907aa286a4acc42d08560ccc33a8a01134626b41e183cb0776339c4ac8a0a935b1a4c4a7821b1b32197c372852708d210b432549a389360f4c1b943c181f603e41e08a130a7628021e0c42d085603cc07d83c1142526661c28619152523f621789988d7f166c385469392862832311c48b09122834242842d085e0d52308c03b05d111fe2cd847e8ab7085410d895687c70f8c1b944c780a2329223fc42d07be0fe2202c55b131d0dce4e889a1001225d44d2840506e611a4202847f138200ec26386a90cc60a2c4d844c786760f0c3494405934625044e04373934225d400489d1132e27044d2803b13a6188c2158a19138e0ca423481cd0d7e10b4263833b07860f144e58611066619d41dd89bd136a03cc1b9840505c626b21b9c42b085e0dcc1b788fc898f10ac50c89c7065211a40e686bf0d421b7c26389ad84ae26b24e8c25d13a1188e216842b0a4a149c4e58623136918ee2a3863b094d27c64e889e3830a10ac1ed841a93a326844e8897493bb061c04649d18ab6012e025898e8e33119c017871887ab0f54329471380a21c4a4d1c9a306ba270a4d0c6191341273e019828a934326844e4c3db131125b64b686a29377122c028820f03ed26ce2348c9e9357071c3068ca9064126a61eb893e934f10b42178d9706ad26864d089c6934710b4217836306ae017c4a449a1814e06740d289a10312268c1eb8610934326844d1c3851381268621583d708351afe24589a887171afc1c5499d88ce0d8c10d84aa92db18742524937820a0a82380c2251a2d026e215842f0135002600486ff87b226221a0c3b906390026216842b1562265c546861908d62a941c2899d00120d0420d841902da06142e089cf00720dd455583330cea339c52b8521126d0dd629286ff191d00264cb8a8d156211ac21683c3079a2aac292864b07b6273c4cb8a8d0c322a944d0896d079a2aac07d8ab10a4a00bc1e1846b064a1bf438087030d821a9c1d5833b06ea0d7c00449a1932e2a3430c8aa5085e0e144ce899981d60e724cbc42d13230f5c1fd498b8786262621683fa8013002454c48018382181421b88010b05260e2158c8f0a92238e0b688e292ff0f6c6744973825e07042ff896f9a1210da325c93b0a8d0f4e1e9864a801310b42178357142e013c0e7800886830f2c1e28341139d259e1e7842b085a0eec6738959889631ea4a3c59b19d1250e216842f0b19250623d8c84926f10ac02389370832106c54685c102da11ac2a48cf90d950f8e2e7842b07c6106249fc19d034a10ac20d8611031124de216842b07860f2c1e48a8d15560cfc00783ba926b11ec19ec3d7067923a6215842f014613641c148e38b8210721a0c64b155501360268340909710b42158622908710b4215842f06aa0d5c228801507051f9e15e82d88e1710b41ff46ff99f21522375c0c11ab119c621b86699a06144a31dc6e50dd5174e23e8cc28ab726742e984670c7619c44ba80390cd20cec35086a90d4631e4331861d0ab615ec67486ff07b2268237fc57b0afe31a44c4897905be0b6411282a512fa074c4a2467187b619c4349c42b0b9e1062338c3db0c9626644ce863b0ba6119c21689a10ce20f1419d86a30c3a156c342c57b07f9192e216842b0c951a0e0828cd68ce306ac2f285f1007600bc4bc89450c3608944c485a51a7d19a61e183cb078e26844cc86538a66339a325c107077518ee0fd8983042a08844bc861b1289188e19986748c3711f468b42a389520a8c03d4619885610bc1bdc4cd06f5184621585d50831174e216842f06c60d744a289930b1b017c1ab455b88ce10b42178503132625f424584ab06c60d5c02f89448a2b0fa41b08582897b16f40b582fc88832c9c5b8838516dd10f60ea822e8807184465043bd998e0a421a5c05903ed0aae28e84e508a2132c264858d1aa90aa60bb8c8e851b05dc64581e4848713341bf423f89b20e020b0c41902c2107a11dc419083e07c60b0841083df12241b080530695074e24589108327188c32b417b9906186a0bac5791a7905c62248447071e0d6400a837e823700cc0168aba822f07dc141867d0cd10386070898481ff07f463440e181c2262c18a8187047503866ca803b08de079432c866d0cfe0f8c070897f18f20d0c4c382a703fe03fc14784410a4214b40fc899700b20ef44c840ff83ae0d0c00280ff03f2265c242848b066614cc4cd8473099e118a070c34305c603841538d95130d038614681d30886001c12140bf81fa01e4070819302f60f64237803b07860c5418b823f017e293452c81e50cc2)))) (q (q (ReplayFast.packedGroup 6 0xc0468341498c9a2ac41778d3f1a460b6421e822f04b60be43038cf90166072403385f70382321c2198cd70fe206240898179029110ce0e4864b0f461fc217cc06711950bbe055864d1562348c3038d3f0ca233e442782f9122e019c2fb85f50bde0c340758c871aee0ae4690826101920bbc07781b085f310f403385eb045e096c128843305fa0be454c810d1a11213e16c82250c0e213c48bc8e7142d213e040807f00ce17dc2f7830d01d6098464381d7057a0a4c1778c7f19ad194655880ab122e286c67c4433838210cc0ad86dd109e194448d4d7d9aee192c6904cf583ae07242fb85ef057a33d40af82930c96335a643c12b196d2ac627380ab19f2071c5588d7e955711e427249238bee17d40848aaa9197232c64389229a5309240524cf58bee17d42698d2919e92a660b38a989af7182c18e4d77844a0aea694c09f09a53486690822e945b28b41b34d2583b204342af47e78c0e0c72326cd7b0a32348c50c81950bd617bc1ff8d7703aa07a412d82511a4a0bf43268d2907ea1c6c3f34d7b84ba35de28c8d23046135c629a829e876f0edc29e42538bd6094c17d84d29a7f34fc0554ca7805a329a269c4d3049935b6325839a9ad7072405980f09ab312541aa4a19832e28626a7c0c5026f04dc0324d19888e34623f3c7e7046534fe1668d3d903a09e44054c658bde3192694c5ef129e005c11982a10fcd34962f780c9072603c40cb8c6587ea319419984828a07140c4724d2388e2331a690c5f70bd617d42f189a3198e34662248506922f245c18488469a13117c14f48e7908e0c0c4734cd788aa335a683ca1712653416268837e99ff03241cd48cb926609e44654cf9921e09e445b4ce780c20d6264fcc9f0d2933762fd84368a2b0b3428a41938326062a632cc6507e926f60978aac8ba317442ae46bb868e10dc35d8d1c8d33075411646518d3a0c0c4de464d88a611642834515825e158c0df86070612332432286990d8e1c1c28a4147822a06fc1848cc90d321a6c321864d028d160609685650b010ab6156865099af116c28341799a0e10da0a3c179028d33461ac8174998f123c25c44838a02120a507c13b02ea14ec15e4667893a283a148c667052132be169823286cb0cdc1b24ca9807a02225d7cbaf06be2eaa632c3af0801315e0eb8d328b07158c2c149b1936208746a54b1f963e31941b18c56994b17fc2184c99838204b464c438d818204c41c64a1b859a286a1c6c3470ace0e32650c3cd08210eb61ff83ad08012e263498bd68de308540fe8ae28b871bc42e143cf879e0fd21d6c3ad02e91ba6110820704262e222c0c6e90b01327e2b28d70993b13e41ce4c999a122d924fbc411079a107a1f3c13107cd1ae630489f6871b1ae41c64c8b8586321e0968aac98ff03bc3254c7b8392192a362c6c5029531ce1848a16941f0b14507468b8c0a07043454c678c1210da5d4c609086111161b7844496e30c0450b4b2186c60d845d44acd857e285a558c49d0a1b18242868436955b183465b4aab821a06c24eec60d0c891ade69184008d5b05ac0b183be8c9f04ec15d448d8d6e1ab21a5c3db13b9071601d8c6881ab035432c418d802e021206dc1c5086e31cc06d418b891a0d2a0aac29f05f505360aa864f193905260a6818b029105e60c68178855b1a1c1564aa986b203341364aa588020ffc1e683f49533058c2af4a95843e08145c44a938156236c163881c951b2a34586820915b52a361108207179919160df8644950f2b341048ad68ccb122c4dd8665095129e61a38b2094db018c1f8835a94cf017415e4a598c0a070421b4a57825a32da529cc7f03ed28c634382ae940300345004a2d9a9a10da50dc1bf142528660d380f0942f343465c89bc9427183468c89bc94230e440814a0f8aca160a506c05f19b9143636b86f50a19281e2d184be940b0b3440e4a01802a02120cac195034203c24ffc1c9031127de0978cb693e3017c1ac49d7839203c2151c0510d421aa43518c790c561874151427b84f612a21bac3c906e90df622f837c81c301e4070428d80660a324e3c60b1a4119d6086867487c7119c1f14403862a100a154c031055110ce2118432936704dc15d470f805a26ca0e9c20f03a5046e01d811a876b15c41da4709864a1c3a0e8c1d10e1126f63068c66936b044c4f84047808e285a4d8cd4b0422087c56b49ad880e0e024d3c03f0249268e24784910bf10ab62b282ac931710dc35d838c9307115422684b892fb018c1ab4967802e04d46b649598456022a4a7c49506b124ee03081b091ab08741118d4e8e9708940454749891607da349c36306be2f6a342cd0b198611dc6bb40e181c2263233ac1a50346194e29b82a08c9710bc06481b08a871d243a584628a070c0c422448389fa118a206c0a1081a0e0223fc6051a490f8e1ae8d0487bb00dc6458c6887a705dc08c42e98a120e6a023c49b0a0626841b9897d07a6284c02383e314360f144a08a0a808f126c2818373134225f44e889d707a6284c23481db05d2286c292804714160d742418cff0af625fa023c3dd008d0ba624d850306e627444eb846903b611fc50282190a86282c1ae848305d1150e24d850306e60f7c4d0804712f9140e2a18a1b0c96262c0ed899714160d7424d848308ce0cec351861d035617c4674857b0b36140c50282bb03f6) (q (ReplayFast.packedGroup 6 0x279468d8dc3006607f45418d1903a20164337866d14fe320c32c849318d210e42368d5503ea2a3c6d18599054e2972000ca3914e209546848a25068624f454582090002097c12d898d13ca08bc6e18033139e0afc68c86590cc2197402c805700aa19b4318867d14fe074411e8a83047203642708241050602b428581b902a60d02120c0d31ba5036651c82551a1203641c78a01048508e612f898d04b627940198dc3062a0c6427184df062605b41be80ac81b3034c141850913f50006538823914720d0c545820914e209546848a2501b22a0c0e8866f0cda096c641865913ca000414540d99b8628e41a18a8b0412122c538893d062a0c5c18c836b1b3a2894684885b10b2096c4f28db300660a2c21f86590cc2196c02c805700aa19b4318861d14fe090426280d901a602b41c781b902a60e2c42f40d98faa1f2c63084e101b2129c43582c50c0e327c3f34d1b9b3a27940198dc3068628e468c80591a2629fa68cca25068634240fe843a9a270e3c50648a388e2228a684c34304ca2892683c101134d1f1e0df81c30f8d19d61798674871b13cc1c64d03858207b45db467f89160a9c10684ab0dce31e433f81f9000a0a3a67dc42d085e33ea67ec265087d294e29283aa887f024421dc43f087610e45298240887f31a406a8659087e19b412040d581aa31a22a7c5550a9e118a67dc49306a905960b4816499f305ac67ac5bd05f51a5e24989fc82cb0594012431d8d2e0c722dcc16b1a5d16d62da85b908c52fb626680a181420e02495c429084a108c4954185830a33ea5d9c04101112ebe0838024886b0b8c132823c81ff11bc07f42ad98ce10d41f440f781822eca07ac0f701ea03e415645518a9a15442414b21862e15bc2fc4ae789b634da11fc0a3047d12ce25984ad08c52b5e2b685a495ab2fb45f8836115cd2b4e5698b21175d2b4e56b8ad306ba2b52298c46d1b09032e1218103019609c2297c5310a5e17e2240c4810ab932f60608cbc99cf11c425c4cd78ad615a4231465189ba1942656c81f04a208ba5cac28111812e3e1668cb4970317544ff47d598c2219c13b87d484332e545c78219041a2e02643c3551ab231fe24b85f8988f268c25c464d8c9a311a06dc37d01b5318614082790f95306613985051ab1305e14087a2893b127443d4bcd83fa08445e6431f83860c7a5d9c4f31aba2ecc13540dd9a360372608c45319cd2e566028b951725303e51c8a3d947a29125d9c6bd0cf1228e24984ba9067073410080511aea0772338c609037619c2415c82b04f220ca440c47b09c9143e44088a2894312842874ba798262d141c28c18941f09e443449678af2283a327c4f31a3913062b88966876b15e43274135826a0ed2187c30f09810e2e214838a855711c415543cf879e319a5c7cbc303fe2e6a48fcb8f05960b0448f4ba58726253a499c51712652e561018bb69663003c00b808888eb123c23a84ba921b004400c8088918b243413f827511892a1e5438b3096ef31846314af588d600e41e58cfd0a951c7e57a871f16ed2e465a28203166d2ac65588c0a918f09d413f88c695632e541018bb88c4b18243128ba89193031c078488184ea09fc46446e98dd22ac2417c881060620ba5c7c893058a220a403c80704f21ff2443c85904f2221a37dcb7311810e9e30581bf074e1bea5a6caef180a083c5db4507892a0e4c2834ab7956e0d8c5a64b8b980a2ffc1b18aee957b2af41ae8abe96e7344c2884b5d97222e2c1e28b8e950f2e941c28ba68de305dc1ba46e98dd21bc4543489d90c209e444e4b2388d62eca58ec21715b12c6607d83c710491d563aa81c70ee52b3e1018d56959700bc4044ac7959e2b0c56383c515952b3e56783cb078e2c8a567cb1d07922c62558cb5d15f22ac45674b5d96ba32b45c04b5d843608045e14b0f95f208645674af596ee0f241e58c109563086c1018ad892f714942a44933891e246e23884ba9147228c13c88648f0f246c13f82750f0d246e3bb82790eb9245e48b8af915ea0d745794917982e0d841b18c0e921b217413c889091971494334c039079620222c0cbff18020d7c57743cf8c1219a21ddc401079e0ffa163c2c70b010ae608583ba82f30ae40bc48c18c160c8215cc2cd0571144630585108e3f1c7c5b947fb9752340c287475186be2d72348c1c7037e06e43fd45af921a1a442d7417982f21d42427c277115d0ec61d8841e8feb075c0ea826088670f6c200435188660d423edc277116d052628c81488f87132427247b184ba08d20a4c37d02911946271846288670a0421941498292036a326cb0f06be310201ec03d01090d461a887f48beb145c691443384ee23021a8c2790fb5036e06d87d880cb0d44032437d850225ea06dc2790fdd02de30280731a86064406d401f8022007c05b42f987b60622177c35d1b950ae61628742829314640a4417985861ec20a4cd3d0c9a348c0338ab105de34fc0a48179087a0be430384330392020403f85f70bea17bc6bb82b91a4203243258919124605741be82a085f3072403385f70bde24cc3e187f10c1a321c6be41798292193455882ef1a7e019c0bc860705f210ce6438cf885f3089405984c9010201fc2fb85ef19ea0af413081d906220be468c84e485f3072432584e5089a1fc20bcc2250166020403f8067126618346438cf504c2) (ReplayFast.packedGroup 6 0xdd623283748b87170c3694671893619c2357c60d0c021f02342c32f066219ae1cd83a30c9f03241cb4641870a3152318c1a50bf1071623781c48bbb15bc15b45c582be0bda2d5c1cd0066024c695417390be05ca21fc033087d152e3b783470ed5148e122881e84331a1410c450b8392008c009841701660494056448d8bde09ba21dc5ab00a910a627685d687731414197833101a20e5a1b2c36504fa09d439443658e4e09dc3ae428d865e0cc427c8396850f0344335417391d620fa003c00700be05ca0f0c305142d06ee2e585c70bf105ce43e894f04e6031c045416f871e090a003c0070115055613b8864815b0c2c680400782aa017c04480411a1e32a400380ad0b1a0b7c1da870d038e284c1808dc91b7a098402f8359092e253c2c6894301de039c1cd851f0bf20bd41f881b0815b0e640aa8007015a019c403816f02b6286c443831b02e62ab4095828682e7125c2bc89fc82ab017c04480411662343c654800700ce05cc05681bb0b1a0d6416f8453076a1c3445288051132221430381bf085203042798565025a052c3228641060218843708dbd029e169c0aa41bb8732143a0b9c857015b017c0448041015a12320b3c1671a5105be50788a8815b001c2498cf2800f0d94451805f1766001a02ac1bb1175001e02a82bf000e123402b836501d6017c5d2894300ce16840448b311a2200fc056826102de17e426485c909ca111c22589fd13ca143a056c05f011200fc68880ad02df02fc1c28000800f001c02ac48d06ca201c033850f00aa0ed4512405580ae017c1ad844708a21394013c60f0b4a154c1fd400780be009c327848d000e193c0758b39132a0afc2d080ad167a099442b4007891a001c02a82bf01d6343c0b785a1015905be18a82551b7902b6687805706ca039c077805f174a250c03385f909ae093417a8807036204ac556850e80af125c2b689fc80ab0d94075805f174a250c0448d11007e0afc2bd80d3118a201c130830100aa015c1a18bd3170e2ed40f0846f0122166c2d0858f0cc2197c19b8bdf0bf218c4372854b0b4e02b40da88bb0a1d015e2bd848b04ce09945148b8d17de28ac5b589cf08d2166c2d0858f0cbe196c5fb85f90dca18741e5854b0b4e129c2a385fd0b8a148c2ee405590ce142c0df8d7b0d361b6421b8864800f12341b280d300be2f745d88aa3057e0224688803f18be2dfc07f846f0cc218c402a8bf500ae001c12a8c53051a0cdc4624057815a05dc12a8c5280ab0244132843b015a219c02b805502e605dc0b783b91af51236246864f106d1a163428a950d89193e02f838f06b21144687837e804f009c044448d81d61234327838510b5193e02f8d10891b12340fe8832891b2cec10a8b2a86cb0e6464d8d8101ce03bc2c683f700be0224020803f1a1e1634506894300ce0d142708a39091a2174432886b10c20d946a68ca4891b1abc44788991136193c24683648d5f18340e3898b086e223444b86d50d5e0d9251cc243106e216c1f88385017e05840d84a259916221a4f2c807057e2ab4096888716420b541be82a105e20bac13049bf8eea09e43ad498d90f609e442b44c98992132c2fc498b818213cc4c5495f8f9a09dc42b47ef888e36c2140c2810fdd24f623c85330ab91fbe49e87ee850309fc14087cc819721f468280ca8aaf11242ab48db91b60b0c40e493d84fa21ea45fc87d0205217e184883e90b7216c5c282091755216e10a81fd17ad20de41b821503fa2f7241bcbb104122e1a419c20916691f7613f827504fa1f723f3c0c901860dfa362c685170608245d14685842a2f32308c46f0c2119fe2e78aaa8cdf04bc3628d68877f031c13943a5810a010411741b7836e319a15cc5270cfd042e0858407079a0ae41df83ed08b219ba195c0530656000c30b83a51b1519be20681b08c5f135420583808b33114c22584b8812b099404a44c5871e0d621dfc407077d117616182790df510e622484590ab90b9e16182e6849f093c05f4435885a35821c5c44b09c90df609d8caa868300fc5d742c5888e114c2ae41ff83fe0804577428b963a2eda143c2df057509062668380847b09d468140e181c225da11cc457089e12e20fbc4671645079601981e50c5e02b20fac45d089e13920bdc451089212e2090c6f3031102560bd81f6800300041808a390336068c18c809504a209745128d09131a04845278c95137e054e0c48177106904864c6830106860c540cd81a3062e0c641718435117e19bc1538c8314ba048434289bf031205dc41b412186860894113895f13762a2a04ac00114720c5418c80951a12133c12b824d131a2794019834303fa0774330863102a607d40b6801d001a04820fac9e500660c6418a8d091b362a0c04980ad01a6035c500895e83e7122c254415386320c546848d9b1506024c4df817704ee02b204ac9e500020c5418c8153144a366c2678257150609344c6832901262634019801d14720d0c0fe8239149e07d40ee80950cb2001463c81f284730c5418b829a83eb263451c8315063222b41a181fd00660774143883312be07d40698a0083eb198431883030159054e1808315063208dc13080a700f2293c06cc2e31159000651c834314e209545128d090002257c028820704be096c4c68dcd087e2792000ca3914e2000412a8d09144a0d0c12f825b131a))) (q (ReplayFast.packedGroup 6 0x1eda05ec44d08aa12ec3dc801b065a004c197818e80ef01dc2d1891680ef008c577406b80e2000c035827d01a602f43db406b8026006c069808700e201dc035802080ef004c00d80d3010e01c4011832d065e09f42c04071800601d43b1873b025a008c556877280df008c4d5406b889a004c2d181eb0dd1000e03a8023065a0cbc0388003051601ac0378c3b0a3a0e22037ccf700de01dc0338267065e0e640118021065a0d7c1b08c3f0b2e0d94326406f80460cb41978bcb06be2f22035ccf70ed21eb411e877e800701c403a8021065e166c2d1814f0f721da43a287ad19ee01bc035877f03da000c5ed82211779000e3dc8cf70efe0e643d980750f5a07b4391832d04d20a345eb846500050a3603a87ad03da00842bd833308d6000c5f08525078a2022001c1ed004600842bd8489094a08843738cbd000619dc518834c84d300842bd8323065a0cc41998bdf17c62f945ec836f06e2122423384a50dce0cac36f414f8042168c2cd807500460cb41978333029e0e6467b826900ee1cec3b587730ec61d741c6876f07ee1db419b828d19320d845bb407780ee1cf40f6874286cb008c010873b0a961dcc3b183f70eda0f2464c428d80ce00842d1832f065a09a40e7859b0af60c8c199848718b2316c62e8525041e122c232876b088a129a134cb890d260d845e8414f8e9e01dc3bb40758042053c16982690b461d84226801303d6019c374407180e21cec03a874484d309a4197833302ea008c3db8745137a1ed2134c021029e0b4c226801303d60cb400d8089065e168c5698917066605d43d187610f2e09a410a8a790f2909a61dc839906c901c6134873100e21da2134c07700e61c9a0a7c269029e0a2e3bb874f0046006c226832d08aa004c19787b9011212ec03b84251609053e1348021029e0a2c163407580ea1c92145c1a7051a0cbc199817519d6008c197846105161cec39387690a96116a145c023065e09f439a87250e660a2c398446199d6008c196832f0b022bbc398876900e21d12145c0770515116e0398b0684d309a43d1428b868e2c1a134c01b002609a4042814f804215bc6a4814e84d300842b78d49096e07ec1978023029e09a4145872908b61dfc039842488b7008c196832f187630fc58283610efd0a2e01084b7065e008c196828b187630fc5828bff06c209dc398428b804212dc11a832f00460a2c13b873107121096583835d16190e26011832f063f0d7c1b18c448517008c1988c03070a097459f4269804600842bd832d065e1cf4392827715de3014600871917fd053e197833302ea117c226845b08aa0e6427086af029e150c3a2873d0e9a1d1c0e384f0829f0cbc199817509c206fc0a7426780460cb41978333188630f41af8b0a83df0fdc56b84e10901063e044891682b31cec13a873c8047008c3a040bd8e62070c3068437017a1b5c3d9863507721a7c3bf41578c2612dc2d2414f8d5e037e3c887a30f3e1e5c3bd839909e21e5205ec0bd01bd02e60ff828a80db09dc396406986c62fca011c021031e01a415f845f00460a842ee406985861e2c0df82bf00d21cb403683b9073211fc3bd87a309ce11843cf406d8a461e54197833302ea1e5c0df877b0f3e1834278879080d302e416482bf029e01a41c480d3004215bc197833302ea006c00987970ec235243d18c1703de182c03686f90a26126c0428caf004101b635e8d150f2101a60a780b90ef601a4306879e80d30ccc19885b9065e05d421282770f2e04bc3cd826902ae056403486eb0cf21b64133406985c201a436b826680d313cc39083230c6a1e7c47c86c30d3e19cc034806d0c3d09a60df86210da2099e6af879e829f02e415f826706660cc42dc832f02ea10940df877b0f2e1e540978269029e188431984ec84d3008413481a7058d09a613b832f06620a341cb87a309ce17ac305850b0cf21a6c134831f046e0c0417e450b8c6e13b634f80730f21099e1dc8794817302e40c7c2c30f1502e616181bf01720afc29140b986660afc010832f0f1605d42b7818f01721dec396826701821e541cc850b0f461d643cf802704f219c20c7c0bb0ef502e63d5818f0ef602e414684ec831f063c3cf44ed81821e520c7c72d0f46063c19983310b7213b43c18d0d0da21b243238d0d0dae1bd469d836d06361e0428884e708fd13b6277846184f2175a163c56f0575094e0de82c683df1e8c276879483830b340df8b94804310040f784e1004105e60e0896e8043260c197833307fe05d43cf81ef08c2117c011844d082e0e6c1d1868518ca0a7c095819f02f2067c1dc80211432097412986e90462358c213875482f3117c011829f09ce0e6c1dc801b0026019c04481490baa189467281790e9e239c4ee453f88ce0f8c244865488ff0cbc198864e8847072405988c883df1eac0f7874084cf13bc27987a307321e520f7c0ab0bf61c841e1845f00460cbc19982cd037e1e7c2118c731a1a1d6436a86dd0db2105432186c70d0e1c1c34e879b199232d42d48301060a1e3c0af81ef0f2e05d414f878b0e2215946a0877b04ce1b8a0f7c4230bf60c8c2b1812f08fe25cc6ad85830dc634e42a0853f03dd18e60e08cdc89e313cc35d442787720e643c34425884e10943de4487865a0cbc1988b1e83df00ac24380fb191e18e400186c10dbe0ea427881ef1ad1) (q (ReplayFast.packedGroup 6 0x259454289ef0282002428e839a828311bc0ed821b06c6329c069846f085e188c10d870f0cb618746d783a0827f238c4bd409592b610b41fd83d9012903d60168201098d025e2358b68812b29bc2f2842d0be20f341ed83ff14d226e41eb857b0b4a149452f8cfb0cd20d7c53140478dfe011c2f285f100fa1694385407d8a3a120a027c3d907f5011e02383d9128e011e4c481a503f6089c4e88047012e01f400484670072188c1e183e312e2025c0d282270012119c02381fb13a201f401c862307860f8c19a82bf085a10bc1e6896901f603d4278896306ae210c027896504a202544a940f58a4a03ec23380390c460f8c19d82a3104a19a435086a90d8218fc2408c8f036a19ba03ec00908ce00e419281cf0c460afc210895703b60d8c35f8a490796008431386a10d521a943518c790d8218fc31586e50c3a1d240e9807d095612a427780bb0aca050409f857b0afa03d4674861702320f340a88a4318da25ec2d48a52812f01340ce40958652073c04b8094833b097451d8961035e0674215842f01e2263c06b837b0fd61f941b68a84834b121c4e88009089e10ac217837b04b60974026802b080a06941ba83c3079a144c38486a90c7e13fc217842b06f605dc08c80fb070a2a7a289c38512c90dd6227825d127d06960ce81a503120024015840514e605dc215893f083a0f641e685c115220dd454444c3885a10bc47f8347120d113616983fe864f0c941938a8087c70824289438389da0022151c059039e03ec3118327085610bc1f1853f0d420a8c26186c10c2e11340478377070625921fcc3d7085a168c1fc451386c60a8c384450b844a186a27fc38514ed13ee4b88a9106be2a6a27ac3db134d00ae0158039005e2522015c9c100562582227c44f136913c61b0835d12c113b621685a307fd12ce54288e9144d1256292852713e6212c4ef4489806e2b3a243c5a305bd120e217839a83b7014402981da88ef14942938a89109629421f3c56b0ad20cca148c5670d120f9c1f4852d0522062a1f3c56707cd0e961d2808a889f11dc227448181f60f1c1d4446188c200441808cf10f39118e38786590cb631e430e81d3054a118a23fc37d05b111ce13c8cf088c73634255446182d609dc395445f88f2174222dc4730ab91156031893a889f089c661444d81f60eaa176c2ed062511162d486e10da21d9a213c5ef0bc616921a0c49518fd000e00183408793000c2a743b9800619421cfc0030b69059600181648243000c090438980061bca1b8c00319ad0dbe0018cbe86cb000c2a8434d800612ca199c00315cd0a4e00182928663000c54c432f80061fc2196c0031a490cae00184828647000c6b24321800634c2174c00309e90a3600184fe8517000c2cf426b800616b2133c00318dd098e0018c7083ff000c2af4025800600920fbc00308c507be0018c8909ae153a0eec1a30c6100660e180188383099c4df418f83fa07fa07fc03b01fd01de1d78076829f11bc0fb411b838e1f1a06fc00304c605ac5ea40838c0e199a03bc45319a1007e2ff87148023004408d801e8023053c008401984ee0c82008c44f08ae00643af84bb002100660b582630e561e8406d81c309de2dcc46080190f1207bc05581c10e7d0066161873e802300640ea801101061ba200fc757003e01dc0a787f5089e115c075818f097101de0ee814f00ee07640eb8c1f02d6098c06f81d50fea08f6075823083bb01dc0ec81d7183e08f40ee4269889e115c25d41dd829e099c0fd81d5089e115c0ee426784ea05aa11ec3030f1906e613c8d1e829f138403b414d86fa0ffa04ccd750e1d01de3d487f500ee02cc0a780a702d61e3439580bb04ee026203bc6010fea029c11e8757037205343cc80770e2e1e3211ec3090ead07be0ec82d30bb9077625d8ab0831f07542278457097605e62d1822c82d71de40accc5710fa075c38e839e829b07540eb8261014e05320a7c1d903ae0c2c2e2411b81661fd203bc16b00ed037e3ad87750eca1d4c18189c68183161c2c985f8817b146428f852e810f15ac24c407783b2075c2de82fe803f007c3fa40758fba1f52038c4110b62107a037c13b0af22a92036c47109c9008e0118b1106c23132011c35f06ba2c5a001c79f00de000c1dc80228007000c13c877a80470ba4001402188d60cea00dc60902f1004e1b08c3a80071e8c00d8003004212dc01182310f220cb419789170026163c270825d00e201b43bd4071865e1d040df833314321abc1fa80de80d7072417c40238f220cb4001832f004212dc48b81fb04c60ee427d802315a60e740698cd90506095c33d811b0cb60772011c25104dd004e0018021096e004c1dc801b046a094466c839c8037008c3cf40138042000c25b87910c2601d422f801b002608cc11780850732008c3d787bb0f0a0e340f787be80471d0403380750046183452b878a800701d4001807100d601dc0438739084e0e6a043c0870e5e008c392812d155a1cda043c02319ee09d43be87850c1a295c0ac4077817a01ac0388003003601d4010832d00260cbc060814f010e01da0a7c39919ee053c03787ae829f063c0f6814e831f01bc3c2414f80de1e140118021065e0ccc3dd8cbd0cee190c34382af0f7e15b41fa874d025606fc0a540c18f5a1cc41cc8cf70f661dfc06084f303da09ac32486950db6) (ReplayFast.packedGroup 6 0xe146044567833e029413340e181c202fa2b1c13b12fa021a2afc31704ce0094023810d057902860b280a087ab222c44d81e1113d026e04d83d48abb221443288a1071a2262015c02b1a95156e01c8b2485970b2c05545518aea12622a7c411079a338a2a5cb9116590db618a804680df01bc1ff4369841e0da2048c36d0121152643a886d10ae0e34438437799e2229a004c00906ee011a0d5c3e315ae06aa07bc36d01ed151e6058af106c6301a2a1cc0b15e2083c5dc4541923e285c447453f800225541b18a448a6f07540248683023a0c8e19189d68a5f130c15e43b18762107226ac3150096025604a84d48a5b0ffc1da88dc86e70cc41b9804702120ca2131c33104c6011a1b9c3150662011c17f85e90b7616dc0fb8373093102f623c80bd0ab9058e0b1804702120bfa291c1af1229125600a849487f3066c0d680f0824f012409383db07f1144e07680e5008d13fe261804a86c30d8455e83630ea113ee20f841d079a16e2278c60f03490d865ac8b5b06c22aea276c4cb09ab16dc0fb4435886a15d40fb44c9942e1fda1e8c3d10781131e2638b7b15920d7c5be44c7898e0d8c1ae8ac4898f2b0c1b08b78898715dc2b981f686831354025432d865a0d02259c047086a04f2255c5890b2a012a252c4cf03ed125600e813c87e70fcc1ff44838b921734025448185b211de2c785a1009511ae29c85be87532d541d48b5288ab325c1ff444f960630d41af8c36885f0ed41ff442d83fe0c8c052442b800225741b18a7a8843004419882fc80d32b54210806915d110861ae835f15d50eae1b885a48047008c1d58c4a880b2adc5a742b98afe119415c4403832a27fa1fec41d083e0e7c65043f980e2106a1f1c5e90bbe16920a8c151196210621f0c00502310f5609e8046875731441b18b1287530d8c55c43a189720e0e1b8809886ef0fc41ab4375801e0ca21b9c3f10b190da6028848b19bd024e265809286930414012432d813e0cb21a3c2c70576124425c43418212011a194c141053d0bd617a824c864f11c44fd4169803a05a464884108557296465c8b8e85471474451428b8a4a120210dc46518e900861e586cb199e0082029c319062e014c1a140098012115210bc009068102f600480bc83df00240f740c180120302100c009099106ee00481ba83b700243d241d380121aaa085c009021507360048d06836b002432941b18012311a0d7c0090a5d06ae0048c86834b0024590419d8012268a0a8c0090805051600482aa8283002429b413f80122462080c0090d1d026e0048c8c8133002414540978012324a04ac0091965024e00486b280fb0024080404b801217e2023c009036100ae15f88d513622c3a004c07d008e024c004804b085e10b4015858d06ba26644c940938e161bfc2bd80470bca10b42f880930b4a0fec1e183db079a025404b89cb13a6012c2928975006a202204bc047035617c404c86690a4a025c5344099835617c453780978576208a04ac047005607ec114861113e6269446589f881270afc2bd8047085a0fec2d183c307b600241b9862308ce00e419d86a30c3a12940158067085a23c447a86b9102902460f680f6808f265c0488047085e23b4215836d11e5024630c8a84808f00ac4a18a81064e1bfc5488477085a10bc1ff83fb0af60f0c1ed83cd13822a2407d8091001211942a386fd00961b044c783a9008e00c41a383490f26185a048c02b12862a04261802b00ce126c1b486b10dae3432029c91d03da230a025c8fd0055011e0498091096500ae37f842d132227240258961008e25c4236802b085a25241fd83ff01360f342bd89690a4a151c3818663038a08444ab404b808e00ac15f85e5085a17c401682170dfe012c4c483c307ae0f341ff857b0b4a33ec27d846d129a11dc292835f152d012e4c486ff0056011c10b83c307b60f5c30889c1152205140158047042e0f0c308846d1ace03d400281db00a636240048a0b19f60f844e14047808e252c015870b009605144cb857b13ce025c0048cfb0b2e27ac4fc835f092a19a2025c047134a011c08989a113c625e2015c047009602544f3802b12f2268408989a8812b00ac023804b12f2252c04a870b0af6168c2cd8009134227e41b1849507962b2a025c095027e012c385802d0af6168c004862304360d8c6ab404b8056025404c81411342012c1b941418b460fe44bf89c0813304fc01681cd005610ac217811306f626a44c78a850652024c0a083d9079a2a44544846d01f6054400481db01310546217842b06f62a141948cfb1502014c2d541418056044c49f413f80560504089813f1352258209fc02b027e25120a0c02b1342251209fc3850c322592015c04708562504015894b12c211bc01d89e31292026c4c483d9079a25c44b480fb0282198432f82cf0dca04fc08c4141805625044b08047129602540e2855b0705026e1e583c712e20f544b4402b808e025404d84ed0012076c3118941085a278c015837302a20734234870f0282196433086630d820fec19483c307b20f345488a8908ee03ec1d5865706ee187a0a8c42b13ce119c1b1815107860f641e6870913f227cc35486a5092a03ec31f86e50a92238c08c4151885a10ac1fe84190af6166c2e08af513f1025e4f3846706c62c644f983d5109627e404b89de8137026c4a08047085e))))) (q (q (q (ReplayFast.packedGroup 6 0x1de16f802b873200aa029c53b0d5a1c6a015c4df0012014c00884db098600ac660825d09c202bc05880b300ee08c425785170a36103a03bc0e901c601fc2af405384be00ae16e808100fe014c112800905a633dc1ff837d03b200ac13082931b7a00741cc8077054100ae02982dd00120b4c1ff837d03b204ec2708317005610d216ec4e10012014c16982bf062e146428f851d05ba0acc118804b04b60bda121c24306f6007464842f78b4e0654200853713fe10742de817303e3285c0f842dd8012014c0f2c2d3029906ae6de80c31ad506a60558845120e244c40d851511e901de1ff80770801014e00484db09be014c05880af04be0044047c4c306dd014e00484df09b6014c28e843d0986020418b822f05760adc1b78251033e069c09980a50732147c28c837b009616f40da405389be136c34c8a1909860aea004c4e10a3a0022015c32f06620c4a004c02b00a606ac0158053046600ac26f8053087a023c03f808103ca0e6428c851f01de039c1ff82dd04b609440048551066613041d7857107ea067c0d484b30d9e10b2004c3ff11ba020403f83ef13e20bdc2f6800906e6333217bc1dd0096108417c817314b50b760158053045d0796200808f89c2023a0d5c0eb0f61055e40d82c311b1040e1328bea811f00ac02984b70466136c0158053096e10f41f381570732146404783f70792163424c408f811e06a405e402b89c200aa048c10d008d00ae28e8091020600ac0598257097a1072048c25f005706ac0ca8103062a137c28c851f0056096c12882f706ea07aa015c02b01221c32015c1ab005600445b88586805702440d580530056147c28c84df09b60e640818ce1062a0ffc18385bd125602ac43f886d10ae21e443888770c0e159427981c7088906ae08181e50c361c3402982190ebe137c26d8371062a0e6428c81ab093207820f2c61b03c907b630985a483cb0794029821900ce02ac436887902b61ffa0f2c05302060c5430981e50022136c26f8371073214640d585b083cb014c10c810306020c5402984db09be0e6428c81ab010e078450b877083c3184c1b884d48357184c0d5858d07ee02f2081c0530206079405981ed0e1a0c4c16e863d03c10b76386802b10f20a260b98a1684c730e45fe8221160507b607581e583ca014c081870d09be07b412d863d1986100c0f041ed89b607940818053005607b4180817304c235ac211823d818609320f2c1030e1a07920f6c70d142e21e20f2c61b00a633dc10c88791a1e2dc46de41e182a205cc2a08c3916060d8c61a4151951a2d32081c61300a6136c26f8103014e02cc12f825d04ae004466c83ab073203ac642802b02e604a405f80bd07ee157450b85491045040e26f84db0c26014c04881d50c360eac1fc80f68123137c26d861300a602441fc802b01ee1d7c1d5409180a614641cc84df09b6184c4868371075602442f680f787b202f2048c04b03520f64047c5d9127a0fec22989f107e9014e2708a09011e014c12e823c80a70b7404783990a3203ac26f8c8504ae336412f825d0166078415f869105b6014c18a84bd08ee169c081809106122484453892d119a24c40f6827501ed0246426883110a620e42d6809110a9014e15f850300a611dc2d381038dd20c7445340538856014a047c519011e0b642c7861302a2164a047c2d90b1e184c0f082bf011e0fe428c82630095023e04781e102a20b5411282610022136c67b85ab0732040c15f82630af1054604782d505b2163c30981c903c20afc0f283f9032a146417c815108ee098e2d381f19036244c47281bf060a0c720f2c4df03920e64008822500fe0204197826119ee048417c8289134e0fec26082e8811f023c16a818f8a3a061e12d8230811f023c16a831305b214641cc822b03c203bc073879d04c5023e1cc82d9011e0fdc67b81e1071a23d2047c2d905aa0fec28c80e703920e642c7857b09be095402184db010201fc112822b03c205fc0c384190b6a034c0fd800102da063c30e80bf1b6606a41cc80810a12023c1fa840707661e74216408f8bda05b41f589f103e212141bf84a7011e07944fa45b588ee1e7400441479252209c492814710a116c604384d48abb1574447440f87fa103c0ee431d8c020c722d6c83904ea20c22d5c3310b050e3647f88d9116e0e3448345a9861610542df426389be0f9c3098cb109aa0dec04382630b19014e029888e8b3f0e7c29e45878dd21dc20f0c4e105b2078412e82d5096e08f2207c40f0839098e040831502ce098a0f0c2d90c26163c28c81e10b0e164e658841c8b0f07840b98acc83c314642c981950b1e184c2c382bf0392100c17c81510226167c64c88df03c2233a2cfc81303c220822c9c5190732163c16a84b70c26137c2c38011057e0894077826119ee0a242c983f7083d164e309858d010e285c26a81728513136c008832f13fe0be40a8828909e91626008824905f60a640ff40098bd205941cf80090931161e15f8b70831f18b432d81c5031e25da2c1c09f049915f6420830911f515e64fb841c8aef17fc2e184368aeb15c41d781a907e910ee16680aa886b03bc0738046860f10d40254213860e10ea108c9230535063e4ec80351b4902e605c8b9315a2081c5c140b98172063c109821115b515ce17581b488131c7c20484188adb2f9c1b18ae48ad3) (ReplayFast.packedGroup 6 0x2dc309851d0466137c27084db0756013c16085dd0a6a0f642ec404f8a3a013c004815104660e7443e895e809f147405b8613017a15bc1da804f0b4902f628e8233016e184c2bd800908c2142426f84e109b60eac1608a35180a2ffc5778bb7171600bc2458243078602f20adc2f106f5055667c841882070d0465d40658272019205ccb4506c62ad205bc52d001214741198151074e2e2c1ce887d016e101405c80d7160a2c341ae8155071e2c1a05cc51d074e0ffc1da823302a200241ce887d17161f3c3eb87c50fa61f2c05c856502b61a2c4008363020502de00480a7016e1f321d3c51d0466054427080090fa2200c4478893112a181431c86dd0d3a0e7443e801910b902e60048251017208b43e6415581ae2c141c28b088197028c06540b7875a0e9c05b815480cb033c0324013987e004c58242b5856e0ad426181a7099a159a166c1a70acd092e05582cd103507de12581f6875b09dc3fe43a784ee21a2160c2c11af10dee26b85be86db024414f41af83ae06ba0f7c009073906be0f781ae86ab0ed41aa897d092e0aea164cd5303ed0b0616482c1102106be2c88585013206bc22d42eb81220a82174c8e5060a244a16ac595035e0b520f0c1e106b50b766b788fa85b7080403642d58b7e12aa151c6090bfa24ba0f0cccd042d060e0cf81e082ff060c0bf8046822b0ba408a837a804f022c0758026853b0c5c048890084ff201c13f827510190246084809080432db46038c0d00422fe2149c4f709310a2e2f985e70b49009e013829303c70e6c43e8076821720843fc85af102501de21d898c804f343c0138b3109e9014e4d58878807326ac47a4027808600e401382930b9e10ba01cc0530c36009c01c808b01de039c14981e305161c7c1cd83fb07d601dc1bf8933135a0e5a03bc57b084e01dc0858396851723bc4398817120a15641d384a083c70b54029c02700a60ed41fd4053862e009c04582bf03c61c7c1fd813b00a60df20f1c02705d5014e0298434804f009c045803907ee15542a980e705260e6c3f789fb0f8627f41cb40278116039c1498027054624cc1ea839b072e104c12040278c362cc401c83f70af6022c07780e705260e6c01381e3084e0e5c03b84cd0516103404d428b8072186c013808b03c6039c149839b084e0e5c26683e3166203bc2b784f109ca112c15b82a1015a086443c887f105a0c2467841e385aa00e41fb82bf0b420a4c1cd861b00ce078c16e843883c709041c8840b0349009e01c83f70526017c5d2805706b61fbc01382d5062e06ea01cc40107b200e2086cd710a6a03de086810906da0a7201cc0430c360a4c25f80f7075a00e41e18ba704821adc1ff83e505b60eb46098b9b18422dd46028c1d1526149414587fb03c6206a1d6c0ab08ba21bc24f88f681ef0a4c25f83ad051a2e9c055857f08ba03da1d6c3af075a090222ec4a3093903de43788f7102a23d424f80f714b1103e1a0838085bb152c16e8ba7069a0e14207443b84fe10ea22ac60f0b490d062688340852f0a5c15e42eb9356240a01cc2eb007200d459344498aae2aaa222c1c9015910ee13a88b8887321d443c89bd0ffd10be21c8aaa85970b2c21d87fe881f080c5df44098132120c008440789c60eaa1fac87d073500ce01d803287ab0dfc03643c9870a28fa1d7c38f1b0e27c21ccc20109c90e3618b84fe8383070443d434d965a2e5c1c28b988197032c1a642e985d209fc415438b8c5e012a1bfc451089212ea1bdc8c7113900de01a855a806700cc01b8b2886eb26ac493415f82be160a03bc343148a000451e807713b50dce02f8ba486df0e6c1cb834d847e33e46cd41c184f2216416187fc82b305640e042f78336062203bc48b040601dc6ab8033164d0b7616e8c1285d72d0c0188b6e85d320ac13a883a85bb2eec1018b96854b11641c542938012022a146cc1518360e145a3424388ce25b419d41f197422cbc1c28b9e83db300c59f838517fd07860cb818881d306fc0744121802204820b4c22b090d008601c8020822f056414640f78c06351a074c4ef08b9025e004839a8113083c332407789161222015c4df0012118419982e9093100262708009012e15bc03b802b016202bc12f801104ce0af2015c097001200ac2b7807714320af2015c51d0012025c2b78077062e0e6428c802b0112158c21a4089833e0af2015ccf701d20afc004802b00ee025c486856f14ce32a43098519034a169c04480411a1e137c26d81e11b7a0c040f840e9801201dc2ee809681c7206c1648878812f01dc015800905be115203bc077001202bc0ec80b104ce137c26d84c3062e147c28c85130cea012a03bc399001201dc28e84db03b2025c26f84c303da0c5c27080f6812f01dc217800880ef137c00481d909b6130c18b807701c60d3429c809681c7038c00480770c2633dc26f84db09c200ac18b80e9032a14640a081a50486045c17884bd04c2330c4ff841c822f1c6c2df82a102d2003c0f58dbc81d3184c0ec802b0012345c68782611b7a0bc414a82e90349038e12a802b04b6002403b8613057e137c26d84e103b20c5c15280d30a12038c28c86e90282069419982eb0ae61214189871b126e003c2d48c7708be0f545b18409158e0144488811718f2099432c8b5d0e1e07145f840e380ee184c0158009062e2cc428c85730349)) (q (ReplayFast.packedGroup 6 0x7fc124829a82eb003c0c6414f8682053c5d68465175505164078279105104de6e4807c824f09bc1398257023d032e0658260820302dc1b98101016e017c04e87ef06b60fdc1ac8a6d14060e8c1c7841902c2049c2084101816e02741d1810107e20fbc05b805f0fde0a941ac80c901de0b6430a831705d60af2093c5ed0869049618a829a820f05940fb41018fde27f2072c313062a0bb2050c187108d027605b802701420b4c2cd80e509c60e8c04e8701057e0e6c28281270a0a039c07780eb0bee17ac2f784dd09c60044130832b0b56162432584d3042212541f681248143039404e85e3014103961d180b7004e01fc5d2809d81ca138c04e858f016e009c08381a309320e8c1df82d3044a183c15f80eb07360404093c301023b285c17940e5816e009c1d1809d044a166c07580e707360e3c0728db30baa00040d185c11b92007427a80bf170200d408e83cd070a049a08ec3fb075a106a072c0eb004e0efc16982250b1e11dc241811d0b6636f41f88494813b0e8c20083ff01ca154404e81d908fd03966d580b709ba138c0724127885e29d208ec0eb09ba10d424180110b56098208bc54503bd041e043840881db07340c440a185b20ffc09d817506fa0c8c186871a813b02742ba83b8813b02dc1cd80eb01de039c1cb802700fe020411284dd09c602840d3809d04c216cc12482fb065a07fa072c5d50022171c2e58307042e27f205bc0b7089602dc2d18126816f041c05b80e50b1e245c1d180ed04be02cc057854702de045c48b839b072614fc0dd40ed820e02dc48b811d04aa034412d80e50462163c2d083a307f210e40768195143204dc0e48d6c826f0c0437483770b4e0afc348831c817302e45a1411d874602dc083854701da245c1cd80c9071e275c08b40ed87460fe405b810701ca163c076411789f605ca072c0e5016e041c48b83ff07de0e8c08b811d122e0e6c064838f13ae13ec189411d816e041c48b83ff07de045c1d189170a8e0044200811d07fe0fac1cd841d071e16e40b9411787460fe405b810701db245c26e83f503c5039616482de816f0e8c05b80e504be0fe40a283a308e2097c1fc85c90b9a06c2072c0b7089602dc2d183a3002202dc23884b90926124408b80af016203b4072813705b1049e6d58471097212442fa81ba822f11c425c84910bea0fe40dd40b7874602dc12a825b1a6608c403b40b7816e095c1cd87a700ee0b2405bc127022e11f41d180b707f2163c2d08398824f045c1d182511a6601dc08383a3016e0fe408b82511a6611f400884dd06e20e6c06489d7032a336c169824500460d840dd88e70722049c2638177030d0916008837103c7141c0dd4187906a1fe4074883c822f08c40f140df85f617ac1b740b785be061c16f82c905be0e8c06f8117020e0524122802304da098423e80b6848b037c1d1826d04c211f41fc861507fe0fbc1cc40b78c2a065400887ef073602dc06489d702e5045e16f82c90746108c0838195022e05cc011826d01a1045e69382451aa1037e06f825b04620b7a06fc2df01be052416c8011022d037e27180df0461069e2e485cd034d0d5e1ae8afc85db011c176804a822f13742718317098606ea068c7a7022d033660c80cd01a20d5a08bc117088e2aa20d3c38d05b104de09b855e820f041c0d3844b80da168c0bd42138fda1fcc3e482130fc106ae06b8b1482030044080809c834f069c5038106834f069c18a81070b6611c42e581b0834f041c11383a3034e0c4421180b3035506c62d181b0834f0afc0d3409d90fa09846de840d0139069e0a381a6881b22fc6cd43a791ce1434281409d813a0e5a191c4dd0022138c1ff8243154906060c08c4e86072d042b48c06827f04fc12642878f4e08fc14342c984ba08c206fc25101bd041e083825707460b2467f89d685930fd418182bf0d222314164411d832a04744ff4303820e09b61288230820f041c12e82310dd221ba0a3c8e106062102083c3a3032a0afc22581d504b60e9c1368107080615f450b814684db0e9c225825b074628640ca83f9057e336c1cd87a70c960724200826d064623121d3c44b04b60e8c0ca806b057e1094225825b07460654035847d03aa0fe415f84dd19b60e6c3d3826d118a171c20683a7037510362f784c3090109b6206826c8897098418082bf034d109647d88f518e621021d3c14906470b4c1ce42978d221092136c3751356112a0d3ca1711e9045e3d38117182209b20d0c3b904d614f2092c5c70a7a0ee41958086820f11f40248125020e0e9c20c411f834206640c440df85be0b640f3848d01bd047608e811f0645037e08b826d034e0a5c06f42eb85d60774023444b9186271c42842c99356249c16488c288770c5c1be89670726050221cc2010a0e012a217caa7138a1bc454e44259356243c16488b6881b26ac281440b869e1542202cc31070a2d2a0c0c64116ad05f60c0817d008d0f960068a14875f12440dd43ad872e0fac03843a78fde27ec0fb439d902a22bc47b80e911a10dee29c884885e7236445b881b01d2243a175c04705e60baa1a0c14f08da11a4631431f9106200c44880e910b90bc6409830510410b2627786fa848717a42f785f3060d03de07b829e83ef0e7c2084101820207dc05b40bd9622035c5a940b782020b22009c013063e1092027c00908c2) (q (ReplayFast.packedGroup 6 0x196463c80cb03fa30cc0a28b01022e095c1178be9000e09940c58c2c828b122c07f865b0c3a196463c846f03fa0d8c4dd827b0e2504ee4a080cb978e00a45ce81fd126a30a423780ff080a032c32d80d30c3a07bc1d1838f0a12147461682ef1865032e0148405019600a45ce8bc701fe197433e865918f213340fe85d504aa2fa4132818b050630b4284817109c901562b784548053096c612802918460c6c5fd4029809a2fec08b8b01027630cc12e8b4b0052035c614836308ce2f1c02a83688277089c31e851d00dd045e09d874b12b22e74619811717f62f1c377866301fe273c6148941169504ee0048056822f045c5e340558a12015208bcbfb0916085423481170952142402b4117808630a41ae8c2d00be00f4500816f0809042e00488da820f0c2441640f7860e0772052c0f7014a0c4400884e100aa041c0858117074504de12e822e822f02cc19789ff02d210ca085c027020f13841d181c9016603c2052c0a5039202cc00180f081ef105c36640df854e233a052c4e10745025e0d182f68127089c13e408f82ea269a038c22f004d015e021806e806f00cc01b4003804e020404784b518ee025c0758027011e12d4258822903f6126c03380090736015c001839113f6183c038826b04c20ee40c68311034a14841a1800118fa236c34883250672055c0e7850d036e13bc27484eb0325000e0138009011e12d42588003014a1f0c049806c814b000c02b8027012e03ac04784b5096208a4040822b093601c40c3826106221a44004818d09ce026646d850d02ad000e04c800300e3004418880f680070264004839b0bee193c34b80e700ae03ac0d180a5004e17cc047810107ee000c038841a8007023c0758027096a12c403f80811702000c0a2859703410266004839b0bee193c34b834500020c5c04b808f0936019c1fb8c7d11b60cdc151836702ae1ac436b843080af009c004839b10fa03bc075808f096a12c403f808103ae015c2fb83151b3a193c34b813b099e095412682a5140602641fb8107083502660d180df1701015e0eb802700120e6c43e80ef01ce03ac04784b5096215ec03f82290102126c0f8805709ce13f419585ab013217041b2810b04aa0be4076410b8a42075c01381fb00121a4412a810b074e0604543846d022d026600487c280af009c040807f011e12c425a80090736075c0bd8057013205aa04bc0eb004e023c25a84b100fe08a4040822b03f6025c0d781b9026e07c61438a1102f504de2bd800903e204ec29082a50a9a170409b811716a231041c28c48837300044c38d9d070a29920d7c0eb004e01fc114822b03f606bc1a18001130e27845108a3504ca0e1421f8a6500b20a1c53041af835e06e404780090b3a0b6a0dcc58b011d06be013822901d61754130417b83ae193c0d780a309b22224206823f004a0dc42db8299076d05ae152813a826f11b42378c40821713b408540f780220c040b5879d026e06e43ab408f801208e42cc817b004e08a4040822b03f6275407580e701de0e6c07b847119ce17d427284910926193c047825509060d0c0008a351442261c53089e100b200ec67e40f7804e00241cd80ef01ce03ac11480810456002411c859902f611c467385f509ca1244249864f011e36dc241408f81960984051808f01ed0a5e46e8a348523002464e428988e20e82143c493098909f6114804e83df07bc1cd406387e2018a13ac4e100dd09ce0ae839e83c7078c110820915b909be004839c838f071c0df881a849309242d1824904de2864004806f1aaa124424983ba84df09240048c8100dd04f623d806e80c7018c09e424984620134004806e82b705040ad804a842f12fc1bf826908e224cc1ea837103750556187815483bb085c1ad41698b9e05a2048cb7501222b0204fc09f03ba135c17a4071876601c2066c0cd050d03c60048cff01e109161908a1884870c8407841d999e221e20e6c1d9039908de1078c20824b049419441618832058411d83eb0a9d086e4d587ec8423083c5e041f7956a083c59b41e3962e081c5e741ab84ee216205ec0bd070a06aa0efc04b09320e7a0ecc27d12bd07363e682750fb106c620e83b10b3d06a620e816507f9069e13b88bc831b13741c1411d88d204720c3c2cd058d05a626e85cb080d02de10680b682bb1404205414d816611120a2c1d9069104ee0eb84a4826f118400487a0826304c4148411d841e118a085c58905f90406040842c81d3119431d40df87ca057417c40b78afe086a050c5e10485027648588d7103203a445a4091841e2d82037c0b702d2015605b802702020154169806e80ab015418083f5057e047202ac055016e0e8c07380ef01d601fc04082250242024400e84f48123004409b81fe80ab02dc1d1809d01220c04189805505a60c540508331086a0ac40a640a182161d5a02ac09d012202dc1d183f5057e0c4c18a830101ce03bc03380a102160cc421a812b01be0c4c12a82ff0b4e028418082f3052e183402a8cb70289042e0b589c70f41037e152836c8123027405b8225074603ac07780e707ea040415f801104c2133c2d5810b05a6037c13080110121037e00880eb04c2133c2d580e705e6037c144410b844a03ac13082370022020403382bf05b20c5c21a812b0276099c12480ab035233140854091830e00746e48090830f) (ReplayFast.packedGroup 6 0x401a800700b228d401d846706860ae405b8a330dda044464a86a7031a0cea020c02d000e01444d780070076126c607804100b228d418b8ced11ba0a2c09483df014a0b1403d812080a300b4020803b0936001c607805f00b228d418b807500a2042c0424051800e016451a8051194628cc1a182a7012603e449c84ef0c160224340828f0a5614a405a4089862e001c02c8a3500a2328c5198343054e15ec01d820d0d1a0b440a1808911a610a40ab4089800e000401d849b181e0e3c1e44075862e001c02c829680a3001c02c8a350076126c06c8a46805b000401a803b0686001c02c8a35041a126c4ed86f70cb61874038800700b228d4000803b08ce126c1a1853f12aa02dc0288da70059016600383430076122c000846709360c5402c8981006a09d4037850900ea14fc4aa82dd06d228dc08e825b1b8101d600383430076122c0008467062e142c4ed8203038a196c30e8d8d094d001e0038059814e061412e80be800f001c128808f000e007402c850b000e0c5418c8255140236f202cc0070076126c1368dac800f022401d8343041201d44ec8265000e1b9c3368c7903a2062c4f689e9071e07ba003c343000e00ec104848b0002119c18b805880eb001c01d83430412122c0008467062e03fc32d861d00b30b642bd84a70a1201ba003c097011200ec1a18209093608bc03a8a21130e2784003826500b1025e04482bf011d016621f805914c1023e01d849b00e201d2044c08f00120c5c04488db04f20c5c18c880b058622aa044c0891442096c1a18265062a0c6452d8097192a04c204bca5b130e066c0d1831902a626da047c0fd0076022403a83150336068c12d84e101b605cc04b82f9011d036e24d8343035a066c18b8a2314b609940498a4d021a29f406cc28b1b51024e1a183170632053203ac03b09360c64119804f07f201d2044c03b00020c64285808912a20d8c01f408986860994049825b000200ec233849b068611f403787010a1210ac044895c81270c0400083150336068c18c827502e600fc19b82f9116100ee0008343062a0c6401d815f0126291406c899b070a2a846cd8261145e11f413280db00de1c04004896b01ae1f6206dc31b14d503660498a4502be0d0c18a8319014e055403c8a2f14aa099406c409382be0d0c18a8317012604f4053818502aa01e405f8a1d146604e417180df1469024e04980e10632147406d409382be029c0c2815500f202fc09c8161027e024a0b0c13901660d0c09f8a1f02f628820afc03b06860c5c18c8a3714f6057c053818502aa01e405f8a23149a04e4132814d14b5057e01d813d14f505560538185049d053615388aa827f0d0c132831506320c6c098c0d91495024e09c8a1f0126288201dc1310076096c05f80a7027b03846df409386860c5c18c8205054e0d4404981ab0f9d04e61138da0826300ec0c28131130214740008385147e175419341318a3a061407080fd8632036a070c00307f100ee1a58343148a096c4fa81fd063200ec557816b05ca08ba01dc3430002291412d89f501fe198416781fd139a00ec01a831506320f2c0b5822f04aa09d4517831304ca05b41f0843e8077266c0c28259017d00161a1848b000201e407080fd017e00ec37b81850cb2267c4c28c79054e0012070c0e1030a02fa090c3d90bda173c11d41198c7a09d2087c403023e0a0409181cc805303e4014410782ee00c407c852705c60ef408c400586f200140fc4105862a058a06ac5ef01a900de19a8036818f137c09e401d80120072062c131055d030e0f484e481470cbc0ca407d80120074130403f807e00246bf403f909e1f8a00ec01d10fa07ba00ec03f099e01b4267801d007e0944440806f045e01b410c805700ee076202bc10710fd00fe12b8251007e0fe402b8170807f094427185cb0b8e133c0eb807d07ae01bc05081bb007e075c26780a104ae331c0ee8a1908722a92050c0a1032501f6366806f04a2075c200803f82d2000c1168216803b029412a801d018e0c640e481d704ae35ac123802703fe01f4087401d8392133c12b815f007e007412a818909ca0a9409e8d6b0fce106411e81550b7231ac08283b519c500fe267815f04ae0954035401d807e0cfc00181f1099e10041fd80c50832048400e80c3014601bc1f18427054a07bc0b083968243075c01f8389004e095c0e484cf04aa07fc1268121020a33d201fc4cf001a00fc0a6824c818b072400a80c5027204fa0f8c4cf0cfd0776128806f00e1073e15f821a83731fa469a87de81eb0e94119407b871e27c2016c20f0916014401686f70cb231e40fc865b0c3a1984314846906c6267403d81f301ea180c12941b784e60c1a0d7c4710bea12e41d787ee834f069418281a0834b069c3f941a1915a09dc3f0419386e20ffa0c6c9af078e29020c0cc85122d05ee153828482f30d0c18a8317146628dc153882e82e3000c038416b839a00244c64145921e00243f6413b849208d208bc1cd00a503562f082b30249032e02784be80532fec5e380cb0052099412b8be880532f1c0a28b0100a2045c28e847100522e7409d8c2901fe196463c803b08de07f40c580d5185a121445181790971051608b8029173a2f1c09d8c2901fe196463c866d019607f412b8be904ca062c0e88c2d1a2630c208bc029173a2f1c09d8c2901fe)))) (q (q (ReplayFast.packedGroup 6 0x4bc1568561057626cc15b81970212090a00dc279068a007406880d7004e00240e08859025a143c686801b142e1b5408986c70e0e34d4041886301560fdc08a80b30602100a071c34501ae04040df886509de038c37d4101837e34341558ccb1356175c36a80ab0586176c3638859058e0ed409583e910c5035e00487fd04fe13bc28886f90db22ea44024099809a010c09d404181320b2a01bc5df008100c601b80308183114c0d8400d801a013e49a804e801b1474266800d070213e4004846101160304050851f01bd0036004800d1402035a048c00908c202141cb851f01ed02362b584ad052500ce04681c9012100c60198b3300622d7a06ec0dd058d036e004806f0089024e0398d5e810b017c085405589c20e8c022c0070b96171c2e7808500aa171c2e580850012001c2ea801109ba138c0b480450126139c46e8cad029202ac50286250495021623880890219011626188dc800f1754003801109c6137427080a10126139c022803f06ea189447a40458a0a07ba003c5cb0b8e011400384710109001e27184e1008a175400881ef067a0e8c06d801d0bde001c1c9832b07fe2a940098135033e367c080802681b7024c1d1804508020ffc1f9841307ae0fbc009866b17da02da022c5d5002205a42e3804501120012035c32f01ce03ac03580da806b002401a410d808a02160428dba80ab0b2c02a82c080a705ac02940fd85360dec14f40fb863a132206ecd4f0266091204cc2c70581025628e82308113022424780dc8113123c0048ce703de168c0018a19032a0434273849b001213f42828393011203ec0d98471003a13946b180fd007e026404a83a7089d02662d18003032a286404481b309ce17bc24d82bb0012026207ec003032a0e4450c80890366168c08684e70bde126c0f682bb01f90436001800908ea0924026822c81bb002448d825d01b903e60f783fb01f21062085c05b072d030628e8009021603d205dc04b073e030203cc9ab0fda22dc05d80788217017c11940d798ee013a01ec03d08f2321401e859b01ad041e16e85c50af9035e06b80ff804e013a06bc51d007a166c09b403d83de002426f84db0c26118428e83ab04ba00f43828231020e003c15f8052807b002426f84db0c26118428e83ab057e035c067803d01fe060401c40d78a32002426f84db0c26118428e837101ad041e12e87050462095c3d381038012073207fc2570f4e097407f40d7872e037c06b40ff801208c40e640f98996000204ac4710baa03e4272858b0b3a025207ec00911b60f3c0ab40dd800600244a0806f045901e60e180dc80e701cc0de86d50dae190c31a814b032201e206dc1c90166028c06d4001800206da07dc00118f503e600081ae81ef000407b40ed80020a22070c00102b5037e00081de81b7000407640d9800205f206bc0010205035600081e08187000416a40c18002103a05fc00102fd02de00084348137000404d40b58002148a04bc001018102560008200812700040dd40918002076a047c00103690226000864a810b00040ce407b80020502025c0010095011e000804680f306f46a24075837e0b9a010c03f05ba008202cc7db028901462928527169230bc1c28c268093110c6dc40458002074a020c5e9012900ee1168003045d00d60618260805f000423b402d807a0982012c35b08ae0092007c1fb004e0004374800f005e087c0a88209006a00ec016833503aa07ec23e806f03d6136c006851f0a320e14570816f048218bc0ef838d06e20b5a017c03b005a029c01a8335001e1ba40fd8ae3040a054401785d300de0944677871d15d6099408788348077003c11082070dd200d401680d7043a054401d8b67014e0cd40fd825b03c605dc037810f00121f2201dc1fb0ba500d600786e903f600d411082070c7a2f5a01ac00f0dd207ec01a82090c7a2b7a01ac6e903f618f458d402d805a003c3748035041209745594035805a1ba412e8abe805b003c374825d19a9003e374802d001e09745a2400f805a003c0fd86e90082054431e80a7005e150c23e811904a207ac0068ba702de090448b84bd05b900be12d86e8805b07ec374802d0ba60242016c00f0dd2083c016825d166d00b6017802d001e07ec374863d19a600d438486a90c7e083c1c28bbf08fa096c26681eb0a86003415489ad007500be00781fb0dd218f466980350e121aa431f820f005e09740fb8045178203ec12d83d30a850116374800f0082054429983d0806b0f0c007804102a21ba4022809107960f1c016803500750116374800f03f60124685802d078a33b401d40418446082c5e1403b8422307201ac5330781003e0008af90dd207ec56c820d02a2003c57d8d73008a07dc006863d15e60464037838515ee147c28c862f0956148a007c00115f21ba401a8091007601140fb800f001a07ec56c820d02a218f457983cb04b601bc128854315ca041c57680d5070a2bdc28f8519071500ee0fd86e908fa07aa01ac1fb0ba61ba2016cafb046e2f12003c39103dd001614883a2800300143668000800b0f5c000c343062a0c5c01d800700b228d4106800100f226040028a3302aa0a9c50e8259146e0b8c467400180760d0c0038059146a083424d819b0346029c01680350a7e08cc0008a4704b6328c685818902f100d60038059146a0c5c0208c7c8003) (q (ReplayFast.packedGroup 6 0xc14239402985d200a2012c0d30c1a182c0a24021804e001c0e38019003e039c00e80170006109c138843d01d6019c01280b7014605cc010812d11b2237c69d88d6804b001c00c801f01ce007400b8003084e09c4013843d00ce04ac010806b06020094014c1570c8900960138003087a001c00b806b0602071c00c80e7003a109c1388067086e1b543218023001234ec04e402380ea237a010c1c7001205cc04e82f31a7632dc16188de803f039c00e80170006109c1f18027087a020407580ef06620bfc0828083024a0fdc3078033015a107a00cc0070032000c00f4019802e000c21383e309e2009c21e801d010203ac004807d03d227ec0c340078002001c0b8804d01b5001e00c82d90032001c075800300e2013401088dd03d900860018027001201c40f489fa8033000c00c801f8002096c0384019804e03ac00481f5003a020407380ef00fa00d400082a508fa132c14e82b508420a82003c01d004e01fc0018009000200640a4800700e211f400f87ef13f60d6c335401f8006009c04c80da800f009c0018001087a01fc040800900e20ed412d847d11ba07bc0ae806b000e27ec0d440198f4e07ba00bc0190012005c22440198012005c23c84e50f86132c04b40178002015200ac47d000e27ec3e1866a801b137c006400b9ac6051a002c10300ed00060f7800100de00f40144001857e24d400f8015000a098401680010016105411f400b800200b420a8016800b00ac03784f9005a14740268001000a021c1c78415002e0092002c06f00121184005802d000a079c1c48015009a000417c8199032e00ac1fb887d04a2089428e811b0b3613e41f3851f018e02940b6833309aa0d6c03d839706d6008c00c80d90041008e01f802300d20ba45b286d30d6a0e1c05982e3034100ae03780298a3e1474004846107fe0b640ae843b0665009615f801f807200660378019014e095c01e87a700de002415f80ab0c0e01e200cc93500de147c00a800b000a147427c802d09b6031c052800908c214240fd80010786007c1128909140209840938183023e105405082411b7a038402983cd07b2024401b82d9090a15ec5d380190519007e000802d082a0014037851d0012118426d802d0a3e000448b838f018e028405c801501920f0c00580a50a1207ec15f8ba707b20a3410d84650152007c1ff80d506b615ec11882e1090a094425380e90ada0124373401f89f2002423083f7069e02ac26a860705d2024c1784017802e21f401f401780020f0c00a806f005a136c063851f000a13e400580a50012118428481fb002e019c112890904c2049c0c1811f0236028450080e1057a0f3404883971b7a0b642d38345006e15ec02c81a5090a17fc5168577003301440744017802e0f6c000401780de13e4002851f005a005400b84db018e002c052800908c214240fd82bf023e0e5c1a280f7003e0b84696803702ce0d3c226809503ce00940798059034a17fc21b86d50dba1b1c343869d0372006445980c51155007e037851f09f2002c063800908c2136c00a802d023e0e5c07b8001014a035423583f708fd005e037800902350006037802d09b6031c28f851d09f2029400484610002106200ac06f005a031c28f851d09f202940048461002a100407c802e802b0014037802d0a3e0c2c27c8009003e05d404781e5005a105403784f90a3e00242308005005a0b641f3804b0b4e15ec185801f02ea023c500851d00860f0c00584db04aa096c00a87a7060202940b681fb018609042df814f0a4200c400b844100520d3200bc0090a12005a014c53100520f7200fc06f031e001200bc059003e069200ac00912120252005c06f0a3201bc0048461008e002c06382d907ce184c0f780cf002a01bc00484610a3a0e5c06f8240801701bc0048461000a00b402382d907ce184c015809504a2005c12d80fd00c2048c00580c718ee0054052851d03de13e41a9804b0176169c02b803f020e0c0a02bc11b0b8a029415f80570a8e0bc41748b6500e6073a02bc11b0b8a02940d383a9017a03ea023c02b000a113403281ee80570054016806f00121184002851d044a016c02e805f0246011c06384db098614bc015809b017e0982023c05f00de0054004846105b202341f38613018e011c28c80ba808f01bc28c808503dd00b603785190a3e1384063800908c2001428e81ef016a0f9c169859b0396015c1128175011621f4015806300be0e5402380e5013e00b202bc06f09c20afc212806f0a32138405a802f0182015c2de841c80af01bc270851d0626015a060c06f000a010c0268094816b01bc0f7851f09c2146405a84db018e0024230851d01420ffc045815d0665022e02585390181015e0b980d080a7130c070852e800b01bc063833d090e003c0f782bf000a09543d38052800b147c06b81ef000a136c063848708c2015c0458415000300041fd408b81ae138416f841903de0afc1fb80cd022d015e06b808b09c2121c437805701a1035e004806f926a01ba068c4df09b61384008851f0a3207bc068803d083a00041ff40d183de008c1c7854700120ea427d80bd0425032649a8546816702cc1ab8afe81670d7c1b18c2a8137116414a824c81070cc4082809a8037002443d801d01a2038c1a2801d01a2035c0df80270012056413c801b06aa0ed406488630a1e) (ReplayFast.packedGroup 3 0x9a449a80030002032c06e826e80170004001800b04ba08d410c8011001e21ba008c00b0162097c00880af003a07bc3d380030002097411a82190032099c020400b8002000c50c80170082005c007800710de005c0078003032a0074000821904b6098c005857c801f003c00089350006004a00cc001126a000c00482c1063e004e00d8012802f00040018232800f072407880038002002400c881d000e039c00e80170006109c138880b04f2071c665881a803301140138007038e006400f80e7003a005c001842704e210f403f808100ce0024012802102ca02dc0958029196e10dc46d86d50c86008c16188cf1156))) (q (ReplayFast.packedGroup 2 0x97450c8347000e137407684b10926237400a400780160024003845100d9001e0058471001227ec002800f0002000c12e8699000e06541fe400f800a000401d40058016000449a80030012032c13488a3000a037416040058016002445189350006000404483bf001e00142c0400f801602241df80091146) (q (ReplayFast.packedGroup 1 0xe5c067851d01ea24d400080fe800f07bc000800c800b0014013851d0012017c00080f4800b000402740038016022400284710002000c0048699001e) (ReplayFast.packedGroup 0 0xc1d181ef09f200240008005000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20596 : (runProg 6 (evenMask 217) (s20596,get4 s20596 0) p20596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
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
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  intro h26 h32 h38 h76 h83 h86 h88 h90 h96 h100 h102 h104 h108 h110 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u112 := (R u110 (R u108 (R u104 Z2491 104) 108) 110)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s20596 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4924 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z973,(R Z6244 u83 83),Z973,Z973⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R Z7503 u88 88),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112)⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z179,Z5235,Z179,Z179⟩,⟨(R u32 Z1202 32),Z6536,(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R u113 Z2576 113),Z3555⟩,⟨⟨(R u65 Z434 65),(R (R Z5564 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1500,Z6817,Z1500,Z1500⟩,(R u127 Z2849 127),Z3848⟩,⟨⟨(R u110 Z710 110),(R Z6046 u88 88),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R Z1922 u102 102),(R (R Z7174 u83 83) u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R Z3094 u44 44),Z4340⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4978 u26 26) u76 76) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z989,Z6302,Z989,Z989⟩,⟨Z2401,(R Z7565 u88 88),Z2401,Z2401⟩,Z3327⟩,⟨⟨(R u65 Z238 65),(R Z5299 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1286 u90 90),Z6618,(R Z1286 u90 90),(R Z1286 u90 90)⟩,Z2666,Z3632⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5649 u112 112),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u32 (R Z1631 u31 31) 32),Z6853,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,Z2912,(R (R Z3918 u26 26) u90 90)⟩,⟨⟨(R u79 Z748 79),Z6100,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z7230,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,(R u108 Z3116 108),(R (R Z4410 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5105 u26 26) u90 90) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1046 u22 22),(R Z6378 u88 88),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u49 Z2515 49),Z7651,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3432⟩,⟨⟨(R u15 Z320 15),Z5440,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u32 Z1399 32),(R Z6734 u88 88),(R u32 Z1399 32),(R u32 Z1399 32)⟩,(R Z2699 u100 100),Z3697⟩,⟨⟨Z576,Z5951,Z576,Z576⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6948 u88 88),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,Z2976,(R (R (R Z4068 u26 26) u76 76) u90 90)⟩,⟨⟨(R u15 Z765 15),Z6132,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2135,(R (R Z7314 u83 83) u88 88),Z2135,Z2135⟩,Z3177,(R Z4720 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5215,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u86 Z1123 86) u88 88),Z6458,(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨(R u113 Z2539 113),Z7756,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3495⟩,⟨⟨(R Z379 u40 40),(R (R (R Z5522 u26 26) u90 90) u100 100),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1447,(R Z6771 u83 83),Z1447,Z1447⟩,(R u118 (R u86 Z2794 86) 118),Z3767⟩,⟨⟨(R u79 Z648 79),Z5992,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1828,(R (R Z7054 u83 83) u88 88),Z1828,Z1828⟩,Z3018,(R (R Z4200 u26 26) u90 90)⟩,⟨⟨(R Z887 u22 22),Z6186,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u110 Z2180 110),(R Z7385 u83 83),(R u110 Z2180 110),(R u110 Z2180 110)⟩,(R u127 Z3249 127),(R (R Z4814 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4935 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z977,(R Z6254 u83 83),Z977,Z977⟩,⟨(R u110 Z2327 110),(R Z7514 u88 88),(R u110 Z2327 110),(R u110 Z2327 110)⟩,(R u63 Z3272 63)⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z5245,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1248,Z6548,Z1248,Z1248⟩,(R u49 Z2597 49),Z3578⟩,⟨⟨(R u65 Z446 65),(R (R Z5575 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 Z1516 32),Z6821,(R u32 Z1516 32),(R u32 Z1516 32)⟩,Z2859,Z3861⟩,⟨⟨Z718,Z6056,Z718,Z718⟩,⟨Z1977,(R Z7185 u83 83),Z1977,Z1977⟩,Z3101,(R (R Z4370 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5055 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1012,Z6318,Z1012,Z1012⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7596,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3357⟩,⟨⟨(R u38 Z251 38),Z5310,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1355,Z6662,Z1355,Z1355⟩,Z2670,Z3641⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5785 u100 100) u112 112),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6891,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2927 49),Z3992⟩,⟨⟨(R u79 Z752 79),(R Z6108 u83 83),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2107,Z7248,Z2107,Z2107⟩,(R u63 Z3127 63),(R (R Z4418 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5113 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1057 86),(R Z6400 u88 88),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u113 Z2526 113),Z7666,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3452⟩,⟨⟨(R u79 Z335 79),(R Z5503 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u32 Z1411 32),Z6745,(R u32 Z1411 32),(R u32 Z1411 32)⟩,(R u118 (R u113 Z2727 113) 118),Z3733⟩,⟨⟨(R Z589 u44 44),Z5960,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1774,Z6965,Z1774,Z1774⟩,(R Z2990 u26 26),(R Z4098 u76 76)⟩,⟨⟨(R u79 Z786 79),Z6146,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2146,(R Z7333 u83 83),Z2146,Z2146⟩,(R u118 Z3212 118),(R (R Z4754 u26 26) u90 90)⟩⟩,⟨⟨⟨Z146,Z5220,Z146,Z146⟩,⟨(R Z1153 u31 31),Z6472,(R Z1153 u31 31),(R Z1153 u31 31)⟩,(R u49 Z2545 49),Z3501⟩,⟨⟨Z390,(R (R Z5530 u26 26) u90 90),Z390,Z390⟩,⟨(R Z1471 u31 31),Z6784,(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R u63 Z2808 63),Z3794⟩,⟨⟨(R u79 Z659 79),Z6008,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z7067 u83 83),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,(R u127 Z3045 127),(R Z4216 u100 100)⟩,⟨⟨(R u86 Z903 86),Z6198,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R Z2214 u44 44),Z7422,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3253 127),(R (R Z4820 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z981,(R Z6270 u83 83),Z981,Z981⟩,⟨Z2347,(R Z7525 u88 88),Z2347,Z2347⟩,(R u127 Z3292 127)⟩,⟨⟨(R u1 Z200 1),(R Z5274 u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1260 u26 26),Z6568,(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u113 Z2622 113),Z3596⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5582 u26 26) u90 90) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u86 Z1546 86),Z6829,(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R (R Z2883 u40 40) u54 54),Z3874⟩,⟨⟨(R u15 Z735 15),Z6066,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z2006 104),Z7201,(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z3108,(R (R (R Z4384 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5069 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1019 u83 83) u88 88),Z6346,(R (R Z1019 u83 83) u88 88),(R (R Z1019 u83 83) u88 88)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),Z7611,(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,Z3378⟩,⟨⟨(R u86 Z285 86),(R (R Z5424 u26 26) u90 90),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1370,Z6708,Z1370,Z1370⟩,Z2682,Z3656⟩,⟨⟨(R u15 Z531 15),(R Z5865 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6906,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2943 113),(R Z4012 u100 100)⟩,⟨⟨(R u79 Z757 79),(R Z6116 u88 88),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2115,Z7269,Z2115,Z2115⟩,(R u127 Z3153 127),Z4464⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5153 u100 100) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u118 (R u86 Z1109 86) 118),Z6412,(R u118 (R u86 Z1109 86) 118),(R u118 (R u86 Z1109 86) 118)⟩,⟨(R u113 Z2530 113),Z7702,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3460⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5511 u26 26) u90 90) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1418 u26 26),Z6752,(R Z1418 u26 26),(R Z1418 u26 26)⟩,(R u113 Z2738 113),Z3758⟩,⟨⟨(R u15 Z620 15),Z5970,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1809,Z6981,Z1809,Z1809⟩,Z3002,(R Z4116 u76 76)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6166,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 Z2165 108),(R Z7353 u83 83),(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u118 Z3221 118),(R Z4774 u100 100)⟩⟩,⟨⟨⟨Z158,(R (R Z5227 u26 26) u90 90),Z158,Z158⟩,⟨(R Z1179 u88 88),Z6494,(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u118 (R u113 Z2568 113) 118),Z3521⟩,⟨⟨(R Z400 u88 88),(R (R (R Z5545 u26 26) u90 90) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1491,(R Z6795 u88 88),Z1491,Z1491⟩,(R u63 Z2820 63),Z3823⟩,⟨⟨Z677,Z6028,Z677,Z677⟩,⟨(R u38 Z1875 38),(R Z7087 u88 88),(R u38 Z1875 38),(R u38 Z1875 38)⟩,(R u127 Z3056 127),(R Z4238 u112 112)⟩,⟨⟨Z935,Z6210,Z935,Z935⟩,⟨(R u108 Z2224 108),Z7450,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u127 Z3258 127),(R (R Z4824 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4974 u26 26) u76 76) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z985,(R Z6290 u83 83),Z985,Z985⟩,⟨(R (R u110 (R Z2395 u102 102) 110) u112 112),(R Z7543 u88 88),(R (R u110 (R Z2395 u102 102) 110) u112 112),(R (R u110 (R Z2395 u102 102) 110) u112 112)⟩,Z3318⟩,⟨⟨(R u65 Z226 65),(R Z5288 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1280,Z6592,Z1280,Z1280⟩,(R Z2645 u83 83),Z3616⟩,⟨⟨(R Z484 u26 26),(R (R Z5586 u26 26) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6842,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u118 (R u104 Z2888 104) 118),Z3880⟩,⟨⟨(R u79 Z744 79),Z6080,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z2066 104),(R Z7207 u88 88),(R u104 Z2066 104),(R u104 Z2066 104)⟩,Z3112,(R (R Z4402 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5098 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1037,(R Z6362 u88 88),Z1037,Z1037⟩,⟨(R u49 Z2509 49),Z7640,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3412⟩,⟨⟨Z300,(R (R Z5428 u26 26) u90 90),Z300,Z300⟩,⟨Z1390,Z6720,Z1390,Z1390⟩,(R Z2694 u100 100),Z3683⟩,⟨⟨(R u79 Z556 79),(R Z5899 u88 88),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u38 Z1724 38),(R Z6924 u83 83),(R u38 Z1724 38),(R u38 Z1724 38)⟩,(R u113 Z2956 113),Z4040⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z6124,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z2130,(R (R Z7309 u83 83) u88 88),Z2130,Z2130⟩,(R u127 Z3164 127),(R Z4580 u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5209,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1119 86),Z6446,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u113 Z2534 113),Z7735,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3488⟩,⟨⟨Z367,(R (R (R Z5517 u26 26) u90 90) u112 112),Z367,Z367⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z6765 u83 83) u88 88),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,(R u113 Z2745 113),Z3762⟩,⟨⟨(R u15 Z633 15),Z5982,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1814 u100 100),Z6992,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z3014 u90 90),(R (R Z4136 u26 26) u90 90)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6174,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u110 (R u108 Z2174 108) 110),(R Z7361 u83 83),(R u110 (R u108 Z2174 108) 110),(R u110 (R u108 Z2174 108) 110)⟩,(R u63 Z3238 63),(R (R Z4799 u26 26) u90 90)⟩⟩,⟨⟨⟨Z162,(R (R (R Z5231 u26 26) u90 90) u112 112),Z162,Z162⟩,⟨(R u32 Z1191 32),Z6510,(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R u118 (R u113 Z2572 113) 118),Z3542⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5549 u26 26) u90 90) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1495,(R Z6803 u88 88),Z1495,Z1495⟩,(R u127 Z2840 127),Z3831⟩,⟨⟨(R Z694 u46 46),Z6036,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1897,Z7128,Z1897,Z1897⟩,(R u127 Z3063 127),(R (R Z4314 u26 26) u90 90)⟩,⟨⟨Z941,Z6232,Z941,Z941⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),(R Z7490 u88 88),(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,(R u127 Z3263 127),(R (R (R Z4907 u26 26) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4927 u76 76) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z974,(R Z6246 u83 83),Z974,Z974⟩,⟨Z2295,(R Z7504 u88 88),Z2295,Z2295⟩,(R u63 Z3269 63)⟩,⟨⟨(R Z188 u76 76),(R Z5237 u100 100),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1205 u22 22),Z6538,(R Z1205 u22 22),(R Z1205 u22 22)⟩,(R u113 Z2577 113),Z3557⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5568 u26 26) u90 90) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1503 32),Z6818,(R u32 Z1503 32),(R u32 Z1503 32)⟩,(R u127 Z2850 127),Z3849⟩,⟨⟨(R u110 Z713 110),(R Z6048 u88 88),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1923,(R Z7176 u83 83),Z1923,Z1923⟩,(R Z3096 u44 44),Z4352⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4981 u76 76) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z990,Z6306,Z990,Z990⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7577,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3328⟩,⟨⟨(R u65 Z239 65),(R Z5307 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1287,Z6619,Z1287,Z1287⟩,Z2667,Z3633⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5650,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1659,Z6873,Z1659,Z1659⟩,(R u49 Z2914 49),(R Z3934 u100 100)⟩,⟨⟨(R u79 Z749 79),Z6102,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112),Z7235,(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112)⟩,(R u108 Z3117 108),(R (R Z4412 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5108 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1048 u22 22),(R Z6380 u88 88),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u49 Z2518 49),Z7654,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3434⟩,⟨⟨(R u79 Z328 79),(R (R Z5469 u100 100) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u32 Z1400 32),Z6738,(R u32 Z1400 32),(R u32 Z1400 32)⟩,Z2700,Z3703⟩,⟨⟨Z577,Z5954,Z577,Z577⟩,⟨(R Z1762 u100 100),(R Z6949 u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2986,(R Z4072 u76 76)⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z6136,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z2136,(R (R Z7317 u83 83) u88 88),Z2136,Z2136⟩,(R (R Z3198 u46 46) u54 54),Z4724⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5216,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1129,Z6460,Z1129,Z1129⟩,⟨(R u113 Z2540 113),Z7767,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3496⟩,⟨⟨Z380,(R (R Z5525 u26 26) u90 90),Z380,Z380⟩,⟨Z1452,(R Z6776 u83 83),Z1452,Z1452⟩,(R u118 (R u86 Z2797 86) 118),Z3773⟩,⟨⟨(R u79 Z656 79),Z5996,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1834,(R Z7058 u83 83),Z1834,Z1834⟩,(R u63 Z3024 63),Z4204⟩,⟨⟨(R Z888 u26 26),Z6190,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u110 Z2181 110),(R Z7387 u83 83),(R u110 Z2181 110),(R u110 Z2181 110)⟩,(R u127 Z3250 127),(R (R (R Z4816 u26 26) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4952 u26 26) u76 76) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z978,(R Z6256 u83 83),Z978,Z978⟩,⟨(R u110 Z2329 110),(R Z7519 u88 88),(R u110 Z2329 110),(R u110 Z2329 110)⟩,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z5251,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1256 u26 26),Z6558,(R Z1256 u26 26),(R Z1256 u26 26)⟩,(R u49 Z2598 49),Z3579⟩,⟨⟨(R u65 Z447 65),(R (R Z5578 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u86 Z1534 86),Z6823,(R u86 Z1534 86),(R u86 Z1534 86)⟩,Z2877,Z3863⟩,⟨⟨(R u15 Z727 15),Z6058,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z2001 u40 40),Z7192,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u108 Z3105 108),(R (R Z4372 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5058,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1016,Z6319,Z1016,Z1016⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7602,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3359⟩,⟨⟨(R u38 Z262 38),(R (R Z5418 u26 26) u90 90),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1356,Z6664,Z1356,Z1356⟩,Z2671,Z3642⟩,⟨⟨Z512,(R Z5828 u112 112),Z512,Z512⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6901 u83 83),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2930 49),(R (R Z3994 u26 26) u90 90)⟩,⟨⟨(R u79 Z753 79),Z6110,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2108,Z7254,Z2108,Z2108⟩,(R u63 Z3128 63),(R (R Z4420 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5114 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1058 86),Z6402,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u113 Z2527 113),Z7688,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3454⟩,⟨⟨(R u79 Z340 79),(R Z5504 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u32 Z1412 32),Z6747,(R u32 Z1412 32),(R u32 Z1412 32)⟩,(R u118 (R u113 Z2731 113) 118),Z3739⟩,⟨⟨(R Z590 u44 44),Z5964,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1788,Z6970,Z1788,Z1788⟩,(R Z2991 u26 26),(R Z4100 u76 76)⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z6148,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z2156,(R Z7334 u83 83),Z2156,Z2156⟩,(R u118 (R u110 Z3217 110) 118),Z4769⟩⟩,⟨⟨⟨Z149,Z5221,Z149,Z149⟩,⟨(R Z1154 u31 31),Z6482,(R Z1154 u31 31),(R Z1154 u31 31)⟩,(R u49 Z2549 49),Z3506⟩,⟨⟨(R u104 Z392 104),(R (R Z5531 u26 26) u90 90),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1480,Z6790,Z1480,Z1480⟩,(R u63 Z2811 63),Z3797⟩,⟨⟨(R u79 Z660 79),Z6018,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1871,Z7074,Z1871,Z1871⟩,(R u127 Z3049 127),Z4224⟩,⟨⟨(R Z914 u90 90),Z6200,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u108 Z2217 108),Z7424,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u127 Z3254 127),(R (R Z4821 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4967 u26 26) u76 76) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z982,(R Z6272 u83 83),Z982,Z982⟩,⟨(R u110 Z2380 110),(R Z7528 u88 88),(R u110 Z2380 110),(R u110 Z2380 110)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u1 Z201 1),(R Z5275 u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1273,Z6572,Z1273,Z1273⟩,(R u113 Z2623 113),Z3613⟩,⟨⟨Z459,(R (R (R Z5583 u26 26) u90 90) u112 112),Z459,Z459⟩,⟨(R (R Z1549 u90 90) u96 96),Z6830,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,(R Z2884 u40 40),Z3875⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z6068,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u104 Z2009 104),(R Z7203 u88 88),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u108 Z3109 108),(R (R Z4389 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5070,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1021 u83 83) u88 88),(R Z6350 u88 88),(R (R Z1021 u83 83) u88 88),(R (R Z1021 u83 83) u88 88)⟩,⟨(R (R Z2477 u44 44) u46 46),Z7631,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,Z3392⟩,⟨⟨(R u86 Z287 86),(R (R Z5425 u26 26) u90 90),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1371,(R Z6715 u83 83),Z1371,Z1371⟩,Z2684,Z3661⟩,⟨⟨(R u79 Z550 79),(R Z5869 u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6907,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2946 113),Z4020⟩,⟨⟨Z758,Z6118,Z758,Z758⟩,⟨Z2122,Z7291,Z2122,Z2122⟩,(R u127 Z3154 127),(R Z4560 u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5168 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1110 86),Z6426,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u113 Z2531 113),Z7709,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3463⟩,⟨⟨Z353,(R (R Z5513 u26 26) u90 90),Z353,Z353⟩,⟨Z1429,Z6754,Z1429,Z1429⟩,(R u113 Z2739 113),Z3759⟩,⟨⟨(R u15 Z621 15),Z5972,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1810,Z6982,Z1810,Z1810⟩,Z3003,Z4122⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6168,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 Z2166 108),(R Z7354 u83 83),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u110 Z3222 110),(R Z4780 u112 112)⟩⟩,⟨⟨⟨Z159,(R (R Z5228 u26 26) u90 90),Z159,Z159⟩,⟨(R (R Z1180 u83 83) u88 88),Z6496,(R (R Z1180 u83 83) u88 88),(R (R Z1180 u83 83) u88 88)⟩,(R u113 Z2569 113),Z3524⟩,⟨⟨Z406,(R (R (R Z5546 u26 26) u90 90) u100 100),Z406,Z406⟩,⟨Z1492,(R Z6796 u88 88),Z1492,Z1492⟩,(R u63 Z2826 63),Z3826⟩,⟨⟨Z682,Z6030,Z682,Z682⟩,⟨(R u38 Z1879 38),(R Z7089 u88 88),(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R u127 Z3057 127),(R Z4240 u112 112)⟩,⟨⟨Z938,Z6212,Z938,Z938⟩,⟨(R u108 Z2225 108),Z7458,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u127 Z3259 127),(R (R Z4825 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z986,(R Z6292 u83 83),Z986,Z986⟩,⟨(R (R u110 (R Z2396 u102 102) 110) u112 112),(R Z7545 u88 88),(R (R u110 (R Z2396 u102 102) 110) u112 112),(R (R u110 (R Z2396 u102 102) 110) u112 112)⟩,Z3319⟩,⟨⟨(R u65 Z227 65),(R Z5294 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1282 u90 90),Z6600,(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2647,Z3618⟩,⟨⟨(R Z485 u26 26),Z5595,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u32 Z1617 32),Z6845,(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u118 Z2896 118),Z3881⟩,⟨⟨(R u79 Z745 79),Z6090,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112),(R Z7212 u88 88),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112)⟩,(R u108 Z3113 108),(R (R Z4404 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5099,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1038,(R Z6364 u88 88),Z1038,Z1038⟩,⟨(R u49 Z2510 49),Z7643,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3417⟩,⟨⟨(R u15 Z308 15),(R (R Z5429 u26 26) u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1392 u83 83),Z6721,(R Z1392 u83 83),(R Z1392 u83 83)⟩,(R Z2696 u100 100),Z3684⟩,⟨⟨(R u79 Z557 79),Z5907,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1736,(R Z6929 u83 83),Z1736,Z1736⟩,(R u113 Z2958 113),(R Z4056 u76 76)⟩,⟨⟨(R u15 Z762 15),Z6126,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2131,(R (R Z7310 u83 83) u88 88),Z2131,Z2131⟩,(R u127 Z3165 127),(R Z4636 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5210,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u118 (R u86 Z1120 86) 118),Z6450,(R u118 (R u86 Z1120 86) 118),(R u118 (R u86 Z1120 86) 118)⟩,⟨(R u113 Z2535 113),Z7738,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3489⟩,⟨⟨(R Z375 u40 40),(R (R Z5518 u26 26) u90 90),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6767 u83 83),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,(R u118 (R u86 Z2783 86) 118),Z3763⟩,⟨⟨(R u79 Z645 79),Z5984,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1815 u100 100),Z6998,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R Z3015 u90 90),Z4194⟩,⟨⟨Z864,(R Z6178 u88 88),Z864,Z864⟩,⟨(R u110 (R u108 Z2175 108) 110),(R Z7367 u83 83),(R u110 (R u108 Z2175 108) 110),(R u110 (R u108 Z2175 108) 110)⟩,(R u63 Z3241 63),Z4800⟩⟩,⟨⟨⟨Z164,(R (R Z5232 u26 26) u90 90),Z164,Z164⟩,⟨Z1192,Z6522,Z1192,Z1192⟩,(R u118 (R u113 Z2573 113) 118),Z3546⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5550 u26 26) u90 90) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1496,(R Z6805 u88 88),Z1496,Z1496⟩,(R u127 Z2841 127),Z3832⟩,⟨⟨(R Z695 u46 46),(R Z6038 u83 83),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R Z1918 u102 102),Z7134,(R Z1918 u102 102),(R Z1918 u102 102)⟩,Z3071,(R (R Z4316 u26 26) u90 90)⟩,⟨⟨Z970,(R Z6234 u83 83),Z970,Z970⟩,⟨(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R Z7500 u88 88),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112)⟩,(R u63 Z3265 63),(R (R Z4917 u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4933 u76 76) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z975,(R Z6248 u83 83),Z975,Z975⟩,⟨(R Z2319 u46 46),(R Z7509 u88 88),(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u63 Z3270 63)⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z5243 u112 112),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1235,Z6540,Z1235,Z1235⟩,Z2594,Z3561⟩,⟨⟨(R u65 Z440 65),(R (R Z5569 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u32 Z1504 32),Z6819,(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u127 Z2852 127),Z3854⟩,⟨⟨(R u110 Z715 110),Z6050,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u38 Z1931 38),(R Z7178 u83 83),(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z3099,(R Z4356 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4989 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1010,Z6310,Z1010,Z1010⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7587,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3335⟩,⟨⟨Z244,(R Z5308 u112 112),Z244,Z244⟩,⟨Z1341,Z6620,Z1341,Z1341⟩,Z2668,Z3637⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5770 u100 100) u112 112),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6884,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2920 49),(R Z3976 u76 76)⟩,⟨⟨(R u79 Z750 79),Z6104,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2099,Z7238,Z2099,Z2099⟩,Z3119,(R (R Z4414 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5111 u26 26) u90 90) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 Z1051 86),(R Z6390 u88 88),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u49 Z2524 49),Z7657,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3437⟩,⟨⟨(R u79 Z331 79),(R Z5470 u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u32 Z1401 32),Z6739,(R u32 Z1401 32),(R u32 Z1401 32)⟩,(R u49 Z2713 49),Z3716⟩,⟨⟨Z579,Z5956,Z579,Z579⟩,⟨Z1765,(R Z6956 u88 88),Z1765,Z1765⟩,(R Z2987 u26 26),(R (R Z4084 u76 76) u100 100)⟩,⟨⟨(R u15 Z767 15),Z6138,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2144,(R (R Z7319 u83 83) u88 88),Z2144,Z2144⟩,(R (R Z3201 u46 46) u54 54),(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R Z139 u83 83),(R Z5218 u112 112),(R Z139 u83 83),(R Z139 u83 83)⟩,⟨Z1130,Z6462,Z1130,Z1130⟩,⟨(R u49 Z2543 49),Z7773,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3498⟩,⟨⟨(R u104 Z383 104),(R (R (R Z5528 u26 26) u90 90) u112 112),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1464,(R Z6779 u88 88),Z1464,Z1464⟩,(R u118 (R Z2800 u102 102) 118),Z3774⟩,⟨⟨(R u79 Z657 79),Z6000,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z7062 u83 83),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,(R u63 Z3025 63),Z4206⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z6194,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2189,(R Z7396 u83 83),Z2189,Z2189⟩,(R u127 Z3251 127),(R (R Z4818 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4963 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z979,(R Z6260 u83 83),Z979,Z979⟩,⟨(R u110 Z2330 110),(R Z7521 u88 88),(R u110 Z2330 110),(R u110 Z2330 110)⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z5269 u100 100),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1257 u26 26),Z6560,(R Z1257 u26 26),(R Z1257 u26 26)⟩,(R u49 Z2610 49),Z3582⟩,⟨⟨(R u65 Z449 65),(R (R Z5579 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u86 Z1535 86),Z6826,(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R (R Z2880 u40 40) u54 54),Z3866⟩,⟨⟨(R u15 Z731 15),Z6062,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2002 u40 40),Z7194,(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3106,(R (R Z4374 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5059 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1017 u83 83) u88 88),Z6326,(R (R Z1017 u83 83) u88 88),(R (R Z1017 u83 83) u88 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7604,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3373⟩,⟨⟨(R Z268 u22 22),(R (R Z5419 u26 26) u90 90),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1364 u31 31),Z6670,(R Z1364 u31 31),(R Z1364 u31 31)⟩,Z2678,Z3652⟩,⟨⟨(R u15 Z518 15),(R Z5834 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6903 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2932 49),(R (R Z3996 u26 26) u90 90)⟩,⟨⟨(R u79 Z754 79),Z6112,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2110,Z7256,Z2110,Z2110⟩,(R u127 Z3151 127),(R Z4432 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5123 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1075,Z6406,Z1075,Z1075⟩,⟨(R u113 Z2528 113),Z7694,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3456⟩,⟨⟨(R u79 Z343 79),(R Z5505 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u32 Z1413 32),(R Z6748 u83 83),(R u32 Z1413 32),(R u32 Z1413 32)⟩,(R u118 (R u113 Z2732 113) 118),Z3741⟩,⟨⟨(R Z591 u44 44),(R Z5966 u83 83),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1789,Z6972,Z1789,Z1789⟩,Z2992,(R (R Z4108 u76 76) u112 112)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6158,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u110 (R u108 Z2163 108) 110),(R Z7340 u83 83),(R u110 (R u108 Z2163 108) 110),(R u110 (R u108 Z2163 108) 110)⟩,(R u118 Z3218 118),(R (R Z4770 u26 26) u90 90)⟩⟩,⟨⟨⟨Z152,(R (R Z5222 u26 26) u90 90),Z152,Z152⟩,⟨(R (R Z1176 u83 83) u88 88),Z6490,(R (R Z1176 u83 83) u88 88),(R (R Z1176 u83 83) u88 88)⟩,(R u49 Z2550 49),Z3517⟩,⟨⟨(R u104 Z394 104),(R (R (R Z5543 u26 26) u90 90) u100 100),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1483,(R Z6793 u88 88),Z1483,Z1483⟩,(R u63 Z2814 63),Z3799⟩,⟨⟨Z671,Z6020,Z671,Z671⟩,⟨(R u38 Z1873 38),(R Z7084 u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u127 Z3050 127),Z4228⟩,⟨⟨Z922,Z6202,Z922,Z922⟩,⟨(R u108 Z2219 108),Z7444,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u127 Z3256 127),(R (R (R Z4822 u26 26) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z4969 u26 26) u76 76) u90 90) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z983,(R Z6282 u83 83),Z983,Z983⟩,⟨(R u110 Z2381 110),(R Z7530 u88 88),(R u110 Z2381 110),(R u110 Z2381 110)⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R u1 Z207 1),(R Z5276 u100 100),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1274,Z6578,Z1274,Z1274⟩,(R u113 Z2632 113),Z3614⟩,⟨⟨Z472,(R (R Z5584 u26 26) u90 90),Z472,Z472⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6831,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R (R Z2885 u40 40) u54 54),Z3878⟩,⟨⟨(R u79 Z742 79),Z6070,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z2010 104),(R Z7204 u88 88),(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z3110,(R (R Z4392 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5088 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1022 u88 88),(R Z6354 u88 88),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R (R Z2478 u40 40) u46 46),Z7633,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,Z3395⟩,⟨⟨(R u86 Z290 86),(R (R Z5426 u26 26) u90 90),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1388 u83 83),(R Z6717 u88 88),(R Z1388 u83 83),(R Z1388 u83 83)⟩,Z2688,Z3672⟩,⟨⟨(R u79 Z551 79),Z5879,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1712,Z6914,Z1712,Z1712⟩,(R u113 Z2947 113),Z4028⟩,⟨⟨(R u15 Z759 15),Z6120,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2125,(R Z7299 u83 83),Z2125,Z2125⟩,(R u127 Z3162 127),(R Z4568 u100 100)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5183 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u118 (R u86 Z1111 86) 118),Z6438,(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨(R u113 Z2532 113),Z7711,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3465⟩,⟨⟨Z359,(R (R Z5514 u26 26) u90 90),Z359,Z359⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6755,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,(R u113 Z2743 113),Z3760⟩,⟨⟨(R u15 Z622 15),(R Z5974 u88 88),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1812 u100 100),Z6989,(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z3005,Z4124⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z6170 u83 83),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u110 Z2168 110),(R Z7356 u83 83),(R u110 Z2168 110),(R u110 Z2168 110)⟩,(R u118 (R u110 Z3223 110) 118),Z4781⟩⟩,⟨⟨⟨Z160,(R (R Z5229 u26 26) u90 90),Z160,Z160⟩,⟨(R u32 Z1187 32),Z6502,(R u32 Z1187 32),(R u32 Z1187 32)⟩,(R u113 Z2570 113),Z3536⟩,⟨⟨(R u1 Z408 1),(R (R (R (R Z5547 u26 26) u90 90) u100 100) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1493,(R Z6797 u88 88),Z1493,Z1493⟩,(R u127 Z2834 127),Z3829⟩,⟨⟨Z683,Z6032,Z683,Z683⟩,⟨(R u38 Z1880 38),(R Z7092 u88 88),(R u38 Z1880 38),(R u38 Z1880 38)⟩,(R u127 Z3061 127),Z4242⟩,⟨⟨Z939,Z6222,Z939,Z939⟩,⟨Z2241,Z7465,Z2241,Z2241⟩,(R u127 Z3260 127),Z4835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4976 u26 26) u76 76) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z987,(R Z6294 u88 88),Z987,Z987⟩,⟨(R (R u110 (R Z2398 u102 102) 110) u112 112),(R Z7554 u88 88),(R (R u110 (R Z2398 u102 102) 110) u112 112),(R (R u110 (R Z2398 u102 102) 110) u112 112)⟩,Z3320⟩,⟨⟨(R u65 Z232 65),Z5295,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1283 u90 90),Z6606,(R Z1283 u90 90),(R Z1283 u90 90)⟩,Z2664,Z3619⟩,⟨⟨Z492,(R (R Z5613 u100 100) u112 112),Z492,Z492⟩,⟨(R u32 (R Z1629 u31 31) 32),Z6847,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,(R u118 (R u104 Z2897 104) 118),Z3882⟩,⟨⟨(R u79 Z746 79),Z6092,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112),Z7226,(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112)⟩,(R u108 Z3114 108),(R (R (R Z4406 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5102 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1044 u22 22),(R Z6366 u88 88),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u49 Z2511 49),Z7646,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3418⟩,⟨⟨(R u15 Z309 15),(R (R Z5430 u26 26) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1393 u83 83),Z6722,(R Z1393 u83 83),(R Z1393 u83 83)⟩,(R Z2697 u100 100),Z3686⟩,⟨⟨(R Z562 u76 76),Z5915,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6938,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,Z2961,(R Z4064 u76 76)⟩,⟨⟨(R u15 Z763 15),Z6128,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2133,(R (R Z7311 u83 83) u88 88),Z2133,Z2133⟩,(R u127 Z3166 127),Z4676⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5212 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u118 (R u86 Z1121 86) 118),Z6454,(R u118 (R u86 Z1121 86) 118),(R u118 (R u86 Z1121 86) 118)⟩,⟨(R u113 Z2536 113),Z7740,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3491⟩,⟨⟨(R Z377 u40 40),(R (R Z5519 u26 26) u90 90),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z6768 u83 83),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,(R u118 (R u86 Z2788 86) 118),Z3764⟩,⟨⟨(R u79 Z646 79),Z5986,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1821,Z7006,Z1821,Z1821⟩,(R Z3016 u90 90),Z4196⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z6182,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u108 Z2177 108),(R Z7374 u83 83),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u63 (R Z3247 u31 31) 63),Z4810⟩⟩,⟨⟨⟨Z165,(R (R Z5233 u26 26) u90 90),Z165,Z165⟩,⟨(R u32 Z1199 32),Z6530,(R u32 Z1199 32),(R u32 Z1199 32)⟩,(R u118 (R u113 Z2574 113) 118),Z3547⟩,⟨⟨(R u1 Z424 1),(R (R Z5561 u26 26) u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1497,Z6809,Z1497,Z1497⟩,(R u127 Z2846 127),Z3842⟩,⟨⟨(R u110 Z704 110),(R Z6040 u83 83),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R Z1919 u102 102),Z7142,(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3082,Z4320⟩,⟨⟨Z971,(R (R Z6238 u83 83) u88 88),Z971,Z971⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),(R Z7501 u88 88),(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,(R u63 Z3266 63),(R Z4922 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4934 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z976,(R Z6250 u83 83),Z976,Z976⟩,⟨(R u110 Z2326 110),(R Z7512 u88 88),(R u110 Z2326 110),(R u110 Z2326 110)⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R Z190 u100 100),Z5244,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1247,Z6546,Z1247,Z1247⟩,(R u49 Z2595 49),Z3575⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5573 u26 26) u90 90) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1510,Z6820,Z1510,Z1510⟩,Z2855,Z3860⟩,⟨⟨(R u110 Z716 110),Z6054,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R (R (R (R u38 Z1945 38) u40 40) u46 46) u54 54),(R Z7180 u83 83),(R (R (R (R u38 Z1945 38) u40 40) u46 46) u54 54),(R (R (R (R u38 Z1945 38) u40 40) u46 46) u54 54)⟩,(R u108 Z3100 108),Z4360⟩⟩,⟨⟨⟨Z35,(R (R (R Z5017 u76 76) u100 100) u112 112),Z35,Z35⟩,⟨Z1011,Z6312,Z1011,Z1011⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7591,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3352⟩,⟨⟨Z247,(R Z5309 u112 112),Z247,Z247⟩,⟨Z1343,Z6626,Z1343,Z1343⟩,Z2669,Z3639⟩,⟨⟨(R Z510 u90 90),(R (R Z5783 u100 100) u112 112),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6887 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2921 49),Z3984⟩,⟨⟨(R u79 Z751 79),(R Z6106 u83 83),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2104,Z7240,Z2104,Z2104⟩,Z3124,(R (R Z4416 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5112 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1052 86),(R Z6398 u88 88),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u113 Z2525 113),Z7659,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3439⟩,⟨⟨(R u79 Z334 79),Z5491,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1404,Z6742,Z1404,Z1404⟩,(R u49 Z2719 49),Z3719⟩,⟨⟨(R Z588 u44 44),Z5958,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1770,(R Z6958 u88 88),Z1770,Z1770⟩,(R Z2989 u26 26),(R Z4092 u76 76)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z6140,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z2145,(R Z7331 u83 83),Z2145,Z2145⟩,(R u118 (R u110 Z3211 110) 118),(R (R Z4747 u76 76) u112 112)⟩⟩,⟨⟨⟨Z141,Z5219,Z141,Z141⟩,⟨Z1136,Z6470,Z1136,Z1136⟩,(R u49 Z2544 49),Z3500⟩,⟨⟨(R u104 Z386 104),(R (R Z5529 u26 26) u90 90),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1468 u31 31),Z6783,(R Z1468 u31 31),(R Z1468 u31 31)⟩,Z2806,Z3793⟩,⟨⟨(R u79 Z658 79),Z6006,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z7065 u83 83),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,(R u63 Z3037 63),Z4208⟩,⟨⟨(R u86 Z902 86),Z6196,(R u86 Z902 86),(R u86 Z902 86)⟩,⟨(R Z2212 u44 44),(R Z7401 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3252 127),(R (R Z4819 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4965 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,(R Z6264 u83 83),Z980,Z980⟩,⟨(R u110 Z2331 110),(R Z7522 u88 88),(R u110 Z2331 110),(R u110 Z2331 110)⟩,(R u127 Z3291 127)⟩,⟨⟨Z194,(R (R Z5273 u100 100) u112 112),Z194,Z194⟩,⟨(R Z1259 u26 26),Z6566,(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u113 Z2621 113),Z3589⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5581 u26 26) u90 90) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1536,Z6828,Z1536,Z1536⟩,(R (R Z2882 u40 40) u54 54),Z3868⟩,⟨⟨(R u15 Z732 15),Z6064,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z2004 104),Z7196,(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u108 Z3107 108),(R (R Z4376 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5060,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1018 u83 83) u88 88),Z6338,(R (R Z1018 u83 83) u88 88),(R (R Z1018 u83 83) u88 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7606,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3375⟩,⟨⟨(R u86 Z276 86),(R (R (R Z5421 u26 26) u90 90) u100 100),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1366 u31 31),Z6706,(R Z1366 u31 31),(R Z1366 u31 31)⟩,Z2680,Z3654⟩,⟨⟨(R u15 Z519 15),(R Z5849 u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6905,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2940 113),Z4000⟩,⟨⟨(R u79 Z755 79),(R Z6114 u88 88),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2112,Z7262,Z2112,Z2112⟩,(R u127 Z3152 127),(R Z4456 u112 112)⟩⟩,⟨⟨⟨Z88,Z5124,Z88,Z88⟩,⟨(R u86 Z1108 86),Z6410,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u113 Z2529 113),Z7696,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3458⟩,⟨⟨(R u79 Z344 79),(R (R Z5509 u26 26) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1414,(R Z6750 u88 88),Z1414,Z1414⟩,(R u118 (R u113 Z2733 113) 118),Z3756⟩,⟨⟨Z618,(R Z5968 u83 83),Z618,Z618⟩,⟨Z1808,Z6979,Z1808,Z1808⟩,Z2994,(R Z4112 u76 76)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6160,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 Z2164 108),(R Z7350 u83 83),(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u118 (R u110 Z3220 110) 118),Z4771⟩⟩,⟨⟨⟨Z155,(R (R (R Z5225 u26 26) u90 90) u100 100),Z155,Z155⟩,⟨(R (R Z1177 u83 83) u88 88),Z6492,(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,(R u49 Z2551 49),Z3519⟩,⟨⟨(R u104 Z397 104),(R (R (R Z5544 u26 26) u90 90) u100 100),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1490,(R Z6794 u88 88),Z1490,Z1490⟩,(R u63 Z2815 63),Z3800⟩,⟨⟨Z676,Z6026,Z676,Z676⟩,⟨(R u38 Z1874 38),(R Z7085 u88 88),(R u38 Z1874 38),(R u38 Z1874 38)⟩,(R u127 Z3051 127),Z4232⟩,⟨⟨Z934,Z6204,Z934,Z934⟩,⟨(R u108 Z2223 108),Z7445,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u127 Z3257 127),(R (R Z4823 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4972 u26 26) u76 76) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z984,(R Z6284 u83 83),Z984,Z984⟩,⟨(R u110 Z2393 110),(R Z7536 u88 88),(R u110 Z2393 110),(R u110 Z2393 110)⟩,Z3317⟩,⟨⟨(R u1 Z213 1),Z5285,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1277,Z6580,Z1277,Z1277⟩,(R u113 Z2634 113),Z3615⟩,⟨⟨(R Z483 u26 26),(R (R Z5585 u26 26) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6836,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u118 Z2886 118),Z3879⟩,⟨⟨(R u79 Z743 79),Z6078,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2029,(R Z7205 u88 88),Z2029,Z2029⟩,(R u108 Z3111 108),(R (R Z4400 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5090,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,(R Z6358 u88 88),Z1023,Z1023⟩,⟨(R (R Z2479 u40 40) u44 44),Z7634,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3397⟩,⟨⟨(R Z295 u102 102),(R (R (R Z5427 u26 26) u90 90) u112 112),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1389 u83 83),Z6719,(R Z1389 u83 83),(R Z1389 u83 83)⟩,Z2691,Z3680⟩,⟨⟨(R u79 Z555 79),Z5883,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u38 Z1723 38),(R (R Z6918 u83 83) u88 88),(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u113 Z2953 113),(R Z4036 u112 112)⟩,⟨⟨(R u15 Z760 15),Z6122,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2128,(R (R Z7308 u83 83) u88 88),Z2128,Z2128⟩,(R u127 Z3163 127),(R (R Z4576 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5208 u26 26) u90 90),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u118 (R u86 Z1112 86) 118),Z6440,(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨(R u113 Z2533 113),Z7733,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3467⟩,⟨⟨Z365,(R (R Z5516 u26 26) u90 90),Z365,Z365⟩,⟨(R (R Z1442 u90 90) u96 96),Z6761,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,(R u113 Z2744 113),Z3761⟩,⟨⟨(R u15 Z631 15),(R Z5976 u88 88),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1813 u100 100),Z6991,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R Z3013 u90 90),(R (R Z4134 u26 26) u90 90)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6172 u83 83),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u110 (R u108 Z2173 108) 110),(R Z7359 u83 83),(R u110 (R u108 Z2173 108) 110),(R u110 (R u108 Z2173 108) 110)⟩,(R u63 Z3234 63),Z4782⟩⟩,⟨⟨⟨Z161,(R (R Z5230 u26 26) u90 90),Z161,Z161⟩,⟨(R u32 Z1190 32),Z6504,(R u32 Z1190 32),(R u32 Z1190 32)⟩,(R u113 Z2571 113),Z3539⟩,⟨⟨(R u1 Z411 1),(R (R (R Z5548 u26 26) u90 90) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1494,(R Z6798 u88 88),Z1494,Z1494⟩,(R u127 Z2837 127),Z3830⟩,⟨⟨Z688,Z6034,Z688,Z688⟩,⟨Z1891,(R Z7094 u88 88),Z1891,Z1891⟩,(R u127 Z3062 127),Z4244⟩,⟨⟨Z940,Z6230,Z940,Z940⟩,⟨(R u108 Z2271 108),Z7467,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u127 Z3261 127),(R Z4900 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4977 u26 26) u76 76) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z988,Z6298,Z988,Z988⟩,⟨(R (R u110 (R Z2400 u102 102) 110) u112 112),(R Z7556 u88 88),(R (R u110 (R Z2400 u102 102) 110) u112 112),(R (R u110 (R Z2400 u102 102) 110) u112 112)⟩,Z3325⟩,⟨⟨(R u65 Z237 65),Z5297,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1285 u90 90),Z6608,(R Z1285 u90 90),(R Z1285 u90 90)⟩,Z2665,Z3620⟩,⟨⟨Z503,(R Z5615 u100 100),Z503,Z503⟩,⟨(R u32 (R Z1630 u31 31) 32),Z6848,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,(R u118 (R u104 Z2899 104) 118),Z3885⟩,⟨⟨(R u79 Z747 79),Z6098,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z7228,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,Z3115,(R (R (R Z4408 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5103 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1045 u22 22),(R Z6370 u88 88),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u49 Z2514 49),Z7649,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3420⟩,⟨⟨(R u15 Z314 15),Z5431,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1394,Z6728,Z1394,Z1394⟩,(R Z2698 u100 100),Z3688⟩,⟨⟨Z567,Z5943,Z567,Z567⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6947 u88 88),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,Z2966,(R (R (R Z4066 u26 26) u76 76) u90 90)⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z6130,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z2134,(R (R Z7312 u83 83) u88 88),Z2134,Z2134⟩,Z3175,(R Z4680 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5214,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u118 (R u86 Z1122 86) 118),Z6456,(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨(R u113 Z2537 113),Z7745,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3493⟩,⟨⟨(R Z378 u40 40),(R (R Z5520 u26 26) u90 90),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z6769 u83 83),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,(R u118 (R u86 Z2792 86) 118),Z3765⟩,⟨⟨(R u79 Z647 79),Z5990,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1822,Z7043,Z1822,Z1822⟩,(R Z3017 u90 90),(R (R Z4198 u26 26) u90 90)⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z6184,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u108 Z2178 108),(R Z7376 u83 83),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u127 Z3248 127),(R (R Z4813 u26 26) u90 90)⟩⟩,⟨⟨⟨Z173,(R (R Z5234 u26 26) u90 90),Z173,Z173⟩,⟨(R u32 Z1200 32),Z6534,(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u113 Z2575 113),Z3553⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5562 u26 26) u90 90) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1499,Z6815,Z1499,Z1499⟩,(R u127 Z2847 127),Z3847⟩,⟨⟨(R u110 Z707 110),Z6042,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R Z1920 u102 102),Z7149,(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z3086,(R Z4332 u100 100)⟩,⟨⟨Z972,(R Z6242 u83 83),Z972,Z972⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R Z7502 u88 88),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112)⟩,(R u63 Z3267 63),(R (R (R Z4923 u26 26) u76 76) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20596 ok20596)
