import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s35144 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342709) (lf 909804096717406220) (lf 57349)) (node (lf 1368227) (lf 702645107706527768) (lf 107764756840516) (lf 1368227)) (node (lf 6241738821) (lf 9150512912042392404040) (lf 6241738821) (lf 6241738821)) (node (lf 16443662515) (lf 129755191410796) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476770955) (lf 1008913529384468508) (lf 8707745989688981749780) (lf 11476770955)) (node (lf 11745419407) (lf 8855419023669752184856) (lf 11745419407) (lf 11745419407)) (node (lf 16443285653) (lf 122607894986760) (lf 16443285653) (lf 16443285653)) (node (lf 16980599003) (lf 129755190755416) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182728842672787832836) (lf 123156241842240) (lf 90166128214052) (lf 10182728842672787832836)) (node (lf 35737953558581) (lf 138546787024940) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843297) (lf 1004393986301149204) (lf 1843297) (lf 1843297)) (node (lf 17249050873) (lf 882798990016725000) (lf 17249050873) (lf 17249050873))) (node (node (lf 10478164982626875817996) (lf 7379400270195359711248) (lf 1062942977796407338) (lf 10478164982626875817996)) (node (lf 13490495621) (lf 1135020364117164084) (lf 13490495621) (lf 13490495621)) (node (lf 13282196226605860028488) (lf 122606687322150) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3391803) (lf 6125057699778824273932) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335435) (lf 3383707) (lf 6789140490831622602772) (lf 1335435)) (node (lf 10846928735012479320070) (lf 1134990677302935576) (lf 129754989428840) (lf 10846928735012479320070)) (node (lf 1695823) (lf 8265105228598277226574) (lf 1695823) (lf 1695823)) (node (lf 16712114419) (lf 107759119622212) (lf 16712114419) (lf 16712114419))) (node (node (lf 702640716170477700) (lf 119857706909740) (lf 6567788577942053109796) (lf 702640716170477700)) (node (lf 63225878470707) (lf 1116978477548273692) (lf 63225878470707) (lf 63225878470707)) (node (lf 1108007568553951430) (lf 12818546696) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105067245805) (lf 134153237332072) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3691175955) (lf 1008916280780783688) (lf 9002812839971183280166) (lf 3691175955)) (node (lf 136351858475160) (lf 963883575726948396) (lf 136351858475160) (lf 136351858475160)) (node (lf 1990885) (lf 1062930883168428052) (lf 1990885) (lf 1990885)) (node (lf 3260681) (lf 891813885987192840) (lf 3260681) (lf 3260681))) (node (node (lf 270363) (lf 8264925050528321617936) (lf 1098981675117740082) (lf 270363)) (node (lf 127007486173319) (lf 1008906378532094006) (lf 127007486173319) (lf 127007486173319)) (node (lf 1941613) (lf 1062972119015325738) (lf 1941613) (lf 1941613)) (node (lf 3342661) (lf 846767998806310924) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000375941) (lf 1008885487810928656) (lf 6567806583544469602324) (lf 10000375941)) (node (lf 32438747488267) (lf 7600878297068635340824) (lf 1062957271447568452) (lf 32438747488267)) (node (lf 7583948873) (lf 9298140915524447191126) (lf 7583948873) (lf 7583948873)) (node (lf 16577880247) (lf 1062958376529264710) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745222795) (lf 117658683621428) (lf 7231925407792333471780) (lf 11745222795)) (node (lf 64325255864371) (lf 8855337961075482624028) (lf 64325255864371) (lf 64325255864371)) (node (lf 12691792317210438467608) (lf 860278797688422412) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1007735) (lf 1062926485121237000) (lf 1007735) (lf 1007735))) (node (node (lf 48932092846089) (lf 1080981569252753494) (lf 1098969576328855590) (lf 48932092846089)) (node (lf 9224227824150620029082) (lf 7600959373956556062766) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047258181) (lf 1004411579561197604) (lf 7047258181) (lf 7047258181)) (node (lf 3408159) (lf 107758314094600) (lf 3408159) (lf 3408159))) (node (node (lf 1564827) (lf 9150422809263519252496) (lf 9003074055346641010738) (lf 1564827)) (node (lf 5973286981) (lf 8855337977568157040698) (lf 5973286981) (lf 5973286981)) (node (lf 138554573168868) (lf 1062947375842844722) (lf 138554573168868) (lf 138554573168868)) (node (lf 3211609) (lf 846774595876175884) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13355901063) (lf 963877532842246168) (lf 7231952420594004721684) (lf 13355901063)) (node (lf 59926403964941) (lf 7896107267041817853976) (lf 1098993765584666706) (lf 59926403964941)) (node (lf 1728595) (lf 107764958093380) (lf 1728595) (lf 1728595)) (node (lf 140754200477940) (lf 1099000918181838922) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 5570453523) (lf 1116999922186387510) (lf 103365099585572) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 9298167905236374257692) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241869853) (lf 105012756414476) (lf 6241869853) (lf 6241869853)) (node (lf 2023663) (lf 801730896981164040) (lf 2023663) (lf 2023663))) (node (node (lf 3959644179) (lf 1135039058432458864) (lf 103365502238762) (lf 3959644179)) (node (lf 1441187619047669792) (lf 900822184887795764) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7047274567) (lf 1098983323445657636) (lf 7047274567) (lf 7047274567)) (node (lf 3391789) (lf 134148203970568) (lf 3391789) (lf 3391789))) (node (node (lf 4362346513) (lf 9150512881256066826256) (lf 891813887195267128) (lf 4362346513)) (node (lf 1663051) (lf 1117005965339246656) (lf 1663051) (lf 1663051)) (node (lf 62129856946281) (lf 1062950674377728056) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342691) (lf 909830488217698316) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 548871) (lf 3449251) (lf 76972793987084) (lf 548871)) (node (lf 29140078338053) (lf 8043483061248158040088) (lf 108864268468294) (lf 29140078338053)) (node (lf 6241738765) (lf 9150548940839411433544) (lf 6241738765) (lf 6241738765)) (node (lf 16846315699) (lf 891820491177246788) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476885643) (lf 1135014318951071772) (lf 9002920916466635718676) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 9150593950447406153752) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134154513055892) (lf 107758515421192) (lf 134154513055892) (lf 134154513055892)) (node (lf 16846250203) (lf 134148203995224) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182836931263069331460) (lf 131954482479168) (lf 90166933553188) (lf 10182836931263069331460)) (node (lf 66524816023607) (lf 1080963973643681836) (lf 66524816023607) (lf 66524816023607)) (node (lf 17181712606) (lf 882786897200971796) (lf 17181712606) (lf 17181712606)) (node (lf 17249018081) (lf 93464662720520) (lf 17249018081) (lf 17249018081))) (node (node (lf 103914386186389) (lf 9297861653864642740240) (lf 7305739413381651562546) (lf 103914386186389)) (node (lf 47834057990151) (lf 1008926169741606964) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742763) (lf 1062972118746890278) (lf 7315742763) (lf 7315742763)) (node (lf 3350935) (lf 846766899294666764) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 109964249595939) (lf 738671709728833556) (lf 7158066364012550996100)) (node (lf 12282355879) (lf 9150368770466037219352) (lf 891820485338775620) (lf 12282355879)) (node (lf 113813078204559) (lf 8265123242996786741326) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712114405) (lf 1098986069003329604) (lf 16712114405) (lf 16712114405))) (node (node (lf 85771370446980) (lf 136350381572140) (lf 9002758795676143108132) (lf 85771370446980)) (node (lf 92487031301390908245950482) (lf 981870486713958428) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798001593970114710) (lf 6980100104) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224719037) (lf 1099008066416705644) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12282175639) (lf 1080973874818842696) (lf 8707691956389057855526) (lf 12282175639)) (node (lf 11585104751532957909018) (lf 1080981565829988396) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1990887) (lf 860278799299035172) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 1062950674377408520) (lf 3178773) (lf 3178773))) (node (node (lf 221207) (lf 900799095143563280) (lf 9002902918560800620594) (lf 221207)) (node (lf 8486466154191170060422) (lf 8265042165009354391606) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727060930605) (lf 105015978377266) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490127) (lf 9002758782482003574796) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13221666949) (lf 1134996725959720976) (lf 765693306687799316) (lf 13221666949)) (node (lf 90068884532266470469812234) (lf 9150404799263056248856) (lf 945864779305205830) (lf 90068884532266470469812234)) (node (lf 7583948817) (lf 9150666042126304673878) (lf 7583948817) (lf 7583948817)) (node (lf 9150697582724241866934) (lf 1004418179181199434) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892968591) (lf 123158389325876) (lf 801730900605157412) (lf 13892968591)) (node (lf 31339638464533) (lf 8043708243428550230044) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825608357357961242) (lf 860288693293219852) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974943) (lf 765693303332175880) (lf 974943) (lf 974943))) (node (node (lf 101715631349909) (lf 1008926174237950042) (lf 6789203553321033809962) (lf 101715631349909)) (node (lf 12685099164) (lf 9298059828740921819182) (lf 12685099164) (lf 12685099164)) (node (lf 7315693605) (lf 945860936114782244) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 108857557303304) (lf 3227941) (lf 3227941))) (node (node (lf 1826967) (lf 1116971880478670864) (lf 103366441762872) (lf 1826967)) (node (lf 48933166948361) (lf 9150666026733141884986) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449960527) (lf 882810542673657912) (lf 7449960527) (lf 7449960527)) (node (lf 3342681) (lf 801717706465624076) (lf 3342681) (lf 3342681)))) (node (node (node (lf 79791760533807327459983364) (lf 1116982327987077144) (lf 828743702276407316) (lf 79791760533807327459983364)) (node (lf 1351139264859291660) (lf 9150485864056349065240) (lf 129749620686936) (lf 1351139264859291660)) (node (lf 12470512451469747699730) (lf 105012755791880) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 140754200477880) (lf 122609640112210) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14161191059) (lf 963877535123947578) (lf 1098981674178215972) (lf 14161191059)) (node (lf 101717107957911) (lf 819750793317302316) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057693) (lf 76972190040076) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958079) (lf 891802890870751240) (lf 1958079) (lf 1958079))) (node (node (lf 12550643867) (lf 684626311687372816) (lf 1098981674580869162) (lf 12550643867)) (node (lf 1597507) (lf 131948912050228) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 1004400584578973734) (lf 16040911015) (lf 16040911015)) (node (lf 3162419) (lf 6051198665889813790732) (lf 3162419) (lf 3162419))) (node (node (lf 10805813393) (lf 9150548910053085855760) (lf 8707773031077955321912) (lf 10805813393)) (node (lf 120410416439435) (lf 1117010363385823296) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194349) (lf 107764756766788) (lf 16175194349) (lf 16175194349)) (node (lf 3309929) (lf 103363489103884) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1062926485121892364) (lf 1204357)) (node (lf 10773348923200854310916) (lf 819738698689380376) (lf 115461338103890) (lf 10773348923200854310916)) (node (lf 565261) (lf 9150566955237920948296) (lf 565261) (lf 565261)) (node (lf 68727597867123) (lf 909834883244310596) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1155085) (lf 100066497314860) (lf 1062930883168370708) (lf 1155085)) (node (lf 1974417) (lf 9298275989428408090648) (lf 1974417) (lf 1974417)) (node (lf 47834326425623) (lf 122608834625544) (lf 47834326425623) (lf 47834326425623)) (node (lf 2072701) (lf 129749620613212) (lf 2072701) (lf 2072701))) (node (node (lf 86321931657349) (lf 927851485340483656) (lf 1098968476817358884) (lf 86321931657349)) (node (lf 66524279119897) (lf 131948912050220) (lf 66524279119897) (lf 66524279119897)) (node (lf 942181) (lf 1004413777510744084) (lf 942181) (lf 942181)) (node (lf 3187075) (lf 103366038798344) (lf 3187075) (lf 3187075))) (node (node (lf 103914654638221) (lf 900799095143497744) (lf 828760194950823986) (lf 103914654638221)) (node (lf 118211393167559) (lf 1117015860944044084) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906726091) (lf 882798991828877354) (lf 15906726091) (lf 15906726091)) (node (lf 3473729) (lf 738667310608580620) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483101701) (lf 89619861766160) (lf 6567788569145960087572) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 927825091356950552) (lf 8707773037675025088580) (lf 8486322024707295297670)) (node (lf 1071978770998050958) (lf 8855446074954330406990) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121147479) (lf 945864779774967878) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301739535) (lf 900827139535339566) (lf 7231889378995314442276) (lf 5301739535)) (node (lf 133603213598867) (lf 1134992876326256668) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526426882121) (lf 134148203995144) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445872513900345131196) (lf 801717702841434120) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12282159239) (lf 1135017070347386952) (lf 103365233836070) (lf 12282159239)) (node (lf 138001394393267) (lf 1080987063388209196) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925315) (lf 860285396368900132) (lf 1925315) (lf 1925315)) (node (lf 3326229) (lf 111063291478024) (lf 3326229) (lf 3326229))) (node (node (lf 86441664369572614215221262) (lf 1080943082922737680) (lf 97863514914866) (lf 86441664369572614215221262)) (node (lf 57729259987013) (lf 8265105215404137693238) (lf 57729259987013) (lf 57729259987013)) (node (lf 110016824881924623630630956) (lf 1004411580500721714) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3277139) (lf 7231889365801174908940) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1006706695) (lf 107212584681496) (lf 6789203541226405904404) (lf 1006706695)) (node (lf 129205167022219) (lf 900803493190172696) (lf 1062958370959196230) (lf 129205167022219)) (node (lf 925793) (lf 9298167939321234718810) (lf 925793) (lf 925793)) (node (lf 66528306077753) (lf 111057050501194) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1140957193) (lf 138549404860468) (lf 7231952429390097743908) (lf 1140957193)) (node (lf 11363716797751741530148) (lf 8265105201110486532124) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 999919527894007962) (lf 882782499154460684) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2105591) (lf 882786895388639240) (lf 2105591) (lf 2105591))) (node (node (lf 101165338640532) (lf 1135026963804553306) (lf 846777896424374314) (lf 101165338640532)) (node (lf 16912982172) (lf 9150593962542034059310) (lf 16912982172) (lf 16912982172)) (node (lf 16443613413) (lf 122606553071652) (lf 16443613413) (lf 16443613413)) (node (lf 3162407) (lf 1098989367538040840) (lf 3162407) (lf 3162407))) (node (node (lf 1318945) (lf 8265042144118633463824) (lf 1098981675520393272) (lf 1318945)) (node (lf 7047028745) (lf 1008916274136809536) (lf 7047028745) (lf 7047028745)) (node (lf 16175194319) (lf 105015709204536) (lf 16175194319) (lf 16175194319)) (node (lf 3318163) (lf 7453313345080875483148) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205143287027277828) (lf 819744752848519196) (lf 909830488754569236) (lf 9740205143287027277828)) (node (lf 61026049810471) (lf 8265069170114444247064) (lf 134148204068956) (lf 61026049810471)) (node (lf 14430134419) (lf 105014366601224) (lf 14430134419) (lf 14430134419)) (node (lf 8389615723) (lf 1062972121699680338) (lf 8389615723) (lf 8389615723))) (node (node (lf 14161240211) (lf 1116994973108994106) (lf 8707745998485074772004) (lf 14161240211)) (node (lf 135801968418983) (lf 102258474123308) (lf 135801968418983) (lf 135801968418983)) (node (lf 794719) (lf 1062954524816015372) (lf 794719) (lf 794719)) (node (lf 8658067569) (lf 1062939679260966920) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550627467) (lf 7600743184681767469072) (lf 891806191687614506) (lf 12550627467)) (node (lf 680003) (lf 981894675969933364) (lf 680003) (lf 680003)) (node (lf 1108016365720617126) (lf 122608164323366) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391797) (lf 6789068428839538032652) (lf 3391797) (lf 3391797))) (node (node (lf 15100813457) (lf 9150566924451595370512) (lf 1062950674377703480) (lf 15100813457)) (node (lf 981897982089117834) (lf 1135026961187029056) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852679251) (lf 122609640898642) (lf 7852679251) (lf 7852679251)) (node (lf 3457393) (lf 7453367388276404027404) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 9003074034455920082956) (lf 1204359)) (node (lf 125355399856260) (lf 981868287690637336) (lf 134153036005464) (lf 125355399856260)) (node (lf 7315628101) (lf 9298167929425630068808) (lf 7315628101) (lf 7315628101)) (node (lf 13724918087124272316468) (lf 122608700555332) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 3020038157) (lf 10939269164) (lf 1062930883168501780) (lf 3020038157)) (node (lf 30240126951443) (lf 927827290380140572) (lf 30240126951443) (lf 30240126951443)) (node (lf 135804116164807) (lf 122609640030216) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025499227619420) (lf 134155384815708) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 702645114753925252) (lf 981894683016511560) (lf 846774597621006374) (lf 702645114753925252)) (node (lf 12416639129) (lf 1008916274136809516) (lf 12416639129) (lf 12416639129)) (node (lf 843811) (lf 122605479362580) (lf 843811) (lf 843811)) (node (lf 3293443) (lf 1062947375842476040) (lf 3293443) (lf 3293443))) (node (node (lf 846764701413228692) (lf 1116971880478507024) (lf 103366039109682) (lf 846764701413228692)) (node (lf 118210990497927) (lf 1135043453861691444) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846250187) (lf 122606955724842) (lf 16846250187) (lf 16846250187)) (node (lf 3178821) (lf 9002749775282748817420) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630618117) (lf 900799095143686160) (lf 747678908178284564) (lf 4630618117)) (node (lf 1515685) (lf 1116976278525083672) (lf 1062957271447437380) (lf 1515685)) (node (lf 794703) (lf 9298239990318203011150) (lf 794703) (lf 794703)) (node (lf 16712130791) (lf 122608834773062) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956875) (lf 1080959579020197934) (lf 765702103586127908) (lf 9731956875)) (node (lf 1089973376418857106) (lf 1080949679992602652) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53332287234073) (lf 1004384090159480844) (lf 53332287234073) (lf 53332287234073)) (node (lf 1153060609204256956) (lf 891789696731021320) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1253401) (lf 1080977171206242382) (lf 9002893904764476096550) (lf 1253401)) (node (lf 138001260109995) (lf 1135039055815114796) (lf 138001260109995) (lf 138001260109995)) (node (lf 8929278100447367282850) (lf 882810541331480612) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 129754989428744) (lf 3391773) (lf 3391773))) (node (node (lf 1564833) (lf 7379517363785671557136) (lf 1062947375842820146) (lf 1564833)) (node (lf 4899528713) (lf 9150593966940080570422) (lf 4899528713) (lf 4899528713)) (node (lf 1135039063399416036) (lf 105015306584114) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3424599) (lf 765688909446594572) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4765048839) (lf 878304192119652376) (lf 801722104512135188) (lf 4765048839)) (node (lf 1053944578863022218) (lf 1080947480969347096) (lf 1098989367538155594) (lf 1053944578863022218)) (node (lf 6510157841) (lf 9298240000213807661152) (lf 6510157841) (lf 6510157841)) (node (lf 113643749955258445950812216) (lf 1062960575552520266) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 87970662170764) (lf 900827140072210486) (lf 828752498369429540) (lf 87970662170764)) (node (lf 31339772796967) (lf 9150566931048665137180) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321755) (lf 909804096918732812) (lf 6510321755) (lf 6510321755)) (node (lf 2056439) (lf 1062930883167813640) (lf 2056439) (lf 2056439))) (node (node (lf 1946378259) (lf 1117015865977405536) (lf 828755796904312874) (lf 1946378259)) (node (lf 516143) (lf 900819985864507444) (lf 516143) (lf 516143)) (node (lf 16443547813) (lf 105014367158308) (lf 16443547813) (lf 16443547813)) (node (lf 3326247) (lf 129749620555784) (lf 3326247) (lf 3326247))) (node (node (lf 6509830173) (lf 7896134284241535614992) (lf 882806688208945208) (lf 6509830173)) (node (lf 13490503876) (lf 963883575726948416) (lf 13490503876) (lf 13490503876)) (node (lf 16040911023) (lf 122607895281720) (lf 16040911023) (lf 16040911023)) (node (lf 3514795) (lf 8707691942095406694412) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2885902347) (lf 963877533110681628) (lf 1062952876085444628) (lf 2885902347)) (node (lf 11142328850567594819598) (lf 8855401009271242670104) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8929206034056095482002) (lf 105014769303560) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255266875) (lf 6376095832) (lf 8255266875) (lf 8255266875))) (node (node (lf 29139004465171) (lf 109962102112320) (lf 8707755005684329529380) (lf 29139004465171)) (node (lf 9076653869361651925142) (lf 117653515960364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843423) (lf 1098955282677751820) (lf 1843423) (lf 1843423)) (node (lf 8658034785) (lf 91265370996744) (lf 8658034785) (lf 8658034785))) (node (node (lf 51129237020685) (lf 9150269686876188377104) (lf 1062942977796276266) (lf 51129237020685)) (node (lf 1728707) (lf 1135017065582231604) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044900) (lf 1004413778718703654) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3424567) (lf 666609716838957068) (lf 3424567) (lf 3424567))) (node (node (lf 319523) (lf 9298167898639304491024) (lf 9003074058645175894072) (lf 319523)) (node (lf 614469) (lf 7896134315027861192776) (lf 614469) (lf 614469)) (node (lf 111830139851395719213236274) (lf 12819333212) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3178869) (lf 8707745985290935238668) (lf 3178869) (lf 3178869)))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 8707773006888699510796) (lf 155653)) (node (lf 1400995) (lf 702645109048705048) (lf 1062957276816310340) (lf 1400995)) (node (lf 7315480645) (lf 9298086864632337252424) (lf 7315480645) (lf 7315480645)) (node (lf 16577880275) (lf 129757338894444) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624254603) (lf 1080953531236483100) (lf 9002893894868871446548) (lf 13624254603)) (node (lf 16040452263) (lf 9150566928849641881624) (lf 16040452263) (lf 16040452263)) (node (lf 16376283332) (lf 12819333128) (lf 16376283332) (lf 16376283332)) (node (lf 16980598971) (lf 129749620613208) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182836931263069331474) (lf 123151745310784) (lf 90166933520420) (lf 10182836931263069331474)) (node (lf 31339772813337) (lf 837769590141796396) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321753) (lf 860285395295158292) (lf 6510321753) (lf 6510321753)) (node (lf 17249050865) (lf 891806189405683720) (lf 17249050865) (lf 17249050865))) (node (node (lf 10478164980977407000588) (lf 7895909104260166680592) (lf 9003074050948594499626) (lf 10478164980977407000588)) (node (lf 15369543813) (lf 1008923970718318644) (lf 15369543813) (lf 15369543813)) (node (lf 1925227) (lf 105014501376038) (lf 1925227) (lf 1925227)) (node (lf 3440955) (lf 6272631652368769122316) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597579) (lf 3506559) (lf 846766899831537684) (lf 1597579)) (node (lf 10847144912193109418018) (lf 6715398552731947221016) (lf 134153036005480) (lf 10847144912193109418018)) (node (lf 5302214727) (lf 8855401038958056620110) (lf 5302214727) (lf 5302214727)) (node (lf 16980549875) (lf 1062957277017636932) (lf 16980549875) (lf 16980549875))) (node (node (lf 702640716170477700) (lf 123156241842220) (lf 846768000416923684) (lf 702640716170477700)) (node (lf 63225878437907) (lf 1134992876326191132) (lf 63225878437907) (lf 63225878437907)) (node (lf 999917328870719638) (lf 6376095752) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139105067245757) (lf 134148204068959) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 5838921751) (lf 1080973869248479267) (lf 846777896155938854) (lf 5838921751)) (node (lf 1531963) (lf 1008919572671741996) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 1062972117538930708) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 909828284765110280) (lf 3293449) (lf 3293449))) (node (node (lf 270359) (lf 9150368766067990708240) (lf 882803389405626418) (lf 270359)) (node (lf 8486466157489772093634) (lf 1080963973643763766) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8389501035) (lf 1098983323848310826) (lf 8389501035) (lf 8389501035)) (node (lf 3162439) (lf 7231871351402665394188) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074117765) (lf 1008895936393117712) (lf 6789167512429386874900) (lf 11074117765)) (node (lf 58827831894059) (lf 7896026202248525037592) (lf 1098986069003403332) (lf 58827831894059)) (node (lf 5302198289) (lf 8855446079352376918102) (lf 5302198289) (lf 5302198289)) (node (lf 16577781975) (lf 1062972120894373958) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706443) (lf 117660831105076) (lf 7453286336677250744356) (lf 13892706443)) (node (lf 29140480991253) (lf 9150485866255372320796) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691900407449987383320) (lf 1004393985764278284) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1007727) (lf 1098955282677071880) (lf 1007727) (lf 1007727))) (node (node (lf 84628054252200188107210772) (lf 1117010366271782998) (lf 1062940778773053478) (lf 84628054252200188107210772)) (node (lf 9224227824150619963546) (lf 8265042160611307880494) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258149) (lf 909832139095752740) (lf 7047258149) (lf 7047258149)) (node (lf 3490079) (lf 107759119400968) (lf 3490079) (lf 3490079))) (node (node (lf 1826971) (lf 900799095143661584) (lf 882808893406216248) (lf 1826971)) (node (lf 7047028805) (lf 9150485882748046737466) (lf 7047028805) (lf 7047028805)) (node (lf 1957999) (lf 1062972119552196658) (lf 1957999) (lf 1957999)) (node (lf 3227993) (lf 7231925394598193938444) (lf 3227993) (lf 3227993)))) (node (node (node (lf 13356032135) (lf 1008895936929988632) (lf 7305739396888977145876) (lf 13356032135)) (node (lf 59926403915789) (lf 8043681219631762702360) (lf 6980075608) (lf 59926403915789)) (node (lf 50033618214931) (lf 12818571352) (lf 50033618214931) (lf 50033618214931)) (node (lf 1153058410315284664) (lf 115455096979538) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10134659219) (lf 1135007172595253302) (lf 103365099618340) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 9150666010240467468316) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605853) (lf 76972190007308) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023647) (lf 828752495148040200) (lf 2023647) (lf 2023647))) (node (node (lf 6107389979) (lf 1135043456478969976) (lf 103365502271530) (lf 6107389979)) (node (lf 1441222253865320504) (lf 109955995140148) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7047274535) (lf 1099000915631702052) (lf 7047274535) (lf 7047274535)) (node (lf 3457325) (lf 129749620686856) (lf 3457325) (lf 3457325))) (node (node (lf 6509830161) (lf 9298086833846011674640) (lf 891813888269008952) (lf 6509830161)) (node (lf 6107553867) (lf 981902372551442496) (lf 6107553867) (lf 6107553867)) (node (lf 7584211049) (lf 1062972119954849848) (lf 7584211049) (lf 7584211049)) (node (lf 3178857) (lf 945859285236727820) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 1062926485121859596) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 8264843990133075312664) (lf 111063291625546) (lf 55528894341157)) (node (lf 7315480589) (lf 9298122893429356281928) (lf 7315480589) (lf 7315480589)) (node (lf 16309182643) (lf 891820484734795844) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624369291) (lf 95668450738220) (lf 945837291514511380) (lf 13624369291)) (node (lf 1433745) (lf 9298167903037351002136) (lf 1433745) (lf 1433745)) (node (lf 134154513055892) (lf 122608700391432) (lf 134154513055892) (lf 134154513055892)) (node (lf 16846250171) (lf 12818645084) (lf 16846250171) (lf 16846250171))) (node (node (lf 86321931657363) (lf 136350381572160) (lf 1062939679261425700) (lf 86321931657363)) (node (lf 66524279136281) (lf 1116992771199516716) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101313184) (lf 1004411578487455764) (lf 15101313184) (lf 15101313184)) (node (lf 17248952545) (lf 93465468026888) (lf 17248952545) (lf 17248952545))) (node (node (lf 103914386186381) (lf 79168327221264) (lf 7453313365971596410930) (lf 103914386186381)) (node (lf 98531217821735768226848834) (lf 1080983764853276724) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7181262891) (lf 1098983323579875366) (lf 7181262891) (lf 7181262891)) (node (lf 3375425) (lf 7231862344203410636812) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1089541) (lf 734172510832263184) (lf 8707601874500905631764) (lf 1089541)) (node (lf 11745419399) (lf 819738698689445912) (lf 8707755023276515573828) (lf 11745419399)) (node (lf 131405532717199) (lf 8855419053356566134862) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980549861) (lf 909835989198389318) (lf 16980549861) (lf 16980549861))) (node (node (lf 85771571798148) (lf 136352529055788) (lf 6567806592340562624548) (lf 85771571798148)) (node (lf 92487031319405306755432466) (lf 1008892084880834588) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53332287348809) (lf 129755190755336) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304224653501) (lf 666609712007053320) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14429659287) (lf 1117002666804314147) (lf 882808892198256678) (lf 14429659287)) (node (lf 11585104751532957843482) (lf 1117010363385823276) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1892547) (lf 1004393987374891044) (lf 1892547) (lf 1892547)) (node (lf 3195157) (lf 1098979471933243400) (lf 3195157) (lf 3195157))) (node (node (lf 221199) (lf 927820693310439440) (lf 909824987169898546) (lf 221199)) (node (lf 8486466157489704943750) (lf 8855337975369133785142) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194605) (lf 882810542271004722) (lf 7584194605) (lf 7584194605)) (node (lf 3244369) (lf 6567806579146423091212) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221798021) (lf 734172511369134104) (lf 765693307493105684) (lf 13221798021)) (node (lf 102816082649227) (lf 9297978751853001097240) (lf 108857825886278) (lf 102816082649227)) (node (lf 794697) (lf 9298276023513268551766) (lf 794697) (lf 794697)) (node (lf 2039929) (lf 111063492919370) (lf 2039929) (lf 2039929))) (node (node (lf 7600842263877932630150) (lf 131952334995508) (lf 8707664933691781955620) (lf 7600842263877932630150)) (node (lf 64325255864357) (lf 8265069172313467502620) (lf 64325255864357) (lf 64325255864357)) (node (lf 104576584825608357357895706) (lf 1004403881369075724) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 909407) (lf 801722100888010760) (lf 909407) (lf 909407))) (node (node (lf 828750302635278484) (lf 1008926176385433690) (lf 846774597889441834) (lf 828750302635278484)) (node (lf 16912982202) (lf 8265069182209072152622) (lf 16912982202) (lf 16912982202)) (node (lf 7852564549) (lf 1004418176631062564) (lf 7852564549) (lf 7852564549)) (node (lf 3260709) (lf 108858631045128) (lf 3260709) (lf 3260709))) (node (node (lf 1564815) (lf 7600959357463881646096) (lf 103366441795640) (lf 1564815)) (node (lf 57729259970569) (lf 927851479636181056) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449731119) (lf 882806688410271800) (lf 7449731119) (lf 7449731119)) (node (lf 3391835) (lf 9002812825677532119052) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740205138888510980100) (lf 1134996726496591896) (lf 8707691946493453205524) (lf 9740205138888510980100)) (node (lf 1351139264859242508) (lf 9298059816646293913624) (lf 134148204068952) (lf 1351139264859242508)) (node (lf 12470512453668770955282) (lf 76972189384712) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 140754200461496) (lf 115461539561554) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 12013723795) (lf 1008908582051905594) (lf 7453367401470543560740) (lf 12013723795)) (node (lf 135802102669491) (lf 837765192095219756) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389369885) (lf 122604942491660) (lf 8389369885) (lf 8389369885)) (node (lf 9445859000902036996286) (lf 90165859352584) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698127515) (lf 6715299469142098378768) (lf 7305793452179133595690) (lf 14698127515)) (node (lf 565315) (lf 136347495432244) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 860288695038050342) (lf 16577781959) (lf 16577781959)) (node (lf 3195187) (lf 6124985642184786214924) (lf 3195187) (lf 3195187))) (node (node (lf 15100813469) (lf 9298122862643030704144) (lf 101161244491832) (lf 15100813469)) (node (lf 129206509461643) (lf 1008926169741606976) (lf 129206509461643) (lf 129206509461643)) (node (lf 17248952557) (lf 108864470483014) (lf 17248952557) (lf 17248952557)) (node (lf 3342697) (lf 1062952875548573708) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1098955282677727244) (lf 1335429)) (node (lf 10773348927598900822020) (lf 83567179038744) (lf 12617220184) (lf 10773348927598900822020)) (node (lf 893021) (lf 9298140907827865796680) (lf 893021) (lf 893021)) (node (lf 66528306159669) (lf 1004413780731969604) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1946263563) (lf 100060054863916) (lf 1098959680724205588) (lf 1946263563)) (node (lf 16107552912) (lf 85765396987932) (lf 16107552912) (lf 16107552912)) (node (lf 103367511432038939215151126) (lf 111063492804616) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727732084829) (lf 129757338239068) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10537345173) (lf 927851487487967304) (lf 9003074047650059616292) (lf 10537345173)) (node (lf 66524816023577) (lf 136347495432236) (lf 66524816023577) (lf 66524816023577)) (node (lf 876647) (lf 105013293285396) (lf 876647) (lf 876647)) (node (lf 3195139) (lf 909824986230177800) (lf 3195139) (lf 3195139))) (node (node (lf 103914386137229) (lf 927820693310373904) (lf 8707691962986127622194) (lf 103914386137229)) (node (lf 127007486189767) (lf 1135030259721961524) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906726059) (lf 891817740988891178) (lf 15906726059) (lf 15906726059)) (node (lf 3506497) (lf 738667310877016076) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630585349) (lf 837759150552727568) (lf 846767999343181844) (lf 4630585349)) (node (lf 1368229) (lf 963853888912785432) (lf 945863679793578052) (lf 1368229)) (node (lf 1071978770998018190) (lf 9150593980134220103758) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121147447) (lf 1004418178912763974) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154239499) (lf 927837191689322542) (lf 7305676355290286866468) (lf 3154239499)) (node (lf 837769598262853778) (lf 8264961085922410414108) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48934106505241) (lf 134155384815624) (lf 48934106505241) (lf 48934106505241)) (node (lf 1153060609606975676) (lf 828739301008310280) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14429642887) (lf 981897979403911246) (lf 1062952877293404198) (lf 14429642887)) (node (lf 103916399583387) (lf 1117015860944044076) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925283) (lf 1004400584444756004) (lf 1925283) (lf 1925283)) (node (lf 3424537) (lf 12617187336) (lf 3424537) (lf 3424537))) (node (node (lf 1319067) (lf 1116971880478572560) (lf 1062947375842787378) (lf 1319067)) (node (lf 40136939708425) (lf 8855401025763917086774) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104396091627) (lf 105015306551346) (lf 139104396091627) (lf 139104396091627)) (node (lf 3293523) (lf 7305676342096147333132) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1543577607) (lf 819738699561877528) (lf 846774596413046804) (lf 1543577607)) (node (lf 837765199679471754) (lf 927825091357048856) (lf 111056849141834) (lf 837765199679471754)) (node (lf 794641) (lf 9150666044325327929434) (lf 794641) (lf 794641)) (node (lf 66528305946681) (lf 122609103241290) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10035172900632860393480) (lf 138551552344116) (lf 7453313358275015016484) (lf 10035172900632860393480)) (node (lf 11363716797751741530132) (lf 8855401011470265925660) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1126021967331868826) (lf 1004410478438940684) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2105583) (lf 891794094777597960) (lf 2105583) (lf 2105583))) (node (node (lf 101165808427158) (lf 1135026965952036954) (lf 7231952432688632627242) (lf 101165808427158)) (node (lf 532543) (lf 9150666020136072118318) (lf 532543) (lf 532543)) (node (lf 15906676933) (lf 105014367060004) (lf 15906676933) (lf 15906676933)) (node (lf 3211559) (lf 115454627168264) (lf 3211559) (lf 3211559))) (node (node (lf 2214830105) (lf 8855337954478412857360) (lf 7305793459875714990136) (lf 2214830105)) (node (lf 57730333745161) (lf 1080973869248479296) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943823) (lf 101161445818424) (lf 16040943823) (lf 16040943823)) (node (lf 3408225) (lf 828739303156154380) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1138699) (lf 89620667170844) (lf 103364025843732) (lf 1138699)) (node (lf 11142112669538808283150) (lf 8855364980474223640600) (lf 1099008059235991656) (lf 11142112669538808283150)) (node (lf 16309248211) (lf 122606552645640) (lf 16309248211) (lf 16309248211)) (node (lf 8389615707) (lf 1098993765584724050) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161436819) (lf 1116999922454822970) (lf 9002893903664964468772) (lf 14161436819)) (node (lf 135801968320663) (lf 4295393324) (lf 135801968320663) (lf 135801968320663)) (node (lf 778331) (lf 1062926485121916940) (lf 778331) (lf 778331)) (node (lf 8658067553) (lf 1098968476816801800) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698111115) (lf 7895891089861657165840) (lf 8707755008982864412714) (lf 14698111115)) (node (lf 1614019) (lf 1008916274136809524) (lf 1614019) (lf 1614019)) (node (lf 66528037642341) (lf 882810541465698342) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424565) (lf 846758103201513484) (lf 3424565) (lf 3424565))) (node (node (lf 1008894837687255184) (lf 9298140877041540218896) (lf 1098979471933538360) (lf 1008894837687255184)) (node (lf 1053955576127045770) (lf 1080987063388209216) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7852679219) (lf 12819333208) (lf 7852679219) (lf 7852679219)) (node (lf 3482023) (lf 882782498684698636) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335431) (lf 3506557) (lf 6125057704176870785044) (lf 1335431)) (node (lf 1368103) (lf 1008889885857513496) (lf 12617318492) (lf 1368103)) (node (lf 6241689613) (lf 9150666034429723279432) (lf 6241689613) (lf 6241689613)) (node (lf 13724936101522781798452) (lf 107758515617860) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3020136461) (lf 109962102112300) (lf 1098959680724336660) (lf 3020136461)) (node (lf 63225610018867) (lf 963856087935975452) (lf 63225610018867) (lf 63225610018867)) (node (lf 118211661586583) (lf 12818513928) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020102025499227553884) (lf 129755190755432) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1237015) (lf 1008916274136809507) (lf 7231925408891845099558) (lf 1237015)) (node (lf 16711622839) (lf 1080973869248479276) (lf 16711622839) (lf 16711622839)) (node (lf 106994141370981130044981282) (lf 105013293416468) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 1098976173398310920) (lf 3350935) (lf 3350935))) (node (node (lf 846764701413228684) (lf 1134986279256424464) (lf 103366039142450) (lf 846764701413228684)) (node (lf 127007083520135) (lf 9150422830154240180278) (lf 127007083520135) (lf 127007083520135)) (node (lf 16846250155) (lf 105014769713194) (lf 16846250155) (lf 16846250155)) (node (lf 3195205) (lf 6272640659568023879692) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483200005) (lf 900827137522073616) (lf 747678908983590932) (lf 2483200005)) (node (lf 12349391012) (lf 1134990677303001112) (lf 1098986069003272260) (lf 12349391012)) (node (lf 925775) (lf 8265123247394833252438) (lf 925775) (lf 925775)) (node (lf 16712130775) (lf 108858027245638) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956871) (lf 10939269172) (lf 9002776810074652622884) (lf 9731956871)) (node (lf 8929061901273685835922) (lf 7896107269240841109532) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526963769369) (lf 860277698176778252) (lf 66526963769369) (lf 66526963769369)) (node (lf 1056891) (lf 76971719622664) (lf 1056891) (lf 1056891))) (node (node (lf 31337759285257) (lf 981902379597906006) (lf 9002920926362240368678) (lf 31337759285257)) (node (lf 138001260044443) (lf 900815587817979950) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876069) (lf 882795693293994020) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 134153036005384) (lf 3490077) (lf 3490077))) (node (node (lf 1826977) (lf 8264961079325340647440) (lf 1098976173398655026) (lf 1826977)) (node (lf 57730333745223) (lf 9150666024534118629430) (lf 57730333745223) (lf 57730333745223)) (node (lf 131957302051044) (lf 122607492628530) (lf 131957302051044) (lf 131957302051044)) (node (lf 3490135) (lf 8707628891700623392780) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11208351879) (lf 89620398735384) (lf 8707664924895688933396) (lf 11208351879)) (node (lf 8633913991695749628042) (lf 1116976278525181976) (lf 111057654480970) (lf 8633913991695749628042)) (node (lf 7583899665) (lf 9298276029010826690656) (lf 7583899665) (lf 7583899665)) (node (lf 113643749955258445145505848) (lf 1062960569982378058) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1204243) (lf 963877534855512118) (lf 8707691955289546227748) (lf 1204243)) (node (lf 30239992635415) (lf 9298140883638609985564) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057755) (lf 1004413776973873164) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056431) (lf 1098959680723648520) (lf 2056431) (lf 2056431))) (node (node (lf 1946378251) (lf 1135030264486920288) (lf 8707691958588081111082) (lf 1946378251)) (node (lf 1564859) (lf 1008906378532012084) (lf 1564859) (lf 1564859)) (node (lf 15369543845) (lf 1062954526426628132) (lf 15369543845) (lf 15369543845)) (node (lf 3162411) (lf 134148203937800) (lf 3162411) (lf 3162411))) (node (node (lf 2214797329) (lf 8043708236831480463376) (lf 882806689014251576) (lf 2214797329)) (node (lf 13490503876) (lf 981897974504865856) (lf 13490503876) (lf 13490503876)) (node (lf 16040714415) (lf 105015709335608) (lf 16040714415) (lf 16040714415)) (node (lf 3162467) (lf 9002839847275296391180) (lf 3162467) (lf 3162467)))) (node (node (node (lf 5033517067) (lf 981874339434151964) (lf 1098981673104474132) (lf 5033517067)) (node (lf 11745452199) (lf 9150548914451132366872) (lf 11745452199) (lf 11745452199)) (node (lf 16443400389) (lf 105015306240008) (lf 16443400389) (lf 16443400389)) (node (lf 8255135803) (lf 14966030424) (lf 8255135803) (lf 8255135803))) (node (node (lf 29139004497941) (lf 113262784528448) (lf 909817290588504100) (lf 29139004497941)) (node (lf 9076653869361651826838) (lf 119852807651372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827035) (lf 1099000914021089292) (lf 1827035) (lf 1827035)) (node (lf 8658034753) (lf 1062940778772611080) (lf 8658034753) (lf 8658034753))) (node (node (lf 10477894764999764770828) (lf 9297843639466133225488) (lf 93465468436522) (lf 10477894764999764770828)) (node (lf 1613893) (lf 1008919572671742004) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040712) (lf 1004418176765280294) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522871) (lf 666609717644263436) (lf 3522871) (lf 3522871))) (node (node (lf 352291) (lf 9150666003643397701648) (lf 909834889485434948) (lf 352291)) (node (lf 761931) (lf 8043708267617806041160) (lf 761931) (lf 761931)) (node (lf 16577896691) (lf 12617244764) (lf 16577896691) (lf 16577896691)) (node (lf 3195253) (lf 891789699013197836) (lf 3195253) (lf 3195253)))))) (node (node (node (node (node (lf 90119) (lf 3375481) (lf 9002920912068589207564) (lf 90119)) (node (lf 1466531) (lf 7379400274593406222360) (lf 1098986073835339844) (lf 1466531)) (node (lf 5033730061) (lf 8265105225299742343240) (lf 5033730061) (lf 5033730061)) (node (lf 16577880243) (lf 134153237921908) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476787339) (lf 1116982328255512604) (lf 9002902902068126203924) (lf 11476787339)) (node (lf 16040452239) (lf 9298140881439586730008) (lf 16040452239) (lf 16040452239)) (node (lf 14094467220) (lf 14966816776) (lf 14094467220) (lf 14094467220)) (node (lf 16846315739) (lf 129757338239064) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182836929063844724740) (lf 123158389325888) (lf 1062939679261392932) (lf 10182836929063844724740)) (node (lf 66524279136309) (lf 100059853537324) (lf 66524279136309) (lf 66524279136309)) (node (lf 8657838169) (lf 105015978131476) (lf 8657838169) (lf 8657838169)) (node (lf 17249050849) (lf 945849385739436040) (lf 17249050849) (lf 17249050849))) (node (node (lf 10478164982626875768844) (lf 8264843985735028801552) (lf 846777896961245234) (lf 10478164982626875768844)) (node (lf 1026930679425286276) (lf 1080981565829988404) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449976939) (lf 1062954526560845862) (lf 7449976939) (lf 7449976939)) (node (lf 3506491) (lf 6567779557548658819084) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335443) (lf 3539327) (lf 7231862348601457147924) (lf 1335443)) (node (lf 10847144907794593103878) (lf 7895990173451506008088) (lf 1099008064067895404) (lf 10847144907794593103878)) (node (lf 100949364644899552838074382) (lf 9150548944137946316878) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104933028069) (lf 1062957271447494724) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 79174300680324) (lf 123158389325868) (lf 747687704002871332) (lf 79174300680324)) (node (lf 92484965266054652776169490) (lf 900805692213329948) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1108007568553951382) (lf 14966030344) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139105067180221) (lf 1099008064269221996) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10268893331) (lf 1080973872671359048) (lf 7231952430489609371686) (lf 10268893331)) (node (lf 67623924949035) (lf 1080977167783411756) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876131) (lf 1098983322371915796) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 101160975794184) (lf 3326217) (lf 3326217))) (node (node (lf 270351) (lf 819734300642934800) (lf 882803390479368242) (lf 270351)) (node (lf 7896134315035445444742) (lf 1116992771199598646) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68726792478765) (lf 1099000916034355242) (lf 68726792478765) (lf 68726792478765)) (node (lf 3260743) (lf 747674509863337996) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221601413) (lf 1008885487811190800) (lf 846770198366470164) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 8264961083723387158552) (lf 9003074065242245660740) (lf 90067113590792198824411146)) (node (lf 7584096335) (lf 9150593984532266614870) (lf 7584096335) (lf 7584096335)) (node (lf 16577781943) (lf 1098987173548294214) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222791) (lf 119857706909748) (lf 801730899531415588) (lf 11745222791)) (node (lf 64324987412517) (lf 9298059818845317169180) (lf 64324987412517) (lf 64324987412517)) (node (lf 51133398278219) (lf 860285394758287372) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007711) (lf 738671705165299720) (lf 1007711) (lf 1007711))) (node (node (lf 84628054252200188107210760) (lf 1117010368419266646) (lf 1098969576328986662) (lf 84628054252200188107210760)) (node (lf 9224227823600260169882) (lf 8855337970971087274030) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852630117) (lf 909817291058266148) (lf 7852630117) (lf 7852630117)) (node (lf 3178789) (lf 1062957271447273480) (lf 3178789) (lf 3178789))) (node (node (lf 1237135) (lf 927820693310537744) (lf 909830491170488376) (lf 1237135)) (node (lf 4899512329) (lf 8265069188806141919290) (lf 4899512329) (lf 4899512329)) (node (lf 7584211023) (lf 1098983324385181746) (lf 7584211023) (lf 7584211023)) (node (lf 3277145) (lf 801717705391882252) (lf 3277145) (lf 3277145)))) (node (node (node (lf 891803995751956615) (lf 1008913529116033048) (lf 7453313349478921994260) (lf 891803995751956615)) (node (lf 1351104630041640972) (lf 8265042148516679974936) (lf 129749620588632) (lf 1351104630041640972)) (node (lf 12470512453668972421186) (lf 12818645087) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1153058410315284664) (lf 122609640079442) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10403094675) (lf 1135014320695902262) (lf 103365099716644) (lf 10403094675)) (node (lf 93696104730988573316399126) (lf 9298275991627431346204) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389402717) (lf 122604942458892) (lf 8389402717) (lf 8389402717)) (node (lf 2023615) (lf 103365099159560) (lf 2023615) (lf 2023615))) (node (node (lf 10537361555) (lf 5756068777307456864272) (lf 103365502369834) (lf 10537361555)) (node (lf 11806492703664705568800) (lf 113254932676660) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6912794663) (lf 1004396186532397094) (lf 6912794663) (lf 6912794663)) (node (lf 3359023) (lf 134148204068872) (lf 3359023) (lf 3359023))) (node (node (lf 6510092321) (lf 8265105194513416765456) (lf 909828285704781880) (lf 6510092321)) (node (lf 50033081278475) (lf 1008923970718318656) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584194665) (lf 1098983324787834936) (lf 7584194665) (lf 7584194665)) (node (lf 3211625) (lf 103363488972812) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 1098955282677694476) (lf 1106053)) (node (lf 10773132750418740527108) (lf 8855139800492854706200) (lf 111063291723850) (lf 10773132750418740527108)) (node (lf 761925) (lf 8265123239698251857992) (lf 761925) (lf 761925)) (node (lf 9224480056519836713138) (lf 1004411581708681284) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624500363) (lf 10939170860) (lf 81370035191828) (lf 13624500363)) (node (lf 1974447) (lf 9150666008041444212760) (lf 1974447) (lf 1974447)) (node (lf 16376168596) (lf 108864469516296) (lf 16376168596) (lf 16376168596)) (node (lf 16846119099) (lf 6980100188) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268876947) (lf 138549404860480) (lf 1098968476817260580) (lf 10268876947)) (node (lf 35737953542169) (lf 109955995140140) (lf 35737953542169) (lf 35737953542169)) (node (lf 140752589668512) (lf 909832138022010900) (lf 140752589668512) (lf 140752589668512)) (node (lf 1157563659344281824) (lf 1062942977795899400) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 88521223348365) (lf 819734300642869264) (lf 828760193877082162) (lf 88521223348365)) (node (lf 98531217785703672605851654) (lf 1135026961187029044) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040960235) (lf 1099000915765919782) (lf 16040960235) (lf 16040960235)) (node (lf 3408193) (lf 7305649320498383061004) (lf 3408193) (lf 3408193)))) (node (node (node (lf 872488965) (lf 89619861700624) (lf 9002749779680795328532) (lf 872488965)) (node (lf 12282290311) (lf 83567179104280) (lf 909834882774548548) (lf 12282290311)) (node (lf 1071978770998051014) (lf 9150566958536455831630) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1135043461982863588) (lf 1004413780866187334) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1171471) (lf 138549404860460) (lf 6789167521225479897124) (lf 1171471)) (node (lf 102816619585683) (lf 1080949679992504348) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526963769431) (lf 129749620613128) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104664527037) (lf 738667307118723080) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12282159251) (lf 1117002669690388552) (lf 945859286981558310) (lf 12282159251)) (node (lf 103916399648939) (lf 1008926169741606956) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892515) (lf 860280998322323492) (lf 1892515) (lf 1892515)) (node (lf 3277077) (lf 107764756545544) (lf 3277077) (lf 3277077))) (node (node (lf 778267) (lf 963849490866274320) (lf 9002920932959310135346) (lf 778267)) (node (lf 1646665) (lf 9150485880549023481910) (lf 1646665) (lf 1646665)) (node (lf 68726792429613) (lf 882803389875388466) (lf 68726792429613) (lf 68726792429613)) (node (lf 3293521) (lf 6789167508031340363788) (lf 3293521) (lf 3293521)))) (node (node (node (lf 882795696851353733) (lf 89620398571544) (lf 8707628896098669903892) (lf 882795696851353733)) (node (lf 129205167055019) (lf 8264979098121896673304) (lf 108858631192646) (lf 129205167055019)) (node (lf 925769) (lf 8855446081551400173658) (lf 925769) (lf 925769)) (node (lf 66528440295513) (lf 111057050468426) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1187857) (lf 136350381572148) (lf 9002812838871671652388) (lf 1187857)) (node (lf 64325255864341) (lf 8855364982673246896156) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003407855819) (lf 105015978065932) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138689183988937637950) (lf 828743699054886920) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 87971199107220) (lf 1080983768276009050) (lf 801734198334734378) (lf 87971199107220)) (node (lf 138551150198940) (lf 8265105211006091182126) (lf 138551150198940) (lf 138551150198940)) (node (lf 7852564517) (lf 105014367027236) (lf 7852564517) (lf 7852564517)) (node (lf 3309861) (lf 1062958370958917640) (lf 3309861) (lf 3309861))) (node (node (lf 1826959) (lf 7896107262643771342864) (lf 103366441893944) (lf 1826959)) (node (lf 7047159881) (lf 963880277192015936) (lf 7047159881) (lf 7047159881)) (node (lf 16175194347) (lf 1004411580903374904) (lf 16175194347) (lf 16175194347)) (node (lf 3490139) (lf 846777894411108364) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9740205143286557491204) (lf 89620667007004) (lf 9002839851673342902292) (lf 9740205143286557491204)) (node (lf 1433647) (lf 7896134288639582126104) (lf 1099008059235991640) (lf 1433647)) (node (lf 14698602707) (lf 122604941836296) (lf 14698602707) (lf 14698602707)) (node (lf 2056315) (lf 115455701016658) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 1008913531397734458) (lf 882795692824231972) (lf 14161207443)) (node (lf 135802102669463) (lf 900815587817930796) (lf 135802102669463) (lf 135802102669463)) (node (lf 12839492374438441861148) (lf 105012756545548) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105473) (lf 90166127788040) (lf 2105473) (lf 2105473))) (node (node (lf 12550627475) (lf 684626312492679184) (lf 882798992432857130) (lf 12550627475)) (node (lf 581699) (lf 927851479636181044) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 1004403883113906214) (lf 16577781927) (lf 16577781927)) (node (lf 3277107) (lf 6272559594774731063308) (lf 3277107) (lf 3277107))) (node (node (lf 10805780625) (lf 8265123208911926280208) (lf 101162049798200) (lf 10805780625)) (node (lf 129207314768011) (lf 1080983764853276736) (lf 129207314768011) (lf 129207314768011)) (node (lf 140753663541484) (lf 122608835592262) (lf 140753663541484) (lf 140753663541484)) (node (lf 3244397) (lf 1098981672567603212) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1062926485121990668) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 900803493190008856) (lf 12617318488) (lf 88255274414894044026257412)) (node (lf 761869) (lf 8855446071655795523656) (lf 761869) (lf 761869)) (node (lf 68727597867061) (lf 1004418178778546244) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 24740957921293) (lf 102265520603180) (lf 1062930883168403476) (lf 24740957921293)) (node (lf 1466419) (lf 85766202294300) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215052822) (lf 111057050353672) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329366109) (lf 134153237332060) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10268876933) (lf 963880282359513160) (lf 846770199574429734) (lf 10268876933)) (node (lf 11511056563710617616408) (lf 927851479636181036) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 942183) (lf 105013293318164) (lf 942183) (lf 942183)) (node (lf 3219847) (lf 97862440861704) (lf 3219847) (lf 3219847))) (node (node (lf 6936696433977169445004) (lf 1008885487811002384) (lf 9002839868166017318962) (lf 6936696433977169445004)) (node (lf 113812943986823) (lf 1117024657037197364) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040943819) (lf 1004411579963850794) (lf 16040943819) (lf 16040943819)) (node (lf 3522881) (lf 738667311682322444) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409392645) (lf 89619861864464) (lf 7231871355800711905300) (lf 1409392645)) (node (lf 12416508069) (lf 1008889885857579032) (lf 107758314258500) (lf 12416508069)) (node (lf 8781650092016033906830) (lf 9298167932724164952142) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986667575) (lf 108864469663814) (lf 7986667575) (lf 7986667575))) (node (node (lf 3154239495) (lf 963865988708352046) (lf 765702102512386084) (lf 3154239495)) (node (lf 1089973376620322978) (lf 900805692213428252) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 66526426882073) (lf 860268902083624972) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153060609606910140) (lf 103363488350216) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14429905047) (lf 1008919577168183374) (lf 1098981674312433702) (lf 14429905047)) (node (lf 138001394393259) (lf 1135030259721961516) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990851) (lf 860288694903832612) (lf 1990851) (lf 1990851)) (node (lf 3490073) (lf 12617220104) (lf 3490073) (lf 3490073))) (node (node (lf 1319063) (lf 1134986279256490000) (lf 1098976173398622258) (lf 1319063)) (node (lf 5973286983) (lf 9298140897932261146678) (lf 5973286983) (lf 5973286983)) (node (lf 139104396091621) (lf 97862910935090) (lf 139104396091621) (lf 139104396091621)) (node (lf 3342675) (lf 765688908372852748) (lf 3342675) (lf 3342675)))) (node (node (node (lf 2617319431) (lf 878301993096364056) (lf 7305712375291212873748) (lf 2617319431)) (node (lf 1053944579064422562) (lf 963853888912883736) (lf 111057654448202) (lf 1053944579064422562)) (node (lf 925713) (lf 9298276025712291807322) (lf 925713) (lf 925713)) (node (lf 66527500640313) (lf 111063493050442) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9731956877) (lf 837769590745808950) (lf 828752497295687716) (lf 9731956877)) (node (lf 11363716797751741415444) (lf 8265123215508996046876) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1126021967331803290) (lf 891789698409218060) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2105567) (lf 81369766199304) (lf 2105567) (lf 2105567))) (node (node (lf 101165808427156) (lf 1080987066810892384) (lf 828755795830571050) (lf 101165808427156)) (node (lf 516155) (lf 837769590141796404) (lf 516155) (lf 516155)) (node (lf 15906676901) (lf 90166329573412) (lf 15906676901) (lf 15906676901)) (node (lf 3260711) (lf 6174736392) (lf 3260711) (lf 3260711))) (node (node (lf 2214830097) (lf 9150485859658302554128) (lf 7453367412465659838520) (lf 2214830097)) (node (lf 13490503876) (lf 1117002666804314176) (lf 13490503876) (lf 13490503876)) (node (lf 16040943791) (lf 122607895248952) (lf 16040943791) (lf 16040943791)) (node (lf 3440993) (lf 828739303424589836) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2885787659) (lf 107212853215260) (lf 103364025876500) (lf 2885787659)) (node (lf 11142328850567594852390) (lf 9150512885654113337368) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14698569875) (lf 105014500835336) (lf 14698569875) (lf 14698569875)) (node (lf 8389615675) (lf 1099000918718709842) (lf 8389615675) (lf 8389615675))) (node (node (lf 7748434236364146507923) (lf 1135009371618508858) (lf 891802892078989348) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 109955995041836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778327) (lf 1062972117002059788) (lf 778327) (lf 778327)) (node (lf 8658067521) (lf 801731996492808200) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698373275) (lf 8264825971336519286800) (lf 909820589123387434) (lf 14698373275)) (node (lf 1630403) (lf 1080973869248479284) (lf 1630403) (lf 1630403)) (node (lf 66528037642313) (lf 1004410480183771174) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359031) (lf 7231790286609372577804) (lf 3359031) (lf 3359031))) (node (node (lf 1335331) (lf 8855446040869469945872) (lf 1062950674377801784) (lf 1335331)) (node (lf 1053962173196812426) (lf 1117015860944044096) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255332435) (lf 12617244760) (lf 8255332435) (lf 8255332435)) (node (lf 3539313) (lf 882782498953134092) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1597575) (lf 3539325) (lf 6272631656766815633428) (lf 1597575)) (node (lf 30239724199943) (lf 1080947480969183256) (lf 129754989428828) (lf 30239724199943)) (node (lf 7315431437) (lf 9298239987019668127816) (lf 7315431437) (lf 7315431437)) (node (lf 13724936103172250566708) (lf 122608700588100) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 86321394720907) (lf 109964249595948) (lf 9003074038853966594068) (lf 86321394720907)) (node (lf 32439150206995) (lf 1008892084880769052) (lf 32439150206995) (lf 32439150206995)) (node (lf 135804116164759) (lf 6376062984) (lf 135804116164759) (lf 135804116164759)) (node (lf 14020088513050675347548) (lf 129749620686943) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3691192343) (lf 1008916278633300040) (lf 801731999043043366) (lf 3691192343)) (node (lf 136901614297241) (lf 1117002666804314156) (lf 136901614297241) (lf 136901614297241)) (node (lf 1892581) (lf 81370840555540) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 103366441500680) (lf 3178761) (lf 3178761))) (node (node (lf 846763051944411276) (lf 7379481334988652527632) (lf 103366039240754) (lf 846763051944411276)) (node (lf 127008023109831) (lf 900819985864589366) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772246187) (lf 122606955757610) (lf 15772246187) (lf 15772246187)) (node (lf 3260741) (lf 6567788564747913576460) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630683653) (lf 927831143100301328) (lf 8707610881700160389140) (lf 4630683653)) (node (lf 1400875) (lf 819738699360550936) (lf 107759119597636) (lf 1400875)) (node (lf 647185) (lf 8855419057754612645974) (lf 647185) (lf 647185)) (node (lf 16712130743) (lf 122608834805830) (lf 16712130743) (lf 16712130743))) (node (node (lf 11745239183) (lf 109962102112308) (lf 6789203550022498926628) (lf 11745239183)) (node (lf 31339638579237) (lf 8043681221830785957916) (lf 31339638579237) (lf 31339638579237)) (node (lf 66526426767385) (lf 738667311078342668) (lf 66526426767385) (lf 66526426767385)) (node (lf 1056879) (lf 76971988058120) (lf 1056879) (lf 1056879))) (node (node (lf 48929945329673) (lf 1008923975214694486) (lf 91265639841830) (lf 48929945329673)) (node (lf 7010609527555859234970) (lf 981880382318608430) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315726437) (lf 1004410480049553444) (lf 7315726437) (lf 7315726437)) (node (lf 3522845) (lf 891820483057057800) (lf 3522845) (lf 3522845))) (node (node (lf 1269911) (lf 9150404794865009737744) (lf 1062947375842918450) (lf 1269911)) (node (lf 48933166964745) (lf 9298276005921082507318) (lf 48933166964745) (lf 48933166964745)) (node (lf 138554573168874) (lf 105015306682418) (lf 138554573168874) (lf 138554573168874)) (node (lf 3539287) (lf 9002776796880513089548) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13355835527) (lf 900827138058944536) (lf 9002812830075578630164) (lf 13355835527)) (node (lf 24741897609229) (lf 1134990677303099416) (lf 1062960569982353482) (lf 24741897609229)) (node (lf 7584096273) (lf 9298276037806919712880) (lf 7584096273) (lf 7584096273)) (node (lf 136905775554745) (lf 1062972121162809418) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3422724115) (lf 981884785264377910) (lf 9002839860469435924516) (lf 3422724115)) (node (lf 65424633258023) (lf 8855446047466539712540) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555816989) (lf 945832893937762316) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056415) (lf 747687700647411720) (lf 2056415) (lf 2056415))) (node (node (lf 3959660571) (lf 1117024659922944112) (lf 9002839863767970807850) (lf 3959660571)) (node (lf 1564855) (lf 1080963973643681844) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 1062939679261450276) (lf 1892455) (lf 1892455)) (node (lf 3309867) (lf 6980075528) (lf 3309867) (lf 3309867))) (node (node (lf 4362346521) (lf 8265069165716397735952) (lf 8707746009480191049784) (lf 4362346521)) (node (lf 1646790) (lf 1008919572671742016) (lf 1646790) (lf 1646790)) (node (lf 8855513644349823500462) (lf 101162049855544) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3195235) (lf 882808890453426188) (lf 3195235) (lf 3195235)))) (node (node (node (lf 9597722763) (lf 981891931620196380) (lf 882786896731209748) (lf 9597722763)) (node (lf 11745452175) (lf 9298122867041077215256) (lf 11745452175) (lf 11745452175)) (node (lf 14161584277) (lf 122607492284424) (lf 14161584277) (lf 14161584277)) (node (lf 16980599027) (lf 12818645080) (lf 16980599027) (lf 16980599027))) (node (node (lf 29138736029701) (lf 119857706909760) (lf 8707773020082839044132) (lf 29138736029701)) (node (lf 9076653868811560468630) (lf 123151745187884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827031) (lf 860277698713649172) (lf 1827031) (lf 1827031)) (node (lf 8657969217) (lf 828755793682972680) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127537679366701088780) (lf 702640709660016656) (lf 1062942977796309034) (lf 85837127537679366701088780)) (node (lf 11953940559313576148996) (lf 1080977167783411764) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282196222757368004680) (lf 105014501244966) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3277113) (lf 8707529812508821061644) (lf 3277113) (lf 3277113))) (node (node (lf 417827) (lf 9298239956233342550032) (lf 107764756709444) (lf 417827)) (node (lf 893003) (lf 8265069196502723313736) (lf 893003) (lf 893003)) (node (lf 16846332147) (lf 14966816860) (lf 16846332147) (lf 16846332147)) (node (lf 3277173) (lf 8707754992490189996044) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 155655) (lf 3424633) (lf 76971988680716) (lf 155655)) (node (lf 1351717) (lf 7895909108658213191704) (lf 108864268337222) (lf 1351717)) (node (lf 7315628107) (lf 8855401035659521736776) (lf 7315628107) (lf 7315628107)) (node (lf 16846315731) (lf 134155385405556) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624270987) (lf 1134996726765027356) (lf 909808494495481876) (lf 13624270987)) (node (lf 131403384971431) (lf 8855446045267516456984) (lf 131403384971431) (lf 131403384971431)) (node (lf 16376283284) (lf 107764957872136) (lf 16376283284) (lf 16376283284)) (node (lf 16846315707) (lf 134153237332056) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182836931262867980292) (lf 131952334995520) (lf 1098968476817227812) (lf 10182836931262867980292)) (node (lf 35737953558553) (lf 1008906378532012076) (lf 35737953558553) (lf 35737953558553)) (node (lf 106390194929471084095537184) (lf 882810540257738772) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249018097) (lf 93464394285064) (lf 17249018097) (lf 17249018097))) (node (node (lf 86322065875085) (lf 9150287701274697891856) (lf 7231952437086679138354) (lf 86322065875085)) (node (lf 1630279) (lf 1135024762163740724) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 1062940778773078054) (lf 7315742795) (lf 7315742795)) (node (lf 3522875) (lf 6789140486433576091660) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597587) (lf 10939293740) (lf 738671708655091732) (lf 1597587)) (node (lf 10847144912192639614982) (lf 8264925054926368129048) (lf 891820484265033796) (lf 10847144912192639614982)) (node (lf 131405532717255) (lf 9298122896727891165262) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980582645) (lf 1098986074036666436) (lf 16980582645) (lf 16980582645))) (node (node (lf 85771571798154) (lf 131952334995500) (lf 8707610890496253411364) (lf 85771571798154)) (node (lf 92487031319406406334308386) (lf 927827290380206108) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1108007568553853078) (lf 12818645000) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304224719085) (lf 1099008059235991647) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10268893319) (lf 1080973869248479299) (lf 828753596807315494) (lf 10268893319)) (node (lf 11585104751532957909034) (lf 1008923970718318636) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1925351) (lf 1098959680724262932) (lf 1925351) (lf 1925351)) (node (lf 3490065) (lf 101162049536008) (lf 3490065) (lf 3490065))) (node (node (lf 778273) (lf 79169132593168) (lf 9002893911361545863218) (lf 778273)) (node (lf 8486430125394151096454) (lf 1135007169977516086) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389533805) (lf 860288695843356722) (lf 8389533805) (lf 8389533805)) (node (lf 3342663) (lf 8707610877302113878028) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074183301) (lf 1080953530431176720) (lf 765693306419363860) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 8855256894083166552088) (lf 909835982286176326) (lf 90068884478223274941366282)) (node (lf 6510206993) (lf 9298167937122211463254) (lf 6510206993) (lf 6510206993)) (node (lf 16577650871) (lf 1099000917913403462) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706439) (lf 123156241842228) (lf 801730899799851044) (lf 13892706439)) (node (lf 64324987412501) (lf 7896134290838605381660) (lf 64324987412501) (lf 64324987412501)) (node (lf 67626206978131) (lf 801717705861644300) (lf 67626206978131) (lf 67626206978131)) (node (lf 974959) (lf 747678904554258440) (lf 974959) (lf 974959))) (node (node (lf 101715094462613) (lf 1135024766928781398) (lf 9003074048749571244070) (lf 101715094462613)) (node (lf 139100906021021) (lf 9150485876150976970798) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693637) (lf 1004413778584485924) (lf 7315693637) (lf 7315693637)) (node (lf 3195173) (lf 1098986069003108360) (lf 3195173) (lf 3195173))) (node (node (lf 1564823) (lf 1008885487811166224) (lf 945859288189517880) (lf 1564823)) (node (lf 57730333745221) (lf 9150593969139103825978) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584210991) (lf 122608164470840) (lf 7584210991) (lf 7584210991)) (node (lf 3293529) (lf 801717705660317708) (lf 3293529) (lf 3293529)))) (node (node (node (lf 40133852274697) (lf 1080953530968047640) (lf 828743701471100948) (lf 40133852274697)) (node (lf 1351139264859291684) (lf 8855337958876459368472) (lf 134148203970648) (lf 1351139264859291684)) (node (lf 12470404365078690807826) (lf 129755190755423) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 136905708437688) (lf 115455097012306) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12013707411) (lf 900827140340645946) (lf 1062952877159186468) (lf 12013707411)) (node (lf 101717107957927) (lf 95661001654316) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321693) (lf 105012756447244) (lf 6510321693) (lf 6510321693)) (node (lf 1958111) (lf 882795691481792520) (lf 1958111) (lf 1958111))) (node (node (lf 10537361547) (lf 684626311150501904) (lf 1062952877561839658) (lf 10537361547)) (node (lf 1441222253865320480) (lf 123151745286196) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16040911047) (lf 860285396503117862) (lf 16040911047) (lf 16040911047)) (node (lf 3408175) (lf 1099008059235991560) (lf 3408175) (lf 3408175))) (node (node (lf 10805813401) (lf 8855401004873196158992) (lf 909828285973217336) (lf 10805813401)) (node (lf 129207314800843) (lf 1080981565829988416) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132323242088) (lf 107764958855236) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3260777) (lf 103363489005580) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 76972794019852) (lf 1138821)) (node (lf 10773348927599370608674) (lf 83566373732376) (lf 1062960575351193674) (lf 10773348927599370608674)) (node (lf 892997) (lf 8855419050058031251528) (lf 892997) (lf 892997)) (node (lf 2007157) (lf 909834889686761540) (lf 2007157) (lf 2007157))) (node (node (lf 7453250302387237781643) (lf 4496719916) (lf 81370840498196) (lf 7453250302387237781643)) (node (lf 16174669969) (lf 9298239960631389061144) (lf 16174669969) (lf 16174669969)) (node (lf 48934106587207) (lf 108858027065352) (lf 48934106587207) (lf 48934106587207)) (node (lf 9298289549712696230074) (lf 14966128732) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537312403) (lf 138551552344128) (lf 1062939679261524004) (lf 10537312403)) (node (lf 66524816023605) (lf 123151745286188) (lf 66524816023605) (lf 66524816023605)) (node (lf 843877) (lf 909808494965243924) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 1098971775351734280) (lf 3162371) (lf 3162371))) (node (node (lf 103914654638229) (lf 79169132527632) (lf 828760194145517618) (lf 103914654638229)) (node (lf 98531217821732469624815622) (lf 1080987063388209204) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16846266603) (lf 882810541734133802) (lf 16846266603) (lf 16846266603)) (node (lf 3440961) (lf 7453223273088327909388) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409359877) (lf 783715955024183312) (lf 6272640663966070390804) (lf 1409359877)) (node (lf 15503646887) (lf 900803493190074392) (lf 909834883042984004) (lf 15503646887)) (node (lf 999912930287337614) (lf 9298140911126400680014) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2023543) (lf 945864786217418822) (lf 2023543) (lf 2023543))) (node (node (lf 3154255887) (lf 900815593925050414) (lf 846770199440212004) (lf 3154255887)) (node (lf 133603213631667) (lf 1116978477548339228) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332287348761) (lf 134153237331976) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153060609606975724) (lf 765688905285599240) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14429642899) (lf 1117002671837872200) (lf 103365233803302) (lf 14429642899)) (node (lf 103916399648923) (lf 1080983764853276716) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990891) (lf 1004396186398179364) (lf 1990891) (lf 1990891)) (node (lf 3293461) (lf 108864268189704) (lf 3293461) (lf 3293461))) (node (node (lf 778263) (lf 1008885487811067920) (lf 97862709608498) (lf 778263)) (node (lf 4899528773) (lf 9150512902146787754038) (lf 4899528773) (lf 4899528773)) (node (lf 8389500973) (lf 891817741525762098) (lf 8389500973) (lf 8389500973)) (node (lf 3162451) (lf 846770197829599244) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1105927) (lf 783715955561054232) (lf 9002776801278559600660) (lf 1105927)) (node (lf 129204361715851) (lf 8855274908481676066840) (lf 1062958370959097926) (lf 129204361715851)) (node (lf 598033) (lf 9150593986731289870426) (lf 598033) (lf 598033)) (node (lf 66528306077785) (lf 122609103208522) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1140973577) (lf 136352529055796) (lf 846777896021721124) (lf 1140973577)) (node (lf 64324987297813) (lf 8043744272225569259548) (lf 64324987297813) (lf 64324987297813)) (node (lf 1126021967331868874) (lf 882810539720867852) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105595) (lf 103364025286664) (lf 2105595) (lf 2105595))) (node (node (lf 828750302635278484) (lf 1117012565295038554) (lf 9002812842170206535722) (lf 828750302635278484)) (node (lf 138551150198940) (lf 9150548926545760272430) (lf 138551150198940) (lf 138551150198940)) (node (lf 6778560549) (lf 90166329540644) (lf 6778560549) (lf 6778560549)) (node (lf 3326245) (lf 111056580591624) (lf 3326245) (lf 3326245))) (node (node (lf 8191210140627507527822) (lf 8043681215233716191248) (lf 1062952878501363768) (lf 8191210140627507527822)) (node (lf 5973286921) (lf 981894675969933376) (lf 5973286921) (lf 5973286921)) (node (lf 16175194343) (lf 1004413779926663224) (lf 16175194343) (lf 16175194343)) (node (lf 3244381) (lf 7231952416195958210572) (lf 3244381) (lf 3244381)))) (node (node (node (lf 9740205143287027277830) (lf 89620667072540) (lf 882808890990297108) (lf 9740205143287027277830)) (node (lf 25841409253391) (lf 8043708241229526974488) (lf 129749620686940) (lf 25841409253391)) (node (lf 16309215443) (lf 105013292728328) (lf 16309215443) (lf 16309215443)) (node (lf 8389615731) (lf 1062964968028889170) (lf 8389615731) (lf 8389615731))) (node (node (lf 12013756563) (lf 1080966176089964602) (lf 882795693897973796) (lf 12013756563)) (node (lf 100617327796375) (lf 100059182432300) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 122604942589964) (lf 1826911) (lf 1826911)) (node (lf 8658067577) (lf 90166933094408) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111123) (lf 7379382255796850196496) (lf 8707746001783609655338) (lf 14698111123)) (node (lf 614467) (lf 963880277192015924) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 105015978278950) (lf 15503777959) (lf 15503777959)) (node (lf 3375413) (lf 6567707499954620760076) (lf 3375413) (lf 3375413))) (node (node (lf 15100813465) (lf 8855419019271705673744) (lf 1062950674377670712) (lf 15100813465)) (node (lf 1053962173398212802) (lf 1117012562409111616) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1990771) (lf 122609104027722) (lf 1990771) (lf 1990771)) (node (lf 3285391) (lf 7305793435686459179020) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1098955282677825548) (lf 1138823)) (node (lf 15369281669) (lf 963853888912719896) (lf 129754989428824) (lf 15369281669)) (node (lf 892941) (lf 9150593976835685220424) (lf 892941) (lf 892941)) (node (lf 13724936103172250681444) (lf 107758515585092) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1946296333) (lf 102259078152236) (lf 1098959680724238356) (lf 1946296333)) (node (lf 32439284441139) (lf 900805692213264412) (lf 32439284441139) (lf 32439284441139)) (node (lf 103367511432038389123694614) (lf 122609103093768) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14020102025499227619436) (lf 134148203995228) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10537312389) (lf 963880284506996808) (lf 8707628905994274553894) (lf 10537312389)) (node (lf 11511308765289750364184) (lf 963880277192015916) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 843843) (lf 81370236551188) (lf 843843) (lf 843843)) (node (lf 3285391) (lf 97863514603528) (lf 3285391) (lf 3285391))) (node (node (lf 720662262378037388) (lf 1080943082922672144) (lf 882808893003563058) (lf 720662262378037388)) (node (lf 127008023060679) (lf 1135039055815114804) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943787) (lf 105014769680426) (lf 16040943787) (lf 16040943787)) (node (lf 3547567) (lf 8707601870102859120652) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 107212047908880) (lf 747678907909849108) (lf 2483134469)) (node (lf 1515687) (lf 1080947480969248792) (lf 107759119564868) (lf 1515687)) (node (lf 647241) (lf 9150666037728258162766) (lf 647241) (lf 647241)) (node (lf 16712130803) (lf 108858027212870) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301985295) (lf 1008901984982138926) (lf 765702102780821540) (lf 5301985295)) (node (lf 1089971177395601554) (lf 1008892084880932892) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 66526963769417) (lf 666609717040283660) (lf 66526963769417) (lf 66526963769417)) (node (lf 1139548161054703804) (lf 882782497342062600) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 7896026202252887867526) (lf 1008919579315667022) (lf 8707745999584586399782) (lf 7896026202252887867526)) (node (lf 102816351084699) (lf 1117024657037197356) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990819) (lf 105015978262564) (lf 1990819) (lf 1990819)) (node (lf 3375389) (lf 12617318408) (lf 3375389) (lf 3375389))) (node (node (lf 1319055) (lf 819734301314039824) (lf 97863514947634) (lf 1319055)) (node (lf 7047028807) (lf 8855446061760190873654) (lf 7047028807) (lf 7047028807)) (node (lf 1135039063399416036) (lf 122607492595762) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359063) (lf 765688908641288204) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4764803079) (lf 837753098071392280) (lf 801722103438393364) (lf 4764803079)) (node (lf 1053937981793255562) (lf 1008889885857677336) (lf 1062960569982320714) (lf 1053937981793255562)) (node (lf 7584096329) (lf 9150666047623862812768) (lf 7584096329) (lf 7584096329)) (node (lf 113643749955258445950943288) (lf 122609103339594) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10805715085) (lf 100066497396790) (lf 828752497564123172) (lf 10805715085)) (node (lf 1499191) (lf 8855419025868775440412) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 1004411577950584844) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105535) (lf 81370839941128) (lf 2105535) (lf 2105535))) (node (node (lf 1269787) (lf 1117015863829921888) (lf 828755796099006506) (lf 1269787)) (node (lf 516151) (lf 100059853537332) (lf 516151) (lf 516151)) (node (lf 16443547845) (lf 122606553104420) (lf 16443547845) (lf 16443547845)) (node (lf 3309863) (lf 6980042760) (lf 3309863) (lf 3309863))) (node (node (lf 4362346525) (lf 9298059812248247402512) (lf 882806687940509752) (lf 4362346525)) (node (lf 13490503876) (lf 1135017065582231616) (lf 13490503876) (lf 13490503876)) (node (lf 16040911055) (lf 105015709237304) (lf 16040911055) (lf 16040911055)) (node (lf 3490145) (lf 828739304229896204) (lf 3490145) (lf 3490145)))) (node (node (node (lf 5033271307) (lf 900827138327379996) (lf 103364025974804) (lf 5033271307)) (node (lf 11142328850567594852366) (lf 8265105198911463276568) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16309182611) (lf 122606686879752) (lf 16309182611) (lf 16309182611)) (node (lf 8255332411) (lf 12818546776) (lf 8255332411) (lf 8255332411))) (node (node (lf 1220629) (lf 1135014320964337722) (lf 891802893152731172) (lf 1220629)) (node (lf 9076653869361651925158) (lf 113254932578348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778319) (lf 1098983321835044876) (lf 778319) (lf 778319)) (node (lf 8658034801) (lf 103365233393672) (lf 8658034801) (lf 8658034801))) (node (node (lf 1286173) (lf 8855121781696298680336) (lf 93464663097386) (lf 1286173)) (node (lf 1663171) (lf 1117002666804314164) (lf 1663171) (lf 1663171)) (node (lf 108807751488355205487820872) (lf 1004411579695415334) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3408183) (lf 666609716570521612) (lf 3408183) (lf 3408183))) (node (node (lf 303139) (lf 9150593946049359642640) (lf 1098979471933636664) (lf 303139)) (node (lf 8634058124478159274122) (lf 1117024657037197376) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7718199347) (lf 14966816856) (lf 7718199347) (lf 7718199347)) (node (lf 3424627) (lf 882782499758440460) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1204363) (lf 3359103) (lf 6567779561946705330196) (lf 1204363)) (node (lf 56628540203047) (lf 1116976278525018136) (lf 134153036005468) (lf 56628540203047)) (node (lf 7315628045) (lf 9298276015816687157320) (lf 7315628045) (lf 7315628045)) (node (lf 139104933028083) (lf 107764958167108) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 86321394720901) (lf 117658683621420) (lf 6272640672762163413028) (lf 86321394720901)) (node (lf 32439284424723) (lf 1080949679992438812) (lf 32439284424723) (lf 32439284424723)) (node (lf 135804116066455) (lf 14965997576) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025498824900700) (lf 129757338239080) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 5838675991) (lf 1008916274136809539) (lf 8707664934791293583398) (lf 5838675991)) (node (lf 16711622809) (lf 1135017065582231596) (lf 16711622809) (lf 16711622809)) (node (lf 1925349) (lf 1062954525352886292) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 882806686598234120) (lf 3211529) (lf 3211529))) (node (node (lf 846764701413179532) (lf 7600842263873569800208) (lf 1062952878098710578) (lf 846764701413179532)) (node (lf 118211393151111) (lf 927841584031465526) (lf 118211393151111) (lf 118211393151111)) (node (lf 9224444023324234301610) (lf 105014769811498) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293509) (lf 6789149493632830849036) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630814725) (lf 981874338628845584) (lf 9002758786880050085908) (lf 4630814725)) (node (lf 32438747504683) (lf 7379517368183718068248) (lf 1062957271447470148) (lf 32438747504683)) (node (lf 6510207049) (lf 9150566962934502342742) (lf 6510207049) (lf 6510207049)) (node (lf 16577880279) (lf 108864469794886) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892722831) (lf 109964249595956) (lf 846774597486788644) (lf 13892722831)) (node (lf 31339638579221) (lf 8265042150715703230492) (lf 31339638579221) (lf 31339638579221)) (node (lf 12691900407449987498056) (lf 1004392886252634124) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1056863) (lf 76972793364488) (lf 1056863) (lf 1056863))) (node (node (lf 48932092846101) (lf 1008923977362178134) (lf 1062940778773020710) (lf 48932092846101)) (node (lf 9224227824150620029098) (lf 1008901980485484590) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852597349) (lf 891817740586237988) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 107758045659144) (lf 3359007) (lf 3359007))) (node (node (lf 1269903) (lf 8264979093723850162192) (lf 1098976173398753330) (lf 1269903)) (node (lf 57729259986953) (lf 8265042167208377647162) (lf 57729259986953) (lf 57729259986953)) (node (lf 138554371817700) (lf 1062954527366152242) (lf 138554371817700) (lf 138554371817700)) (node (lf 3178841) (lf 6789203536828359393292) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11208417415) (lf 963859940656201752) (lf 846777894947979284) (lf 11208417415)) (node (lf 59926403964965) (lf 7600959361861928157208) (lf 1062960569982451786) (lf 59926403964965)) (node (lf 12396716473472877395984) (lf 12819333215) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 141303956283577) (lf 1098989367538212938) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5570207763) (lf 1008913531129298998) (lf 882808892064038948) (lf 5570207763)) (node (lf 93696104730989123407855654) (lf 9150593952646429409308) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369947) (lf 1004418175020449804) (lf 8389369947) (lf 8389369947)) (node (lf 2056383) (lf 765702099425329160) (lf 2056383) (lf 2056383))) (node (node (lf 6107144219) (lf 1117024662070427760) (lf 882808892466692138) (lf 6107144219)) (node (lf 1564847) (lf 1116992771199516724) (lf 1564847) (lf 1564847)) (node (lf 7449944167) (lf 1062972118612672548) (lf 7449944167) (lf 7449944167)) (node (lf 3375405) (lf 129749620588552) (lf 3375405) (lf 3375405))) (node (node (lf 6509830169) (lf 8855364976076177129488) (lf 9002893914660080746552) (lf 6509830169)) (node (lf 1646788) (lf 1080977167783411776) (lf 1646788) (lf 1646788)) (node (lf 1974385) (lf 1062954527768805432) (lf 1974385) (lf 1974385)) (node (lf 3309923) (lf 891816089708183564) (lf 3309923) (lf 3309923)))) (node (node (node (lf 10403029131) (lf 1008895937198424092) (lf 882786897804951572) (lf 10403029131)) (node (lf 16040452267) (lf 8265123213309972791320) (lf 16040452267) (lf 16040452267)) (node (lf 16443400341) (lf 105015708942344) (lf 16443400341) (lf 16443400341)) (node (lf 16980599019) (lf 6980100184) (lf 16980599019) (lf 16980599019))) (node (node (lf 29139004465157) (lf 119859854393408) (lf 945846087607533604) (lf 29139004465157)) (node (lf 1515577) (lf 131948911951916) (lf 1515577) (lf 1515577)) (node (lf 1827023) (lf 860278798225293332) (lf 1827023) (lf 1827023)) (node (lf 8657838145) (lf 103365501861896) (lf 8657838145) (lf 8657838145))) (node (node (lf 10478164982626875818004) (lf 702640710196887568) (lf 1098971775352143914) (lf 10478164982626875818004)) (node (lf 15369576645) (lf 1117005965339246644) (lf 15369576645) (lf 15369576645)) (node (lf 13282196226605860044872) (lf 122606687289382) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3359035) (lf 9002677717688710758412) (lf 3359035) (lf 3359035))) (node (node (lf 1351843) (lf 9298275985030361579536) (lf 107764756742212) (lf 1351843)) (node (lf 614413) (lf 8855365006862502707272) (lf 614413) (lf 614413)) (node (lf 16443662547) (lf 12819333224) (lf 16443662547) (lf 16443662547)) (node (lf 3309941) (lf 909804096448970764) (lf 3309941) (lf 3309941)))))))
set_option maxRecDepth 524288 in
private def p35144 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4af61b992bca5ef13ec97b428986be0a2221ac4ff0869094e101825284af080c12b4255840609521c2c3730709133e27d84ce87ef0ddc1fb43f186ee0fc21f7c37707dd29261028a48885f13fc217442d89fe10b2219c4ff08650bde1ae82f685f70d7417d42fd86ba0bf21a2c35b06890cfe1ad833e867b0d6c19e4231840208c212cc20304b10ace10282b2856f081415b447986f211e21d4c375075112a627e84a8894f13f425344a589fa129217ac35d05e90be61ae82f88577081415d42b5840a0ad215cc2050571096e101825a87570dd41d543a786ea0e9a1d1c37507450e961ba83a487e70ddc1f943f586ee0fd2250c4fd0941128e27e84a289af13ec26b44d389f6134a268c4fb09a1135627d84d4a51b0ddc946450b89f2142a284c4f90a114dde1ba9376a6eb0c749ba534384064d0a961c4fd2585067e102819ea58f0d74963538582861f54399c8090e654e0e089814c8e831d040d853818a5218b23ddc7d90f751de640487788fff18641be879f0ffd4dfe06e9360a6fb09f40428256a6f71cbc3ff456d8ada198a9bcc5b30b6a14e29bbc0630ade0eaa062c0c5018200a21bec36b06f94dd61ae863d02520be29b9c4f10dfe141a9b8c6810d651cf63cb873ca6bb07949ae536f8d060cfa9b6c5cf0b9a14e29b5c35d02520bd29b4c7d5100f202440353679d9e3ad40bc8f34a6cb09ec12a53638da21b64357536186d600f4082932106f94d7e27e8643072e129a9aec4f10dfe141c9798366a6b70ddc2ce853886830d6c1a0535983664d5e0de814aa5974b2c0f381bd03314d562b685690dd50aa60fe82a8a6a71a0c1a052ed8e064bb29a8c56100ae4d3e2be934d80da4d2e3f487238fa21c8a9a4c0af04f10d0e1ad8342a68f0d6c3418342a68b05a40cd53438b3a023412c53418dde185434c533f8a8215f299ec1fb00ea091299dc5d90baa14e299cc1fb00ea0922286c70b0a194cde99b9237077e489a99bc3cb0766493299ac4bd18094cce25a84af0966305a77ecefd028204f47b84efd9fa604ec7bb4b6b96d63bf47fa840320213bf65b58efd08023fe2801c3cb0a820df277ec40716d7400c80084191fe12d7e20a841107fe48ba5abcefd208604f48aa4a2b947a28ac5b58b5706262d7a5b5c30706162daa515ca3d147228ac1848a2ca663011c08c532f8db21b3c334532d82561292995c409080a48fa994c1b3037a053210cc1ff04311e7e3e8879ea64f06cc0de8152a64b4afc082472f8fa21cba10cc04304314c8e2a886ad0c594c863d087318f121cc298fc41908363b0298ec51f0a421a3a218c4f9017e10c298dc6f506c94c6697e87010dd54c5e1ba84ff09fa0eaa98ac141027a4182989c13d02094a862f980dd0c364a84155476990221da259ac5ab0b4e2cd2988c1ed248b02fc06c415582aa15342a4924482ab43c42a290f282a305440da8154a61f03cc23c42e186ae0b82986c71f0f3549d61a99274a6170dd402e80c907554c2604183f0a60f05ac0b383f0a60b13f42e0802902ca073a981c78b0ecb20843b253018372072c06c473990321ce297fc12b02a54bf633f867d0a7102ae2ca85dc814f029c00780aaa5f7020c1f952a789fe032495352f981060fd297bc68508e6134a97ac5910b754bce3c987d78fb21f5a978c041255600a2977c35b0d164bb62e686eaa5d713ec1ad868d0dd54ba60248384a5cf189c359419f8c1603cc15b419d833a06cc0cf52e58a86084a971c21125c301ac96fc7470e3f204c38f52dd881e47ba96dc13900d94b661fe91e4a5af1e641be466b8d061baa333c66b0da2199a96ac7030d5d4b4e96691d70aa64b468f7841323d54b3e06680a4a59b10348f552cb83ce053a3f6c8030fd94b260f68152a58f191c09a82f8a58b182434682b8a587191c09a84a4a583041c95fc74b0e5b1fbc39652bd808a0e1295dc7350fb2203295cc68109a54ade04080a0a56b13e428652b186ee4ac2959d2b302920462959d2ab039e051c08c52b18b3a02341f952af810209ec12b52ad8232007c95580d701414aae07280e3039d4aa624f8648a5431da440887f88ea34a843a852a78bb610c235cc4ff0bb610d235bc6b70d9e1ae2952c06100514a4610292908eb313fc218471b8e361d623d1c55925351c4638887a2a5471e8c950c8110fc51d6e408875a8f6304ac0e7476d8fc61fe43b647178e2e1ec23f2c56107191c5638a87e48edb15f428a86168ed71c5c3b647538ea6204c3b5529f90261d4a94ec8110ea14a6e0ff8218a533158c2be529783d2027c0cb45c1825e04cc01445bd8b82147c2de5295826204b40145293824e04940144ba58d0205ac269436786a60d9a524c0e7056d28f65248ba506220c1451e4ba594922e941818a5a94930c3c180830d14914a460738601056d4a3e0da81bd0335479e94791d9080a479a947c40908364752946c16702d60fd2945c1b7037e066a944c2e706414a1e94391fd079a4802943c3c507863cda108c1f704214a0e1008529055e08c2940d28325014a167e08f89058a3fb2941d28321d20af48d0528385820b2c85f5281a19e461416291d0a4ff305422989d2a4fb112c227843713b949ee226845108762ff293cc05b00be073a93bc3190252054201ac03524ee00b40188f68a4ef00d476280371d5500d6017803500763ab293ac1e506c9) (ReplayFast.packedGroup 6 0x4d1c9be92e304ad517e1a38bc70d7b08fc134875f0ec61d943c882770d7a0d9aa2ed45d13c210fc4ea545d88b2111c600545b8872114c22589caa8af515c4fb845113f551660b49352a8af114c22a8c56a8ab0c044de537d837e4df41a15453821a0454014545188da1292a22d44502de0acaa27c5510c59513602a8226a897071417e5445833e511415a54498b360962a23c6730d351e163c2817ea88b18242695443825a0bd2a20c34b033150fe0b2810f032d50f614b8328a877039c1595439826a129a989c50726261a62a1bc46d0db2134aa1ac37906ee1342a19c63505c150960b984d4a813054c0a8811525254f5e00c8118a79b1b3c36992d789aa2e460df87588f0b1cec3c24b7f80aa158c96b4b77837e1352557c7150a3526ce23692c28ebb092402a800b0eb903e607c93cc919f1c543cd48cd955e26cc9f78b9127b2233c46693d703d250945bf80bf0ba210cc2258b77072a50c404e809f281150c60f49244a84b2abc4d993ef08722e429ebcaaf27ae26ca5cacfe701a23cd24d9cb95155e11544d981e908a2142c5c84aaf955e50945c8942f83e2142aa12caaf08a25092a16c7330f1e0d92a15c59d0eb150a60f8850c955f26cc557845508a62e545c88b998e061422557c9b3155e4f645cc809709d6029c7f354278e161422a12c2911729508e094814ea84307c49f853c584ae094c2ce93c4a83f0a442de541d8aaa4a6aa0dc395086550661b394178302505639d8792a7ab4f541be54138c0a1922982c09f260950460b281670051503e08e8144a81b0bbc15b540b82d24d1aa04c029280f05940878198a80b1b4436c86b4a80718fc37554018c0a1baa9ffc5cb04ed4ff6023929aa7f715f49fcc7150e8d4fde2f987daa7eb134c36c84a4a7e71c3c3a28214a7e31c1495a53df8b2609529ecd3df05224f623d8c4fd0f614f669ef93d927af4f5c5c893ef8e164e1a9f6c6f527d70d9c9f4c69b27cf1fbc3c653e58222042c01453dfa7b24e9c9ef53e38f7212529f0c705270d4f7e5ca845117214f760898150a7b30d449ec8b9127b71c1428453d988a22e5414893d788a626ca9eac74f0f414f4e0e2814aa7a34a5417d53cf8d1a135a9e6c15902fd4f2e23684d6a79304a417c53c78a420ada9d2c0410145132e2d386f109d6057c33983e30d364e9426553c582ea13523a0c7390e811cf639e881ca787058c33d832a9f6b3ed41319178a7271d943bf939304ed4f0631186aea77f058c26553bd836e07140a653bb82520bea9dcc3930a714ede12f8f5ea76b4e441b353b3823e05129d8c6f506cd4ebe0b584d4a75b15bc1d453ab837e03629d4c15f09c619cc26553a783d6142a9d2c78910354e8e356848ca743079c0898196a73f0e1c1eb539d82ea1a3426a539b872210ba9ccc39108661b84253539783ae4e5637e8366a7271b0c19553918e4e1e4a9c7c1e50dfe0d9c3c6876104cf099420b8266a71b0d9c13587630f214e2e37f8366a713020c05453838d0213523fac7950fe94d960f892b48e6b1cd43c953518b9609e29a4c7170f394cae33984c8a63707140a953138fde1f4a976c1ef25694b9e3cf873ea5cb0214971c08d0eb14b5e005873e8fbf06c43ef52af8ba210ca956c1e727054a862e885eca0070e44253482589d2141a411c0f30c160ae2410c7ef0d3d207e2a592d6903301049564817877e4d42409c1fd2541204601892e28edb14fc3b64809805e4c4a401c40b26551ff601990028cff19fc97647f784024d923f9c35926911f961a9931a8fb30db43f247d183ee4b923e6c6390cc11e5e38092e6871f080c95742a583fa0a92106c1f7041909de1ac8276849307ec124424783f6091a1c5c36d07150d5e1b6838e85c70d5c171422783f2089a111c1f9044508960fc8224844307e4110427986b209e2139c35904e50b961ab82e485bf0d5c16f432786aa0c9a13ac35904e9084e0fb8212841f07dc107424583f6091210ac1f704290aae0fe82aa854f07f4153436586a60d921b1c35306c50d861a9836088d30dc4234438d86da0e32232c37108c9119e1b88466899713cc26547958f2e1e523c3c7970f0d1dee3cb877a83631f640d8473b8fb21cea3d4c7d90f511e263ec87cc8e4f1f6439347358fb21cd23a7c7890e9d1c963c4872480171f4400547c78fa21f1a3d6c7d10f591ece3e887b28fe31fcc3f847638fe61d8a2fcc8090bf11dce40487728f7320243dc47ef9032205a3e5c8190f951e0640c87808ee320643b8476190321d823eec8210fb91c6641087188f6f20843db477f90421dfa3bac8210ee91f863f787fc8f8b1fbc3e2477d8fde1df23e7c8030f9d1eae40187aa8f83204c3e047db90221f6a387c8110e1d1ebe40887ae8d9b209436647df90461b323eec81f0d9917e63fb85f88a371f7428d47db8fb6146a3a1c7e10a351cfe3ef851a83631d0c0d847198e7e06c2005c71900151c4e389800a8e1f1c3c005432986aa0ca2195c3550655132627984c8892713d4249449789ea125a24ac4f50929109627b842488d70dc4235450789e2141a9bec20326f94dce0f29372a6df0d6c9b752b989f64ae2286c4f90a194cb627e932ca6b7080c9ad535386b64d4a93ac6ff24e94c1e1bb9306a6130ddc984530f8c164c3a97cc37725f14e1e0f592b4a58b081496252fb86ee4bea974c37325d1)) (q (ReplayFast.packedGroup 6 0x15f43f387e129e235246a18d5b1a6211f420394e11a2953c61de85610afa1fac3a7835d0062205c3e8813902820b14a7854f79c7e34fc6d78e45006217cc162864f0c3236143e854f5801a0e12a79c031005e33f2a78c3211b4d53be3a28212a9ab0f74974537ba9aa31d2404c0dd058e53849bd8808a9c314fc16394e0a9db08dca6747a58e2e1e929fdc54327f61f42a75ca8309b22a22a74c53f0afa1f9c3f0861709ca137c62754e7895e313aa72c54d058a084aa71c4b5097627924f4c9e912f212bc4fb4857a5be0842429c0dd03fa0d6c1ae806d0e3a1c84387872d10a6215c14b810492d725ac184896ca963037416194b0a9c317cca5f54df827a29a2a6ec54d1d41536e3d9874ca9b3002c3a654d583961ba4a6984330dae06e4a6a804507024c0495a945ba8b649f45fe843d13a1535e36f81c108f6134aa6ac38507ba534e1ae835f29a315bc0318230a99f533ca688e870ca239f2a68c6550ca63a82a67cdd11bb6193c6f254cd80760b2409d94b0a997164497c54c9802e028aa63c74f04255316a0a817ea9870504036438b8ac20e2aa60c3c306f952fe32786188fdb05dc3f654bd86b60d74079860b057552ee2c885b68fdb1a441a745b18fda16c2a54cbf706162e8a6c5c35b06be52ca6b7c35b06be4f7a694c193069133fe2ad821898eb35bc67f8d8b18ea34a41ad81b9038252e4a5d86df0dae08642ac86ae9b1731d46948d7d1add360e30082b49afb35ac6b9c35b03720704a5d4d6b8aaa086267fccff06b631d469480470dbe1b5c94d85551ade359e357834a99ff31d46948cc1808e1e8a63accc11ad6359c6c182c51b160b0c67f8c75006235f43a682110a9e12046b94cc19ad6359c6c182c51b1635bc1618cff06b60d241a581930d5a33026becc75006235f43cf94a91ae6153ca4a54a99ad6359c6c182c319fe0b14a5454b78eb20eaaa4ac3c906f9360e6c18543292a35cc01f87d10e9a1e7c1be83c71af952566c194b719fe525401d87d10e9a1cbc0828d7d027a31d2a5dc197069152e61ad834aa96f360c36b86e50902362c6be8661296b193c46654b38102094aa58c105257e1f42a57c64b064152b61df856100ae0d5aa55c03b020a4afc10954a98902362aa53c3b10ac24cfaa52c03f28d5528e2fb80e108d152860e381b902a5527e36b86e50cd152765ac8a2f060e2d8aa4dca2b292f1b5c37286649ad70d6c1ae82b5056650ec30080db19fe362c167803b0a9a084c3a6874b0e5e1f8408294970272192c1908a2b1ad536163f0874a998336141318cc0a9331ab41a5549786b60d7415a85ef0c0218646c5549586b60d7406d80dd0566359a249c4b50925524e0918635052e0c0417087e529231dd43c5548fa91e52445fe844913a1524622e84451395523e4e98bff088e3052a00c6092801523633a869aa91700ec10654898aae4af2a43c6230c564ceaa42c1b70eb1520e0de84d6a90304ac0a6547f878e4cfaa3ec06d25be084a952c1cf01da4a92a3dc1750d1a134a989c6f3262551e605c80bb005151de3849386a7234e441b240938126056c0c0547582ba19d419454738c8a0bf2a38c709256951be31a812305c5124e08f8631092551ae2a7837c989712ec2578c4aa5e3020410192f0966b51ac59a8b30a8db0c2c08e863305c551ae59a85af18b14cd699a91f50ca649ca99ac64f0caa47e253bd333151229942588a76a6674ccc99a8c44a8cb2ccc58c84bd143529ee53d9464a8d351a4a3584ad1822136c60f546b957613a46055469896e12ac61f84db189529ee25c8a7aa8cf04d4254414583be0512a32d457181212ec5305457895a12bc5344a7b896e12ac53d522f8c621962078cb6b100648bc20e925c81db03c407681ce95b7139427384d915b5506e51085a7143950362d58a8ea7c711b4250537d83ba1bd4186836493474df44d189f6a6fb114c9be538b8dea19cc26f93ea9b370d6c0b481ce9793031c2e8941a978f05a41a14605a50650320b1d3e10c0a058ca2b4b5384520a224afd3e30f1d058e30293e103d22f1c4ae895f18ae2cdca3284ff017e0a2c5a9943117ee024404f809d03ca50ac4e08bc9047e058c9c58c530f1a05ac3b082690826366c0e79293252a0c845159156978f0a2c22893e11666519c05f86052862024404e85ab178e2704a15c2570ba650aaa33d3e128ce30ce21d8c32a8cf1144a32d3e10c0a518e62b8439186d5186a308c5713f6111c61b5461a8c211742248c32a8c327dc22289e0a8bf176c0648432a867048ca1953c3847e4f0aa05d43b25014f6619592e306cd4efe0f28163847e19ec0b1938b26e30cac971c7810f1941260408762978f2fd462b8b3316a21d7c5e347638b26095a3afc5c7047e09a43af87630eca1e4413b81a527291816148860493e34c0c13b49c1868e502a35ec1e52715181635e945f0c0a268e21c89e08c0b1af4a2f89c9051a1c0c2e885ed0ba213fc0f289a313321c0c2d085b325c609544e0823f271e4e2c3c9878d0f121d841348091082a0ffc302937113e219ec9df46058d4a1ab49ec8d9b22fe1bac16782c52092453407386050571517e22986bca6e313fc5d2937108fe0672971c683068e4b8a35ed3e1051a27dc5fa86bd26fb10f461946bda7c22d4405781e116661c0c2e885ed0b4216cc04c945f0d7a2f1c34192e382d2) (q (ReplayFast.packedGroup 6 0x904288835d1b16363c69f82130e8a1da4152823f15dd1446a8a87450426144428782a90ea6088aa8ad29d0ed25452a97c03b0a9a54b410947198e321e2aa0cc1d7283154b61ad874d0e961cbc3f081070fda186aa60c54f298154ae16282c31a4954a63569522aa4f10646dc5525827a01b2a91c5512a4316442df551f8f2a203aa8ec6fb0cb2546e407879506c9546637d83649aa7354c69c551782ee0d226a9c40d1aa51c6e38d87a0aa2b088c28a82a8aa274a74112551184261d343978105027631a2a87c011003e0292a86c0170149542e0bb80a6aa13007c0515507a69211a2a80c40f1a3d53fe008801f015137461e08dd0a9fb0b3ca7f54fb86b60d74a1d54c7a98e2002a7cc5210a5e16faa7bc05500d953b61ad835d287653b2a79c6510c31530601f87d10e9a1e7ca6054eda97a0d6c1ae82b50c02122aa6dc2630421534e1df8deaa95f0d7c149537b80d64d2c2bd533f999e09746c752bb8caa15f2735ce6b006600b46674e6b990e00e46344e458ac215ea720c03b29e631ba71fc193015138be5ce830b17a938ae03a80771b1e39647074e098596084a63ac03306fa4c34035424198ea08cc1204daf80661e843cd87250e2a01b4185933e9b271c9403643578a4e16fa120c24106ae34fe69f85430a8234e269fce1f0a9e3562698c51d0a4e16ea1abcc7504820d5a646c11f245e24ae95d81428b47164497d43578b4624ac6468d311a7e34e40e381b906ae053269fc5a3191a24ac69c8d3129a634fc6ac83b106ae31c467e8d4d07b604f45174d319ab2358471588cd0c9e3532646c5a31256534c6988e3f1c120dac01f8daf191934c66989509007e084c3a6879f1b260df2715c6d70dca08dc3314deb80ae01b26d7c2130e9a1e7c3fe4d938766329a69ac03b027651f2698ce1f190e15841ae8031077e015c109874d0e8e1c8c38a806d0afa04e43258a2b06423722696c52f0c5924ae1ad9501125634b471394991bcd24aea8094d306ba24ac6ac8d3f1a620ec46c98d3518e200cc02b8daf1ac217cc69b94b90d220df43d0879d0e4a1f8403686171bcb04e4a574daf925634dc6a4c6ad29710d5e6a694d31a7e31c402b80331ab20ec42b08deb0f3211fc3888d49091e0d5a6c9c35b05823584a4c8d369257364c4958de5297236ba6f5d4d306fa0f2499b4daf807e534c6d74de5807e534c3568daf9bfe37ac1d8837d26f6320a495c03f29a639147508561076232bc02b8de506f9168ea6d85a32a0234b44958d59058a36f2495d50129a6364c69f8d5b1a6217cc4954d93aa020b1416582371b4d34b669c82c51b55168ea6d94d30b46382470f8d390ac2321c1df803104261d1c38a857d0ca208dc6e445a3a9b6534c2d185f329ee34b469f8e411c56534c720840329f6324c2c48e591b2534b6a7b8d2d1ab639ac6554d2da9ee17cca84892b98e215840fe836b0806350c72c8d2d0b1253b439f45a3a9b6534c2d18e3f1ab200fca7c82128b470daca69892b1a7e36bc72081f7007e52f471785f104261d143a6874b0f3e1f843fe861b29fa168c3ed492b8762541c4958d5b25cf00fca82492ba97a0ec42b0836b06b60d741af95091a9217c449582310a4e14a415d801f01ce096c67e8d2d007a07ec2c492e706f924ae1d8836b06b60d741af804f002e006415d8c710a5e1ff412d87991a5a07ec4955509807e0ec4a82d3d50425536ea6d9504aa0f540c6d55505a9fe5404a81c40f1b7d54061ad835d06be0ad41598529003208c2a7fc35b06ba389c6c18daaa9f31d343cf83af06f9536ea6d8e1f29ef3a6c20c8e8aa9b7536ca7c8c871956100c6498e59007e534c6468c79076253daa7dc03f06d653f40fe835b0e861d3c108825f29f64d0c63c54fda9a6158464654fb8dbe0d6c374835d06be53ec293859f0462005c12954fb86b60d7c12f825518f153e663894dba9a6536c7048d3f1c8238aea7c84031c5553e61e5803f29a639646c994f784be53c69ea8210a9b7536c69c8d5b0832354aa76c033077e1e7c1be54db8ac20efc02b80311cd6388ca6d87450e9a1d1c38887230e2a1f6403584490af5536e1ad87d104220b0c6838de70692098c0c98ccea6f700c42b083bf00ae0d7c3d0879b0e4a1c54035857b019a177c1494e6b80620efc02b836d0ffa1e643d087110e4a1f6421e806a9cb30d6c1af8e358b3a023412d4de586ba1e843cd87250e9e1c5403687d10afa04e4188864b06423792120d37b06fe0902604d4db08d12f0e01882c50fa124ae2b0836d1811090663a94d326f614ec2ad85570aa60d7c1ae851d04620d6c28f801704b6148400c82bb1256013c1208e7d1c6a0d6c1af825b1b2e35341df80311d0e07ec2b0836d178636cc16287d10e8a302638887db0fb2162c2c4842107e639625e1c5f31b6524ae6578cab191a329c6388c7918f616241b6856103ee097c2f982c50fb61d14107424186b60d7c12d94d3048232bc6558c8d194e31c463c8c7b0b120db42b083bb0c9e07dc2f98853955e15f2120d4d30dca071c25394f729da0902150d3f90af509061de86d70dca19841ad835f04b6071c0dc835d181224ac5a38bc3175a123c1508d591cd6367c6de803108fa09040a68d1b027a214a150c3bd06da0d6c1af825b0ac215f43f187110fb210841f994f11b8a3a946d182a10b121f6aa78c3bd0ac2) (ReplayFast.packedGroup 6 0x1b5437187a30472198c5428e991bb219441198dd903921b8c17d8d81177a0b646dd8dc781ce4f1c9fe4a85950a4ff42ad8bf119ea10646694bf183260d425dac2b706892a1636a86e3008e1e8c11c866319de564c5428bb51be213ec27f84c5261237ba5dad4e70a424ff2542c23909f631545f88dc703921b8c27d831306122a14acb8bb4ab330204054559784665502ac9c4f90376070c27d8cfb1996066c3288c5b18aa1374572557d861a3446a168142955f39c468584fb09fe32e469184079a324c242038d108af32abc2bc55379a320fec6884e719a1655346b58cb89abf0a442dc4d0b9a16552c20b8d5e9b87158c2b095549b431a5430b4d5f9a16348c6d08d5f09f613fc1f7851f27f918662f886189b43342c67795971b42105c69193391b8655f4738533989fa13fc2b185612b25370e27d84ff03ee150cabd95992672370c2c183eea67355ecacc80370a8654da754c01f0231370e1b8875b0fb64ce42fb85f10646370cabc8ea8ab3f0154408559d833604626d0cd0b2b2e55ec6d0841f1b39073637381cd2b370a4c11b8288ab33098c12e8da0ab2f552c685559581ce0462467c8cf06f9518632a9460ab27390c9bb8d889b5f0f2c6d755918b161f6aac5c5630ac2560e69593771a811ffe1e387fea5e7079437f836525e64dcaa7ac4fd09fe53d41d248538c9e214a74fc0552b15342e74f95829a0313f427f85630ac234049bb8d0aab1f13ec27f83b708462fea74fc4151d3d563627e84ff0ac615846bc93771c59383627e84ff0ac615846bacd7526ee3832ac5c0d118e9555627e84ff1afe4ddc71c550187b63032723c4fd09fe36349bb8e46a9cf13f427d95549d3f3a7c72980772b1654046778e990a7e1b54371847d1cd2198473d864f29ce0f4c65254e7ab120dbc27c84fd09f613fcac6848f1c7a4ddc6c08ca503f201542be87e30fd21c3c391846329ce01b2ac6c4fd09f613fc61f83e31849562e0168ca4ab1313f427f85630ac236049bb8e3cab0f1ab46fe55858b2616e274fce9f2b0734642048d109d3f120474f8e532a03101470e4e9f8902102420d8e129d1f039c15c4d158a9e345272bc6012a01159602c8565071933be72b8cef07fe105c74f4e5789f613fc9848e5707f63a3aac0c4bb18493a7e72b954b1d3d4e1608f81df095e1bcc9c285069b27364c3a143578a3a0d5aabfc04b253555f627e84fb09fe0fc41f7801f0a5e11e2abdc4fb09fe02342ce83f6aaf3039cabbc601057155d62288a72aae74f9c34b55718ab20862ab7c32d069555b627e84fb2aa155ae1968348aad30bf4190556799821aba504ca0b09b228229ffc0b727fd4c869908100aacb1f043cd4bf9939a30142238bf893e302dc2e589f0aac713e427e84ff2ac6279421c89d8aac7114c27c84fd09fe10f4610556188763082aafc6fd06c555760f286ff0ce6136c3f2955ba7ce1a62aacc85700e14cce32584f909fa12ec9995547aa96551c675555789fa13ec2f785f119be55560748478aaa712d45c1555186f24c3aaa7c2cf0425335e66b9377198555362aa93fcaa9713ec27f95498b220fbaaa3c4010836336aaa2c68d02ea0d0a9f5c6f50ce64faa9d6c0632759550e38386688cd71c0c335554186320bea9d5c1b32755538e20b8ef093d3538c4f454bf8a7e52faa9fc1f128e11ece191825888d31cbc3d98105096a11a2a9ec28d04ad54ee3c083289e1b09747865539aa720b141638ec4aa733b2c1678ee0aa6f1d1410855358a5e0962a99c7070cc254c637085ecaa5f193c25f552d8b2616faa95c5930b7554a62a18210aa2b16441f955118b3a0fd29fcd3f90421540e2b18055044930262f880e118122f0aa80c32d057153062b083bf00ae0e323d2c46b0f4a1f62a4cc58904c24ce2a33c563289939f62b083bf0af937461e885e50af536fe94f87129b4f022c04683429a3f191ca334d15807e0852686c03700623ada678cce7199a352420c8cf08ea74a7c3a345119aa653b43a985111b5234341618d049a1b153c01f82130e9a1e7c1be8d0387820f0c73e45118ea6354ca768dbf0a22340c6e8874b0fc21d34397854f007e0d6c1ae94c106920d2c0bb8691020e042406e81391b8a369c515864b0c3914462a7803f06b6540c28894991a3d14462888d152a021004a948d0c8a2300fc6e8874d0e5e362c1ad85111b4e545c084813f1b6537462a7803f0425144606e854f007e09043a2874d0ed21cbc3cf8107020a0df46e882d901ba090436b81b906ba144415292b52a2212e45ad551183721b5c95a835d1cee365c273823f160d540e6628cb51992037416195109b7f354c3a994ed1b7e352468194c12a0610346dc55039a925454a815527aa3e1962a81c40d1d29530668194c11a3536fea808dbf1a06540ca8a840f1d49545606e952e9a0754ac68182cf1b8936fea8a8d1faa4e347c1618dbeaa4f54041619526aa2b153c01f82130e9a1cbca80951501ba540aa8ac35b06ba041c0828177027254ca3a9cd5329da09041ad835d1b56333c683803b058603743a982d91b92379c6c58d8f2a2a54c4711825f042a1d343978107020a05dc09c952d1c4e54ce1a68627064154b601d94ed1b5603741618ccf1b16363c12f82150be654b2a98c0dd05863524713952f8be654baa8ac35b0a9a152471394991c451d4e01d82c301ba)))) (q (q (ReplayFast.packedGroup 6 0x145e2ae85630ac211ac6bb8d0b080e32cc112446b8ac61584027872b08d632146e183d3020a08d469782c3058a101c4298e472672562424084191c1911ae08282bd057e11aa027cdc30ac2158c0e486d509f206ec37184fb009e32140a9866902821954a759588809f04142b085631002013c72382cf047234ba027c6010ac61584ab68d6d1002037c6e1813d005e145c28c855d09fa13fc66b9377262e35046488d71009e006438e82250e1e0ae403a832d1ac932462b185612ada35b406f8dc3027a00bc28b85190aba13f427f9377262e35046b8804f00321c7438782b9065a359403d8aaf2b1920062b085630aba342c20382251002391c94882e7196635da400c0471a5e158c2b081050aba33ea395c4fd09fe35a2082c5610ac60414aaa446b808e34ba082c5630ac204146958e46820b15842b1850f0aba13f427d81051ada11fc23d85ff1a02383423c83c701b600649b09317027a3242082c5610ac611ac08288011971053e3138350820b11ac0a785610ac6157463b8d631a5e011c11a80df005e35dc0828d410e3e1caa6b1c5630ac231dc1e9850f0062084c3a6872f0e4601b40038cb900760412400c13d18ed1ffe6f693771ae11fe637386d50bd911ae70684610a1e121407b80471af634ba0a7c5630ac21ffc6b68c85029e011c69784071a160894aaa850f0a2a35ec7068aaf2b1a12047238d630ff220043d7874f0426000c23584c52b1135ee01f83c72a091ffe0a780471a5e101c2b18561190a555432a850f0a2a11fc23e8e471c1a00fc3ff4d699b624ddc6b4414f839206ec07b814f0ac2158caaa8c85027e1b8c36a86690caa13e454484fb15061364ac44d6d89fa13fc6bd93771c65358e287851529e5350627e84ff07464c5c1d6804f00d931de27e84ff19224ddc63b4d2b8c1e15842b186d50dc61984a5a955499f7101c6858225059632146598cd7846e35da659c04109fa13fc9bb93171ae2005c71f4c8589fa13fc6e693771ad931b627d94cb080e214c1118bfb190a164c0408257051631b2642ccef008e391c29f84fd09fe32cc9bb8d411c5a36c46ca8c9103ee0dbc2f9858b190932ce29f8d2b1af235a46b281f706de17cc2c58c77190b1d0c3a78bc290a7088c5fd8407008e342c67784fb0aba146428b850f0ac615846978e47044a532cac688531aee35a498b804f002e31dc0188bc30e8a1d34391879f00d603346368d6500f61c3c0708d7b08fa0df47064c6d80821b740e1859304b24adc0c9834090a733bc27e84ff26ee348c2b086dd03860d146948dec844b13f427f8cd68447342c67784fd09fe088c2b1856119ae33bc111856317f615842ae840700820894429819318da35dc98b8bbd802e02a2429c6dd03860d0ca1d82e71ae1089667785630b26214c0408259065a35c2111ccef177a101c0738bfb1a16088c67d8041190a363411281190326381a112c4fb29963984ab68e7506e2150c0fb8139196600c402a806d0e3a4a74112946704da0b5c52490490bde56446d24c8589f6532c730956d1cea0dc40208cef0a8607dc07386dd0386086c17388531c8e2924a1d8da5068617bc2c581930fb60464659871d027200c46f54223846e088a636c40705ce292429084ff09fa4ddcab694d50905214e1738a490a5e0e3a111cbbd080e342c6778223027231b44298593209202041368259065a35c4642803100aa01b41128cd3a53a1c72429c4fb299633bc2a181f72ada334c6bd8d791aca35fc1b885f10b16214a669c4fb299604e4677854303ee55b4669864f1b32393c7328c9f06de162c2f8803100aa364a669ccef0afa1f9c3f083190dba070c524943b0bde0d0c0c986170d220d42636c54319863394636864f1c71088e111840719a62fec6b1947c99a72fec2038d0b19de1b5427c86e309f6334caab866119ca193ca74547d81ce1b7436a81c3008204640c983430d6653e415c4d63880e039c0dd81c30b26412412a8257065a003cace4223880e039c68582231986010408c81931ae1088e1368cef177a150c5fd86d50dc6358c32786610afa1f8c94e82231bef0b5c1904d63880e342c67280e7008204640c98df6977b2fec0238d0b19de32fc6b18d2f177a164c824826d071e34ac697853f1aa231cc3278d3d80aa15f43a882249a5f13f427f958a977b13eca658d471a5e162c0fd853f2ada352c2f883710fb61f8c3fc8bbd1aa12fee20380471a1613ec5fd8cbf299612046a38d3d0802355a9a7c08104ad348e2c9838e97f7101c5fd8cd3269e37f2669cd0b19d52fee2038d0b09f632e466994cb1a462fec9a78dee9a4713eca65847f1a4638529a7c6ad17e138e60188055269d2fee2628cb919de150c27c84fd09f613fc1ef8c0d17f638e41d2804f0a06386464f844718e938e626285032b1e38e23d3c7250f4d4f1e018805528f939c67389553146939c625684bb1465380e27e84fb0caa123c61f4d239cd210047244cd3aa8e334a65cc481080f342c65c84071a4613eca6595369be3154c95e4bbd8c9e15dc30b85df0d2216f2203cd0b197213ec27f840687ef13ec27f808307ed2abe27d84ff26112a161dd83b11c31011e36e86d51ce22abcab38aaf1ce2342c542804719d633d434a8cc119f5011e02387a317e2381c5de869519ea2fc47014bbd99d62fc46fe4a85955e011c7388d0b19de) (ReplayFast.packedGroup 6 0x32cc4ee844113e932ce22c8457087e277a64fc05d039d3266225844f089a27d2648c22d05f5172e5ee844317a1109605b85cb0849322e1b093030fe531de0f480bb039d31ce63b8c8b18e60edc7a14c8b991631de1e28c76991731cc79e4c85877243da640c0dd0f6d31f663e91bf059e416263ec2c50586426a63bc3d1077248a2639c3c3075e3d2a636ccf1199d31160e181c11643500415c4ac789fe02fc0e74a8583ba050a430c20106ea15bc97e485f90be218429c4a3983ae07840ee896481c312b40704957928612bc4ab4a0989e213d462248cf852e0b4a429c5d30a71200604082588fff1b4c36d86ae8dbb1c0433045f7958e1114569438982be0e221f1c1d902fd0e260ec818086db0c241838a8881c31be491740698be60aa2023c069008e339473d84091c9e552c20f8e84808f011c23d80e11cd20734247804700d2038427e81bb038613fc2408ceb032e0db41c48439158d0e2667584fd09fe026c21c8b2086db13e427e84fb09fe308461d83e31ca607f6aa584171d2503860e68069008e13e427e81bb038613ec070848f0902065c0fe84e709c230ea0fec4f909fa13ec56784d915a10386034804708f606ec0e18cdf1a1603dc0cb80f702f2072427c81bb09f605340fe8c9880d3011c0e69489070e0f72023c1cd09f613fc54287ff00d2342c5fd804719ca3a1420193091c9d011e1c48069080e11fc3ff804710020734542836d10a634cc6a586dd091e17dc070950690a7150401f837d0f321e843d787251bd6326463e848f294520062a081cd150a0db44009333294e1fa43cf86dd007e0df236ec7fd18e50e260348407039a2a145fd80471a161ffc112929105ce0e244298541009e32fc665803f0caa1b72429c1cd150a1ffc0348bfb080e089494882e7155e214c6f184031b9d214e0e687ff00d2342c0238407150a2fec23f822525220b9c55783890dc61b5433488531a96351c70184c51aad214e32a8541009e00fc36ec8cf28fd0e266728e85155e100c7274235888a2c52083c5ff08f101a63ff81cd150a150401e837d0f421d3c39880f7044a0e1c1ed8069090a13f427d8379261e041c64f8db70276375411a8d510586084a083c4fb0bfe13f423c80db06f24c3c27c813f027a320463e823518e60b0c08386dd16dd01a607b81bb039205340e6838707b61ffc5428541007a0df43d0873109f213f427d84ff14c2298c52f8a650712214c07b81bb0392053427c8a6509fe297c01e837d0f421c94652844700d1214e07b84fd09f6137424281010bfe036c23c47ff839a2a141c381c909f213f40dd84fb1c321ffc07b8c8b07b6053409e8a6114c62994a2b862714d6136c70e4801a73e07323ffce19039a2a141c3840708fe38542478e1d07b613e427e850318091fe6300862c8f6f00ec96082128f6748bc3db88048e570b2410946dd895e161e07d8b728aef138c56842259b0208941fd8d78844b36045578415198507f609e8a08839b08942a087ff0a760734abf81fc844b07340fe82250a2f012c1fbc55b2535089663b81cd03fa011c01784fd09fe1ffc1b587fd0f421cc41fb93770a2e1564aaa8d81027a089228bc5771ada1ffc1b58c770ffa1e743f085171c8d15de3ff836b18ee1ff43d08731039a07f402387b3005e15dc36e858702011b7663b81cd03fa011c3ff83cb06d61ff43d0873109fe13f41fb93770dba156401780fb044a360236ec7b326c2161e09e95548aef11840e681fd008e03dc2454517839a07f402384fd09f60de4987872b29c25552112c7b3020205e410c822487ef1ffc1b58c770ffa1e6c38a83cb039a07f402380f7009e072427c84fd037613fcaaa814d07b604f45308a5f14ca12b4222857683fb13f427f9582839b150c27e84fb039a101c0fe8d6d06f24c3c23f847d0e56391caaa87ff058a35ea0fec1cd1a1608942038c770062150c0fb804f06e2214c72385f10b0e35dc1fb87db0e8a084c0fe852919f50fde2c183f70a2e38b22c3c8531c8e17c41b881cd080e342c11280410a8607dc63b804f0dba1b5427e84fb09fe4ddc2c394cb1af220043ed85830b16359404082590ff21d343cf87fd0ffe154c2df80a9068e1aca3fccc7717861cac19687f89003342c1128c770062150c3a2879904261ff416587ff190a154c63683ad29e9161e4298e470be20dc40e68d0b044a150c0fb804f1b12161c3ed87e31001161e2c1858707ee35e2429c371039a101c42984810ffd214e0e68c770a86013c27e84ff07961ff45fd879b0e2a20049bb8dd11c85200663b8543009e37446c447ff89fa13fc6ba41cd839a55523d9c0df01ba1ecc6b6860b0e551fe627e84ff0ffd073663b84fd09fe0f4c3fc8c85039a1ffa3fcc543059253340038d34839b03dc0dd81c9029a31dc09e86d50dc607347238661059e193c51c41cd98ee04f401894b10e5608dc1e98543009e18040e6857b0afa192c99185e51b11073663b813d006252c4395956d1ada037c1e987e90e5e1c8c080807102ee03341a48351065a1ab43fc81cc85430a8410947b389fa13ec06d80df08f235b22aec6ad0b7114660c993a48a2f162c1c78d9488d700ecaa741fd858a0b2c3958c8505ce2922082c76903fa1f6c15585830f65013e2b1856118ee04142b085630aba013c395846b1aee4c5c0068517058e0b0c72387a31a5d)) (q (ReplayFast.packedGroup 6 0x46c17149b7a0be461416190ce934f581c528496992d2269c4e4831112d9269e186830f12f125a646689a7062625a24d2c9a5249227224d2c9b7061e0c244d249b7a8aa23324b5c9bd12d60c4c18589b6937b27244bc83071379378e0e980fb1bc5215e42b806c8b97172c4e355898dc256244294b4f895e2d3a5a6c4bb096a2d324f4c13913d158360748482ac17208cabc8484ac130e54032560786222d8ab01c47d0c194f0636d86d32781492e92596052c062a1ab02c4bb096a310ab01c4ad14f158062b383aaabff4a74a3355fda0560b1c86555fb8c020adaafcc0bf085d57de37c86fb17e557d6162905aabe710ec56555f181760192af7c6312a4d536e523830914b152a6a6d94a8a49b49341e883b71e9149367ab83b9249957b65e98c1b0626299a56bc4e709b22b5a5d9c6310c662eca501c1e503b2077c50151b1a362440aaf5d23b058a468aaf4c59704b5579e67d8a76a48f491c5b455e58ace0e8aae9c51d2ba5578e00d8017001a08b494a8064abc31bec0ee8c8cabbf1dc43c64a7b94ca0c4c60b4a7794f629daaa7d5572a9d577652b81d3156d344608f8d10abab0c4c1878a2eaaab1804aaa547f8a9251fa4a2c9452baa57742568916928b25144ac55dd896e5752aedc30f1759576637d95d78dfa306a0c2d5ad282a06124a2c945095624baaeac93f096224825efcbdf08a210ec5ee55d38a3e1772ae2c1d72b5a50540bd541783ae505cad646e78dd21b6c37386d32b8957462ca83f2ab9f01fc03e81ceab9b011405055cb80ba0e9aae4c59704ad571e04481ceab8b4d5411855c3830e02a2ae0c2b905f956fe1bc837309052ef60068bbcaaab555424455bd920a10e447d55bba0e20fec83a55b9954e10dc55255b78dde12ec2728506ab6b06d417c55b38b2e09523ddc7bb0f2556c62588a32960b0c0c58255af82520c6496455ad83ae0d92ad5c1b5256924ae08e8633125556a618688ccab4f18b4940481f867e207c1a0559dab3a0bf2a93c31326fa1854a9355a588de1292ad1c1bd2571568623d83daab3b06f41a2559780820462ac9c58d0b715646100820505ed563e2cb934e8f0b51d40ae8784ab1b16342dd558b80624b846bb558987225502429c5d710a5560e00a80230151559e1868d10aab311cc66f4d1183ba03ec688555786f20dd42505555840a0de43058538915722a44558538914b228c4528538aaa70b1c862554f8b82129aaa3c46f2659550623784a0aa7307bc28655378196073aa89c08504ad1cf6339815f0d321cf40bf5509900e1fbca7454a38136528aa74c61529d1541ea838313061e283aa83ca1306222bcaa82c62b0ffd267e4cf8439134124ae4958658a9d7026c07d94eaa9eb0cb412a54f388a610f45a554eb8b5e13ac0c1873d0d3d529e04b8a96a58304d417e50c98da61b843304c7d98fa529c86491108f4f1e9c0354ed3a5823b4aa74c6970d821962864c2c7059e4322a73c1b309a5391e7238c15097a315aa6dc313060e2eeaa66c1e9158d53260de82fca96b047467854b18c621252a53cc7d2051511e3f293e7288d528e07d818296e3015c6e78e448997132c5b8548f897212ec5ea547f80625562a3ec0ef039d2086410878c965712cc5955457861a0c1c5775439806235dc1df805725c14ece09a82faa6c3115c4ca5339858a3f2299bd5130e894cce7b19241076649423a4c3470d6916c62d887489c7338e4719511da06e0b0c88e51b1a11e0b0c8d84e6581de399298bc1d70fc94c3e9349009083a48da3e5c7cb0f194c0e76c82c31e313bd61618ef4a583081ca9c8edb05863c6a78bcf171dad060e0c181a103093c5e1618f16a497315c54684af189149264db8305134d491e52c831117ed48ae8fa8f2907964772914c2c7203943de8788f97080a43f25efcbf308722f7a875c4af180d3e3e0ba83449e97158ca818f3d8ea215ea769d5391de53a164ef843913e939d630a922e9ccb0cbc15c4e47897212ec60d4e438dde185432c4e03801a5322585ce0316160c045894e41943612b450b4e39897612d45934e33943e2ccc2578b2a9b8701046e14e19896a4eca70ac07f031602a2706cb1d06262c32703c02f1dcd380e182830f160937b625b8a149603169c5804de3828606a40bd4dd5a55604626e8c3bf079648aa6e7d34b00d53736328926c9b87064ca8481189b6f03b423c4db184520bea6d2c2291ae9368630a830f23a10a1e14385dc9b333664875840b1f15366620e84031f1d15e62b185789b2b02040524d9381d60ada6c6c343178e05c4054481f8112095a1b5c36b103d323625a8c8c9b1316541fa4c8b83c2322a6bfc5451b4135ee29e8dd09a6b00eca584605859234d202fc05f0c09204e1638812988b03bc622438989ba0e226bcc03729b51cae01d872a8abb15442ae466b86b619aa697c2611a5d32460988c909aef00c4a944d7582525502686c03f1a1935c61038e409adb075c9d84d6983de4bfa3fec36b0ff9359605f92ae974b13ec5d24d63840a080c6a8c34b1a970d446a0c169068934ce02293889a5f01d4695c589048d34062a5949499f7191ca1c4cf18c660b82672c46d19bd32ce659948e99bf05ac2694cd7a4964924262924699970b241668ef299873ba479082c91da532fe99b8f49075e3cfa65cc1bd036a065a659ccb31972110c22d8c309973) (q (ReplayFast.packedGroup 6 0x5acc714804906e613d427880832d6e3a5c2098ea71be254541c883950152043c9d396b8ad77105474b56b7ad6638a4024837309ea13c404196b7030e3a5c2098ea70aa6532c2c88df12a2a043c23e8ba509a64e9c2db86d917921284b5cc93d00515adeb598e29009202a2b5ac19327115ace2068e96ad630f3c74440798eb601e412481610e1d56ce016806a9b5f158c02a87991b5e4a74a2652e58ba24b943b14e35ab6638d43ac5511811a5442b57c0632d5d5216a42850aa4f307bc285516d80260084052516ba4f208c2780d16b22da0efc78054a78132529a7e3cf93058a3f1ab57c56f074d5ab630a8b1cab63190c2535449897a56c219ac33528915aaea0082b4959f13ac26f8ace8c0f181c30186eaa6a3154c1c252e38bfa17ec37547a583aa02540c047358d060d122fac10f022e03122bad2e3064d02de05b9350898f1bfc0f283650f1e201c318865b023e1cd42ba83130c621bfc0f284f106a611142f192f306ca1e3c3c587330f721f7454294b1092617d426380df00ae1e9239ac3130e694a8e3c787b92962111c72292a30fb15aa639c878d06c15a9e31c86370a715a9631884b50cb55a8e18e93baad4318ec330569f8c765a761c89003038a10cab4dc29905c11cd60a2873524e952c608f84b529615a661c883dcad170a4c06485db2d164a9aa8dc6f9061e546c07056978e021aba914c31324e942ae91490aaa99f533c466569583d2065ab49c02107e95a46381867f0dd61a0497c568f8c3e1b72038c19701221442037c49b00c20ea2000c071000201ba9f2c7090a1119ee1d195e5034b15ac37541118cf60692085c11102160d7c06281cf02ce4f92b46c20105115a2e9a18288820f12340838484a9b301741d253d983c20d9a9dac1e1276a034a44ec1130331226e44d889d00511dee2cc83ee8347163c2dc41a1834606843bd4b6b8f1e1e2c3bc877f16d60b823c0c6db0d9e17b23b3c23705f90cae31386dc834b08fc37e85c7065609dc0d281ab27b10cae3b387650f021e2c19581a12729042636d86cf0bda0a4a023c04719dd040e0f79470800704240018102841b536410651d3a3a6476c1d791e2a92b00bca4a405f81d6017a143c597050d151e2a78546ac931684b2455a58c7e5692afbc6f72bed52d618594b4aa8318fcaa04d0180663402b44c0310fa135e62a48d78aab31a14aac55478d024ebaa2cc63f2a8d4ece32393b2a54b0d1ca2c4e4186ea4a92234c0df08d138e620b83fd1fa138ce7198e391c81494e929840f082e3f3a929d1dd08223f62856c2632159141e37c8506a3ab0ff48ea4957a46a401c202925290d35a244ab8868ad135a2443184b512795a2625d84ad10bd590eb439642a163114421d89349f633ec4131826121613ec67d8825f1f154606887918120295a1e76f8f8904be3eba76fc2631dbd5a162228924ad070e4467d5681a1ca3fa412e9164ac8f11342259646acff1b6c37084a92cfb06f4269567bacde45e61e083cf1e3d3ed67da9178acf307c49225677a9220d82b1ac4af17cd2ec608e811f176115a6b1a8bf4850f15a41435675a1b2097c8ac4235963608d458c56738a860efc02b92e0a16b436c7ec825d22b53b7e13090ae9d5f3b7c7574fb59f6a42d41308f909dbf09841318edea2f345e4805825d220959c620b83fd1ffd59be79283d123d959b60f680d8aba7574cac6566b9d720ec475f56698a9a594ab33cfe521c209748b053d58aa6563268acd150a9e00fc9ea56658a964442b31c4af184559862a192728a8f151c2a0910eacbf150c2a4854f2481186e2f9861aacbb17c430d565bacb224742288924acb3112c2268954acaf174c97c95f8acab10e45ff5631ac623c041e18f0aac630f44b184eaf9d5e097c7564a41861229028c0c25d23013c367608f0d1de1594e02a92e09f6b097c7da5651a04e04ec86a52e180624b8410940ab884e02aa83ed07d0276475ab27d29302a5593601d8ed0ac97152410956498a8e0552ad6d15304be4342501d5ad140558b6228962ca4f749ec60a9647886e30c25cfc30b173d57767ec83ff23d1474e1e183b723a524ae185892a9407280caee56459fd2098c87256439fd6459c12e90e6ac831b4c9b2563f8b561d7ab1ec3090626291ab1dc013004202a2b1cc1e503ba2992a2ac1e503ba218a1b6c36d28aa0c4c5224e0d9c1a2852b1bc6fd06c958d65f284b514ad2ede5db8307150d3fee1d98ffaac6708040ff823aac630f148b6562f8aa60f7ab14d62f08a258a2b17cbf32c5b11345e8562b897612f45e8562997a6112c5f956278e7605eab12c6fd0bcd588e09e905eac43158c9fd561f943e12e458e561d8dfa179c3fa9394ac3740241e88ebaac3309748805617836a071406c53c3977e30349e18b429bdb519425d8decac2b15d42f35613ac2610341fd91faac27482c1fc91feac230dd41b983d6ab5b280c0ee81d714151326339815f09c61322a2ac36d1771208622894628f0f2084ad647138e2a1c4a3bdd45519e10d561aa8633060a0a5c366877b0f0e48c66788b6b83520ca2401c16b274103c65b580f11006107c20d9230ac1f26ac21f89a8ac0f111c5e5482189d62082a9dd51f1c85209637784bb1049344625a8d10a8ab54ec3bb47318e621faa9e0c0b1015e2d2a0c2c0fb03094926a8293c126d926f621e8c3085c7) (ReplayFast.packedGroup 6 0x318c651c4a518cb06d42854ac9a7d20d924edd6930a71250e27984f51286276c56493db18812b264a184f509e6276c5f180a309821b2c0d385090e1630f456486952c392b2627a89db09e6250c2848be313df13d4279870b187a1b140d385a727d9276e4f7894318ca0e4427b84f313b64f6c61749db89ee27bc4a18c65072213cc9d38ac917b6142c0f889db035a1afc04b84eb2831319628581b5094e318e368850898130e4c2eb843293df250c2798c090e1650bc4f74c2581463092604c509128527be4f78c09181d27be227844d13dd309673f83c11c41302622a89ce928713cc278894306d73034226844f06d631325bbc0bf089e27b24a1c4f109e6252427b8c2909ea30ec1bc845f178656242168433038a02fc043900313da0fd436884550b2217b46264933885a10bc37087fb838a12a23f3c95508aa210a3e4c42d085e1b6c5bb47c5899e134436d8b908f8705d49e747c189ea13c427b8c210ba2113462146858d0a1a2429c47bf8ba21d623dac7070a7213b42f686810b7d1ebe05f84328c1713dc27a84f118423014226844f188635944f244ed89de15ac63286ea897f1b8421384a886d70a444f640a3814613041b5864f079a179429f87c30f8a1f9c2c0436b8146104c73c40a389da0dac25f8ca301450e2e063802881470dcc22f84c10146193c3e187bf0f5e11941c5848719ba33cc02492e912863344305839507220e4c3da85390d0a4bdc26780e5011600a2305ca0925f6133c26886d9037a12921c5c4c101461f0c3df871107161f043fd87c90e9e193c1b9845f08fa24cc6748cb718d63354a708e5f198e32f41fd82050c16012c66c83850b2214e41cb8393141124ce1b98045257a0f74499894308ea11cc2368a09072a214cb5e8028941313dc27a84f1184a4f94610494389ee13cca658bc30a121b4c3849485185924ce27b84f30f6a0e4423689328f6b13d4278893d27ca250a051c37308be130427a84f11cf2338c64e8045257a0f743da83fb1c9a532c041951508ea11b41ca8029127a4e9c28581f101451ed6631853f09de13d42438e6308ca1ed43a78d6b1a9e00c46048e091b6a374c10280e7141237d2651c4ed06d6130465187c3082a39e2651c4c10f921c94656847d082a328c68b8e7901a204f40004cf38e221ebc1c584651c6132b620a8cac99a3163c2c884ce995b39e473387c31d2e11923e7c5910a7112fe7418cad098213b427a84f10c9e12fc1b587bf0f5e119473787c90e9e11f46908725005e04f472f8d5d00da01541198d8686d713b43e7836b081a3a421b5c4c108be104420683f919d20dac29f8cd11c523932668c03f007a35149fe8d0e86d714fc27783770b224bec2dd85bf0ba21c0c64480130056010c0208cf90a225a4473386071aaa14e42b5836a992b17a43754c8981062f225e1c4f709e613d42788c3b072230a23e7ce250f9e2f0c6b58cd098630a440534bc3882a386a3e7cc611c4a13b4260853f08be13bc69d8c8900621f3c6bb9689178638241678dad1b9637a4684820501ce2824668825d1b2254ac19685e90bd62c82504c04103263854ac192b328f2029a3e7ce170e9a1f1c3e184c088bf117c27687ad9cfe0f3c65444ed879a0f4464e445f89da156c26087cf19e6349c50485e507fa104c02284f709e23554728808318621d343d692cf08bd30c6b4482cf1bf6345c0c98d32941332746189427098213b43e78c9d1862193c2a984f11412370464a8c16941313dc27a84f118422824746c5d11bc31c1c2f64c95898213b43e78d2719e6147c64a4dc18e0e5a8264ac3dd07224bec1fe8c9498631f3c260864f09da349c2f28cf30a3a13dc27a84f11b82305462196991861370602284f51b820f746f090c92a7e51c438481b703d619840518e030c76020ca5b4de189ee13d461b9699189137066038c1b0e125a82693c55b0aa63574290853b1d06193c3e187c90f8a1d3c3f3846b1a4232b40188bc31c1215f46e08de10ac629241738d8699e7349c2a98cf3082633a2693c553082e105474847cf89da154c74e84131d191f0e27a84f12a5d1eae2098e2489db349c7108d2709da385a30ec0412d6913b62608cb109ea13c432784bf0f861f043d587cf0ff6349c70d83fb1c22104c712841519a2155469d8083098232c429d84f709e613c430e84ed0d2216f42ef845f019a3a24246461d82ee13ac054861d00820b3c6844e89810601040524e3b81060292693c4c11a4e38ec2068e73881e3a4271dccb10a7615542068d55007e39e4714c4f509e2193c714837c86d700fc71d838b0e220daa72fc2cf2d1138a6ab284be9a4f10347464cf986fa4d24232c5f109e613d42324cb19962385c1e78c8899630f141e08c9c89835ac426096b31c512f2614880a48983130472f92bd2d7633e2260ccb12d6e349c5e48e731d12119e27a84f1027a13042338e978f5e1efa5e4cbc91cbf154c75384131d2d2f266588ea306e65adc69384f509e25afcb5d8cf9008a3a2474b813d08260fec2608ea71cbe1f0c2c894cb25f6020c3d5847508da2f22b5fc5df0bca3a9c74b83fb25ea397a5e4c4f709ea13c422f80cd01464e9c621893d17915af603e80830eb10e2e27b84f50715119e27984f501be119ab58d6b119615ae638592a097932f2401456b7ad725adc72f56b987f63a5ab5bd6bb19f2))))) (q (q (q (ReplayFast.packedGroup 6 0x69c35f85e509991196051838b06d61c14213864b0c59109e1b58465097e109a232c36b08ca1b4c27984f1189e1c1cb4f8c4d089a303225fc4f30e122fbc93c95a91505109e1b5842708cb13cc27a84f118761c2461f4427884e0dac36980a309e613c4627969f0cbe30346ee83cd1ba5109e1b584f30e121c2c629845f089a30421c5c36b07161c14213846513dd12a634c93e72a3111961b5838b014617fc3688ca2871713c421384f306d61b4436980a30bfe13d461d838b07223034290852f089e27b405f875907ea003c38b4427814617fc1b586cf28f6134c66f81b3037a142c051862309ea13c4ad28c4715a213ac1a68dfa875f2afc2c38a6487171fec219436b8716142427984f1084e0ebc1c8836a8857028c2ab8cb0875f0e2c05183af0bfe2f8a1d7c4f30a1213c4213894b12920e2c1d788530866071421580a317c656c423d84c108cd0ebe05184f309e2155c1d795008857142427884f3084e25244a5838b014611942158933085a17fc429442b8a12109c27984f10716028c36486bf0722303421586230c4251645c48c51189e29fc25e952717d510ae284842708ca13c427989491296214c27884270a1213cc1c583910eb22ddc60644278716109c23687c4884f0e2c2848427037e10aca1b84a8884f0f9c1c580a30f3a109c36d85fd0d0210cc1c884bf002614941c285bf08cd12fe1bb80a30a7213042ab8466884f0e2c2138391086611b4b3f442789de028c1c584bf0f3a0f9c1bb84ed0a72155c21344ed802614941c28426897f17fc26981bd038212fc97144278716028c277846d09a606f40e084bf25c6109c2a88466884f0e2c21983910f3a0f9c1bb850909e214e4658891c8717142405184f309de13d42788c3b127e24f41c58c470c461a04315885325ae0f9c29c842708660e4c2b584ed180a1bac1e194d718c1109e27884f50a1224fc49e80a30716311c315862309e630ec340885325ae06fc21484d32b42182a1c5c50909ea13c43da8c430d2213cc61d80a308aa279405f84270f8a11ec1c544278a1213c427a87b5159e310c2d387ed0d2224f449f84f31876028c27783e7084e250c2338c670aae4b8c29c4acf89e213d4621845513ca02fc2d3869109e630ec05195f908660f9c36d894308ce3a4423d84eb19be2b424a1c5510b6d1fb627884f50bae113422a8c0513ca0e4c3d747b58a1213c427a84f31876028c3f68ad1127e24f42e887b52ab205ac4f58691128527ae342853907ce13524a1c5270b7e4a823f6c9430fda13ac6fd4983a91600ec06e9324928713c427a80a30a1213cc61d86910ba205dc4a187b5127a24fca3d939d08f60f9c29c835708cd250e27a84f109e630ec27785fb25c64bac1a68c5e8f9f05d434683408f9320743ca8366830b0c340c247c183724ad23dac5510bd913361b2951f0cad12a605f81cb038a13bc37584a906ea0e74214839109e21ed42328684895312a4266842c8f6b247422788428f5b2edc5f944678f5639cc70d438b8eb2119c23285d12b260e2a3d5c40d0f551e762eb839d086513061bb85510f9d11ce97185ff0bf6071c2524465814615442ab84670717396c1fc8e248147028c284838b0146250c368846488cf0ff42078e1088cb3194a28445f8da61b44b4e438b814613dc27a838b0a12142c38581f1184611544ec438b8716028c4a1845f27b656fc28493a70a164f3438581b3036e07c41f394bb25ee10cc27a8465089e115460389412771119627a89eb13ce260c2d384eb1d210e2e05186d30a11028e260879d08ca250c22f84f509e20dcc051838b07220e5449e847508e60e04014885307d2030c3ac438b86e613d4278846d127a11d4239838110a61f2421983e90715028e3ce84651286028c22f8373075a13d42788e7f07ba32a4736846707220e541c98d1d127a1a1402487c509a60fa40b7479d88ca250c22f84f709ea13c46108935126e13043ce846d07020fb41cb8685099d1e7626084f709e224dc49a84f5184211944a1845f08da0e041f68399072e1a14269808b02df05bc01444c187be11921f6c46d2a824f8c25186d90c8606f42e0853907da135a1dac4c1076a0f3c64744c19c6e0ee464e446589e213dc2328bfd01461eb2232c94308ca11b426043af8f3a385c1d78e368f3b0ed41e08e0a898313d42788c05127a11941bc89430146117c305879d089a113c29385290bae310c3da89e488cb250c051845f09ea13c4232893f127a301426083e70c16109c226844f188627943ce85290f6b1ed473f8c2514ee4af4988479d88be0ea40068717870a32c2260c4f509e2119460289430982135c0df87c10eb1130627a84f108ca301436d8759017e113c4f2446592862f8c23286e10db6109ca4184a488cb2f8c1ce83751286117c232868500260e14241446592862b3c0e2875907d204bc5f1839f06ea028c22f84c11cda39fc23287170f3a310465483cf1785310605184c109e23094710891d0a960df40158028978713c40958a6525d24af46729617157e274404b8ce3196e04f46354acf97c60e741ba894308be13c425286d90c7e2b3c3ac83e70a72004c1c28c2512392b3e0df842909ad250e2788acf09e6250c27a8c3b09ee30a45f18bc306d52f8e25184a1038a1b842194acfa7b6318c4f7c4f509e631042848be3274e2b3c4f74c639286) (ReplayFast.packedGroup 6 0x3742f98d071982389a151c2ab04723724a768dab058255c471340698556090470f856329da36ac11c8dc905b2321c02a82270eaa1dac15195711c4e0b0403442ab8482387c2b194ed1b5608e46e482d9190e01541138757055607e41ae8ccf1cd638ac16f82a300160dbc4498e0f047e39646c742a38482387ca768dab04723724643829d054603746838cc11c4e194429f83d103990b7e6678e2b1cd6090470f856329da36ac11c8dc905b2321c02a82270eae07e41ad86d706ba1b9446a800b01ba341c6608e270cc619445cd42ab8472090436f835b0dae3724a768dab05b2379c155954d1982359a155cc871b92071c0dc835d06be341c0a5813b14450aa62b1857a84470d6c1ae82b283fb10442069010828b07740f0897481c312ec22c878f100e1ee4399831308ba1be4a58811f2d4a03840a2853f00ae4a8a0e6c56305b215f43f1929d0ed2089c00382a8808f011c6ab851704463872023ccef008e07f465281cd0a860f4415584552b3d07f6677854303fa2abc729804709f213fc16f83ad0556108c193c45116450b7e0fe82231c3a2abc7298df107fa3a4a155c047009e15ec3f5874f1aee3292111c1fd09f613fc98483f91ca507f667581fd07fe394a082c48f2959011e0828e53008e0fe470e4105820a55ec6ce825f06aa548c7494047808e39ec1e78ca4808f041427e84ff008e3a4c2a4825f1bfa36746528031044638f49bb8d8100aa120468c82df1cf604f403694ab0e420b0c3968dbb02020cb4a8b4223820a011c749826319d62abc72984230446120468c4223994a11ec7348e7b01ee072427e81bb09fe04f4247814d14d9011e082847b1cd20dc40fb822319d600dc12e8d9d1bfa55ec2c9855d1ca6177c67780471a1601dc2a1804f0af60b7c3f184ed0e1d088e6fe8ca5020a120468c803b05be13eca658e5308f639a41b8855703ee1ab42de952d0bbe367403d8cef008e150c027857b00aa1c4a082ce99020a367412f825d1d2633ac15582cf058a0b2c6dd8dd9194a39ec1e782228557367427d94cb1ca6162c1b78e99064e15340fb8ca5006213ba082ce992af6394c6fe8467020a33ac13180771d26164c167803b05be0c9c2a681f729de55ec729836f0ed21c3c15587f71b0213b602a8ca485570c8c19682ab1b75041674c8467059e0b7c6fe957b1ca60dbc193854d010213d46dd84f709da041227bc2cf00761534a7744f581020b3c01d957b1ca60dbc193854d03ee0cb412c858309df13b43ed94ee89db013c677446788ce37f2266c54d298e5972233cd191a1633ac1f6c081076b010471f435584be561c74942df81be037416f43278be617c416fcdbb2ada39a20d7c6f5061e1f943c795090f1906b62a994ba83434cdc1084161860a0a5c31986750dde18541da876f100a205446782d11c86195c34b853d03421e0ca3a8329064e06b40b0825f06aa17842af803b04221d343a3872f0e2a040425e857a8343185433a86ef052e0c141da88150d2e1a6431988050cae14f43b788cf1c860b4401d8b6b03421f943bc82df296a33c4a198563023606bc09083550b8617842c283ed08ce07dc01d8a5717e6240c5f284a90da24cb4a28846117d617e427187db0e520402254c5a10bd9119e93c942714b10fb627484b702021cc42bd41a1860a0a5c0d043b58eea1dfc918438b89d20764989436b8c52188429c41a786be176437541738a1606cc23d838a81470ed427b836b09e605cc5ed80a30c1e1b140d386bf24f2142453787090e161c146168c2b095230ba1dac17307da06cc0f783b507150fb62858172876b11b40b993db06d6028c30786c509ee069c35f84f517b2309c536850914121c2c189846718450e2e26986cf0a1105ce1c5836b09ee13cc2788c29126e24d427a8c21076a0fb41cb8685073211b41ef838109a605be0b9816e87db13c427b836b17fa32c4278836b09ee2ff41c584f5184213cc614846d24fa4af4b0b93ab27e90ed627b84f106d60fb41da8bfc87db13c41b584f7071624dc49a84f5184213cc61483d707020fb225fc12b03ce0532213c7c90d2d0e2e05184ed0146155c1b584f709e232c45fe436b86d61b441c5842708cb1b3c215c46d2cfa51421c5c4f509e21194215893d127e109c1c5836b279a0f9c29c87ed18861c0c1b5846509ea13c4215838b127a24fc21393cd07ce14e43f68c430e0e18b4051442b88ca028c27a84f10aae10ac1ef8c0489530c4c233c4bf2ae65462232c42706d61c1438586cf01464f3428583e70366250c269847b08cd109e1b586d1014613cc2138465099a1c144f784a924f2117c5318313179d133627884f306d6109c23284f518760bfc36880a3099a29fc996847f02a1133627884f306222e22232c36b09e613d427884651876133422f8c0c899b1194213836b09e613c426684ef18a21c0c5f584bf189913be21384ef101e1e5423284f3034e13c43f28bea899b109c277880b0fe211941b586cb09e6069c35f84f1099a585462644cd8e0631442668bea89df028c30786c90d7e19641e68656899b203c3ca87e488cb119426644ed8aae0f7a266c36b0e0a27ba232c36b0e1613cc23284cd08be303a266c36b0da2028c254ccb108f6328a232c36b0e0a109c051860f0d8a13cc0d386bf08be11345e78c1308ca155c2a887ab095112fe051860f0d92)) (q (ReplayFast.packedGroup 6 0xa5c63282c506ee0de41b4925924c21314933436991b222fc14b88e718ca0b0c16282bd0a6a153c291837506ee0de41be8cd70f421c941b489310c5a19cc61789170716044c616885d1242136c9c2438b804e005443b81190716040c49043698a6a009c15b8015254a046409c8dea80b3584445f8535004e0ddc1bc8f531e9e016446c82b71e2a0a5c48240599dd62424792854f11fe584445f80591e2a0b14161887c80b358441ba83791a3e245c1bb8f4f1ea63d244148535004e0da417382b91df20c8c02c8c6508c60df43cc87110e1e0f942b2490986ee3d3c1bc8f532c2222fc29a8027057a3c5415c8323120b31942628f5491ff00cc01f8eea91f7148c00a929a90fb0bfc1ba83791a3e0c6c18c8917125e0a3caf0885c90eb1b643678664906f1b6435843558a82205a147c28f06aa0dd41bb95f886ab56f41aa890f28420a3e1478293106e222421e88fa86ab21d4484835518cd21d61aa890510ea0dd41bb844510f921d622e883686ab254c43a8bd911fe137c0f5869106ea0ddc95a93ef0da624241aa842d0b4e493c47d842324b9254e635869112a60d544448c2711f531ae348895306aa319e1ba837717b656f2613c43d087620dca14890892a705dc1b983772b0603c2444c37506ee2f6a43ed5f911f51dd643e895311110a3e6138beb11f60a3c21d89088ed71dd43b54c6586ee0de447387c31231318e88682c32375318629a852306e60de4316848292a7254c4ad4c5f804e0dcc00a8379023212124a9c4dd12a5310688690c70582435a61fcfc7202521f643e84e309d2252a43ec88109b621f20c0c097030130be31d9556984f0a346134c2d8a6a148ca3b862c984f20dc5f588fb08922422612c37506f204ac2514bfd8e0a4bb25f7c6272b7d2fae2ed837506ee032421a4bdd837a06d40cc4bdb8ba210b25ecc16b28691ae606486b8978755dc41180ef25712ede0f38d9a9737366487b45758cea15d25bbc5510b752dae87991df0592420a5aad07921ce0b3c9124a2f945e12f425b8a34945f2dcc25d8a2e967f1a941ab4b3d887e2e3a581c58d0b1e1baa57dc40d082a3fca575d5cf2a6d288e2a78a2295d3424c81382c520ad2b9e2c8848d0aa2130431185be959f1b3c3064aaf8d421232541c51f1a5927be52c963517e5250e4a189ef060e0c0c5b44a6f825e2012531c6e10da619a21f5c0c307d5151eb2f854721e214f48774a23807e53c24d8cb8f08a626c2504cdcd24d127be51b830114b1267eab8848c92872d74523830d174524f638a82a8926f15ac31d83aa9267064cacb49039982199a2adc55b202a156c2078ff691ab10f45ee4897817e02e41f94893a9e6267a1f5c3eb0eb1223e2a792e6902b1744b00480b8256201631d84a4839b17cc16081cc8ff7191c96047f787221eba3f6c68b06891f262b192ba8f8b0154a6147b58ade08dc96382308f57529c4c8459d811a167412b479d812e000a3bac2c5059e414a3b5d07b058646823abc63d2d451d5630a869e830305740c0473184a6030c71a421f860e503a107ce77041e104c740420f8eaa01a410785171a99083e6f98d491cee3a1c398854d1ade365c12081f906b61b5c0dc835d256a1dd43ab8afd15e2223c57784d90486087c57d820f288a1d149fb8db28eaf3a1c398854d1be61dac3ab8d13090e1edca5e80dd1b651dd60dc86d7256a35bc6cb875500d2154c36f81c106be2b9c59f825d09b2338459e804509aa1dbe2c88c890b751dae6f9835b2a2d1cc61ad835d0e611da636f86d70d651d5e6b78d970eaa01a4120825d19c2064c6f880a7075a0334b298c9a8eab1d5c2078e810eaa35ac6704757883639da3aac41106f633842888df30c3a39dc2008e4a8e630b3c1628d13287636ca396c29723091ca627e94028e43500415d45b78a4216da38bc09b28311c4e09a864704520bf224fc49f075510c6041964108611b2e0f481988d9352a454646c58d8a2a1c21d8a708d8b10e4aba46bf8372071c0a6460b8dea057c27194188bff4e5c0ae93708bf31b0419445e180aa15041e58c748b0f094c04295c68b0b0774a16455d882a104c7fc455b8822105c92044f78b220fd227ac5330a4a16fa277d1e71f9e0fe47e841fd881e07f2276c5412cc9119e20b840f1fe50dc6b38900b07fe495a1aac5310a4616da16fc51d07510a9e101968c854b1c1c18d866885470d74096947d053b18f417c420d9f6245bc878825d1ff1012e025855b070901a60348d3905460a941538e2b006e0a74683820d29da36aa106c24106ba0b0c16f820d15dd0a760348d39054e00dc71582a5054609040fc835b06ba50ec6d582df041a224c577829d1c3e321c02a8dbf28cd08360fc829f052e0874447820c85bf0d741af8ae7052e2ba2153c06906b6333c2888d291bcd0a9603482a5054e1442151c069054614441528d071a720d6c57882c329f90a8e15180691a7209040fc835b06ba0d7c1538aeb112e087416f8e2b006e50ec5788dab05321c3c3a28d3f04210b7e6678de705570d6c69442a786b60a946f38d29199d0a8e034835b06ba2c0c15294ed0a220a8c6d542a580d234e40488263267e35bc71142a386ba0d6c5818de700d234e45aa8349058a064c7138ccf1a92098c7114069848253b46d582391c3e321c6e4856300aa0b6411387550ed601a415182a5054e) (q (ReplayFast.packedGroup 6 0x87443680791ada1e343f7820503fe080494088db0c1e0da4432889111421cb43c1889480f335b43c687ef0f161dfc29b82050a4a14cc2968203111a01e444a8783067e228436c866d0d9e138c43293410c1e1984455421d915a226437a88df112a238417f83630f161dfc44680798cea1bd44138205040201e444887fb11b20c6444f88a9109a12d4af74079854e08140ff81f50402080c14b914b217e44648ce83291e22090c10e8d77006201e43a248e191be225444c82050402223446d872d06d22242396c3010e59237e102820306a9236e29b820503fe1494ad348d9840a080418d836890b7515448081df10b522760f3889c91a718c43ee48cf840a0804101833f067a1b64a6448c9a22a428c12f913291870a5c46848bf89ea590a45cc6270ccd1f7e81582bf21950b7619282db05ba1f7a445d48d27d6222a45bc735069122d6475878312911fd6b1287f52abd22ce23c8486915f08141018d40905f20bc44189610c162532417c6fd105e221c4a8815f283120be2d4886d0c162282153c82f051a0a9a43cc1c505110a9e14582a710f1222e41f8783106521e643c88818876115441e4879908e213e21e8938854f03242ed82a6905f20bcb1d884f110120be4178293109e22dc45c843b2cf222ca427c82f08a222e2417c879105e213c45b8453117d213e5cc84f4905f213c45b870b285220bc21e92a11165213e44581ff0406114c2258439105e22bc4598d6526220e4442788b5095e3ed245fc291105d22c614885ba9137149429985ba9113097477f4881a74e22da43cc29122d921de90f90e3058a466a432c4e3098917e62fc82e08f0705d43c1469f83d6065a34ec69f0d761a7242fc0152756027ca08485d8a9e0f14b2948598c4e1b6436e485586820cf42cd934e90a3306455f84e3181920ee2b185430af920a601e932106f9206e0db81bf28811e9637a955b06c51e160ec81d703aa271a3c1c20504061a341a2477783ae075441a477589d21a6a3b8c45f25411d0651c83608e7b115421d89708e6f1c1c33147179d5e3c32379c6db0d651a661e591708a6b18f417d4531815e1d043d2452b84ae0d0a291c6710cde146a200c633061219621f1c6d90d650de60af84e10e2d0dde7ee84011fc10dd60ee963686e7407482082c5209d0a3e8a682c522fd05fe90183f9241d009e0ef95b6803b08c411d4015803a009c1b9801506f205fc612848501ee04640bf8c2f18c205fc6128c2f06ea0de468f8535004e0dcc15b8483254a183c515837506f205fc2519557023618bc6178d1f051e238446688f3052e0ddc170428f851e0dd41bc817f0946309408d8d1f0976215442883e310b10a3e1ba837902fe128c0da95570da24ad408d8c25185e347c0138373002a21944ac88df0616120c242860f01ee4a44147895b0232232495288ed07c70a5c67883778eee1dc4467428f86f20dcc0bf8c2f090614d429186910c5905fe1b983790a5614c41f1885d02062204241848517de183c07b895b06ee1dd44a5817f0e76206c262828e82ff05fc147437787c614ac42e810317de256c298888111920de41b9848501ee120c3078535004e0ddc3e184cf11da0ae49ba88df052e51d43c18773119e0bfc99743e38a0221dc3c284ab0a6220ec3c284ab06e60de41f18bef0906121430780f70e6e13740ec86f30e790f8eadf83e30dfe0a3a1f1c6270f0a12ac295837306f2121434c83e309d21cdeb0889308d331e14255961112310f8e07b860f06ee0de43e19435099e55e40ab866d26ea0f8c39b873b0efe206c34c88d311ee50f447247858a6214ac1b9837706f221e424184850c1e03dc4618829127e076442e8627128e13a4379873d12761f0c47495790f0a4dd414b88da90bb14ac43b882986f20dcc24185350a4607bca3893f10c5914c6295837306f2044c242452b8a5614c449f8c5f27c251dc630453198be14c444493e118c114c6a3b88288a5714acb08885c8a5714d429185310a5612ac25c885e90bb245c257885c9113219425a8958886b02fc21a487d863e054243bd611128920eeb0888769053219425996111241205ea6293d882ff075c0af817e8acb59dca1944c58ce61bd434c44918c7a118e38486688387070c37543e584c643821b4c63d05ed0d560b4833c80b307dc01b807727e5014696e91d68047255c011922d08123fca011c40108363ffa00ec37306ea32fcb088027003a008c1b9801506ea22fc47d8051244e3cfc876803100b2226c105835523ae0a3c186830f102e48da1aac37306ea489c1bc92331a3e245c248831b063224bc147885d0df607741b4957c80b30de41b9923306ee48b445f8535004e236415b91a3052e3194262923480a3584447d88bf0a6a009c1bb837900a243ec87f805911b20adc862829718ca13148804059ac2223ec1ba805121ea016447f88bf07ca0a3c186830f06aa440a1f2c37906e60f94307848287cb23ec86a837906e621f41b4c0f709090a9631e82a480a3584402882911076222421e891280a35844494805117d60a2c489844910750146b08892911f623fc02c8369117e153c45885c7071620ecad7828f10ba077418683610f161d9463a805500a209e21c5c0cd05250da629a8027056e0da41bb83f923550da646c88bf06ee0de4161829718ca0da4843908b098a42321b4c8d9117e) (ReplayFast.packedGroup 6 0x1e0c457883f0d9e1b6c254c4a909b61dde9f78842895320d437a83670f1a1fbc254888a843b20d447f8849107a002c153882b0eee20b41a78783043a20fc3c584e30c1623cc9f548ff907a4f6c21c884291fb0a9c11f89f106cd23ee23684a291ef177c13748f58afa379403648f38eca09849ff4071838206e403848ef909a0532476c061193d23a63788615061e1a5c9f3955e91cf452c85f825f233d239687482c7217d238e063802891c3079c0de8195013a027c426489d82d6227246fc6f50b5e511a46ec46d2b46514246dc15f26561f2c98b48d9a54e5aba46bc083008a0294458c5530b2222c22c0c07f2b8515fe95a81b528a1143e2c0850f0afd159e0179524834b159c0d2447788ee180407a436b861e54ec3f24015802a0daa469c01513b5233e00a89ea8d0b0054342416f802a05ba2fac0150be9230e00a9304917f0054a0848ad802a5a9a085c015021522ae00a93d0914f0054b2748a1802a492244fc0152b11226600a95e290a700544294895802a521a448c01528f1221e00a9452910b0054978487b802a4cea439c015281121c600a937890db00549b6486b802a4c62434c01525f9219600a9294909b005494945c1802a1702014c015005114e600a85388bf31e3c3c587790efe17e2425ce71119920be29b85250a6614b44344827990a3bba412d2b906992076488968512391ed612f82631f351e1e7c08261213d1dd688b825d1f4d08961208225039d1cfe31d9542838707040e1472d8c9637b2278c52109e11cae0f083648e33018c3da447389fa11ca34dc6810d5d0486090969a85bb1bec16e46799ac6002a24fc56b093d13b62a784ec8cef150c3954637824e4b220a2c1e5028917fe31b968e87d7174c1f540c5802a09b415380c48a371bbca7444f38dea1e1a278c5292aa90d66b2b87ae85bb0c4c688418583ba061203cc1d31049004e063960880170a9c16e800b047e080c1ac916d1f5e10548b1400b8026002c03c829127c2228c229882c86b30a44009c359114e004c22888a286b3080c15382dd047e458c29285330b76104c8b342dd840a080c03c936f05ba20cc00593e1064b114c47542dd80160814101807926de0a449f0811c84870a4445341f5817e1d6208ec8ef08a223aa059c8cb08a2231a005c00b00274f6c03c400b8166228c005829108a2229a005c0b3114621b40ec8205040601e49b7889502ba002c0108013105a028408e81f5012e3f020fac2a704e220b405784f106b20c940fa889105ba1bfc44c41f589e20a9c1ac820504021fec44f88990dfe1af446c878b11a622a208ec01300420284416886d0402025c7d040b380160814101807926de0a9c11f88eb03ea114c419400b823a228c121811d054e13cc1488899104e21b445385ff0b8e4e5c33c86770f161d9413b80b50166002a279c2a7113221b4416815d015e1af49c9878a853f0a9c137c26d0525090e08e8205040601e49b78894823b04740fad63b04060a440ff85250a6616ecb21400b840607fc85782052296080488a81f522ca3bfc2b1854300621cfc28d800b253e0a7ca26411d8026008405082031f5e026c43f8453105501e608e807903fe080cb1d88be823b0a9c03c811d047e080c27a826f22cd04762798243023a13949d388ea8a63103490144f3823a01e42d784f524390b6e06e82c30f6d09be03c85af0239090e08e8079040a07fc1018783067a233c0b4826f0486237443881d709c6182c76f93ea848713cc1028203067e1b3c19e81690f06047412193650a6213a416d4243840a080c19e816904860244279826f023a1bd40ab833f0cda1e0ca0c869b052220ba34dc6f527da1a6c0f281dd103a21fc425879502060d8c18488848487090c279c07904de047437a820504060cf40d9833f0d9e19b40b4878303fe008400980a1043a5a1c3c687ef0d364ad4279853190f6136c43f44f38d361dd416dc4e3129109be1028203067a055c0b488cf0f06047403c82a706b20084100801311fa235c43984f309c609bc41a80a10eee02542988fa105b63f02137c26f04850ca6148890684df0814101833d02d258ea121c07903fe149429982031abe590a08ec079054e14dc10281ff0a4a080c468811d11ea08fc8a590af052e0b14471916911b218b208ec8d104860bfc194884900f2243410281ff0a4a14cc101833d02d2055c44381d706c21e4c39d811d229642bc14882c30b7205ec0489642823b090c17f890d054e0814101833d02d2221c0eb83610f161e4c3c1895109e6233c4718157067e19b4194884906b2047418f89630df618cc3ee85c703630a444b0411d921a221c0eb88d1054e0d640128201002621ac08c811d01f606c41379032848701e4153890d040a080c38c823f11ea1e0c19e88cf02d225440ab88e3110e13cc0eb88d10602090c3c983608e3324341028201040644548a5915105b2238c46c936b12c60c4c4354329854e01e4101832911ea08fc38c88e311b207fc8578205229614dc292862d11a20b148b44719854e01e4101832911ea08fc10288c322950ca648681e1054e02bc066807906b2081401082010406004c3c1833d119e05a44a8815711c6028444384f3012a3e847e082d905b61c641b04243854e0d64102820104060c048c2912322a20b6c13781b0843b1bd49ec8d6d105501e64468899115a)))) (q (q (ReplayFast.packedGroup 6 0x35c06a81ce991f323c7cb853d1f29323e2a18549202932260df81c501e9321e1828ba0990b2c2c5778af318ef0c24466498d931e26341848998945f28bc4664c6b82de134a633c685099d319616482cd220d1b26a5494db0d912ebe5f08307175d11ae2a6846a98c3164ca7a404f809e233262fd60f135d2086410901898670b3c90c4beb925e0ada59ecbeb1866110459e4c3397d62df422b8b7a97f72fec6198ffd04ba45ca619c25f04c63eca617c4b3188d30b6b0389c297071a1426a425b8676096a027c04f096e12c45c14c278dd61abc1ad834c984b2ba416782c32369302e16182c923192fee7c690f904c242ca5f7d0b71f2609848854beb96ea2db42228b72957b13a426d8abc82db05c40b6802897b31c542874bcd81160fd25e4c89101b12ede0db93d297330d7409481ce96df352c19f414b83d22482085c12b03ce042c0a54b2181a23cea05ec1ed017a073a472c76b11ca408a581c32d10452bae062828894db09ec2ce4a398a7e0b1497049f1837e4c1c94685d30865276e02b83bf13b527ae29f929893b704ec017806c92f351cc0968478864f10ec19349719c0a0b146d449638112073a4adc95b1636169c58f4961859e34524adc5ab0b5e30724acc3f307e2166426946698c7619a2476c8ed12b2050409e902092b33b8c09f8ec491db59447754047808e23b20d2c047034920c6023883092af011cb554953808e37524a8c04715d5252e0238b02928f011c5db4587808e161a390c0470e41069e02381a68547011c1514945808e2c82085c047021524fe02395ce8c0f011c303493b808e4b8a33dc0470cf524d6023916a9263011c63b466b808e19aa497c047280124a60238e409243011c6cd4885808e2212076c04701d919fe023867e9233011c9aa486b808e21aa48bc04725dd244e02392b29223011c9554819808e2062375c0470dd5073e02381ce921f011c3038db6921b22b433249098b2609542ce939c898f0c4c26349078f8630ca027cb73095a2dba023c04f008d24163a387151c8923ce5e684af14a1234625688cc907b152c41e48c5a69e147c10c48bb806251ac98688ae916b0f2451148af806253da452c01f04b122364ba8973095a25e2421c00d27ad20fe6d787fc907b0b1c9bf46e386062e8236acc1909f629aa30dc54300aa23ca27fc54d058a186a266c031099913f6145904889f712bc25c8c0a89f301542b3448f83ba22ba1b5c1e5095a18c41b544078522516a0ddc52f0a4216ea027c1bb07f6013a0e4c7230acd06eeaa5883c809f013c2068e12809f013c41f8df1082a336a027c83f082a336c02284070a4e013c7278c97075a33bc36a84fd0dc613fc1ee83ab002e06ec5fd8e610cc2193c05481630b7906ee0e484f9037613fc07b813d029a1b12203c04f107e0fbe2a985ba809f13ec27f848f07de20fc1fd84ff09f6123c1f785df082a103466d8e13052213fc27d83ef0aa616fc6f883ad1ad6029c6a38c9719de150c027857b0fd61d3c6f786ad0326398472f8406891f0fec42185910a4e14bc27e84ff082a103466d8e13008a123c71683ab002e2f22247c29109fa13ecab1950f08f239242478e4e90df0034a864849968613945a44843907a20fe20983fb1cb920f627d84ff2612104c20a8cf4906b0d6c27c87050d060692419d1151f42097485148318bd63252416d5fd059e57d2410cf7d059e3e5a3f3d01904ba460a3e1c501104113ce18786150b4e13ca3bbc77714ea12b45364777895e560227ac191256d12a606180c7110d0a3e0ba868d2a8a0d042ce819f0f85087627284df171104260848831051e042410e88d11176002c010853309521bf437d86ff1196233446385d127c20d2441e878307e912a6446800b040a080c9ec87930e7612a44378349012a1e0c39a88c503660e249f888c689534f8422988c6851f0a3c0848830853f19b41a2428f8d2208748b6828f053e13d4b5c428f8d2213d4153820308a6228c14789010b5e3eec0f0938b047e22d2192c2ff0ccd042614f84a90eee08742e885370a4a14cc2968109105a17b42df93e108a62292084c29f09521ddc10e85d1001614942998109068e16fc2f64109854e1ddc005834b27c2042411f83251065042614f84a902121f9c8b6820503fe080c7d58fbd058a3e0a084c29f043a4a84084877709ea4f84229828f8132228a084c777053e1f9c00582a7040a080c41688350952042427a834727c220cc421823f271e105414744a98d9e1c0c33c4109906a04240e881e5256a210a084c21d053e17443f3800b021221241a58783095220fa084c2a704da0424357477780160a7c1a883490a66008410e87830406081439a81bf0ba21dda47fcf871fb60b147df48fd859e414247ac261222523ce6bb80310e8a1d343a3929d0e46236e38a946705ae23d2457c11f2af9222e1d48c7291031fec190484f83ce4e840899356908f138c46d47e7853e1f9c10e800b0e0e4a8435684f48fcf08740058537040a149410193230c5a1aa442792a10fce114c2288846909f4f849f881b3116d20f63848759105706dc95a477787ea1d6210ec21d1102213c415821d27de1dda415c21d04060814005835106921cd40d993f10eef10f42298934830307542758180843b087441a88ff109220f44408847105607943bb482b905a20d437a88fd1066) (q (ReplayFast.packedGroup 6 0x2bec803841124692f9652b84b317c9374650584b315a12d7e315886c96a317042524b1390da2d4225bd48f096e2942076c48501da041a55ecabd16be3742438d507143e56a458947298b6a1c0c43888690e513abe50d8b3306262c3a704c703043609041008e08990f321c37541af83ba06ba753c8ad06553a8e4568dd30d421baa74ec33105693a4e04e809f0051052e1a8814b069504ce09988c29cff39fc7498a1b1d2612cc5934e998db61ad274bc5530b7e0e14340800f09ed3a4e73f84ab0972285a748cf3307a24852743c6fb06c53a0e20784171fb93a0679b83bb1e5d39fe50a8b19095e2c5a73dc5ed1cf317342e78014916f22dc1a84e779a5215c2396c72d2c3e519248cc2411231234657e88d115f139ce05c80bb110d39c60c58c949cdf01146db4e6d8a4e50ac1d54db38b9e36ca34bc6f50d2e4f9c9be4c138a7e32a255ecb5f1fe921464288abd158a13746094e6bad4211ec4024e6983e20362733c16f09a1398e7ee90df04ba457a730c1bd011e219242fc00b10be066272fd617029924362da85b30bd622b448686a1106139768b18fe704ba438a72dcf89082a438a72cd3ab2d2939462a88d491ca1394e15b8d509b5f4eac98092451b5d39466fd8d1c9c9f10541fd840d1fe139361ee95e69c974b943b184a3802e0eaa097c12f0945353e3218d4e9c9345dcb0c90069c8f10342088fd4869f023c45f8171069d390e1ad81ce9c83189cb4b4e3fa1ca097c8b24e3d8dae1ba42f6412b80c204ac1d54e398ac63cf4a334e378a8632a271ad151219e097c8e747758eea429a718c6d12a6138be29383aa9c5b097c1318fb896e3150c5b84e2b9dca097c77f4b7180622dc2714c3d11dd1389e1db83b91ddd3896712925107a23d32712c3b707723d8a32dc65b114d388e02280a89c430e640144e1f81ae3254023849e9c3b3ba412f8f029c37166c12a4e179f2e0ffc87e4e139c7257726dfc35b066e36fa708c263220535767ca826121710ece8e7826122a10ec66ae83b304c20ec2707ceeb04c63aea705d0b51c1609848564e0b9f0e097c7d64e09845e37f2702cbad14d228fc1848a509bfb16cc2da88691b1d37ee352858f0b7d2eb6717830706262eb259fc21b048208c459f8c9c9beb295cb158bf4896f12dc52d4df3827e05047644d45838a1d626a0cd451a8137be19682b50a5e20026f6c24d065a37ae69482fc9a9724ec6a54de98c8e29da5a8c59f0a71128e23884a2944f289c5a68b508cb701040a8454f8dee196a2a5c54b0a9e59248894de7865a067c4ac859e8b0301042c04ddd86b61bac6aac9171aa9376634383449bab5af40544dcd8db2373268acd150b0d374e45686608c7f1c0c31f86ea9ba30fe4800456d8ada198c31e8230918702744614dcd8b3e34a26e5ce47151a299c25b8a869b932a1c07d8adc9b7f073c0758bea9b771a347c74d1f8322347a2dcc551150616e26dbc93f015136d649d944e9b6717346904d19802e34624a8c18b127e254400680a49b5f011c1d5463f834a0ea431f88709b5b534496393ac9b5710e45b24d9d8a3a24d26cdc0470751366636c833105f9365e09e8f289b2316cc38185b50d4a363e69486ea9b0f0d2c1578b6e858f437485e82c7204135766ae966b07963fea6c0c32d258d359e0268028817b09b4153818b013e02f2552d0db154a41aa6b2cf5924720f2c9344d63a9fe565a6afc7ef0d3935767f78ff7077e3ada371cb670dc6295a6abc58f1aab1a1c29c4c878e52190c29c4c25990e2fd2574cae9184a554c8834d4f872e15c25d0ccd300d90c2e5d0830b17e935362a9952c92db077c4b64d4b8c0e122a6a3c35f034a4c2a679ccf31db204fc7ac4a09a66a28226a2cefd1d5604fc75d4d419dfa3aca69dc5af281934e607684869a5b06941d34d298c8a190429c433384da0a9c1af824b066621340e7488d93d22232693cf631e16097c7774b7982de13522ecc45116f1175613682a70bb21754690c0152191347ea8780a5026e24fa2ccc5990dd52de62298e84954b0b0c8c944cb954a2de45ba84cb16d9347632e865f0dd5346600f81369a2f0ccc1a44d158666073a479c8f317a1341e35286ab0dd533c65ce830517a902f61af884d01790c2e1858a5699df33c40a08cee8ca7341c68a92230ca6485268ac6510caa4862689c1e703291a66328920487634ccc6e88f4507623d321d9cf0107661a6478143b387620ecc785467d8b7e19f429c4d119a26344479b4d139a220ee49044d11876e0f447974d0f813602644c04d0b812a2ad2684d1c307f24712683d1d1239a193c8e441cd8ca214fc0e64cf9a56203c267ac08110aa094a050c07f0141240e481887c99e7050409d909099e33b3c09f8f3299df04ec8394ceb9e3a588c8e44ce99e0e04ec8234ce38436090449782f1129614e2670c21b0482073c432893499bb1c0435846cb917e1b2a66dc6ff030910fe2e5843f138933660df8cd7836e066266accd51dce0f448774cd587860f147774829827a525441487a1000e1c942b34cd1859e223a667d1d1059e417a5eccd010c9e2f643cd4cc7915a21aa65fc84d128d32f6353893a996f01140524cb1a1ca0f2c7724cad9ee60b3c7f64ca980aa158c9bd4ca5859a43a2651c93f0149327e383932f054a327648c82309937550c33385511159325e0738028992b) (ReplayFast.packedGroup 6 0x5c68f4d0b9a16270a723c759222e031c1d444278dea109a715cc0313ae111c60c468f86721a3a706ce2b1e712bee20e8f40934f269c53dd5d51c8e233252fc47307be3c4452f8f571c19297e78883df08e60a4452f8f5715f629ec04c900694f7270c4ea831312dd297e1ef823b14be17a4148804314f5297e52f847308cd269e4d38bd494bf297c2398f5694bf08ec78883df1c0a010c1488e311156297c919c5d12d793c462398f1123ae10447e94f11847611cc14880431c763c4253dc0a52d7a516a52fcc2d14f651741898a5f12dd30b66168bd0a46325a48e6c45317594536b3a91f49cc30714730498f931e266418989669aaf06dc2fa8196997b021c0e74bf5872e355c6434be5997a1a840d28f3c975b2f945fa8bad14ad2fd6188830d17e93efe34183489bbb15c46ee4be5919a2d9c1898a34975b0c3c544430b92d6114c1854a45821e061c0238028948711d466f4a3f89c6313a25bd5ad23b911ce239870714860a440848c9b2a860f7c7df85910c7608ec4798a3f0cce55c4277447385220f7c25b8a4307be17ac2f4823b0aaa2914aa693a314ee1234239862c94ab114c4ea4a4587be0a4411d91790bbe29148e68cc119d529164b7845314c9290e1488bad07be12dcaa182a50c7628fc479c8f317ca12e42558a54947f3c0c522914d097212ac1808a42896f29dc25b93b3147d2a4653e8a8b095a2a4241fcfdd1fd23e8441f8eb4975b08ec14892531e0e010c71d4a3f861625ac22c8bad147e0c24534522da69a15ea8e6d1d1239a470c5ec8f1ca44f188c31585389e573cac1678ecc9de7430416090f29dc33bcc16582c11dc13bce78d82bd1de5483e8c390d1058a477a8eacdd1157d16c62d882109e0f3c1c8ea91dc8d1f166c3475207976a0ada8fbca232385229e02488a6a3d349948808263200d479e0db931a849f093c14451d98bca143a8d5c193014d468e69482faa32354acac682889fe7098c7f951838bb6460a7abd1911eae0f0c79f519187a20f1491b51619fca485c1309160a30b438490b825f22c1460e064828894bf111c52f50bb8dd6069432448f59f3223d485d43b387663f328bbcbb5057545ce06a80d7122145c662d84b5188d45be0c98d629033035440c516d810245ae13f95c8a2cf214c0fa516589020f7a8b1c2911351453625584b91465333e66790cea2972ed415c4df59f9a433c13191ce94df0adc0cf8a6e896f12dc6fa512388aa11444d7511790a610b288ad63706ca57dc62b510d8822480a50fc2c3232d0dce1b98a1f05860b3c8a75009a35e423416191009fe351ec7f84e11a01238449344bd7ac8a48825e7cbd717a2136c5e750ff88a2139460e50fd88762db21f2d21707ca3f927fad2170bca48524e2d03d0586447a2aed10521220b0c8d941fd83fa15724dec4551379235646a84530872271246ac8d5138d29c6538888c8abb157491f84171fe90a862a18563054143e643d8288a1ef16ac85550f588a210ec5bd4f939f26140c7c850719ee60ffc8384815902a17b285ec2e9065e073a85cd27304c6405a85bcf8321c942d63698288a1671a9c3508d8ea15f176cb0050adaa224a9a855c09b04d1296e52a84ad14b5429e95393768f5b112c22687aca13f112c5c748fb91f629da342c68509a5422e37286d70cc1421e0c8818b039d414e1ae8bb5288537363708dcca0a314749c04b2588722c925dac0eb176941067c385bca033353c43450138b9e15c27d9d1f7058a4642595c63d0cc1287e85590ba942f3ecc50b8b2b143d285e25884bd142d400e83490d9058646427ffca1d095e2ca27fecb8f146e12bc5c24ffbabf61804721c0ef01d6390c15a4ff98b2a0fd27f8ccdf0699166638086628b2b16542cc4d218b2a175c6904fef9076150c9fc4b7d971e10e45be4fd1862656a27e3c6e103ea24da7dfc35d0c7a252a7a9c65f1ea53eee2de87011f0e19827dcc41707fa40027d9cb17142a12d458e4f9b9f3616727d8c88d08aa492a7d7c37918513eb621c9662958b139c5624fab8e021aca6c7c35d1b1d0fc6ae883f307e21a2468e4f9ba8be4ac27c7c6d90d9e1982751c6e10db6183442947778e023a8a222c4450eed3e3642984329f0f1544353894b0b7516de29785b69f07467416190769ea719744a580149e9b2bf457c84af141d20a61e4882897b30f1c5ec48df89be237a4cfc193133d2c062d58b009e9315ac9544b71877e2dc274bc5911d2d02f604e80bc88031bec20048e180162382278c52f09e13a763048e9c9afb55346be449f80c2127a79ec5b50b660a4408485389233086c48c481783aa205a02cc36f00b11d563778754898f12d42634f2f83ca546a788d1d707f24792538c43d08a6268c53884b518413c367e983ff23c9119e23392390822402a783c40f07f247a277fcf071dfd2c4e14881091625393e17c959110c92af67278abc9e17294407d8ab49e0f103420991dc9dfb10e43bb48abab2222aa6d5cdab16cd391e1868a6899e333c418095da86db391c77e84151f9d0c2e1b6830a8dc71b8c522cf07146a0c045224f07860e0c345ad4f03a93a0c041868a3e9e032ea4532830717a13bfe8f8840f23b12ed607781ce82e3007c0b88bb49dfb391c8ec4ac98dea2b220c1d41503053be683990e105864662774d21521c23cccb3992069dbf1bd4ab987e49d77))) (q (ReplayFast.packedGroup 6 0x1c14246530d84764c2611482928e0b154c69885bd02121c144d88d310212154c2de8705070216ec2c881bb11ca121c07989e6a60f02644bf52fd850a0a4a65ecbcd197a13da6d8c5bd1b624bf40c680412a1e4fc40dd8e3b02120f7c2a989e6a60b0c64a1152fd8b7a4f846d88d6b25fa23944d852fd9b62543c0dd85bd05722704a95855309194b8697092f188a24b9e2298996a5c3265422a8b309b63067408985bd27c20a4c0ce85bd037604246d88321046e4a2c94786f307c60a2417e8e8f01ce092c2ec92e7022e00a26d8c293033a06ec2de928b251e1bcc1f18db1149228ac95292e1051246449a1855309dd4b860878117021208ac13d802923aa16442dd855306d9333e32889ea994b333c9708ca5204538163688e04a5df2b7c2708c4ea5cf08b40988012a5c734a429c8853045e0e4c2b852e185920b2c83d52dda1124b3e1ff8f7ea5932ed41594a2789d6289a250c39709412e1e95d8e908feb1b1c3fa4a3b970e12d451d52c5a6164ddc14452c183961ba43ac52bb879a0f3c79b527fa0ea438c167921ea4b30e4c2eb842ca3ab059c0474c6386ba0bac4a54b2196423fb2619d07318664382554c4d909ce2aa261bc759085e175c1d44abb9d5a3aac1678ec2940f318c84b4a05940e475455d84af1409279e2ec88e310a61d62373ce65032d016e216842f00b61b9a4f0cc7d07a23b4a423c461108d27664ec84b513c2115421e8c3693c327ec21d89e093b3276422a843d184527664f3843b13b11ece8709219225e59a47994495896a18c408f87b309291c16382928ca1e7326493f50ef86424b0c53b44eda4b213b4879853f21dd277e2268437089e277a95bc2eb06621baa959c8e30865374683782cf240931461ad82b2969f15aca094b4d8906335c23c4a459ba20f0c1e28f64945306345224a2789c23142512ca27169a28945144b4d944e2d345a751ff856618241a1405d810a01740654cd7ac1a12324f8c43313e2335a62dc7590bb10196032802882c327dc0b089ae947f28fc62d4405a3fe1014905527fa4fe115422889d082c327e44dd8161137d406680c8c86944b12b425d8a248cb31be432c40e9891a120c0749330a14f429c1ec49798a5255444bc52b1806600f4762527ba4f61144b2a52ab96ea11445b949bda75a4b0ca6845d98bb226f238dc71b28cd37ae5418deb06413d5e0df81b70329021e043951487830f047ab4973897a12c44b952a3a1c2193c8745299a5324a8c20890dea547343492c92a29ba33d1c1e89242940f374425c84ab140d4aa6948819f09093a1630a8c16937b26f44ee843b1d094a5694a86ea91c7030c47152a38422288c3a29201225657fc796529f8e4622ba739c433018613da6c2d61703da0364739814c8de71b4c37942159a1a153410a8d8509fd1c865da8720a5333e245118fdc9e871b4c2b843e38da20f8a624cbb3177618d4624497192e234da1e0c3cf07820f347a1529592321772949c08f0b8106862b181a0a51b21a4359527da1be465c1629204a4c350ec5248609178d497643282fca4b313b42a685432485495e4eb84551839406636d9018a49f1eeca585249a58a337a8fdc409083647ea916c6d1245948fe10e8b92a46f05ac268522d8db21b84643519994920adc092814ca24706749a28e8e9f3f12240cf88e49c8748648cc82c521c1381636c86e10dca321a681cd0300d12f362c88bcc9863390c15b4b65834a14e25add0e3204605e47c449b1a24626c2518c8cd14620c4c5b248a5831a328a33dd31f1e8a107c75b43398b360ce44528720874719ec1d18903047519ee33d83a302262d6a612c40f07fa47ea33dc67b0e060e8c976829102120e8c33d8c310b6a16cc7028c252cf6269422c8308984b0f7c612867b07460a440848f9f1861334e6698b72986330c40fe4f9f8b6a16cc7028cf09c8f3f742068fe699a7305c1878bd0984b30c41d181390522177c61283df0f5530967eb8fcf1d663e7c2a08033177301542b1922c8cf719ec2f583a325da19ec1d1823b0aaa16fc2c8829107be479c612483f915e334ca33467b87462ee441f8d690e1619ea41fcbb9052220fc6874c258f7e516a5dcc3a32a720a4441f83df1632114c4c8483f977230c41d1829106a208ec0a88cc1107e026404d8653130d2ee6618925296b705441d14309977223345b3830916b52ee66128301061e2ee2032c84d00c9381669493ba976f12a45db4cf199e238124b1c08512c538165ac88cc9a1f112c227899496b32d641848b6294bf544c68a490d927e4e92239c0e712890e8e2398d0f28ee297c6878473121a0d441d1490d8e160a4408487c112190e8e239870b1a1e19a41488a5f07be17a4a3b83a30aaa08ea1d1c0a729f20d5c08485bf0b22391c1d18c730f563f741fc8fe09a1f48fc1ef8a5f047615542398d0f0e160a4408485b3246e381291fc3df14be17a411d85551a1e0a44084835729f216fc2c8923f1c8e0e8c63989a6a47f0f7c6878291276638164b5844f1c0948de69495ab05f53c4619782f48cf70eb43c092a11c7a19ec639487990f214d252fca5f03f9343e52f836c89470fac25147ab9a1e1eaa52fc47305224fbc053447394be48dc2394f03921a189ca4b44739e2211cc1ef8f57173b52747818a5106062e7291bc63d2a8539ee14881091cf548d60538d1f814a) (q (ReplayFast.packedGroup 6 0x7b41a8834906b60cbc6db84ce8cb34c5c59645f995521962197c35b040a0cbc4488912899f36149d582030e690966a3d934304b21a2426744db958213ac60e44b1a21249c416291b682bf46bc93382c52201057655f8bd106f2303208dc5bd1a624a32027c4e103da057c005804511de02046998091029a049c092811b277a4ca45cc948105fe044409c8291019a21f428b88eb11ca0cf4466804f075a0dfc0ae84db037634c45c188b282bb239457f8aef15262bc457984b10dee05740eb836525461e4c2fc8d352c4d136e70680010e3e1d1c26d8e3f2441136eb4492a2809f145c0228291019a0e1428e83a91dd2136c0278b75086243f2475d1ff2331203e8c0880f1ab923462a9952a915316bc855480f9c5a4602270d3bd2cd9057e0af838103da4ef4407820309c223ba407d3bd03da4ca45cc8111116e067c24346178c9e185a406d1050c9e444a2bbc8d1230d0c9e1938b2516610e0e7b28ed7059e3bba0afc1ed277a4ca45cc86bf02be14842928383240e23bc45b84e181020362088c4810222054226dce8107a60ef490444d1a1c6466c83a8d35243512c6872919d130641da1a6c85109b651a42588c470aee30ea088c1110902155c0afc1ed257a397a088c4810aae07b4994814d024a049c088880f02221204994815f25ee155c406415f82220d3424092790cd24ef40f693291732053409295fb05fe0a4443e85b90472057a088c34d09024ef40f693291732053409295fb024e0e0423d86270c464ae49f884d1254a4e8474982a711d624044a489550222228a268d3bd03da4ca45cc814d024a57eca4086bf05fe155c1488239267613440afc15f119a2aac5c48b6711522bf20afc8f102be1382478cc5717e62cc46268add115357dc1bc415f8b562ccc5878b2d153a57dc0af8417282d13868859095058646e2268c29109a257dc97744d1852213445f98b3115ae0de462644d183da134443f88ef08762b2c98888532d7913460f684e109a2252498888532d7a23ba32ccae109c22e22268c4e1087630a21a6c48103da053409381252652155c454880f1152120499493bd070211ec0f6865928f613441a6800b11de020c06c465991521964240831f0a0219a49de81ed265205340f68b99024a57ec466823906a24caa454c65909024ef40f693291732053409295fb024e11ec31392b917164a949d08e93054e242c4a788f1277e22a25c5c6590c4e1204994847b25720a442288bf718a62cdc57186ff06f1203e9d08e930a6e203618f862c8cb3203424085570702114432593bd03da4ca45cc814d024a57ec17f860f0c5a4bdc11c8658901b12049de81ed26522e640a681252bf60e0417f847b0c1e4ae411c84510cb31be432581ed277a4ca45cc94810522312432c84ad17ce250461e88ef101a2b4c1bc8b28901b02749d046598cb2203440787d70f2a2fb45b48b8b09b24dca5f6d00924ea13645f6496d828a25b29a2c145268a076c4e3536d838a03d4471535782260d429aac877081a49f29a6c59d2c853ef612f8fbc866709f4199534985d60d029a2c14512da295a8afc25f22bd3a0e741910da21a3faa99fc5cf1a9d2d4600f847116a139de2da85b31cee2eba99dcd310c923e1a91fcd31037656343248d0699cf07440cb8a0298a310442068ce6989f313c53f94b1187525b60f1896c97d731445f548a5814e01044524b6592962d928c3caf325e62bf2553c189023125fe5538aab088e25fa7a1c6072175069e32281a6948329045294f15a3be0b148c349ad935a233262acf5b1e2a0b147754ba7a01a3f141628f90843b087491f4b8d887a114c5bd4989930a13944c44231923208c2570caa915550c0e1818ba695b74a2c62a4ad58da23d0a10ec21d09b22e32334c66915b62b8426f8ad4a66f07849c880d293e727cc4f684df13f126b64d784ad13594cce27284eb15554cc65388e4293e7139426c89f299130a246448aeaa4f70e4c7c64dfd8d7e0c825adcdfd16b605e493d4ad795ae2b72995cdfd20e949ee1618fc09bfb438c161919a8f6f150c3db4baf86ba37f25cfcb9f175d3ee6a058ca4944f591c93d466989ce289a02dc6b900b5190e2098fb88943190c250424f8e1219a2060c0c1049d325e1028c9692bb0424148895c92ab0424148895486530ca408448cb82120a4446541b183620422441c1090522220a4a6c109052225324a0c1090522250249cc109052224e2433c1090522219a492c10905222492121c2430211379e1978de6869f005c1a74dfd8e0637f242fc1e910bd37b61018dec99c308046704ce3840a338a70fc6e51c3d282617f8a0889bb13747f651698596470a19cd16b06712b9611d8ad9a9a20f7226ed16904ba43a226dc4dd15be2b9426d8ad8a64b32945249280973f0c4c5cf5321872a4aca949c1bd038a4a4a98fc23723060a4a754c00f1d5147568b586ea98ab475451fc117021e00a226eca3f09d2137462a531ba0be472c0bc8fcca633238c3ac46998d32480298bc4e115394c36a8780a713820aea19cc3390dd542b685691829b634b1414947058b7a4f6c4d88db10e0a4c34149823707be154c024958d2a5604345754db19b621c1498683210b7a0a4c11b83df0aa601248c8959507c6512a986d54d03764a049868a4881df0adc15a80ef268d4c4e10d823a8e0b1c1428b848c8e0b) (ReplayFast.packedGroup 6 0x17fc218831b01ae0354380829129fe50843e78c3117d606ec35847cf803a035c3e788e505220f7c94392aa8f9f1c0402280a91b6e5a8468c44318bfe0cfc11c801d046e035c19087cf05d232543e7801d06420ba449f942102ae024414880a9008a10c41e083df044a58a41fb891d081a5062218c3df086124766e890de8f9f007419080cd11ca1feca10884b0f6517fe19f891d0636035406b87cf0bfe30c248ec33f003a035406b8349064242f43e7c3490f9e011424647cf9c2a1f3a406c08128551f3e05480810e6910c600e80cd145e1eca19fc239067e0d4411b942f01ae0354145829108620c6c8648c31259214bc14792f90cd207d493f871e88630074190843105d239ba218c3df07820a442de891d10190cfe11c835111ca08dc14580d5019a1ecc00e8431067e0c6c3fd884a867f024400e829106423e3c8648b870e3e5af40fa942b1a660cfc1ef848888630a442de80cd0f660074a9f93650642233436886d30ff628ec17e9449086206f41ef8cf51a6607d43e78e0d0b5e260c91047cf95fe10ec57b44cb9cda4d3a218c0910522122421887cf09952bbe3d78a268bef0074148924b0bee3bf421d8aee97172c6c51cc45116311ece74887b292270e64489419583d20652406c3c1101906569d5819488630a442de80cd086202a402284ed250e256c8998a3921ce217479c4b839dde04f481447c3a20e1f0c7754b7d96324bcc5864b638e2e0f444074b6187a23d02561cac317aa30443058c1e93df2f4c5608c0f0c16307219bc33707a23bb49db8f08866f0cdc937480d89da007414880cd0b7a256c51c89ef111e4414778910f101a537a5aec01d05221cb419396991c652cb6225844d16612c96b298f5895e30a4419347318e620952577c6fd1f5d2b9600e8291064e0e447194ae18826105456bcfa71f2e3b0464796529597104c20a900a9563139c58c4aa980c204da503c0471a72281c2434a39a26e43c4b298f44926b035c02292bd1c2a147464a8047126a0ea2516c5e51951287e0ef81e51459281e24d813693df223c8154983899e193c4069653228d253e40783d30e2d24d624d8486925f0ba405e81ce925b00741488d3a923b256c5aa49158c761b7232cc4e70cb1244e2e095f0920f007414889ee912f02ec05f8e2f112d23be00e829114ce1144532468f925e1a3c37548e18ac6089a463d0c90cc22fac00c89368c0712642b586030c9122f66e7857c917716747da46b18da61b6c35846578d82195a416c0551471207688185e522091f0e88190a5220a1794609452ba5922924304852f0a551afe0d283a884b71feca3983aa8387241ca3140898112070c2cd825a8cb74d3c67a852f1861152e41691c122260b0c84e41558a96055231bc20100c600a2298d15721ae097c8f844e1882614c219bd10904be45ea0f6c8b7067904a610d824128464d6449a40ed843609044a586ab0d4a341c1419294817b022419b95352295013e5b4935d171d00760f6801d0226138404f809d11de4ab4092804f2902238408387830a6e123430780bd0a5a04a435f9329277a0a4443e834b0c922ff407686a90d461bac05583df18e622f2270c4e1003917de27887c3095a17da278d5f315b90fdeafb95d6844b2b042288abe803b56bc02783df03da089497f881d003a002c32d80830c6e479c61b804f07820a44684891319e1089602783df103a0fdc11c814701aa007402781ed027208dc1e08581039e08940348d531176320a1fbc81d003a07b435f932929020244027813905220c7c11c8237051613c467a885507820fdc244caf516c22cec5b1963f16e90fde7cf90b707ee1222442ca1f21bd122646385e516362f045d5829711cd0436999810c865f0c041878bba803b12241a4835b065e20740f680d5051618dc9938885003a22da47ccc7716b912261978150876b1d8c45b432f903a03541da881d010201fc00f800f009e22dc1a495fb033e0cbc24443b5929e0ed440e48bd91f2247448a892d1e5e22f24a7c1ed29020d241ad8351009e07b499484f10e6a0a2c2ce80ec929349041e88f44922754fc513401d949214849fe801c903b07b440e93f106a2002c6c24215858a0852485c85919b909561298255002e38ba40ec81d009e0f7a480d4050655207602781ed05220f04922881d1b0923ae9d6828923065792278c14d025213c48cc48c7a1ce480c79c88bb226503b69c180ec87ef16e40dd933a82a749141488a26809f231c02283f703da013c0a9812911d623c61458ae491d7231c0f6804f02a604a40e381bd05164af46ce823a918f07b4027961702a52096a3d88249183203c38b83bf17f50076294801c82234eb411d404f809e044c0f688eb013e0274088820511dd044602788eb013a027c089811103da0a44a40814d11de0494470820303fe14dc153848724f211e46dd887d069623c44608c7d06e6058c08e864f047e281c28188a29183233446084ad118d23c60ff8ae9016523ae02784e18226138230bc53f0c2d1a26267910f0a8a4442267c5430a7e14f4889410d9562139c5c9404f809e04540a381ed021a002c26794fb1b6e3612267c10d0016013c93c847d022a051c6c284cf0d1217e46998bbd1ccd1c7e87a8b7c8d1307b46fc8db6899f013c086800b022204546c28239028e07b44b88db6821b013c0868115028e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19a226ec6d1159d095e50f8a3503ba2d9a0adc4dd0c9e5a020acc159009e00741489617275608dc145832104ae16f40dd815b03d250c449893e101b202e4043876313823a3c12d8e4d0046132e2a994d482b705641488257037616f400e8321009e0a2c11b93ab2c2e3aa43b1815b268e3a3c1f182fc82b70a2c00e8ea90ec60a442de94211a620c849d586ab116e056caca8049157a02ac7268eba84af056402793ab2c2e095c0f4893101b202e42658565801628fa265c15904ae07a406c80b92756585c498801d0642013c11b84cb26c60bf41028a3e8997585c11b801d064207a406c80b906963664220c679147d095e0278159046e0a2c11c801d064211042658ea905ae4eac14886b7066e1c342b292872532590c12b95c904a6166c9a486ea8acb0124aca9285082a21da265c01d2c2e4d9436882fd2b2a01247414441803a0d441a48683046e585c2659595009207f2121c59b04ad0566121800b009e010400e8d630b02027400e815919290cfe5968b8a8487013c00e916e832b41cc7f281792425056e1a492b7116d05664328320823b4bccb14404f823a013c121823902b605641ef83dd032a23941ef93ab05220dfc35b84872a564d1c4114195a842002c00e829106fe1c7c1c9833f12164324663859103e9056600e81952842280cb0b82ff052205642b288e52c52140c5c3844106c208943c9873b294623ba2b2c01d052228bc36e863b0d6105660ca9617003a15940ac8b87157e299404d80fb1ee515965c38b728a0b32b472d415b809e08dc11c80cd18661eca0acc44113c22c62027c11d04864eac00e829102b2013c35581bb2d2a0f7c1ee85532a5616ec45b85330b22318c8b3815a83f716ec2c89166809f047472c8239023a08dc0ac828b0486508402793ab2c2e0bfc00e82910692280c0fd83dd0aca1db428284510872140c2bb8a0d159a12bc05f939915a515de1d69617006a007414880cd013615dc64780bf273217fc925890701f61c0434d837915011db61ef801d14060eb414582372756585c17f82910eda026c2788a0b10fe2adc05f939906c22b443c784b50ef22b7c18d870121920dfc55981f51ba650cc2ce82950fd91db601a801d0522033464788210b5637242ff4565803a280c17f8291064e2b9405f9399063643240fa859d116e0a542b284511ffd15965878b270aca2c1a387d49128651a1e45d83708bff3dac7bd8ca91d5515de00e82910d8a2f7cb5494a283f70eb401a80cd0f862b2c93382cf2119013e9d5961705fe007414880b30e3e50c400981fb037634c4027833f07be43242a992f503e9013e148857706921a0c02785fe8aef2aac2288aac809f0a442bb845109ce013a2bbc29116ce2e3c37e83790aee2e222ffca93230e139c57e4577904a13541f488cf08ea154c6b341fb85221c7ca1880bf075a585c17f801d03f60cfc9cc90c91e9a3ff40fa85ab08a2167451a8aab0e2e026c1fbc13d1ef907ee0668ae10522013c8c385ab08a22aac04d8ad682b7231c19041598472047411b824328421a449d5803505fe0074148868707ee1684b4a8ce72c520d843c787930f1a1ccc3b9873b0ec215dc1128b8b013642ac11e81fb116e0a5447780fb2946378c1698f6b02f63dec75585030c9e01540ac815b123e1c3c3b64577803a0a44596844d08962b746e48a8701363dec1e68de287ef1a1c11c811d048650842ff82372c2e0a441a486830aee08941489629003a5a5c26583f70f06026c41084130b560614533478385fe11045588b7c8aef2784ab585768d0f090ca1082912556196e226909e8bff07a40a9457796c62cb2265d3632d2e55a2220c72d1cfe0c6c0cf880486e72bfc57b844115e9090e08e8243051608dc11c82910b7a50bc19b8b55166a30cc281927e866f0a442de871f066e02fcb0b801d019a1ecc19f90c9273207d49a68f4c867f0c84b41884a866f0a445c392aa85bf0f7c4ad4243823a06c672c8350823b0074148833f036208dc08e824306421adc1f18fba8487002c06a809d013e07a41488865192a24840b286b707c606ecae0411d85160cfc0d893e1013a027c11c83471ce252cc08e831b091a39c40c580d503d200741218a0706fe10c2121c70127c20a446f889350d360d64513411d803a0a44190886505d20a9c059811d06e608fc4518451048506c619f81e9047208dc14580d50362132c18d833705be123219bd2c9186205a4343865b06850b7e16f8cf502d252ca16fc8e5099654fc00582910b7a027404f809106aa0b7c45f816b043a0cdc1d689130bfd0cde244833716590b7e1aa88e503d2132ca9f800b013a027c64a85c10aee011c16f83ad0bfd1ac62288ffc8bff0a442de801d019a1ecc7fe8f4d1602383446488e721ce4884416922485bf0b7c1c2457787ba02441488d110911132e00580d5013a027c0f482ff003a0c844328c95124205aca5984cb1046121a265c2910b7a007447287fb05fa1b449b2821d109646142bb41b185160cfc0d8831b036212340c580d50296027404f81e9003a132c2ff8205176a30c42e08aa90a4210c2265c203269e170428f8431008e132a2ffc34b1f1e2dba0d8c34b01aa052c04e809f003a0a4419088650a5a14cc29285370cf21e0c46986cf0db607d49c38af110b62f7c85881b1129a16bc9c5443187ba4af219fc239067e) (ReplayFast.packedGroup 6 0x412450381bb0d320f7c1ee83810e3236344984699852206ec119800b075a28b43d781fb03ea5af42a98699008228a49c44699994a233434c840d111e438a34cc699238528b69bb83dc940f28046b5823a94031da4043411b80160a44b17811a92632ed48bb893105de24fa4edc43b0ebe2f124c6c01d05221b145ef8313038517de2fb8bde83f70a440fd495faa9a08ea482c51707bd23de89982631f410fbe2c883ee8efb179486c467d806e3fba33bcca5119918160ee951c81c3233457e80e115f116660b69346818314e443d80c08b1f1b441758bea8a3324fc04082e924c1144e24192e9090d106e739954888130cdc35985be866f163c33e431781ce081400e8bc9031e5652137c01f001e092c57542478e324eb2000c67702764b7c00040778aa2068cac98d1d0b71000e20d90cd000644848df854300ee3c6c01883d100aa091c7e580d12b6632a438e85df253a09bca814247862e04e4123905d066e468218bc41b219a46fc00191210ac63c6c1e880770a860c5a123c41b219a46fc00191210ac63c6c1e880770a86091c18bc8af0e3a1c9494e87eb2a0623dc2bd42479e3604f48da4077a37e01dc1e691b480ef46d40668003224246fc2b1841b219a150c6e28f1b0062015403587250fd615f43e4864b02b24652029c3c90f89000e8df805304f6453c136841b219a150c78d8237232a0a2c11480031f9601dc12e86b10e8a1d1c3ad8715048e144c1e8857d0c962632001c05305160a3411b91951e360a0c001905d23420cdc28c91b50cce49e4b5e94608007106c866813b0592542c00143158a8635dc1df890480a7014c7e5841b219a0c5412e914f0b3a46b420491ba862b3c6c11b9195062e106c86691bf1aee1d34391943906290c5e0298a011f950c568d48719275a0eb4503405380a64682094c63d0b31000e20d90cd00065a22029c053003a46ac029801d046e465478d91bf0402106c866905d0cee1d3439189db235215bca6881292792064414986d10dc20d445d785ec80a708dc8ca91bf0836433478d8543066e417433b82c902761d343a587230efa276c8d4856f00c6534438c82d7075228cc18a8317075a18c437d86550c0a0004029895f27b10cde6e28193066e370a503ca07000101de03b8075145a46b220dc517234e106c7e58d6b238210648dd441b8a2e469c20d91ba945b29b48a74a1f81a228b2507c2390bfd281e0a091b4931b03444c64a0181a23c6a001d2bf000527c66e181930292051c4864983ad5a2c7a4bed06523160b0c869495b90f657a24a6c7030bd9251e9de8758926b553c5a88e20926300a411682ba828b05141b2490b93e24bea41bc6d1106d241e0f080d28cf3015433c45b18a9216c2480d50f05711d2634187488dcf1b9c0ce422b84560a4a44cc8990641239e14982810475234e0ff8293046643e22b2c87b0525059e0cd81670ac91d9e3b383208267002c099928e898f1b8437486f31f0e1f3a070ca0f01c22bfc2638af281c30a444c58a0f01c22bca45dd13521460b1488c48a7acce0652444d377047521fe00e808710ef0d74845832090b707b46dd8bcc90af251c1a54843813226a20cac19d032a0e2a416c19f28f65112415c3d11e95207e53b888727790e2e1c58a01103e2a740f7850d153e0e2c500801d08aa25f21c5c82d152a0e2c54d88430c1e2154550953f105521560ee84b50c620c4ca8e4843908620ae415897c90870e2c54d829103e24d94a9f8a9f27e21b5c5508a9502b22a8c2de84b50626169c8f7482ba84e115454f438b90aa2a7c385936512fa210c54b838b105610f454c48558716210c54b882b08762a62415c39108be20ac2194843889a2a7c148844f12f90e2e416838b15321b4c9b2843d12f920b640f8a9c87171b4c1c5936512f90e2e2e885db071503860709228903f11442298a9f052225f22cbc59116ed0cee98080868113161c19d80890b2e207a412c01d26ca38ca410c2b3056a007ca9a4335866a4752124c589049120662ce8e0a900b3db47be825f1ed11fb62078dde8f9f1b4c74c47c3822e065c02284848f6705440f788a68aff11b42bf92b50db2539a3c1c42d0866071465e476d8dd60bac4ab46b1806e084233cc03110ad17fe11983a28a57181c643847889972c6c4c8845d163112260df936c88833ad44448ee4809b0e040264337803a2062043c04f02b20cdc04382910b7a0ed642c8faa810f0c6c00e829122de585c9d5828b283e06ec3558a4926ca0ed40f4943112620364ae980871a0e3f1c26583d902a50ed675483b482bf2e9c0af840922ea097487d4337866e07a4220815909120f7ca9f81528913013c19b8187013a02440f4828b0bfe11040ac831b052208e406a852b10aa4a1c1ef9355091117fe0278337032611040f4942f07be054a220c1590882166e7c7969688830564027833703d2166c06c80b92756585c4988f8f0881166e0278159066e51dc024801d03d20c6c148809d0326061c00580d5192a24442e08aa921920f74577433782b2013c19b83df0b3617fc4808291250e256c88645ff803a0f7ca9f884305220d441a487010d065a8435f90c915dd166e00e8d62866f0564027801d2a7e11f402481192b2a3e3c072969709a619a42cd8237051608e41a88877066d166e027801d009245cc08c458180d64d2c73e457788da)) (q (ReplayFast.packedGroup 6 0x35120b8c15b00e216d42d98703052204240fd85e9046e08e420484730d4a1ab41a48d8f06b619ac456832125da095c0b8853884af181c289417186b614a40d282571f36216c0b8882d09ed11ce14892870f56391a204c5b50b661c0c2398409033a4a3c294810f0a564a1c266452b8a520a440848d2928e619ac15c44cd82264f841488a490642189c9aa84b19352114c5b944738b6a16cc381829102121a946c784731a0e22b41908479a742044c994447398a201a2135c5b50b661c0c33583490ae210220fdc5b30b6a057c13581fb00e20db4148844f134907ee2f481fa84d701c40ad836d0b6616d40af85e919e207ee70483a282bf0a4408488ad0c4e1cda0adc3df0a2e056c14685e907ba11e411d415b8bd216cc2da8291021207ec753823905fe509c23e848101ee0e0403887030b420a3411b83dd02b60d6c335868328f62fd4694856b169e42ec72592a51bb2216c0ab81bf0eb20a4446a876904d639240af85f884d7268c743878d0ec21e3c3b98473099a193c2588415267209aa266c2d5099a30fc12e917e899b10541fd900488e7268c37d85f912fe205c4d6415b8b6616d414881091d4e08e4a13870327be11cc089834908120e4c4d1815b0ed111ce2da85b30e060a440848877064211cc5d78d291b1e0bf41c986810ef63982250c0d1182507ee0fd828d0bd20f7423cce0929a108be381829102124ddc03188610ba2363c1468c9c83f716cc14881090b6a3a9c0fd8381253601c4381828d0bd20f7480c8be5045e0e4c79e8607090d056e0ad9666845f17a43818be5045e4f6c23c8603090d11e638182910cd6341c9ef8957114e23945c689ac845f16d42d98703052204245d78d8f0d0225e424341fb870216d494d85b30522042475380e18482086c1ae8dfd047501c6148950f014e03840e081b90dd209040fd819904361ab46b580711be2235caa3822f0a52353c459422f81c207ec14880a7038206e40cc8d6b00e2235c37481cb0e0637c43ac835d2a1e2fac35686df0dca21bc79e860d08de07461d583dc81c317a414880a72a1e16d42d9870302123a9c0708df1045e123455793a3090a0744859852b113a0c82117c0e11be216cc14881090b6a3a9c053886f0e061e6c0c98041147e044c2048e3b0a52551c146822f10ba0c848598b4c845f0a4405393e1047608bca688257885a516a070c0e107bd0746148950f0b6a16cc3818109091a2abc242922711d614aa070c291014e1c0c65b88d7008a01f4aa381d11946095c48780e102262224356848684af16d42d9829102121ca491684a11a0e11f45ee40e1852201140e88ca3196e01f404080a71382235caa385b3021216d475393e101221c0c34885a112e2243c68c840917ba42cc294879b25c63a3c99888cd1b56038412b884b0df64e347999219099a48420e8c291196e01f404080a711ae551c2d981090b6a3a9c9f0950f0e0607440da818d0322079c204852926be11e4243860f21661a845f280ef0dd64abc6b58a2b0c5e24fc5388ef8927f212c49f49718522029c0848d911a3d24fe466951d1b5523ae381868112320e8a32cc6590715110e62f844308b22dea46dc1bf036e065a204c2910212489c20448afa58e338c9d9486ba75a460ca6c88ea90bb0aac0c6893f026a0c823d0c13105e915b6383856c8f37029c02080a50106064c28b96128f331e643d0879b253a1c9446d46b38902580a2fbd4050f9e21aa155c2ab29da01a445782410bee08e42068ca11d2a36e46eb8e8b078a07322fbc1fb295e0aaca7685f7140e22bc36f86d70d66507a2fbc0cd0556354ca768069115e090436f86d70d5e2fc44b885f710ba32aa2fbc2ab069b103c03442ab83721b5c95a834d041e28b415594fb03f622bc0e386df03821b9423e837f1466183425284d3014e0074412882f1a66459c2fb4a33838e0d749568320869b1b5c0dc92b51be228b4457820f038e1b7c37486d703821b9423e84a50d5e134c53b8113184e0d346fc4a2d915e422a155c24104360cea0fdca2d1c7a553414888af03f60d6c1ae82ab1f72533a516c291115e071c36b835d0dca198419092ad014d22be66084811aa601a41ae92910482086c11d8d03140e52943d0879b0e4a1c5445783210c9620ec6ff48af848204e44578c82940f362c0e08193116d28068e891cb0d2a473a4afce3d295d24c69948d129113079c99481988fef044c43e44a782d2129a3b4c769132a10e44c94769887a114c591433d82d2498419e46f384960a4a34cc27b0475129e7fd834489170e8c19dc517047507ee3728737295d046e0de81c11a2903960728aa6811f03b49d5808f01560a44b1781bb0b7616449c18b4d0a2e0a44005962f037607ec3b483dd26ee021c11d408f81561bcc1f1800b01da0a443fb88dd2c5e5524a9583df07024a4c5a88891094e023c71040ab81da0a4435286ab023658cc980828b2c5e0f740dd8b650156191c24c94d112be121a055d62f023658cc14881bb03f60f7444480ed0516585c980811b2c6622e435586a505221554aa6823306760fbc2c883d90916468c0d280ab1e850ceeaa6855527060cec17a923e8677554428b848a82370cec076c87f1ad60f7c148811b0376154c2dd853303f60e0470a86ab052208ec0768e1f07b9046e08d80d714021da406a83b50de6002c14886cf0516) (q (ReplayFast.packedGroup 6 0x4ec41e47ed803a033411c824106ba22f43258a2b1afa1fb20e6c069006609041ae8d3f121e53b44868d530a220aac6768cf7198a0f2c16281cd278e58846f28cc8927b24fc487893c92af4c4c120493f80d2283ca5780cd127d22f602a80330a82158c1e588bc927f320c6ff85e1048124f628882ab1999243e2088068921b31b4155851090ef21dc90149039ebe49bc1e992649187230c83c48eb82f23d7a472c05511d6193c47248eb87a6159a472d34b13d5233e29783f4907b0f1441e48cd895a141a461cfeb02f24872459d367071510168fd84048b030f4425043bf877e015c2c048a59ee641dc250903290ef457c86f4861813a061c4328c948d77171c13c46578d76195a1ddc561077615f242ec53910d2252c35a485b882e209e209900e864f0c9c1488768902f29b4407461987fa104c92d44698e961f843a6803b059e17c42348618902b24b400e829128351666005859881830084060411b837e046a408c2ab13e1080e101895a80a700cc02947378556229200dc01b0e6d090e12193c48b1f1b842c747c9a68a14044b644ef852213ba345c68b1bcd1f163fc8dea869f003c1a747bda4ea44523ddc04114511e5e0f488c28ef711447d64737801a4c8236fc2ab121919ae18f89028c7f115421e8bfe8c1b1a0c1a387968c071ab483a45f98ce6273a2eecce5139d16d65b98b6d167a111c8b145a3863e199a278c4f108a210e456644fd904e389c71443b989fa478c1dc8f2689fb0edc1e88f2089df14cc00e952b2c5e154c1e084fd0b46199c145859d134e13ba0acc159047516cea0e823a85f3585c17c45a38a6635bc043456d8b2635bc52f45338aa254aa295c55307de459a266c58d0bb910262a99520874304f433c41458bae0514216839d074207d49538409074a0a4a239ca6512de117453344098bae4b040a2851d0a5a149c204442182f22812204c7770b7d05162eb81450eb206dc0e2814d0bae10b41ce9259078214743ac81b70842102495e961a881310241e883ff1e9d10261ff9254828b175c3ac81b7038a053420482ff24b207d4216839d08e613340a284d189a21be437d8bd089a3305c37f8bd4828b175c3ac81b7038a053420482ff24b207d42168387073a11cc26684d108a6305c5328bd129621eec0a2451397a211745e944d185fe27544b789d129621be43de8795028a270a266c5d70eb206dc216838703ea496428692b50dda13344ea89c312de274ca5887bb06e9133626681e106ca1e3c3dc845514ce52c460d44cd88aa2f4a239c9cd08e6114c60244738a1a115460344218a1629da204c5d7085a15bc11d43a58e0e20521c6c25f22b909ae1679242845f4cbc531859e809f013c135908283db4bdc467406b8b8243aa027cedb009e427403581ed07de42220f6c1ed259d05c62a9957e809f426c0b8804f20d905c684d82ff0bca05c2113c3d30f924d2c3e241eda13607b411385e50aa64272113c04500d617941c6909c83db426c0b8804f847208dc027902c82e3424c84d806b20da0544333865502822a32035c171210601ac207909c82e307b47bf8171209e01ac84e828d0b3a102c84441ed82e2413c14880451b2905c6035909d1db60a4408485df02e208cc816909b04be0c541fe8417210a42247bf806301060114a87802882e33b6c28b902d009e426a035c06b1efe3b6c84d8171009e35ac816417180d63dfc146909b0bd208cc11b902d0a8605c4842856f00c653442b6907b20da0a440848baf06a206449f79305246105c684d8edb07a201ac7bf85df1c8a1f8c38894c10842108c0b8406b845e40b484d8edb005a0a442ef83d101a207b481f80550ac601ac38e8725253a1fac113850f04720b5c325906d02a225aa0f6c1ed045f426c76d85df009e03445b890850ade34942089083045e024496e422f8aa608042c883ef0b7e17a4394822e809f40fc1359083074a011402785df0bca42742a9838d9be2235c2de81bb0b7603b49ed853304af543c4f3404fa07e095c1359083074a011401883d10ac6150c1038055195220ac15480cd087a09b43f18d950e22413c1c6825f210a013c84e425787a2150c01880552b16095ca9443a584d6420c1e8854300623dfc96e80d1082e32a484e85df07dd013e11d88d70aa6349483d8dfb009e32dc053829300fa421c3df849f106109ae206909684af1d1c22a893c83f70af400141ed846640b20b8c5a32111057e06883cf1021056e0ad84eb09ca2afa0adcac51831016e0ad85b502e20e1414685e9001a012c97480710b661c0c0f6815f0476086c7048241193a2cfca6886a11d2e0674652805b119a56e46888b59263507b60ad85b502e20e14007828d0ec617a4008800d00e216cc1488109046e07b40fd8baf1cee14ac09a83a483f716d41c2800f0ec607b42f4800d25d216cc38182910212095c1d2826b115a07ea135c40904d6341c0ce44098dca07040dc819704d5095e2da92e90b661c0c14881091c0a095c41881b9038e5204735832084af1a84b5081fba8b64bb419041ed8bd216d41c280110e0607ec5f58257138207b442d8b9084af17a42da85b30522042475385b5070a0044159800d00964ba4381832102724bb412b8291021237f49de863f0865095e35286a10d02067447285f909a107ee2da8385002216cc381829102122ebc6c7852b1d2e) (ReplayFast.packedGroup 6 0x3ddc1319026812b03ecaec9567091e06a458b89cd012a5712163c2c711fa013c4adc2c3000523f616288fc92af3efc35748eb9db223ac760486193522db42248b74805700ac430485d805621720acc02b02b1254e01594cc8a3300ac28c45f7805617da044c02b011125460158962929700ac4a8433580560cd2099c02b02651e0e01587828edb00ac3b646bf80561afa497c02b125d251601590bc817b00ac05e468f80561a3a49fc02b256d24f60158b64927700ac91a433980560ce2494c02b19791eee01587ba8e4300ac39049118056328a487c02b21752436015914a917b00ac7fc48b580562ed23cbc02b0f2d22be01590868b2b00ac2ca43f180560fc2452c02b20811ca60158728911700ac683487380563d4a3bbc02b0eed21460158d14906300ac73848198056366a3f6c02b1a951f460158db48f8300ac6db47b7805634b23d8c02b1a391d5e0158c9e8e8700ac64a40478056011a0d2c02b03491bae01588308dd300ac4a946e58056252a2c3c02b0b0d1b5e01589448c0f00ac303467f805624ea301c02b158d17ce01587b08b9700ac494458b805619fa2c2c02b1221160601586ea839f00ac0e7457d80560a4408492d50cfe489a21fc57d087e30b22becc2d08b2172a27fd1c32392433c45a8f1c89ef0af4164905888430b2c027431d8eae0c7431e801d2a864c2210fc1dd043d10160618a3e86ef1b646aa436f880e289a1afce0f1eb106862a181a086bb07bc439435b8c765142043c7010c4e00ac31d80870cc90d3640c8e1280ef00ac03b432b917e0662185d4d125864dda155c3ad111509060228e3a841f083c83c841320e908562659361132d083e767820f1ee6085446b95ba842b41bc2069074841f083c10a85172045085610790770a8602441e880d1042a013c120904504ba1444838959f0e8e0fbc81987150bbe08dc287865120bd090610a804f20ee0f44107802d012241c4468859d0bbe09ec4524223915e534210ac20f0122105483886030811083e208906e839752b4a6984b51cf9071e1868b0c83830124aca41b99fda43a41319224829b05dc18680fb03061d0206ece5d080a0dda038c3111ce901a60de8f1080b347f420e9216805700ac4ab8071009601a2015c239005601a40388557257a0164634802b00d206e424081c1032e1b940e3847b094a016436b81b9256a083c03881c718de32840a6842080b300ac03480710902071c36b81b90dca11eca6b92b5094a083c0a68a770c4e01c41ad81b903820d2c6fc81991bfe0f4c428402b86b60d7c01580dd0396085402c8ea504c6097c67b94b31b45085665780591d4a3a846bb87470e2a09042b18d7a839703741a6802b0396329c01880591d36088c10a821084470d6c1af826304be33b4a598d9e842b1d2c3f08e8b0d2a107c27f8ced1b7a0aaca5e8486839700ac10a822318d201640e542bb8b0a2a12111c0dd0062090402a8563069a0d74107908b07a6193c2be87e906421c8c96d421586ba0aac8458dfc839b1d1c38a85e5055103766ac8c7101ba0f441558cfd1ab209046b088e5041d037665d8d611ab209040158c7100b2356c01682ba80b301c49a88068805701a4120802b008a07342ef8059197631c46b085811ab101660e680690092003c03881c70dd21b5c0dc86e50bda016427b8215061501660158069008a01242ef80dd0dae1ba42f68d6f00b103761208cb51a3631bc2c0804e80b30d340348045005609040fc822306560b0c06e82130e8e1d3c38a80590ac60aa41e88caf192631e42f9836f0b161d0a02cc069008a09046768ca71caa367c02a825d00b10d362a194dc865709046628c7b1b7a160400142238022088a185d451041e05348458a76839b08540e642bb8bca16020e6c069008a01c40dc815321e5072e20b8caa81c32e7c5208a7480e3073415581c7037205340e681cb00e20d6c1ae8957064203841a58d36839733fc034407180e2081c0e682ab075a090410d81c70396257c0668d7104760aec0a58e011bfe320c2f28e3685770d744af801d06420386372832a80e3081c0e682ab00e252bc2de80ed0c4e0382038c1cd05560d6c1ae829100e2029ca8794f902ee0aec1ad834b1a0a36a46ff80dd05861eda0e6c3ad04820d6c0dc81c106164c041a687c1295e177c67687ed197600c42a182a90fd61d3c3e88ccd069235240e694fb032d1fb63e0817100d11f06980895e869b4c04a579301048201a410d895f0aa60d34abf823a869b0c2c1d680692602257c2ef8239069a15b602d8408869b03440168241069a38dc1ff8e54869b0ffc6a1430ba602257c6349301041e329c10a83ad06ba35bc63c94af0bbe0d343f5874f0a2231c411c94a1293e0c2c63f45118a860974358434d84820aa428785430caa31c411c8c7e842b1b5c3e041cd998a32ec1628cf680d3073465382150a221fb40e6893d00d231c4637834d083a32aa1a6c1c703720d7c2b68d4918f232bc12e83c312c1085628880910fda073449e81c703720d7ca7d8c7118f60d34655856d2972352463c8691195e097410a45118fda073428882ab18d120f622b8b9c8fdb073449e835d0472283c63f94af003a20f45158d732ae2525a0e6c1cd141e1fb4a578091260120f61ae8cc129351fb649e81cd141e52bc11c806929da1fb46768dbd1bb60aacab88d1b1d42)))) (q (q (ReplayFast.packedGroup 6 0x1d0c5018107114d02563008295040a183c35686a91cca0254315862701d60bfc11c80c1003a4d9419082eb05d225e43a1885301e60f7c23d848125865a54673810701960c9a083c01d052215a4425825709e203ec36240c181d618ac35486ad0c02081406092a92c1624fc44a886d052503ae07583df012903ae23d812f2586180473292b90d5a030428b84810c4e1aa408382b9069203ac4189694820f4d9400e8291068e0cb409981a5020e1d0a0d2cfb51c16492c0b1c451175904ce9b2801d10e2196441291ea825f1804732847b25721ab406086a926ca007428b86271b26360c5158743068e0cb470586591faa105c8f8410785de0ba411d40958d5a1a8c720809481e718041968e57003e080a065c7431f6902563008095056e006435486ad0d464aa4060801d06420cec1458230812b18ac065897905e20bac19d86a90196081430089790c8a0bc4175812f1cca582c156809526ca08ec9fe810703da0dba04ac0cb12f21ab4300960b065a0ab41a386a90d46191417882eb025e39943078283040a0a5411d820725364ff42ff800d001e041c93b86bf03da234c04a8509103d032e31580cb0c0208144368564819704bc300820501961564429929b27fa145c0078011020e55dcae8939c81971aa4099812f26ca007453b82910c02399435682050c56214c0b1823b05de0a1c06587431f6a21c407941638d5204bc9b2801d14ee180473286ad05d21d0c0b183472af25a520b1c2912ad63ed49268234826704bc30082052bca18ac429412f8c021aa43518cfb034a191c4bc82050d5a18ac44a857d10a60a4c9b2836e812b02541d88861134e0b443b9878f0e823c2c6858f70812b0e2c438837323a6285404a8b0c8183180406082b5025e25e417886a90d461db419d412f8aae180406082b9002208144298385056a208c96180192c020f72079d1ef1fa6102c8f240c18aae1804102813302c625e43008e65018203cc95c82ad003e00442ab82050c4e4f6c1c28285025e38141c8868a850b2d3c324852707ea10b42ec41638c02155c10285648183180415b80c1065a155c3008e650d521a8c102828502c60a4c0d39183054e14e42cf847b12b1058e2ab81628183155c060828585ce0bc417784448183081430085570d461aa40608517052621b449f823a8183069c06042838056029a065c6a90d46081448c82f10b2a489a015c02b068e032c30082b900221e8c00f82b517861aa43518d8912f21db4178823a819700ac300834705720ad400c801f0d521a8c06582eb0eda0cd414182850c562582142c601040a2d7a141c285086a4bf2065c60100560d1c15a82b9025a006400f86a9098222bc302897905f60a0c97e92a10195181601583470c020ae400f82b5025a1304457856b040a18ac6e6456b84fa094a260c02b068e55e430086e7036e0ae410282b5025a007c9f0862b088a1b846e68253051a316a222c601040a25e417d886d12bd00ae315802a886b174406542578f7a577c169402b8056058e3008205026721b44a6402b80560674abc847f09022e940ce8117138204cc00b89c1052609341fa80f082671bcc64b402ba7c21804102802b13821d24149827b049a14e456a90f307261762015c6011201008e35386a10aa2008c2c086eb2b19008e01586ad033a10d402d84810b2e008a015c05b0bf61ab4005862702c606340c3804104ae03543a1802b026634c4324425782c6010422294cb00b617ec356800b0aa24f8412b416389821114a6586e103ea007402d84350c5e189c30793e10ad6058c3628bdf061e18122b5d4cb03ea1c7a260c05b0aa254ac3568cd9086a17ec313829312c2464411492cb14564722222c5fb0dc21ab40059547174a13042c8856b08fe242c0ce443580b617ec356800b0aa2189c9f0952b086a15ac26086b9088a0674660848112fe26541cf839906dd265606e8e3292ff06740058ada8f2f03543cb44458dc21ab400585fb0ad613042a886270d724f8402d952b138225fc1ef848119b21d64048844507321e5c2ec44458b42492c71992c5144a15a422289da92ff37c4b0946b98d5a222221ac05b0b2e1b8402d93e1086a0a4c35c85d8886b4f8421a87768d9b0a44084886c854f09b4153887a8ad315a452d84af09762fa2051c0a30d991f7605187dc92f31aa435185808997325c7274215842a132c22c845b16611e6602a85630f3125c62288924926f47cc86b82c5231d206e36787031aa11f364ca801d143515fe148810903a23c0c0e895430522042464d950f0b22029c43785930c7a298c3838beb265e51dc5318b6f0afe24dc3bbc3dd06dd15feb5e8759085a1eec40d41d183a215fc383865d0dca154414881090c3e21b43bb457f83a21544383865d0dca16fa0e8c707052204242bf8df1196e1f34b50886f1b665af40e8457f8bd20a442bf96bd014a0104246457f814e0f7ca3b945a80cf2c7c4cd8067144111962bf86d108c925b604c838a8adb15b41f744698a9a11a23d3c0ed1be1198e2a886e10da621fc331801d0aa6579c63989a725a517ce5808aff0b5e2e5a214cf29082e3aca1d4c3a9085217ca211c4230f4d2226089888892c70af460590568993118426447a7a982015c3d34571a80a15c442e496182120a4c43d959a92bf0a0c149495792ae1ada130c80504c2098c80e48fda122) (ReplayFast.packedGroup 6 0x1dc1ef85530212029c2de8357066e1cdc08981d106420bb43754077852201dc43f4603812e25b215cc01f04de0ae22ffc5e9175d16d65ce84570dc5110e8b3836e87c74c1c1c5432586de0be62e882a685e702a468c87c084030bfc0fd8c4080a33c948f692d100a2449c17982f907be0f74786820106490be61798fd301a200b4b378051224e08cc86a82f922aa29b434c91e507c647248f08c611b590be67e980d1082209748eb8f0d11622642179c051224e08cc86a854305e637c496691d685e7348c11990d505e60f7c1ee80a7008a05dc8e4851503260be40b8918d181632021f0c76924664b82028d31300a20ff48f78d6b00a20f847864051843608ec8f292d300a2110c7e984110ada475a221c0430edd01468f291ef06223f4c02892d304820bcc95e4311805a14f41e88a1e85e70f741ef890504760bcc8f784171fa60c4496c42f3920a08ec1ef83dd2c660c947868291008a035ca0f8443004622e43e088a503760bcc7a441898312063c0e7403d807e4ac201dc03d0076381a2d1c1e7022652022ccc7010d3512ae53e84ab151515f637d86f518b909861308805205609748264571889e11344fe4567979610f44e14565833a19a472e4559813a21944574545899e38e2299c58106621b5a28ac8310322244212cc08d04b254420fdc2cb03f513d611d828b08d51336a1383148983191c190446ba6ee12641854445a1c644c490d8fe71e6a2e5401b8e3688870a443d385bc886b15342a2910a8847276439e8a73087a25da1e3c1bf1aad07263da8774800f52ac3a6800703910c569ed85bc82e305c47b8842320c20c5446b83c720c90ca634c934e862b108c18a906082e33b3483480d108464184b19841720d605c4810823b086a2dc4831832507fe4192192c56f0aa6164419283291a52534221ac42320c2105c83585df07fe10d20b8c42320c2105c0b8906a886b0fbc8324423881a419a18ad06b0a2e3b3483485e52042105c7b88045062a418c11d831107fa419218ac31516e2097c0668d95208504b61968801010237bc297856b057239944868011025a1d0c27a43e387a2108a1e3c3fb20cd0ec63fb8350830713ac0c18d6c820b029c3d583511d6a3fa47f285df07623fb45ec853f0c9e3f74287804b0fd604147c4874f1fbe00c414394e5041e3f040e0828d0b460f8a1d8c0a70f560d4475a8fe91fca177c1e38fdf0ac20414287857b0c9614f42108fea820b015c3f187e90e221c8c08283b11fc51086a7c944e878f029c3d583511d6a177c14683c715060f8c29d853d0b7e3faa1f1cfe507c60b5c71c8fa1046e4eb47e689b30caa2b0a1f1d4d119e23e847e682a904720c843f48f8902724a7a1e3ceb51fca177c32582a50a1e53443f48fa10e461e7c02a8567041e12043fe8fdc8763159c107847f08fa3fb45ec8fdc873719744bc861f0c4a21ea01cc039006600fc756437786ee04bc79543779dc6332c76243298aa60fbc19b86ea864b0a341f74311808a020c031856f040234cc0528797117e035c44b828b19c10be617794d105160a340dd930d0b790bde00b953c845b0c445f0420586022842055c0ab0c4e0c920acc0ab0c4e1c0417f93e10cca18f4371883d128504c628b8a0e81574f849188131015628ac17f8377040a08b417b82010736056417c42f785fe28ac11693e1175a07a417b82f528864d8c0de83b11d26114443388cb061a0ca21d8c197090207f2116c22d0f410dde0b394051921081610281e9012a4d8c6488159287e2f220acc831025a3a4a055c0ab0263027c08b93ab252d02ae17f8a2b00460ddc35584ef13820a440dd8d3101561b840ac8019026208b436b82f482b328ac17f82911a6206ec0118377015650740ac839b83d2080417988bf1062073ca1f889081570a2c01183770d561a940f4829127c256444458c91099a214c45f8603015604d435f866286ef0f8c648816783d2501c0058e9302ce0672076c7010c4e216407686ae86e7016c15ac8a1054f016c4a642878c9e00ec167846b27f61d2c28a87e1297d0a162418607169908be1178014838f071c50a428385060f241e38f62850749041e98f4484af32e41a8423589021aba118c13f1b2d080e018964c834b0a44084834b06ee3542099c98909ce13ac4fc412f85921082083c1ef173103ce22185b4819702540078017003e25442cc9576818303ec10740bd8c4e007419082e9019602f411c82eb2512030414880cd012a22942a380f310ee4a1c7068c7500aa2322079c2910182508404a928707be2e2a065c01d0c4e08e419082eb01820a4404a8601040a032c35385510d4214cc49e93650b02214c1ee8c731c9a599c11a40ef87be0dba065c1fd0183025430080cb0e02197406082b701de007c19c40cb8472155c00e80950c020c84944847b09020b5c17480c12586508436786a7019629dc95e80ea8197007414883ad0702032c9258e330b56083c91090e71e7244cc09e883e8197032c05e80eb87ca065205ec0d701aa02f43a140cb914e035c06a8d8d1219030617482eb0472007404a80c10902189c23d828b25864d9453b80cb0b021a0c70d8c450e86229a065c291098d0306313936505ce0ba417582390aae007414882ff012a180414a82050c1e11ec240828b2586217445284c70a4e1ad42b892e30d06386c1cd8c4510be)) (q (ReplayFast.packedGroup 6 0x88602a8753044103864b586c90892038222bc45708b2116c543445792ee115c4ba449391ea098c7de425384a63604a68448f882e3f6a235c5492cc1096e6778cea811f0f7c047825b052206ec44d88a50a56145c27a83dc86b73f9c1ff920a811f0a4404785bc869f35ac72c425b90fe0f7c11c829107de0f74a0f94210d5a131c0fa86ad0522229424f84c7051611ac35087b109de02f4011801d090211ec19092c304b6083c5de88a710960d3c2784307803a0a4452c8ab901f62da2163cc1b06262f4a0e9c01d1455053600e82911b9503b6413901480f301e40e98a1d01da2c4203cc2c727b601c40bb8307132e180c05380791652074c50e814d166e12d459c84eb200d0c1e0a68b3700f22ca40e98a1d096a14b40e98a1d00f22ca43078855162105360388b3909d605dc0e98a1d2a7e265c3018aff029a2c42163cb3100e2139c16340719622074c0388a1d01db0c3457f407180e22cdc1c580ed060e2ce210ac6750f4903b60388b3707164f84598821500de4b8419380ed28610c1e183947716610c1e272821480e30e2c03893a7166101c658881d300e22ce40558a1d00f22ca491482150f1e13643dc8b2f091e124a038c6f903a6287403c8b29096a009c3ea880700e22bfa163cb1100f22ca40e98a1d095e4d720e9d279003a4b9c598407980f2287400e899703a62cc49d3838b17fa119459c8b2f1622180c30541d38a4e01e603c833f058e01e69d3838b03a6174c59c8b1100f22c2418384c916620d6c30244c989d208521adcd6d0f261e2430584e327d6102c9d440798ba62ce41c58b111ada1e4c3c4813500f22cdc1ad84c880f3174c59c838b162235b43c987d700f20c4c59884652586211c597460588ca2cba264d2c309922cba2e9caff27b62cc41c58b11061a139c10a44df89be131210ad2f3042a2ca42578527943a00749784215a5e614042938b1b0972085450e45278a020b1e1ee8391064d0afe15f82c687ab0f5421642c1814e2af215fc2bf05960b021ead3d507a905fe612817e820f4c9c8f381068a3335b43e593a889a31fcc3ae82768143011436b80a10689128e00e8149028e1b7a247c461174910be089893087c3149c251418d8cf61db20c3ce33126a1cb2079c041031a061c0c993a7085e1e6ca03800b022603cc1ee83df0f76120423e837f0a32020c04083e10c0a176414683730eee0c2c03b8321230a1fec53840f3808206340c38193274e10bca03800b022603dc0798a3f00fa020c3b790f281e7002c02380f32566238c2e9889881e732cc21f80f306e634443bb832109a2393467d8bf9091e18723bbc7070afe39eca99442fa80e002c08981671122011c44c842f0eed1dbe3df836e8e271c4c190476d9d7a2bec7af4769a40244ac79686b98ac6186a256c4ad245e4da4466425d97de097412f82631f6d18fe11c964280b301647f24599a66a28240284571889e18fa28ec51d0ae115ae00786b88407189c2cc4085810a15aa0d9c0950ff100ae011802a823700fc101401b8366046a00cc01900351d26084801d10cd02260d980888e8306444a547219656231a1a7c0f716b50086010834e8a570a442954519831a1462357c00d12251a066df87208baf07ec78a45718a5249ea166c57124ad0b0616082cd203d0afe0278003057e0b1a296c87f00a101be2808741052201bc22584e7044905663be90da80df112c3a0850106de1abc03787af0db6290c05f8769052214b4a18945f07ce4d3c3a4800d2ab23e3466f85d7003a114487f8159244e541426389c110462dd4499941d10fe0b1a296c5012cb225c2037c6af0a020dbc3a0816b12a607a4023876d0d022e94521806f0a5a1d223b6c44b0e820a4487f47698eb21b6c9d747499d2650c23a0c50121e60dcc22984e50896275a39cd3ad07451abe225845308a213644e78291181d0f8e47f81fb0d5e3e620bec17d07c506a630189990136261a0bec6030136262a0a1c7d50fa61ccc39c8143035205f21ebc0bf07224e6c9cc83d71a66585a39ec63b11b91c6e09e8170880f4a8420346f38e2e382c09d82608dcf0a847d046e398c63542178c5531bf61bac146805b0aa654b41ee85531bf653441788d508daf0204ae646bf9d6a3b941318f388d73007c0408aea86e70a44084837288bb0b34165902a860b0c2422e83048d6b491c7e88a37061e2a32197c1e103b62962182c32f17462da41828bf6865f0cbc47c457d86ce4e542be425da02209748be46af85823e12353c63920251a960a38149039d00e601c8d0d1dce00b47c5408b91c600a404587588ba743242e985d700291a6e4ab83508d17155c30086cc8403080449b461d94d629945288a6106d629a2292c61d11ae1494148805b02120d5c57345258b2216ec2928d3111ae1874573408b8116073a33bc63d1155199646883de885f10bc690843288e32f8c44f84712565198e32986670ced196610789b705920afc85f4215803a085232ac3d311c919261e989ea8c8f1c6c3fe46059d464c62222c01d021212a43df421d8aa64ba20e8c01d0525043e98f8db080ef01dc08483df0aa610241ab847d18ce16f4a13810f0cd2177c0e88239075a08dc1a88444821f01dc1ef847d0902074411c810f046e04241ef85530b7a10241ab8c67284e177c19b952d075a1bac2c78d51088a087420a928483a3) (q (ReplayFast.packedGroup 6 0x48c2111c00d0522042422d836e83ab07540f08ab4816317e44eb405b801a174420d8bda809702bc0588b40801b016c025800d05e2088c12382912c5e0f7c2df840907c21efc65b928a801b0d5c01c822300190bc6111803900b60d5c178800da6ee0eac00685b285e3012c02d83570522029c2668247021258bc1ef833708121efc0df84d50cd20d6a111c04b052204241cb82230bd21ca2111c04b072200e439f84cd048e0a4421086531345012e11193ad0072012c01c87390447088c01c83a30097012c11d422380721cfc1468247052204242b78233044653442ff85530aa204d41e086630e6e16344d3836c848f0bc419d804b051a0bc401c824704750cee14682f100720e8c123d3ad048e26f2178c3df00720bc419d4247ad5e174424c888b051a088c37594d1048e0cc44d9931c844715bc01c85e90bd60a34111447388ae11ca1f7c5bd27b60fbc2ec92a7052514fe2028758873b1c649bb421d8072087415f839d0cb21ab42de421d89020874047854c873b0a4408485530072158429f8f0309020e749978d510cb11586148854d80720afc1009281235610541f1453f8bd617a433f80392646120432c43fba18e0fec20690c087f714fc1fd8f8511ae430a29fc415218d14ce2ef8de12a66249473c452b88f20d42292c31f0cce148e240815088d715342354297852e0c042ba87e489f701bc9ae44ed94ee014219ac24b06691306a3d834a86270a445f9801d0522315c1898a86897312e497944bf9012444a255ca91189645c2159c20f07ca04f435f41c98eea07243c3408581ce55ac196818f010a24bc159448d9bc21a2ca99446d8ac60f4c30d4195a2c20652221c443082e10548f844439fb2104c7ea44418a12142c36895b4887f0c3c53a422d845a28c2216c7df21b5104616482bd20b50e762c98c9b2b090e1632188c2862b14ac6a04305857a415a153cdf319d103d638b8fb50282382a032d329003a0424032884d01e90a868c2934f07c906ee8c294b307c9069618289a4807700ec812410581f605c2063c84b00a101de45786b680af1ccc3dc8807007f132470c80570dea0d4cb5294b110aa18c429f8e450ac218443f187150e221f6c29187d90b92028a01cc03900ee06ec14685e90bd6016c0d2831b020a06eca13803f00b600e40d2834b018e0a4403b83df054e1f241e082370bd217ac08482ff0b42183c2a8867f062a19743d88ddd25d619b45e784ab1dbe0e7471541a58376509c01f805b007201dc1ef82a7046e17a42f587d114ee335c22183210a661fea063c1bb00b600e403b828d0bd217ac18d80c7020b120c7c78dc119ae181c72989091699031e0dd9427007e016c148807707be0a9c3e483c1046e17a42f582ff0b42183c33f83150f621a9c33684ab073a10fc5648e2a807f00fc0dd8039052220442bf80770bd217ac3f69323091900fe03b8eba8073130406381bb00ee0f7c153828d046e17a42f582390522177c1ab94f9062a13b408283210afe00e4150803f034a0e143b1801f17d610b49424385870a1104208891c88830cf4a1d842da4fa3a7c45d43858a0a498494241a595ea210c0d242a180ee4a1a01fcf2d1dca3cec79b8ef7007e10441508eb50ba6083a082c31b05ae01dc0dd8239098253e41ab831509da031c0bb83df054e08dc2f485eb0bbe4e1c1e0810521de1cb453b8443145e11b43fd86e50d1e11042e992f9123a083c1fc88291e6104168978f331c724852063c1bb00b601dc943807707be04140dd4077898206ec204842d0522031c0538077082a0fec7f04077885a08e4260855303760e14a9680770522031c05388a707ba13342f585bf0dca00d420483ad046e17a42ef8e5d064e44c41c889471c66083c90d90e30cba0a8490f442d8376016c063835085430b3c1504385870a06ec02d80c7020b0a4408243858376031c02d8604834b3e243738fe8818f06ec25f85eb270e0dbc0dd856d00b612fc6f88553051a17a42f58291021210b43df92e5018e030c51f835729f20e1419b8f57034a24f4008858e880b031c20288da89eb120465c44ab91e63b7c25586d48983016c0dd44bf8376016c0dd80770aa617a42f58291021213d42bf8cb710de5af4a7c835707ba0cdc1d5893d097e130227ac1bb00ee10242a985e90bd60a44084819d1972236c3df885706ae53e46a685bf066e13d437183dd09f6243c39081a489f7370419044a1a14a3bac88184a1220d12ae25584fb185d0c560dd8291021221cca2741bb8a4a06ec18a8665263e17621eac39107a9191e32786488c3b4a0c6ec45d381e6128c6b14525862a06ec87944439bd20c820ddc08f062a21fc2a8889b0376165c2214441ad02110441986471cc50ea61868cdb0a06378a023c04707510a9e30e81e70bd21a841538bdb0f06200c292889c854f174c30e867b0bd2079ca408819054e0d5a350c61d274e0dba33dc61d274e079c0de81bf02d624a43b7461d80b6181400e81048c0b0d445c345d38ba608741e045d380b600742c6c11302090e361c691f88a5b16f401180a68a57105c679452788a2286a27ac6ad0b7e16343568e510841001e2a4813d000e592a277cbb7086513a60f481bf017202ec51f8196899307749279518898f127c4eb8c190522114460e449f88a6306222dc51f0a5e164488b416382c61ad222cc14903e5) (ReplayFast.packedGroup 6 0x10f460140e9893e275a05dc1e303aa4e9c5e840ab801a02ecb5c80aa81770a4419d40ab8522159a01fc00d0a65002602380090e0e0d6ca3b8009808e0034148800913aa114c21e8c172d723002004c009008e4fbc0ee93b10f261f5c0138ba90c6607749d887930fae009c3c685af008e016c46f87610f1e201c3bc87b90e661e543c586f50d220d4c148836f1236247c4e88c0d175200fc04c946d180a09a410d8ce5047a19b48c187dd159209c442440098b5e011c0ee80ab00b600242138ac900de4fbc7428b72801304e405580bb0ce219bc02381dd01560b5c9d8878d0fde1e3c4038691001a122c0748693020604a402393ef027200344928239020a002477d913f21de04f423f903c82531a4c02d865709ca4fbc60b400983f2158c15487e3253a1f6c00488e0820b14ec2a387c5291213d2081d273228e08e42a28f6681d3011c006869d228649bc023800d04723d7c21a8e388177011c02d800d017603a4349823723e103a611b91f88177011c02d8691046e011c00693ef09da4b1c3fc85571dfd02ae152804680ef167445b406b9ef23f5409d8ebc808f011c03b4057a54a0d1c01586b6808f011c02b8bd300d62b0460a86ff0156303a035c057182a011c60781e906de054c1ac809f013a2c6c035816502d218dc5e090ad277e2d1203bd0f300af01dc02b40ab86f201e203bcbd3274e2b040238c0f09c6075c305851908164faa023c0bb008e015e9ed8c1c808f011c05d8465180e02ac03b947700ad01de0238a6700ee2f4a023c0bb02064e9c0238bd280af306c3778a6703b6248c4938bd306ae4f643c7879500ad02ee0558453182902ae4e98bd301763074a1080aa8177274c00e8a6700ee05ac035d3a703d200745338925182a0dbc0a984fb12a6027c04e806a81572f4c05584fb182902ae00e8a67182a0534257873d180d01de0ee86f506ce1e4c39d878f0e662b040558077182a0ea45ba407781561a444f781dd0dea0d9c3c788070f721ccc3ca8923124e119460393e500ed02ae560809b00f101de60d82c7007d011e0238ac080d305a434f401180d2004407481ff015655c402180d501ae0a2c10c88c50a4230c405d80771c2a22da03bc077013a170205dc0ab0a2e010c034899f01ae007417940ab847202ac0f8806901d2007414885170aaa250c1ef85b48157036411c80bb248a01a400880e9003a145c2aa80ab03a60d24380868307be00743db8c73173903c600e8291131a13c436281050e3d01a611c8233002203c4ab8812901d203540ff80430ab200741488cff069201a43a1886501063c1c35a845128422eb2078c0e92c2e052c07881b7017608cc28b82ab0aa9052e008823305e903c6734801101d2007414885170252058c2aa40118992585c16f823901d200740a58517046606dc05d80bf01e2004410b82ab14560bec67c83d9a65e354217dc56107e50aaeb0b801d27660bec29a86451b5e0aac1ec89a687e7199c51540f1817e02e428b929b0a3e0fcc07844c983fe010c06a84c901aa010cab882df047200740ff8351051615644628a2b10ea35422b6c38b1432284c3058a2085bf08e428b82de8aab08cc2aa91dd1f9e3c7c892831123b5132694d8351029614842ac8d9285bf03a4066823305be47748fa91290bc23ca216fc2912cf60b7a1a7c01d0522310c5438bf30992315a074c2910b7a55341a786ad003a145c0744561836614d4afd4307a5e60c1a2aac37b24a50bd604a82f4844f026c9c6402d8a7a00b41134553915e217a2a6cb6124790c4e225831289fb4d3c8b6885115060bb44bc44ef84c613f21f7cfe5082e485a178cee521c213548738039001a433c0a083cf07de00740478a5105e254fc47744d58826438a22dc4171f11090e9ce82431c3650921fcc4ef09aa116c219922107de4a1c90083f921ca153474496128a9b13541078cd10a99116e006922108b61354006922110b6090430c43f98a2e116c9108555001a48041fc85bb0b2248322a6c52d2445135626a84ef09b610cc9104513827a083a277cfe9082a486a26dc08f1be11356900840d2435134600683ee8963488420b8fe888b7103c90044338826486a210cb931702111c4da441b881238cc0284409801a1dc2203cc3511be30a21f0c0511c1638ca1cbcf7b04c642621aec00d1bc10d6e0068406848f003495041ef815a1efa0bac10916f24ebc70140ff87a604f45dc40f98aae06ca04bc4bd2949024e00685bc808f00748798c1b003a274c04b81d702ee249c49182470ae2546402387930f161e345a2873b0e4e1d943f780af120e2dd45fe8c1d09b606040c1934101f21d5404980ff0d8619c42d784d0808f140449282b91836075ca8c878d0ec2517c02393ad046e35a2023d2a703de460c856823d00f24d0c0ba88a9008e20d460e435780b657b215cccf104520bfc4d38da526d61b8432082b906ba334a187c05b134e007417885010a26270a02dc35700b60bc4187435785220bc44e1405baa72016c14882f106ae5ae42b3435785e20a448e689c28677270c187c45317a10bc653d801d048e0bc452a8c1685e329ec00e8247061e12c2123d279134d088e2759010801b016c00683dc80b700e41488109284e088c64d85e9001a0dbc02d82470866071427788fa848f00342f4942706de10cc14880390212088c64d8051176e))))) (q (q (q (ReplayFast.packedGroup 6 0x3c60318129000258cca178291038626340788233018e05fc02840c7813a0652031c3dd035a0e4405f800100c62ef40949633011e50bc00e828b04762034a6880d707be01146998e2306fe1f040fa91671b9a01fc17786db0c3a1acc1a486590276031a0d6c06301e30004a7f8129285e0074acb80f080c7018c1ee41958d5e1e5a0bfd42f003a0a4436284bb096a5584b02406383d20a2c000809d013e58cc11d80d50ade018c45f8ce0825300041ee812903d2027c04e828b120a08ec06a94d1054618da094c0012c66023ca7f8bbd0252004402180290297020c28b817e825300041ee9633011e08ec2b783df008a34ccacc822f0ccd02e62ca9166800358cc00e8001001e007c5e481e9017204a475481ac8253023ca1781290276494a094d6330002023c05c80110362003c145942f003a0dfc09481b71c2616741f040b9811e0754b198001001e007c5e481e9017206541f5851d03ad00060478001285e052c2214195a85e0c9c14884f10136052c7e64001832a0a2c9d59633011e50bc05f9431285614740ea81fd0cce12042ab847b0d0a17dc28b80010aca0e2a0ebc0150ccd075622181b7a85e04ea0cac195035a023c00881b128620a2c05f942b285e00741eb813b07c106c6145942f131a0d3419341ad80220a2cb0b823b035a0a7456c41ad8cce02540d84195832a0c5c02483de832b00444789617011e50bc14e813b088505ce518830d0459058e1c690dc82970074148871f0d8a0c345ef413b803a0a440b14121a1a20b3c8ef410581aa027c2ac86ca8017155c23d84810016007493c810909a2110c29587f9020a43cc2ec83810912147499481ed033a19a400e810501a643ca082c01d09a208e43c0819d02724ca42698669041e0fe472d8d352335002e00581050126110a082c557090218b429b823704ae1f12005c1050aae1204005812082530e44238400b833a002c01c800d0b6e134498d81ad22ce13c2090c481033a041423d8443047204841b883850c86385c01a838b17ae1afc11b88f7025211441598a0a8253150c07f820e824303ac12c9643064e2d7471992e108121cb2082c481285e4e9c0b984d1088604141b8951106a20652082c5090da211ec28581b5094a1b4c0db942f02e6509c24084230eb254441a884d1015e083c09e82392c8615b40558a1682072a94208842c81d3425420b8f7880d7040c505829108a62592000c06b0a2e0002035c5230902139c33484eb15164cbc082825a8003148c24084430002298c18a89031bc2115c226892d00f10006221852309020004074841700d503a6240844300020ff4074809b04ba400434c859c81d3298c2408de101d1041623d8ff0820728342288a0a81d3110ca0d800191d64254885901124de034400040d381563f9a013c027008d02d626d84d0815f02bc796840d1e6902be0578f3909a2136c75a84151e6902be2098f348157105c0558415243902ae04784d080eb150c6bb86b11d69016e2d78ede809747e41629192807f23d424987e6806f25bc25a89cc804f04c4004c28d006e00fc0048103064a131a004c1390156177c0048026807f012c9d380ab0df600343c08291007e016c08287930e4e1e3c40385df06b61c0c074807503c202d45a18b73163202bc30a80990b5e034c9c684270416082436186571772322a05ac0e908a601d64e889a90c2a0dacaae85dd1399012e148803f13aa4e9c2298c16806f00dc2ef8925001a0ad41a84037806e00fc02d800d0bbe0fe403a804b1c6a174c11b8e0d041e23240178129015b150c29e90e680970a4401f80ab00b604143c687610f161d9403a83f9006e024411e859d269e52cc2c180b504d2099429e804b133a4ffc4e581ef01560a44006803f00b604143c58765133a4ffc4e596b913a207943c6876104ca26a410489d5107207dc1fc82690a7a1e4c39d878f0ef21dcc2ef827304ee158c15486c70fc61fa43ed872f0c26547425d896f06320a3c4dc89cf02420a6c1c4810105a5012e11e8291007e02ac02d81050f161d943c9872707f202442ef81e1009602bc06981d704e5012e9a7958f012204ec056880d009504ee055803f168e1bec59d800d07f2016c2ef93371e96253411b8a831692185489a40b5806e4d3cac7823d052200fc055805b020a1e2c3b2800d07f2177c867823b1e3a150c018821b016a2d1c59d894d150636845a440b584e609d405780b50abe4dea082ce8706c207844ea4075806e024401f80ab00b60a444c88b1d15da078437d9519015e1e2c99b876500ea00341fc85df020a135487341058a8635dc35c874704f21c542af857a80eb003414891cf07fa103c8e28241238500de01f80ab00b600342ef81052c862bd458e813b07f23f3486791cf22a200dc28880750b121d142d8875b083e185410a8248827702ac148800d020a590c4c881e1007e016c58e95190f161d9457680af0bbe0fe409d854303b61ac43a387150af60aa42af82788277003422d90e6820b1674082814b027607540edc3f90a8600fc2ef82371d6a3e840ebc0310251075614887aa829700fc02d82910f563f3209dc00d05e22e6a094cbb91c7204e46fb4105a74e16741b7928b0f7d009e055829113221bd401f805b001a1cac3c987d7004e5ae40824027942a2c740138b18820b10f458a4103801a5ae414893e113ae) (ReplayFast.packedGroup 6 0x44c04063800227ea021c001138d009600089c8803b00044fc4015800227b2008c109000301fc00881e9000250c406c802509d1000602183dd00224e9c0bb8001052200541938071072a0e4c22888a300c621fa00ac04307ba0e1c00a801100864e9c00e82910d8a2f7c0ee80250122000417f887f051608dc307847b018e01bc228843b0b561bf45a58c210ebe12545e281c30c1a51ec203406f8c1e00449d3801d05221b145ef81dd013a000417f806f069e0fc4313923718b2237c626406f80224e9c00e82910d8a000401c82ff0ef610e497986ff184613642728495185630e410181c2804b00449d390b1127210e44aa40158022010c06a800101e600741ca83910726059c2a9806f10fe0c6c00a8025026d01be021839307220e541c3806f0b56004402193a7000208e4079837f00720074148887f0366018c417855d016501be00893a700020bfc1a7887f0c1e018c3a4895d011e2502021c011274e010a031c001002203cc00e8105002a0c82021c01103d2054c03f8001291221fa008c001002221fca1780390522010c03b862b0aae0d4459a84e12439010e031806f051602fc021880d010e000411c801110fe50bc01c82910bfa188c3008d87166a083c873919f243a0b0c086407780c6010cb1d91671a6601fa037c06f00020074190406f80c6000443f80430c5201fc95e8431072658ec00a406380c6000443f8043285e007414884f10ba601bc38f8321029e0302037c043000221fc2e9828b01aa035c148942f17be13c4031809105fe0c6c0e1871f2bee03ec06095c506a20d244a284fd02ae1cd2031c011285e007414886c5150e018c52b800107ba0e4c505886310fe0054544809f00de0044a17801d000221fc43182910d8a2a1c03183dd072600545448a57141618ac03b409f8c4601de51a84f3151501bea178011003a0a443628a8700c60f7452b86fd0726282c43180cd22ce14e41f38a7f06f21f3200ac01500010046000887f0c1e50bc17f801d052201dc0088451089623bc3a48a0d07ba0e4cb4c81d909ce296453c86ff095a0054546401180ee010c048809f017200441ee83932d3202a405e806f0a06336c228942f003a0a447fe40bd852211445f3406f813e01dc00883dd072602a4273800105fe4bca008d42f00020bfc148801100de12e4b1440b9a85e000417f8291095e02e4037811c8173027c03b83dd072602a425784e708a2000443f82ff07be1204183908c815301dc000887f052211444418ae3002b005432e865f0c52188405c409f80ee000443f860f05fe0a4404f8451089600441ee9699070e023c569409f89761be40ef8077000221fc3078043012250bc17f829109ce141c256814301f6027cb4c811c813f11441488b8480ef50bc00e82910d8a13c4021809117be1c7c03b8cda811f1be424a40878002174c0214077a85e0a4427384f0808701dc1a8800100fe010c03b803909022e1c00880af041e0fbc055813d102a3faa03fc3df0782004203bd3ab000200e400e887f051608e411b80bd00fe01dc9a98321170e1fec00883dd010e1cc4b214087a85e000401c829100f22d747fa407780fe0074a178a03000221fc05e860f046e0a2c9d5961705fe0a4403b832105fa1fec31786e103ea2f7c36284f10e3e070ca8e82dd09765584925407f8002189c43f4011852200440234063889a0042021c87f00010046a17836f003a0044a18845114ca2f4455f86fd1472010c0ad809b00c5010e51c801108a22f4437e93ab2862000401c815d03fa4ae423d887e80230a44b2d8091000200e4148845111de58b437e804300220114020809f171608942d58063081a3d14840813d2471018e0c28b72808702fc148801700fe020c04e96bd171630dc0ae86db27950046000962d05fe23bc1ba878b0efe11441488b8b0152010c2e08010808702fc0f48743124205ac0b28359278618dc856401188a2301405481e905222e2c2d580012c5a0bfc47783750f1e1de43c580bf037a21945d4863528660a54008945f254e21ac2e5825880231bf41a98091101a2d0c2e3875f0fba0a7c5df4001803a0a44a17800106de0cfcb14965b017e00440f49431013e027414580912856010c228844d0b562d0cb1c875f177e24844e088650126306478088df181a473c34695591486394a021d42f0002009c021806306260142031c0430002009ca17836f002250c404e809f05220074031808f275a19dc043408f80860004013942f06de0044a18809d013e0a44b2d801d06b205ac4a98865010f1eb40284063a85e00041b7801128620a44b2d801d0f2e18ec648839f0f5a0ee2021c291003a50bc000802708962a1c1b780112862027404f965b029a12cc62187970c760e7caa74011852250bc0009629067e007402180270022112c0a68add150e026c2598c43010e024c59a8c590462060a021c01d285e280c14880012c520cfc228844d0b561bf455f8367044e026c3c9878b040e1cec3b2828b168608ec10d86bb03560ebc0bd401180a20a4400e942f0002009c2258a872c520c3432d4001811e00040318011008603c40a580a881e30f740788391072a58cc05f851d0002018c021801102520244047942f003a0a440f4809d1d2622fc1458ce120a6161445a880d06aa074c0b8805116ba15a49258a250b5611443af82311499)) (q (ReplayFast.packedGroup 6 0x31c11b88550ff602ca00cc019004a047431e809d010e18a40c2824d0c7602cc3138028810f0c04021402980862dbcaaf82950e1d00962ef814c8033189c00e85a9023a183c02183510fee023c10c830d0d2e4df402886c10d8619cc3c7961d002a1ee4a3d842b079a118423d80b30172047c9cf8496802304740a8801106020c7404e4011822601c40d880f70c1e0d843c7877300220b54103823a8023086c07b860f0ee61de4169829526ea0274a3780b308fe202a007c8af1779002e17c8011001e05440058011001e4ef41ef87bf0472090423c800d06a203aa005c3df0022003c9de87bf02120d441fc8011001e05440068e8d277a1e042e880190f7e08e4084932918120e041bf85ed00520d441a182f12a720904b2180ef075a04e4012803500163fac3278d3506323ad4a3f8b211b063f02014c08d268654449ad8029029e0ac423a847709b9002e006824104720bfc2ef807701a2002c0d48417099e193c6548237228d01de1a880ae804b08e417f800d0bbe046c0128603006a323c11b80c2804b002c027864f00ee06a40128183010d046e42d90988213090499493a081df04242298b3281873aac7b58bb91ef500461ef800d01861dc4b5c85d1129a3a3400c83dd070e0e4c077805100223abc22981dc8023174400c800d1d1a2534b5c877107ba0e1c1c9828d026203bc008868681df08642b481d3095638cc1c0837f2762114c2d7878f271603ba061c00d2d7208642e885ed0dda1dc44a68e8d00320bfc1ef83dd070e0e4c061856903a612ac719838106fe0d9422988df0f1e03be3dc8c4f02de07b2061c00d07be08e42e8800f002203ac2e88019001a253471883df046e3a34190828d07ba0e4c2f6834b01860ab4157838100520fac1bf80fa8187174440d82fd0b3a3512008d6bd0385003e007811b01de004412387030e161b3c0068e8d0ba2006422f8e83009211f40ff866924262e540e9400f823603bc123870b001a3a342e88135001e007c06181f30f7e0e4404681f701de0044123870b001a3a340ad863f1c660fba0adc0ef0022091c385800d1d1a0ecc20d41358ba2006410a411b8ba20064b5e821502b903be2e88113022a37542e88019048e1c2c38183df022600440ad844507d2034e33480d28023091c381935701de174400c824700221c2c368800d1d1a0a34098823b0ee20f74a6884cb01865af43df859d03ee0f82077c2470e06045c1a84011848e003474685d1003203bc190870306a2063c2e9834b0ba2085400882c7011a251440d40ef848e1c0c9ab408b8b0a022a01ec2c9239500ee01e811b007501f60fa969903ad015e0048237014e00e403e805702fe4f840eb407d80fa0f7c03e8009029a08dc0ca81db014e03cc0c88045038606cc28a80c50ad61b6c1ee90af093604d4177848680fb00240fa80a70322142a023c0470ae210ec05e400980721e04053819106e603cc077800907ba0b7c02281c30366145403e817505df129c1a54175808a09040ba8487093655446a842df87be002605381910a1a08e401c800906de1744b5e81c305be1534209894885bf00e41e183c51eba10647b140ef807238c405381910a1a08dc11c80ef038a01f417e81c3025a0b7c004963119aa077c12f894907860f1469342df81de01f40e183de81df0dcc1a580390f02029c0c8850d051a25146a88081101a070c07740378c323d8c92883bd0c3249a2000c001006d028600080a080af000402b42dd80021342166c001084102c600080b08023004420242c7802214fa15cc01105710b06000847282eb00040ba42b5802224d20d2c00103490aae0008458855300044ef42a5800214b2070c00101c1061e008818685470004160429f800246aa0b0c00102c106a600081a881170044045429d80021b5a120c001048105f6000817c821f0004087429380220f1a148c01107350a2e0088cbe8057000401540678002019a13cc0011f6109d6000895e84e300044b0405d80020172132c011065505b6008816c84b70004984425980021e6a0f6c01103d9095e000874084930004473423180224972117c011066d08ae000822a845b00443d942278002566a112c001263d086600087c8842f000449d4133800204ca10ac011147d080e00089f283ff004463541fd800229c20fcc0010e0907de000923083eb000487941f380224aca0f8c001136107a6000897283cb000416641e3802238120efc0011a1d0776000898e83b7000443741d98002224a0ebc0010bb1075600088d483a7000444641c3800232da085c011021506de00884a8836700046ca41b180021e120b7c01102dd06b600885f48357004445f41958002543a0c2c011115905fe000968a82f700044f44167800225a20b2c0011931057600093a482b7004444341578002268a0a9c01110d1053e008884c814b000405240a78002029a0a6c0010525052e00081f2828700044bb413b80022112094c0011081047600089ae80530044014410d8002259a084c0011331041600089be81f7004429c40f18002268206cc00113c5035e000899281ab00044ee40cd800225ea063c00113ed02fe00089c2817b00044e540b980022742059c00113c902a600089f4813f00044d5409d800226ea048c00113a9023e0008974810f00044ff407f8002259203bc001130d01c6000898480df) (q (ReplayFast.packedGroup 6 0xf7c007c0a9001e027401b85df004e0f441e6800d06be077a054c00f0bbe009c2e880a92d7a027401b83c3001a0a340ef81c319aa4a1c4a4825f001258c42458253022102a6b5e81c318e5003e007870b06dd003e2ef80270152035c2e780370bbe009c1db83d1001a05a48b68e0d02de0e9cae58061001d05be70e8e2482d3173401b85df004e0edc1e8800d02d238942778eb882d3173c00683a705ee1c5a06bc44f086e035a0b3c03f0c9e3ed2077c167175a111c0b98a31087e294a01bc03701de015c1fc4161a9ea162cab740ef801a216c80a841524dd03b677782631d7d00de2ef8037004e03bc30c83c102c2003412080ec81df177c01b8027001a03ba0b0c5df006e009c006841701df3d8c1e79268806f002c245800d02d200dc07680ef0c0602240988161082e0ffc23191f524be205c0ee40ef806e002c24593ef02c100de1ef800b0916003405381db006e090414680ef27de186418591f508f628240ab41698016122c0b480a7006e168c9bb4169aa72002c0b0c00d01da04c420b832707fe205c92f415da3b647d420e8fd6806f00342ef83dd004e00dc1208c7282b70b3c0b8414f808a06ca09dc13b1e3e0b7479483fd08520904791413b82760074794413b86f6103c78f406986a201a41a541358c9e3404ab284c282674e9c1a841299112045c23c411f88fa054208ec52507bd045e089805702a104267ca8f991ed23ab432a8f80820b0f2423340ff8c4e0ed207bc6990299030636284f101821c7a00dc1bd003503c60068b1281df0a343ab40dd996203f206ac2a716ad00060f48000818f00e431f40c3801a54ca05dc1e1017502de08984a281670fec86540a9801a17b204ec00d2d710236006878081130034718401b80360222043c00d074901ee12b80a680e314a4729405b925e0b9c14440478552011a021c6f70bcd00a60a88025a64e044c45b402398ca04bc813401d81264f6c00ac093001a0054b1781f4802b003469882dd002a00e42dd958d045e16440fa81d70cce07e41ea92d70d560a1200ac00d002a07d200cc00d0549005600685bd0c4e241400685bd0d5a008c2a882a5114a165ca95801509020a8a00ac03902a20b7445380dd090a0f6c24c8e32802304740068011011e0dcc00e8015003216bc0128707008600a437a937d01721e3c3bc813106365a8404e8bb1016650cc2598295057603dc2a540298022023c00a8373003200946e080b3023e002c06a8707023a0074021821926fa1e3c3c587790eca19847c78b2b0c5e027414682e1292603c414a810527fe08f45b74025803a16bc08e800d018e1854912834b0012010c11c8321007e0cb401240198262003400c8e0b023a0dcc00e8011011e010c9be878b0eca08ec11e821b04f629b407880b704e607bc06a4019823a00341b9801d002a2804008916f02e20afc096853102c61a5416790da802b0dcc008808f001a00640148131051a38d46fa810929660054541402980220a34021821901e2016c1b9801d023a005418d8105013a08fc14b40158e0e0dcc00e811d0022023c021937d0f161d94038865d122e006430782390022010c10c8373003a0474008808f26fa1e2c3b2878f0ee61c1c325800d027604a4146823706360a3c150809d002a00a43398087084d01c61b98011011e006400e800d239e04c404390ce80b70dcc008808f0032183c00e8a8300e2086403d819d00b60474047804326fa1e343f7828d269e551426f801480b700441b982190c1e0074082867500b6010a03dc47f022e03dc00e80c70dde183c64680b3258602749488161067a24ac0b484bd068202e436c82b5094a02049474071818e023c077807080230dcc08e801d00220234021835107621bd41b180c70f1a185403d408d81860046008801d001a0234063831f14010236008811d003a00342ef86150dde48948e885ad00860d8c3c78807047243a40dc82090ba6083c18c82370866027489a80af01fe1002008c00d011a02a40218011150604c4084ce35065237d2054c08d003a010c37a83630f1a1fbc18f860f003a02a409985af0d3903f617890de8153079c089819902d20c640b0408d8c1e0074061804306a21bd41b1878d00f71fbc02b84df1006005200cc11d00320c340214019803204e400e811d00864df43c687ef0f1e1de41a583510c1e01ec063832110aa0094059833119ca005410184c480f700e418d809d00f60a543008a6f286602ca00cc01d0b5e0064054808d023a0074307804326fa1a5c3c5866d0ce61d9400a8ff108f60e8c915821b0172002c06a80b7051a03c2077c11d003a183c37794ea8033177c00c80c3011e031c00e85a9023a010c1a881af11d205ec336867319ca0052061d3dd06a1006600e80a90b520474307804306a20d2c3fb808f0d2e19b400c408d801a16e42a881a3015200641a5407b8c1e027419082370472192c32e865f00f6187c312829112f21b340a6407b8432010c08e808f061a0d843c587650f261ea43c787730e6604ec094801d06a20d2c0b4808d0b5216942d6808701520b4416a8029051a091c14c829b01ee03f410f91b1214a03c406a83bf16fe4ffc03d8424811b3b7c3368673068a005419a859d0485021e2d4825f01520a3412380f127fe0352014c2d105aa0a6c07b813d17063bc476e85a90b4a16b42bc4025811e) (ReplayFast.packedGroup 6 0x1a8c45e868d0695020625380810d520d2a040c58102a204dc24e87c280f708cc11b801d14da213c07a805c808308cc00e8a6d1c1a590c04180a5014e090402081770a8e21dc107882923090186119823700f6020c05280410cc604540748083014a01040ca805700c101ee536801d00d60bfc08a803f101e194403d964301d20b2c3338a2b02260d440d493db1f260c2203dc01d14da01ac17f80718de6054402e406b846e382a030c2bf056e20b4467405f841e383409e80d880bb01fc046805d08a6020202ec07f011a01e404c93db012601742d7805f00d6029c111405f83d6023403d808700f24f6c02e85af00fe026404f814300be4ec49c5878f0f1a01843bc876102d610f41348089047a176c064918316a611940e7821b016e030c171807080f7023403c93db00ba16bc03f8099013e050c02f93b127161e3c3c9878d00c21de439d8761087a09a4044823d0bb603248c180f316a6086c127807100f6048c31a82e5052a36ec045818128ee01aa046c45500ff043409293db02c20334046807f014e024c04d8222811b02349d3808e824b0234047c451011d03a600e8125274e03a2092c0e927b60d44092817d014e3faa0b9ccc1047505bea818055174105b6370827f2b3905a670582c904c1059e32591d882cb09ac83f4161819a16a4046415781a616a401340f784da027a004c00901ed030600480c080fb002403e415380120b020a7c0090349038600480e080f3002403c414d801215f20a1c009065d043e004810e826300240e8412b801209e2093c00904e9049600485f2823f0024138411780120cfa023c009008d0456004825a8223002412440fb801208aa079c009044d03c6004822481df00240fa40e9801207c206cc0090d89034e00481e4819f00240eb40c78012250a061c0092c7902de0048bb2815b002492540ab8012059204fc00902990276004870c811b00240a1408b8012293a044c00914e5021e0048a8c81030024543407b801229e2038c009148d01ae0048a0c80c70024031406180122a0202fc00914b101760048a8e807b054c2cf80fa806f00242298451028500be7aa913d24c608e435c9100803704bc22e9112802f189c2cd4011836e0454045400f85d61a3a003c13b005e435c01e8006801b04ec1e9805080171afc1e983e48013509c098800f07be00441b980890012005c2d1932d06a2002c14e8139075a04c401b800d0bbe02b4178803101562ee47d08237023d002e0988373001e002400b85a306a2029c0058131001a590c1934017801204e4098800f07ba0f7c008800b06e602340448037001a4ddc2458d75002e006c02e92ad085e04ac092807080bb0eb41a880ad05e2031c05586791f41006e0048131001e002c1ee937709160f7c05b80a7008a4ab40f38117024e099200bc131001e002c1ee937700120f7c146825500ba005c14e8081008a0a2a00bc009011235d4098800f07be0dcc1468017085e0a3c069401780120dcc29540098262003c1ee83df0022002c1d683730112003414680370bbe027411b805f0012095403d806b0036058400b81fd00c20eac8288321099e0b5c71c8fa5082e44fa030c0610ecd005e1ae8087002e45aa00dc08d011200341f281fd0e0e123400d834080f7053c1ef400980f60024053407b80be0274098800f07be002c1b9800d00d63ed406381fd011a00342468d5080d7002c193400980be0274098800f07ba0f7c005828d008a023400681db064e002404381ab068607f40dd405f813a04c400783dd07be002c1b980890732027c96184a5037a06d4193805f00d601ec004804501e6099203dc13106e601ac00783df032e1204061832080d70d4405380c680bf04c4007800b064e022404f84a5038a06d40de83df00220dcc046800d051a167426b814f00be19a48f4806b027a03a402486e880d701ac321809b2021017e0bb8131001e002c1938089013e12940da81bd013a086402f819b01120a3411e82ff0262003c1ee83df02c20d843c5878d0eca1d8413380cf0902030c03d40cf826200d411b8011001e0eb401b800d0bbe150c06780d1082e32a481e82db223d033e01b8543026200d411b800f07ba00441d685df00f6192c1ae850f0b861fac3a79689015220ac65480cf04ed02a67ce82c31ed5027e098800f00160034193809f013a08dc99f83df06e60234044803706fe0e0423e847b08de0ad406180fb02ae02a4078808302cd02a604082510696067204fc131001e0f7424d839907be002c1b9800d051a052c05383270aee097402e8587039e0e040b6409d8262003c1ee83df00160a3411d830b08f6027402880892a8604c401b800d064e055c3278599091e053c0b1409d82620224aa1800f001603ba03dc131001e002c146839d1102122a02fc00f00160752008c0af00be02a4007800b06e60034146834b064e075438b859d065a01ec04e800d00160c9c38b823d051a0f741af839d09160bfc04f8011278210f404c93b50dea30d204fc43908a64e3c35e850301b20b143c685af1abd0276006828d00160c9c38b823d03b20b3437a83dd073a122c17f83630f161d949ff8b7b08a6027a03dcf191e26102c758405f813a053c054800f0016003402f8e0d064d017e0468373001e002c1468d51069601ec02b805f0915035ea3b807681530dcc9f78076813b)))) (q (q (ReplayFast.packedGroup 6 0x59ea01dc023040e08ec3338027822a4a42011c02700ae0f7c0558023012a03d2013c02300f60f7c1038023003a03a4040816902a2025401d83c1004e034c4d38a230b4e477201dc20701d205a401d854704221d343cf87450eb605441e080890922360c5ce83231446454c8ee94991f9d02260a88153294a022203fcff71d6e1ae47d1407b840e08ec04a83510222045403d402380fe015c011807f040e0074074812d025e03b40b88a23059e058a044c10702763cfc09f8ed08047081c074837701da0f24011407f811a0eb403f8089040e00e40aa8a2301aa2c0c242408d811a02ac5118088811b01fc0448039078a0632044c07f021a0eb4074810b040e00ec0b2823702421ae4044808d013e04f4136816e821b02ac0864121a2720b3c81a410d80fe03a40b282070076042c11b8121059e043489c412181d208dc0b2810b206a081c01d810d80aa03dc0d0410b9da20b3c7a340ed840e04bc0ad8b6a80ff081c03f812f003a05c400d82cf01da0482082c0b9142901fe00e807f031a0414447407f82a201fc083805c80ff081c01d815504261d34397815102763adc7688f3f027e1e7403f4107a62a41f207fc2cf12b5000e001864f234903d6034811681b3081c06c40f3a34a3f0c33e911a81e34e9c07740ed883a3f6a070c20709ee400a06bc0d7041d0366442820e81af0b0c88c40d58e2e00fc7da880f0c9e017a068c64f0051019635180950d52189c2ab847b019a1cd419a824d049609f413f85fb03c61a94487838100c9033611a932881930d2404f86a3012a1aa4313800902960c8438981a702da25e417680c907b6155c23d84811bda0e0464440c9813e351c0878d17039d030e8c285131c1902fe1ee812b0722033a05ed3db002a120435b40bb80721c24a3b869a8173050438d40238046014205bc46b042102c6149809e8157000404f40a5a4f202aa051cf671db20b3c778409b960a284a049c26d00c5024685680ce811f105c89b406f8a2e01ae1ef800180d6145c1e0800080d70004037806b003a0d7c1e88e108117022c862406b80de000404783cf00d5023e1e6800081030254ab7406f80020f04120806f254e0dbc9ed813280df2e1c0004043803a416c80f82631edd008600e90b9222100060008455004d000604880210c9602040138009017e024c05c93db01a63a1c3c687910ec21fc404780010086171405e9183274e08f487b806e80033a1c3ca93db06a6009c37b864d0bc6028c05885090a1649e436881b528a20002047c021004e02fc743878d0fde1e3c403801d0012014489f808f0a3608e42b98b251039024e28080ee8123055c9ed80ee811f1bdc1b1878f100e1fd42a74081861e0ae2031c01d00121afc01a816f11ee428a030c335049a0612010c02100c64f6c0308080811b007491c8ff321d9022e00e91b304c63f12044c01d1eea42041319024810f483c2eb8ef2804302ac010408385063592040cb87004101c6004817280d700740768f6280c70084035844f00c501ae22680218012008411d80ef27b6055c00e806b015e0fe489980290a82145c901406b8012008411d8207004e03bc9ed80d30de2055c038806b01222f5405d80d1271901ae03580ee80e3027c280813b05724f6c06b402181de4f6c01093a700ed0086010809101de4f6c0ab802717aa02ec0a684490f1a30043b080f1047a0344134406ba7b60182010c0ef27b608e404f826d00420186a3b835080bf0074004880f00520722025c1fb0095011e004823a80830b24107401b8036436c0ad91f88053027c13685631a79008600e800901fe0fe4057815721ce44cc41d87512a050066660871d0e4a4a743f59467199e0b5c16c8dc70005002601493db012600640238237046600a49ed850100120104b21871700be0eb404f8281101e00847da80f5026a08341168237008e183c333809f0466002402092a700c1017e004823300d6011c30782370052203c32886671f6a03d44a78a69020e33c2023c009046608dc00c801d008e017c119800900320074b21806b013e00a49ed8501022a0ae41d88b9c808f011c038405f801208cc00c801d013e01041d688d91181011e0148019099a08cc0049165007d00a602080cf254e027a00cc27b013d00260418019046608dc0048083008e08dc014932f117208cc08880811aa100a607480830466017c0238237008204540888081005245bc515810312fa100c25b4047846e011a03ec65901d1011e02f80830082027c07d8019008e029c08593a7254e429c1b74047813e09ec11980411c6a383402392a701b205048c24047813e09ec1198e35022a017c02092a701c2093c853804680bf08cc02080b5010e01f411b809f022a09ec0a88e35230a4a9c02f93e501c101f611b8045014e064408a93dd042e142c03e40878902020e11982370106198c04f827b010e02d471a8e0d230a0504053811300b9021e11b82330106027c13d81150cce007443b8e351c1a46141e483df19e1020e11b8233013e09ec0538193003a054402e88ed01aa097c67991f902e24534028800d050d020604a811506a201ee0c88ffa80c30454070806a808308cc030801d14da01ec053806b0082027c114835127b6189c0a7407b824e08cc11b8111008208dc0308a6d00f6020c0ca80a503b6064c457818b0322045404086d90d9e) (q (ReplayFast.packedGroup 6 0x4f6c1a840038006174c074800100ae1daa001c0070006003e1ef80aa8007001c11b800f0782288c074800101120b1400180f2801f00e40748001040e31545d395eb083a4c3c04186b9227d001e0748237000e00e4235800101fe081c2e98ed318fa013c57489e1058a193c0149030800f03a401c846b046e00041038007096202bc45d8e4307a61ae406881b8800f08dc003847d0092000404f800f0022063c009834b28f6006c05d92b5002e0c8200dc091013d005e36886d304de08c2009c04901ca027c23e823727b64ae40484011807204641a880e3002e4d8c3b3400f813e012401c80010292044c1a8834906661a0c39a81bf216a0332005c0cf00260042003c0e9000203fc1038ed318fa013c16290310086278435c400180460004003848108f603a4103800b001e08ec00480b5008204ec0288171239e00c405c85490422471c3a680df0e5e04040bb8d3307fa4712007c00b0046000400385570c0202d402282070902003c18d83190ff24f6c01587cf1a66566401e81450181003e0118007000257ec00f81c28017001c000805700f5001e1038007001608ec08a82070cc6008c00080e91f724c942978609071e2f1c1a193270381002e0038001046e174c0748207186602bc1fc820f00764aec01882cf226a03dc0b740078002081c04f80070476199c0048229190a04ec028829f02a2006a003c05700030004011801d040e1204074800b0082003c0b88051239e3f3495d841f000d003e00583f90002008c2ab800b046e0074103800f004e1fe432f865d063657ec06d801f00420ce4b21402180460074240819d00ee00ec0104027801e002c01180010902067400e847b040e4f6c3139405006e0ba418c90ef02960134065809f030e009cb2140378002189c00780230016007424082072bf60c8406d8139014a00dc049809e806f067411b88b30043081c01a95290e9a1cbc2368021020244c40bc8fa080433dac81c841f2079003e000802300160074240820701d5002e005802301d20004240800f004200fc05c803701f100fe09d82c91dad00de43e805c80430144164908e801f008c0008481040e0b7404080e9001605a407c823b08f621f432580350a8654a43a38715001e08a401083bb006e04ec66182c9137a3b641d691d8806f54a43a687c70c9602e41e9803709850086074805105923ddc848841f2119003e1038023090200d407481692a521d1c38a87450eb6150c6c18323001e0eec00d813b19860b24a688eab1d9209b499e401b81720172007c0510592411c7bb94992121002e000802301f20c6c74e87b10baa027a000c001003600e411b800b001e49c480b841f24e5003e01c8207037201ac0078f671d86107c7b0400f807211b47d48417228d002e011801b000208dc010847d01ce012402a83190232492418d82d7017a00e4103800b015e0fe489181eb013a00fc03a809f2c8609fc007403f8e8a4a74a33912f225a17c401f4055804200e42358207105a2924a1d852f0c12002c0dc80731eca49ac80b914500aa057a039c039040e06e403580731b4e0fd2039c03900e611b47d49147081644ea039cf671d86102c7a8406b8072403407d926c801700e42358207015e0fe403583e511ee002c068406b815e00c41fc85ef007202dc1f7803f8e8e1c543a587e10c8e185c89986952261008601c80e9040e083c2828c33015e0fe45aa82cf2576098c35c91348003006c01c8023046e027c000804901ce02140628aeb0da643243ff869b0696044c0c789450641000604f826d003608dc01c846b01d2081c00083ad00d60b5c01f838300e60b3c010926b07424512039cf7b20760e5c11086b0807f006c11b809f04da000403582d70072081c069807301da00fa039c207006a00e407480b70e8a4a7403940d3803608dc04f826d00020eb401c846b01d2081c06980d501db2c0c24340d3859e081c01a8039016e1d1494e80d30c9e03b2069ced52a0640da035c3ad040e00d401c846b01d2067c08380d500f202dc3a2874d0eb61c8c03580f5059e3dec84c8d2f209501ae103803500720eb423580d5016e1d1494e80e900d6179410380a32a06451a035c7470e2a1d1494e875b007203a410382cf01a601ac6978abb2a063daa000c09f0002045c034d3db00d1041e196882081f745041888f5a81eb013c103926b070613e48a240ed875a081c01a80b70e8e1c54167811b23b2034e1678207014640f4323909080d740bc823846d00d501ce0398417040e2aeca338fa880e7081c0519467228d006e01180e905ba006c0248667040e08ec004809f022a03ec1368699149250ec6428c970bde0c8c09d805100e600c405b87450e961d6c3f0824522ba455c8ad91590c9e35fa00dc207003604bc0b882cf091d030e05a8045040e01740d980c280d73c3c76484691e0900ee28980ae804f09f44974023813e009c11b806b00460f045118768804f027c01182070476002411480e9004e4a4401d4089a476490c7a3846d227100ee0448a2322d24812013c0e9008204ec8e183f9079647da011c023004e4a440cf8482804f0f7c01382e9004602ac04f811727b60d440d68188804f0f7c011803b040e009c11d403b8112081c11d80090076288c069820704760024678805123be476c3278b1c81a7081c046c115047502260748a450596) (ReplayFast.packedGroup 5 0x8dc07482f10002029c01a826d02720eb41a883490d220c8c010956b003d00861a893db2306033a00fcc7d1da605bc80d90a1102642a2007c001001d0036000800d027a3da2007c0bf214a440c8828eeb06223e42006c001170604f4815831120350016000881d0941000e000800329c63ab2001c0010006105c8878001220a02cc25f902a800700047b48f991f0a3e544048f90800300341fc80e90006003400f801d000a0004103809f0042003c11d80710d3204540098c8502b90086000916f07da009200fc00101c10036002800301d2003400e82070476002400f82bd09fd007e0009197081e467a006c207000608ec00480050002003404f81150d3200948b78013190a0db2009c8b907b1003e000820707c6012c20e8086801b081c001823b01d200040048079040e00742f28102800b03a40008003000a0384240800103f63eca002c207000603a400080052502120403e4005800603a40008207000a04ec77082bd059212047654005840e000c0748001043a001404f8699004a45bc24083e30096107c1004005840e000c11d80091aee1d1c38a874d0e461d14388875b0062150c0748001043a040c006801f02a2003c05c81cb00da004c002826d0d3208a46958a1314220c048a4401f857a0b0c0b84013840e0004074821d0206059c00080e900261c64a68800f02a211040954013800241541649188801f0004605830500a10036000800301d20f4c4b1800c800708dc001800f002602bc0748001040e007c2e990b6803f00e41038547250e174c01880e90002081c06c801f00423be2009c057001f000c01c818d0006003c01c855a801f000c00780128043027c13687990052025c0b74013800600e468682070a8e08443a6879f0ffa00e4001823707821ae4047807e8007000c11b8013004212040748001040e3be47c180af003e0f4c018846d013e09b40b781390185008602b8013800608dc0098481007203a400082071df23e0c05783d3003e1ae404f826d0566018a00fc00101ad004e0018481003e08dc01c80e90002004c0108023005600dc6bc8eab05863ac201bc543039900ae00093028047000477a8ec68027007c0018557046e03a400082070026008c015809f041600dc32586270cbe017c030834a806f027c01c871300d2074c056809900ba16ac1fb402b807203a4015800102360b0c7e48417237900ae01c80e9000211b405484171389008e01c80e90002081c01188fd0586022a009c013000608dc01c831926524e84013c351013e01941a440138026000a011c0e90002081c8d886b9223900860008f16803f000c1d680138156045c2408068800f))) (q (ReplayFast.packedGroup 4 0x22e46428158800b24140748003013e08ec34c8229000208ec0048079069604441a893dd000a4cbc3338013094e4a440f588ed0a4d00160008079147a0562001c005000603c2002c2390002001406e80050016151c11b800101fa02bc019800c800b000c0558007022d000e1ef8001000608e402b82f080070f7c000823905e2004411b8381000600140c7847d013e02c4007801b174a1302007d3db28ee4e1c1a583210da6016c00b4005802208dc1bf82390006001446d809f274e003c31386210cbe0d2c030811e800b004411b83ad00ba08e400280e8802304a4001400d80020fe400680fc80070f7c11c8003001700041784003800608dc1a893db055600441ef809527b607043ff8147001500461ef80030092007c2408010803f000c2408003028e0d449ed82ab046e1ffc005400380060f7a006c0af21461e641be4003800208e4001800d05e20d44351809501420d22006c00104720bc4001801f047208dc1d6809f06a24f6c31380c9012a1c4c71980208007000411c82f1014e007c1a893db0296027c11c823707ba003c18d90c90e02245436e86392616043c3408002800b000401a80050212003420b80a280430004882802f083e3e4200fc001047208dc93b801f004e0bc200fc01f0261001600080051f21007e00082390d12) (q (ReplayFast.packedGroup 3 0x2c1ef80ab10e2014408b813b22f24f6c0338b0d142a260c9be813d2bbe0032005c0e90002145c119866719820f7c055800b00a204ec8bc8104801702ac5318667038e008c1b4801301024a1a000c00b008e007403c88710001002e074801d11720094002808d001e031c011801f0b52002a012c025003a02ac0008078804b02ac074808d0047026ca2b8204804300e4001401f803e0c34181401f94ba0c04525401ba40600b47ee4017a26644ac20e8fa0802721e404f401180de027a000c00102b1003e00090ce801b000416a400b8002439a003cfcd239e10748e14005920a0004001823b001201e404f8229000a) (ReplayFast.packedGroup 2 0x9279002a000c074800101de0eb400293dd02a20024119851719820964335800b106e35d400380111615002e12c851700ee0fe4003801700b2006c00c80528013000c00280e90476002408a800b1616003a005c11d0003008407480010a2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35144 : (runProg 6 (evenMask 217) (s35144,get4 s35144 0) p35144).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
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
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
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
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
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
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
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
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h38 h40 h68 h84 h86 h88 h90 h96 h102 h104 h106 h108 h110 h116
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35144 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3849,(R Z7012 u110 110),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4905 u86 86),(R (R Z7694 u30 30) u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1929 38),Z5766,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2947 113),(R Z6526 u30 30),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4176,Z7135,(R u65 Z226 65)⟩,⟨(R u88 Z1161 88),Z5048,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2182 106),(R Z5984 u68 68),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3153 127),(R Z6682 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4538 u96 96),(R (R Z7283 u108 108) u110 110),(R Z481 u42 42)⟩,⟨Z1395,(R (R Z5339 u86 86) u90 90),Z1395,Z1395⟩,⟨Z2454,Z6108,Z2454,Z2454⟩,⟨(R u127 Z3291 127),(R Z6783 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4758,(R Z7486 u116 116),(R Z695 u30 30)⟩,⟨(R u106 Z1753 106),(R Z5565 u90 90),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2673 u20 20),(R Z6280 u110 110),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3591,Z6901,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,Z7041,(R u65 Z29 65)⟩,⟨(R Z938 u20 20),(R Z4951 u86 86),(R (R Z7730 u30 30) u116 116),(R Z938 u20 20)⟩,⟨Z1977,Z5824,Z1977,Z1977⟩,⟨(R u106 Z2994 106),(R Z6559 u116 116),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4294 u86 86),Z7175,(R Z294 u86 86)⟩,⟨Z1248,(R Z5086 u86 86),Z1248,Z1248⟩,⟨(R Z2236 u108 108),(R (R Z6014 u68 68) u110 110),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3208,(R Z6706 u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z524 15),Z4576,Z7331,(R u15 Z524 15)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5391 u86 86),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u113 Z2527 113),Z6163,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3355,(R Z6820 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z726 15),Z4809,(R Z7587 u30 30),(R u15 Z726 15)⟩,⟨Z1810,(R Z5604 u96 96),Z1810,Z1810⟩,⟨Z2753,Z6344,Z2753,Z2753⟩,⟨Z3641,(R Z6921 u30 30),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4033,Z7069,(R u65 Z66 65)⟩,⟨Z1037,Z4983,(R Z7766 u116 116),Z1037⟩,⟨(R u40 Z2036 40),Z5856,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u127 Z3057 127),Z6594,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4398 u90 90),Z7217,(R u79 Z340 79)⟩,⟨Z1292,Z5154,Z1292,Z1292⟩,⟨(R Z2264 u42 42),Z6038,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u63 Z3237 63),(R Z6729 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z585,Z4682,(R Z7391 u108 108),Z585⟩,⟨Z1496,Z5465,Z1496,Z1496⟩,⟨(R u49 Z2544 49),Z6200,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3462,(R (R Z6844 u68 68) u110 110),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z749 79),Z4847,Z7632,(R u79 Z749 79)⟩,⟨(R u40 Z1829 40),Z5669,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6443,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3726,(R Z6960 u30 30),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4100,Z7108,(R u65 Z129 65)⟩,⟨Z1086,Z5015,(R Z7836 u108 108),Z1086⟩,⟨Z2083,Z5915,Z2083,Z2083⟩,⟨(R (R Z3118 u108 108) u116 116),Z6628,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z426 1),Z4464,(R (R Z7243 u30 30) u108 108),(R u1 Z426 1)⟩,⟨Z1364,Z5189,Z1364,Z1364⟩,⟨(R u38 Z2357 38),(R Z6082 u108 108),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3257 127),(R Z6751 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4726,(R (R Z7439 u30 30) u108 108),(R u15 Z630 15)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5522 u90 90),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2597 49),Z6230,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3528,(R (R Z6880 u68 68) u110 110),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z766 15),Z4881,(R Z7655 u108 108),(R u15 Z766 15)⟩,⟨Z1871,(R Z5730 u96 96),Z1871,Z1871⟩,⟨Z2860,Z6487,Z2860,Z2860⟩,⟨Z3774,(R Z6984 u30 30),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3861,(R (R Z7028 u108 108) u116 116),(R u1 Z11 1)⟩,⟨Z881,Z4916,(R (R Z7702 u30 30) u116 116),Z881⟩,⟨(R u38 Z1933 38),Z5777,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2956 113),Z6534,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4188,Z7151,(R u65 Z237 65)⟩,⟨Z1181,Z5052,Z1181,Z1181⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z5991 u68 68),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3164 127),(R Z6687 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4544 u96 96),(R (R Z7287 u110 110) u116 116),(R Z485 u42 42)⟩,⟨Z1401,(R Z5349 u86 86),Z1401,Z1401⟩,⟨(R (R (R Z2501 u104 104) u108 108) u110 110),Z6131,(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R (R Z2501 u104 104) u108 108) u110 110)⟩,⟨(R u127 Z3296 127),(R (R Z6789 u68 68) u110 110),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z703,Z4767,Z7569,Z703⟩,⟨Z1783,(R Z5577 u90 90),Z1783,Z1783⟩,⟨(R u49 Z2707 49),Z6288,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3613,(R Z6906 u30 30),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3934,(R Z7050 u116 116),(R u65 Z34 65)⟩,⟨(R u84 Z948 84),Z4964,(R Z7738 u116 116),(R u84 Z948 84)⟩,⟨Z2016,Z5828,Z2016,Z2016⟩,⟨(R u106 Z3005 106),Z6567,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4306 u86 86),Z7187,(R (R Z298 u86 86) u102 102)⟩,⟨Z1259,(R Z5110 u90 90),Z1259,Z1259⟩,⟨Z2241,(R (R Z6019 u68 68) u116 116),Z2241,Z2241⟩,⟨Z3216,Z6712,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z544 79),Z4580,Z7341,(R u79 Z544 79)⟩,⟨(R Z1470 u30 30),(R Z5405 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2531 113),Z6170,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3412,(R Z6827 u68 68),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z731 15),(R Z4816 u90 90),Z7604,(R u15 Z731 15)⟩,⟨Z1815,Z5613,Z1815,Z1815⟩,⟨Z2768,(R Z6406 u30 30),Z2768,Z2768⟩,⟨Z3686,Z6931,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4046,(R Z7078 u110 110),(R u65 Z70 65)⟩,⟨Z1048,Z4989,(R Z7782 u108 108),Z1048⟩,⟨(R u40 Z2040 40),Z5860,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3068,Z6608,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z346 79),(R Z4408 u90 90),(R Z7224 u116 116),(R u79 Z346 79)⟩,⟨Z1302,Z5167,Z1302,Z1302⟩,⟨Z2318,Z6054,Z2318,Z2318⟩,⟨(R u63 Z3242 63),(R Z6733 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z603,Z4694,Z7411,Z603⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),Z5472,(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2548 49),Z6210,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3491,(R (R Z6851 u68 68) u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z753 79),(R Z4857 u96 96),(R (R Z7638 u30 30) u108 108),(R u79 Z753 79)⟩,⟨Z1833,Z5705,Z1833,Z1833⟩,⟨(R u63 Z2820 63),Z6454,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3732,(R Z6968 u116 116),Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z163,Z4114,(R Z7115 u116 116),Z163⟩,⟨(R (R Z1100 u24 24) u30 30),Z5019,(R (R Z7846 u108 108) u116 116),(R (R Z1100 u24 24) u30 30)⟩,⟨(R Z2107 u42 42),(R Z5954 u68 68),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6660 u110 110),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z441 65),Z4492,(R Z7247 u30 30),(R u65 Z441 65)⟩,⟨Z1370,(R Z5314 u86 86),Z1370,Z1370⟩,⟨Z2364,(R Z6087 u110 110),Z2364,Z2364⟩,⟨(R u127 Z3261 127),(R Z6755 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4737 u90 90),(R Z7443 u30 30),(R u79 Z647 79)⟩,⟨Z1659,(R (R Z5539 u90 90) u96 96),Z1659,Z1659⟩,⟨(R u113 Z2633 113),Z6244,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3553,Z6884,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z786 79),Z4892,Z7665,(R u79 Z786 79)⟩,⟨Z1912,(R Z5741 u96 96),Z1912,Z1912⟩,⟨(R u88 Z2889 88),(R Z6495 u30 30),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3799,(R (R Z6989 u30 30) u116 116),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R Z7032 u110 110),(R u65 Z21 65)⟩,⟨(R Z887 u20 20),(R Z4939 u86 86),(R (R Z7718 u30 30) u108 108),(R Z887 u20 20)⟩,⟨(R u40 (R u38 Z1937 38) 40),Z5781,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨Z2966,Z6539,Z2966,Z2966⟩⟩,⟨⟨Z247,(R Z4262 u86 86),(R Z7165 u108 108),Z247⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5056,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2204,(R Z5996 u68 68),Z2204,Z2204⟩,⟨Z3177,(R Z6695 u110 110),Z3177,Z3177⟩⟩,⟨⟨Z496,Z4558,(R Z7291 u116 116),Z496⟩,⟨Z1410,(R (R Z5370 u86 86) u96 96),Z1410,Z1410⟩,⟨(R u49 Z2511 49),Z6140,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3318,(R (R Z6807 u30 30) u68 68),Z3318,Z3318⟩⟩,⟨⟨Z711,(R Z4789 u86 86),(R Z7575 u116 116),Z711⟩,⟨Z1796,(R Z5582 u90 90),Z1796,Z1796⟩,⟨(R u113 Z2732 113),Z6311,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3617,(R Z6912 u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3994 u90 90),Z7055,(R u1 Z38 1)⟩,⟨Z969,(R Z4971 u90 90),Z7746,Z969⟩,⟨(R Z2027 u104 104),Z5832,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3024 63),Z6579,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4332,Z7192,(R u15 Z309 15)⟩,⟨Z1280,(R Z5114 u90 90),Z1280,Z1280⟩,⟨Z2250,(R Z6027 u68 68),Z2250,Z2250⟩,⟨Z3225,(R Z6718 u68 68),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z555 79),Z4588,(R (R Z7349 u30 30) u110 110),(R u79 Z555 79)⟩,⟨Z1480,(R Z5412 u86 86),Z1480,Z1480⟩,⟨(R u113 Z2535 113),Z6182,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3420,(R (R Z6831 u30 30) u68 68),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z741 15),(R Z4823 u90 90),(R (R Z7624 u108 108) u116 116),(R u15 Z741 15)⟩,⟨Z1821,Z5639,Z1821,Z1821⟩,⟨Z2775,Z6416,Z2775,Z2775⟩,⟨Z3703,Z6936,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4068 u90 90),Z7095,(R u1 Z89 1)⟩,⟨Z1069,(R Z5002 u96 96),(R Z7794 u116 116),Z1069⟩,⟨(R u40 (R u38 Z2044 38) 40),Z5865,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨Z3086,(R Z6615 u110 110),Z3086,Z3086⟩⟩,⟨⟨(R u40 Z366 40),(R Z4418 u90 90),Z7228,(R u40 Z366 40)⟩,⟨(R Z1310 u30 30),Z5179,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2343 u110 110),Z6063,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3249 127),(R Z6738 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4706,(R Z7423 u30 30),(R (R Z615 u68 68) u108 108)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),Z5504,(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2572 113),(R Z6216 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3498,(R Z6862 u68 68),Z3498,Z3498⟩⟩,⟨⟨Z758,Z4864,(R Z7642 u30 30),Z758⟩,⟨(R u40 Z1837 40),(R Z5713 u96 96),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u127 Z2840 127),(R Z6474 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3756,Z6974,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4138,(R Z7120 u30 30),(R Z167 u20 20)⟩,⟨Z1142,Z5032,(R (R Z7850 u110 110) u116 116),Z1142⟩,⟨(R u106 Z2113 106),(R Z5962 u68 68),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3126 63),Z6668,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4506,Z7255,(R u65 Z450 65)⟩,⟨Z1382,(R (R Z5328 u86 86) u90 90),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6094,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3266 63),(R Z6762 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4743,(R Z7458 u116 116),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5546 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2645 u116 116),(R Z6252 u30 30),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3564,Z6889,Z3564,Z3564⟩⟩,⟨⟨(R u79 Z793 79),Z4896,(R Z7683 u110 110),(R u79 Z793 79)⟩,⟨(R Z1919 u102 102),(R Z5746 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2920 49),(R Z6512 u30 30),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3829,Z6993,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,Z7036,(R u65 Z25 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4947 u86 86),(R (R Z7726 u30 30) u108 108),(R (R Z915 u86 86) u90 90)⟩,⟨(R u38 Z1941 38),Z5785,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z2989 u42 42),(R Z6552 u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u38 Z263 38),(R (R Z4270 u86 86) u96 96),(R Z7170 u116 116),(R u38 Z263 38)⟩,⟨Z1238,(R Z5080 u86 86),Z1238,Z1238⟩,⟨Z2229,(R Z6008 u68 68),Z2229,Z2229⟩,⟨(R Z3200 u30 30),(R Z6700 u110 110),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z506 u90 90),Z4572,(R Z7321 u30 30),(R Z506 u90 90)⟩,⟨(R u84 Z1428 84),(R Z5378 u86 86),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2517 49),(R Z6156 u110 110),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3325,(R Z6816 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R Z720 u110 110),(R Z4797 u86 86),(R (R Z7583 u30 30) u108 108),(R Z720 u110 110)⟩,⟨Z1800,(R Z5586 u90 90),Z1800,Z1800⟩,⟨(R u113 Z2743 113),(R Z6332 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3632,Z6916,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4011,(R Z7064 u110 110),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z4977 u90 90),(R Z7761 u108 108),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u40 (R u38 Z2032 38) 40),Z5836,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u127 Z3049 127),(R Z6584 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4358,(R Z7199 u116 116),(R u79 Z328 79)⟩,⟨(R Z1286 u90 90),(R Z5145 u96 96),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2260,Z6032,Z2260,Z2260⟩,⟨(R Z3229 u110 110),(R Z6722 u68 68),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z565,Z4638,Z7361,Z565⟩,⟨Z1491,(R Z5416 u86 86),Z1491,Z1491⟩,⟨(R u113 Z2540 113),Z6194,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3452,(R (R Z6837 u30 30) u68 68),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z745 79),Z4828,(R Z7628 u110 110),(R u79 Z745 79)⟩,⟨(R u40 Z1825 40),Z5648,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2801 u86 86),(R Z6434 u110 110),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3719,(R Z6943 u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4076,(R Z7104 u116 116),(R u1 Z104 1)⟩,⟨(R Z1074 u86 86),(R Z5009 u96 96),(R Z7811 u108 108),(R Z1074 u86 86)⟩,⟨(R u40 Z2048 40),Z5870,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z3094,Z6622,Z3094,Z3094⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4432,(R Z7235 u116 116),(R (R Z401 u68 68) u104 104)⟩,⟨Z1343,Z5185,Z1343,Z1343⟩,⟨(R u38 Z2350 38),Z6071,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3253 127),(R Z6746 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4716,(R Z7431 u116 116),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5511 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2576 113),(R Z6222 u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3506,(R (R Z6876 u68 68) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z762 15),Z4877,(R Z7648 u110 110),(R u15 Z762 15)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5726 u96 96),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z2850 127),(R Z6480 u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3763,Z6980,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4168,(R Z7126 u30 30),(R u1 Z211 1)⟩,⟨(R Z1154 u24 24),Z5044,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2135,(R Z5970 u68 68),Z2135,Z2135⟩,⟨(R u63 Z3139 63),(R (R Z6675 u108 108) u110 110),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z465,(R Z4514 u96 96),Z7263,Z465⟩,⟨Z1390,(R (R Z5334 u86 86) u90 90),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6099,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3270 63),(R (R Z6774 u68 68) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z689,Z4749,(R Z7481 u108 108),Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5550 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2669 u20 20),Z6264,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3575,(R Z6897 u110 110),Z3575,Z3575⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4900,Z7687,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 (R u38 Z1925 38) 40),Z5762,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨Z2935,(R (R Z6518 u30 30) u110 110),Z2935,Z2935⟩,⟨Z3842,Z6999,Z3842,Z3842⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,Z7014,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4910 u96 96),(R Z7695 u30 30),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1930 38),Z5767,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2952 113),(R Z6528 u30 30),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4178,Z7136,(R u65 Z227 65)⟩,⟨(R u88 Z1162 88),Z5049,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R Z5986 u30 30) u68 68),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u127 Z3154 127),(R Z6683 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4539 u96 96),(R (R Z7284 u108 108) u116 116),(R Z482 u42 42)⟩,⟨Z1397,(R Z5340 u86 86),Z1397,Z1397⟩,⟨(R u40 Z2465 40),Z6118,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u127 Z3292 127),(R Z6784 u68 68),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z696 u30 30),Z4762,Z7488,(R Z696 u30 30)⟩,⟨(R u106 Z1758 106),(R Z5573 u90 90),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2700,(R Z6282 u116 116),Z2700,Z2700⟩,⟨Z3593,Z6902,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,(R Z7042 u30 30),(R u65 Z30 65)⟩,⟨(R Z939 u20 20),Z4953,(R (R Z7731 u30 30) u116 116),(R Z939 u20 20)⟩,⟨(R u40 Z1978 40),Z5825,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u106 Z2997 106),Z6562,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4298 u86 86),(R Z7177 u30 30),(R Z295 u102 102)⟩,⟨Z1254,(R Z5087 u86 86),Z1254,Z1254⟩,⟨(R Z2237 u108 108),(R (R Z6015 u68 68) u110 110),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3210,(R Z6707 u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z531 15),Z4577,(R Z7332 u30 30),(R u15 Z531 15)⟩,⟨Z1447,(R Z5393 u86 86),Z1447,Z1447⟩,⟨(R u113 Z2528 113),Z6164,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3357,(R Z6821 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z727 15),Z4811,(R Z7592 u108 108),(R u15 Z727 15)⟩,⟨Z1812,(R Z5605 u96 96),Z1812,Z1812⟩,⟨(R u38 Z2761 38),Z6346,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3642,Z6922,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4034,Z7070,(R u65 Z67 65)⟩,⟨Z1038,Z4985,(R Z7767 u116 116),Z1038⟩,⟨(R u40 Z2037 40),Z5857,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u127 Z3061 127),Z6596,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4400 u90 90),Z7219,(R u79 Z341 79)⟩,⟨Z1296,Z5155,Z1296,Z1296⟩,⟨(R Z2268 u42 42),Z6040,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u63 Z3238 63),(R Z6730 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z588,Z4686,(R Z7393 u110 110),Z588⟩,⟨Z1497,Z5469,Z1497,Z1497⟩,⟨(R u49 Z2545 49),Z6202,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3465,(R (R Z6845 u68 68) u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z750 79),(R Z4849 u96 96),(R Z7633 u30 30),(R u79 Z750 79)⟩,⟨(R u40 Z1830 40),Z5670,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2806,Z6444,Z2806,Z2806⟩,⟨Z3727,Z6961,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4106,Z7109,(R u65 Z130 65)⟩,⟨Z1095,Z5016,(R (R (R Z7843 u108 108) u110 110) u116 116),Z1095⟩,⟨Z2096,(R Z5935 u108 108),Z2096,Z2096⟩,⟨(R Z3119 u116 116),(R Z6655 u108 108),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z434 65),Z4466,(R (R Z7244 u30 30) u110 110),(R u65 Z434 65)⟩,⟨Z1366,Z5190,Z1366,Z1366⟩,⟨Z2358,(R Z6083 u108 108),Z2358,Z2358⟩,⟨(R u127 Z3258 127),(R Z6752 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4730,(R (R Z7440 u30 30) u110 110),(R u15 Z634 15)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5532 u90 90) u96 96),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2598 49),Z6232,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3531,(R (R Z6881 u68 68) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z767 15),Z4882,(R Z7657 u116 116),(R u15 Z767 15)⟩,⟨(R u38 Z1873 38),(R Z5738 u96 96),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u40 Z2865 40),Z6488,(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3793,(R Z6986 u30 30),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R Z7029 u108 108),(R u1 Z18 1)⟩,⟨Z882,Z4917,(R (R Z7708 u30 30) u110 110),Z882⟩,⟨(R u38 Z1934 38),Z5778,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2958 113),Z6535,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4254 u86 86),(R Z7158 u108 108),(R u65 Z238 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5053,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z5992 u68 68),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u127 Z3165 127),(R (R Z6690 u110 110) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z486,(R Z4546 u96 96),(R Z7288 u110 110),Z486⟩,⟨Z1404,(R Z5350 u86 86),Z1404,Z1404⟩,⟨(R (R (R Z2502 u104 104) u108 108) u110 110),Z6136,(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R (R Z2502 u104 104) u108 108) u110 110)⟩,⟨(R u127 Z3298 127),(R (R Z6790 u68 68) u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z705,(R (R Z4785 u86 86) u90 90),Z7570,Z705⟩,⟨Z1786,(R Z5578 u90 90),Z1786,Z1786⟩,⟨(R u49 Z2719 49),Z6290,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3614,Z6907,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z35,Z3978,Z7051,Z35⟩,⟨(R u84 Z949 84),(R Z4966 u90 90),Z7739,(R u84 Z949 84)⟩,⟨Z2019,Z5829,Z2019,Z2019⟩,⟨(R u106 Z3008 106),Z6570,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4308 u86 86),Z7189,(R (R Z299 u86 86) u102 102)⟩,⟨Z1260,(R Z5111 u90 90),Z1260,Z1260⟩,⟨Z2247,(R Z6022 u68 68),Z2247,Z2247⟩,⟨Z3218,(R Z6713 u68 68),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z545 79),Z4581,(R Z7343 u30 30),(R u79 Z545 79)⟩,⟨(R Z1471 u30 30),(R Z5406 u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2532 113),Z6172,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3413,(R Z6828 u68 68),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z732 15),(R Z4818 u90 90),(R Z7607 u108 108),(R u15 Z732 15)⟩,⟨Z1817,Z5614,Z1817,Z1817⟩,⟨(R u38 Z2769 38),Z6410,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3691,Z6933,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4050,(R Z7079 u116 116),(R u65 Z71 65)⟩,⟨Z1063,Z4990,(R (R Z7787 u108 108) u110 110),Z1063⟩,⟨(R u40 (R u38 Z2041 38) 40),Z5862,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨Z3071,(R Z6610 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z349,(R Z4410 u90 90),Z7225,Z349⟩,⟨Z1303,Z5168,Z1303,Z1303⟩,⟨Z2319,Z6056,Z2319,Z2319⟩,⟨(R u63 Z3244 63),(R Z6735 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z612 u68 68),Z4696,(R Z7412 u30 30),(R Z612 u68 68)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z5484,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2549 49),Z6212,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3493,(R (R Z6853 u68 68) u116 116),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z754 79),Z4860,(R (R Z7639 u30 30) u110 110),(R u79 Z754 79)⟩,⟨Z1834,(R Z5709 u96 96),Z1834,Z1834⟩,⟨(R u63 Z2826 63),Z6455,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3735,Z6970,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4118,Z7116,(R Z164 u20 20)⟩,⟨(R (R Z1102 u24 24) u30 30),Z5020,(R (R Z7847 u108 108) u116 116),(R (R Z1102 u24 24) u30 30)⟩,⟨(R Z2108 u42 42),(R Z5955 u68 68),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6662 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z446 65),Z4498,Z7249,(R u65 Z446 65)⟩,⟨Z1371,(R Z5315 u86 86),Z1371,Z1371⟩,⟨(R u38 Z2368 38),(R Z6088 u110 110),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3263 127),(R (R Z6759 u68 68) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4738,Z7444,(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5540 u90 90) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),Z6246,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3555,Z6885,Z3555,Z3555⟩⟩,⟨⟨(R u79 Z788 79),Z4893,(R (R Z7678 u108 108) u110 110),(R u79 Z788 79)⟩,⟨Z1913,(R Z5743 u96 96),Z1913,Z1913⟩,⟨(R u88 Z2900 88),(R Z6498 u30 30),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3800,(R Z6990 u30 30),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R Z7033 u110 110),(R u65 Z22 65)⟩,⟨(R Z888 u20 20),(R (R Z4941 u86 86) u96 96),(R (R (R Z7723 u30 30) u108 108) u110 110),(R Z888 u20 20)⟩,⟨(R u40 (R u38 Z1938 38) 40),Z5782,(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨Z2969,Z6540,Z2969,Z2969⟩⟩,⟨⟨(R u38 Z256 38),(R Z4263 u86 86),(R Z7166 u108 108),(R u38 Z256 38)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5074 u86 86) u90 90),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2212,(R Z5998 u68 68),Z2212,Z2212⟩,⟨Z3183,(R Z6696 u110 110),Z3183,Z3183⟩⟩,⟨⟨(R u106 Z498 106),Z4560,Z7292,(R u106 Z498 106)⟩,⟨Z1413,(R (R Z5371 u86 86) u96 96),Z1413,Z1413⟩,⟨(R u49 Z2514 49),(R Z6150 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3319,(R Z6810 u68 68),Z3319,Z3319⟩⟩,⟨⟨Z714,(R Z4791 u86 86),Z7576,Z714⟩,⟨Z1797,(R Z5583 u90 90),Z1797,Z1797⟩,⟨(R u113 Z2733 113),Z6314,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3618,(R Z6913 u110 110),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4002,(R Z7057 u30 30),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z4973 u90 90),(R Z7754 u108 108),(R u88 (R u84 Z997 84) 88)⟩,⟨(R Z2028 u104 104),Z5833,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3025 63),Z6580,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z314 15),Z4338,Z7193,(R u15 Z314 15)⟩,⟨(R Z1282 u90 90),Z5123,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2251,(R Z6028 u68 68),Z2251,Z2251⟩,⟨(R Z3226 u110 110),(R Z6719 u68 68),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z556 79),Z4630,(R Z7351 u30 30),(R u79 Z556 79)⟩,⟨Z1481,(R Z5413 u86 86),Z1481,Z1481⟩,⟨(R u113 Z2536 113),Z6184,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3434,(R (R (R Z6834 u30 30) u68 68) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z742 79),(R Z4824 u90 90),(R Z7625 u108 108),(R u79 Z742 79)⟩,⟨Z1822,Z5640,Z1822,Z1822⟩,⟨Z2781,(R Z6430 u108 108),Z2781,Z2781⟩,⟨Z3704,Z6937,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4071,(R Z7096 u30 30),(R u1 Z90 1)⟩,⟨(R Z1070 u86 86),(R Z5004 u96 96),(R (R Z7808 u108 108) u110 110),(R Z1070 u86 86)⟩,⟨(R u40 (R u38 Z2045 38) 40),Z5866,(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨Z3087,(R Z6616 u110 110),Z3087,Z3087⟩⟩,⟨⟨(R Z374 u24 24),(R Z4420 u90 90),Z7230,(R Z374 u24 24)⟩,⟨(R Z1311 u30 30),Z5180,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2344 u110 110),Z6064,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3250 127),(R Z6739 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z4708,Z7424,(R (R Z616 u68 68) u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5506,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2573 113),(R Z6218 u110 110),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3500,(R (R Z6869 u68 68) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z759 15),Z4865,Z7643,(R u15 Z759 15)⟩,⟨Z1838,(R Z5714 u96 96),Z1838,Z1838⟩,⟨(R u127 Z2846 127),(R Z6475 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3759,(R Z6977 u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z194,(R Z4146 u96 96),(R (R Z7123 u30 30) u108 108),Z194⟩,⟨(R Z1150 u24 24),Z5033,(R Z7852 u116 116),(R Z1150 u24 24)⟩,⟨(R u106 Z2115 106),(R Z5964 u68 68),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3127 63),Z6671,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4508,Z7256,(R u65 Z452 65)⟩,⟨Z1387,(R (R (R Z5329 u86 86) u90 90) u96 96),Z1387,Z1387⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6095,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3267 63),(R Z6763 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4745,Z7459,(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5547 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2658,Z6254,Z2658,Z2658⟩,⟨Z3566,(R Z6890 u30 30),Z3566,Z3566⟩⟩,⟨⟨(R Z810 u96 96),Z4897,(R Z7684 u110 110),(R Z810 u96 96)⟩,⟨(R Z1920 u102 102),(R Z5747 u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2921 49),(R (R Z6514 u30 30) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3830,(R Z6996 u108 108),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3878,Z7037,(R u65 Z26 65)⟩,⟨Z917,(R Z4948 u86 86),(R (R (R Z7727 u30 30) u110 110) u116 116),Z917⟩,⟨(R u38 Z1942 38),Z5786,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z2990 u42 42),(R Z6555 u110 110),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4274 u86 86),(R Z7171 u116 116),(R u38 Z267 38)⟩,⟨Z1239,(R Z5082 u86 86),Z1239,Z1239⟩,⟨Z2230,(R (R Z6010 u68 68) u108 108),Z2230,Z2230⟩,⟨(R Z3201 u30 30),(R Z6702 u116 116),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z512,Z4573,Z7322,Z512⟩,⟨(R u84 Z1429 84),(R Z5379 u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2524 49),(R Z6158 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,(R Z6817 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R Z721 u110 110),(R Z4798 u86 86),(R (R Z7584 u30 30) u110 110),(R Z721 u110 110)⟩,⟨Z1801,Z5596,Z1801,Z1801⟩,⟨(R u113 Z2744 113),(R Z6334 u110 110),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3633,Z6917,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4012,(R Z7065 u116 116),(R u1 Z43 1)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R Z4978 u90 90),(R Z7762 u108 108),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R u40 (R u38 Z2033 38) 40),Z5853,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R u127 Z3050 127),(R Z6587 u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4378 u90 90) u96 96),Z7201,(R u79 Z331 79)⟩,⟨Z1287,Z5151,Z1287,Z1287⟩,⟨Z2261,Z6034,Z2261,Z2261⟩,⟨(R u63 Z3232 63),(R (R Z6726 u68 68) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z579,Z4676,Z7376,Z579⟩,⟨Z1493,(R Z5421 u90 90),Z1493,Z1493⟩,⟨Z2541,Z6195,Z2541,Z2541⟩,⟨Z3456,(R (R Z6838 u30 30) u68 68),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z746 79),Z4834,(R Z7629 u110 110),(R u79 Z746 79)⟩,⟨Z1826,Z5650,Z1826,Z1826⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6436 u110 110),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3722,Z6944,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4078 u96 96),Z7105,(R u65 Z126 65)⟩,⟨Z1075,(R Z5010 u96 96),(R (R Z7812 u110 110) u116 116),Z1075⟩,⟨(R u40 Z2049 40),Z5871,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z3096,Z6623,Z3096,Z3096⟩⟩,⟨⟨Z406,Z4448,Z7236,Z406⟩,⟨Z1355,Z5186,Z1355,Z1355⟩,⟨Z2351,Z6072,Z2351,Z2351⟩,⟨(R u127 Z3254 127),(R Z6747 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4720,Z7432,(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5517 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2577 113),Z6226,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3517,(R (R Z6877 u68 68) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z763 15),Z4878,(R Z7649 u116 116),(R u15 Z763 15)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),(R Z5727 u96 96),(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨(R u127 Z2852 127),(R Z6482 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3765,Z6981,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4170,(R Z7127 u30 30),(R u1 Z213 1)⟩,⟨(R u88 Z1156 88),Z5045,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2170 106),(R Z5978 u68 68),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3140 63),(R (R Z6676 u108 108) u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z471,(R Z4524 u96 96),(R Z7267 u108 108),Z471⟩,⟨Z1392,(R (R Z5335 u86 86) u90 90),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6100,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3271 63),(R Z6777 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z692 u30 30),Z4750,(R (R Z7483 u110 110) u116 116),(R Z692 u30 30)⟩,⟨Z1712,(R Z5562 u90 90),Z1712,Z1712⟩,⟨(R Z2670 u20 20),Z6272,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3579,(R Z6898 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4901,(R Z7689 u30 30),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 (R u38 Z1926 38) 40),Z5763,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u113 Z2940 113),(R (R Z6519 u30 30) u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3843,(R Z7006 u116 116),Z3843,Z3843⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3858,Z7015,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4911,(R Z7696 u30 30),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1931 38),Z5775,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2953 113),(R Z6530 u30 30),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4182,Z7144,(R u65 Z232 65)⟩,⟨(R u88 Z1165 88),Z5050,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R Z5988 u30 30) u68 68),(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u127 Z3162 127),(R Z6684 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4540 u96 96),(R Z7285 u108 108),(R Z483 u42 42)⟩,⟨Z1398,(R (R Z5341 u86 86) u96 96),Z1398,Z1398⟩,⟨(R u40 Z2471 40),(R Z6126 u30 30),(R u40 Z2471 40),(R u40 Z2471 40)⟩,⟨(R u127 Z3293 127),(R Z6787 u68 68),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z697 u30 30),Z4764,(R Z7567 u30 30),(R Z697 u30 30)⟩,⟨(R Z1761 u102 102),(R Z5574 u90 90),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2701 49),Z6286,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3595,Z6904,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,Z7043,(R u65 Z31 65)⟩,⟨(R Z940 u20 20),Z4960,(R Z7732 u30 30),(R Z940 u20 20)⟩,⟨Z2003,Z5826,Z2003,Z2003⟩,⟨Z3002,Z6563,Z3002,Z3002⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4300 u86 86),(R Z7183 u108 108),(R (R Z296 u86 86) u102 102)⟩,⟨Z1256,(R Z5105 u90 90),Z1256,Z1256⟩,⟨(R Z2238 u108 108),(R (R Z6016 u68 68) u110 110),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3212,Z6710,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z539 79),Z4578,Z7333,(R u79 Z539 79)⟩,⟨Z1465,(R Z5394 u86 86),Z1465,Z1465⟩,⟨(R u113 Z2529 113),Z6166,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3359,(R (R Z6824 u68 68) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z728 15),(R Z4813 u90 90),(R Z7594 u116 116),(R u15 Z728 15)⟩,⟨Z1813,(R Z5606 u96 96),Z1813,Z1813⟩,⟨Z2762,Z6348,Z2762,Z2762⟩,⟨Z3647,(R Z6927 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4035,(R Z7071 u30 30),(R u65 Z68 65)⟩,⟨Z1044,Z4987,Z7768,Z1044⟩,⟨(R u40 Z2038 40),Z5858,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u127 Z3062 127),Z6598,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4402 u90 90),(R Z7222 u108 108),(R u79 Z343 79)⟩,⟨Z1297,Z5156,Z1297,Z1297⟩,⟨Z2300,Z6050,Z2300,Z2300⟩,⟨(R u63 Z3239 63),(R Z6731 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z590,Z4688,(R Z7396 u116 116),Z590⟩,⟨Z1499,Z5470,Z1499,Z1499⟩,⟨(R u49 Z2546 49),Z6203,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3488,(R Z6846 u68 68),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z751 79),(R Z4851 u96 96),(R Z7635 u30 30),(R u79 Z751 79)⟩,⟨(R u40 Z1831 40),Z5683,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u63 Z2814 63),Z6446,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3729,(R Z6966 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4108,Z7110,(R Z139 u68 68)⟩,⟨(R (R Z1097 u24 24) u30 30),Z5017,(R (R Z7844 u108 108) u110 110),(R (R Z1097 u24 24) u30 30)⟩,⟨(R Z2104 u42 42),(R Z5943 u116 116),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z3120 u108 108),(R Z6656 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z437 65),Z4468,(R (R Z7245 u30 30) u116 116),(R u65 Z437 65)⟩,⟨Z1367,Z5192,Z1367,Z1367⟩,⟨(R u38 Z2362 38),(R Z6084 u108 108),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3259 127),(R (R Z6753 u30 30) u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4733,(R (R Z7441 u30 30) u116 116),(R u79 Z645 79)⟩,⟨(R Z1629 u30 30),(R (R Z5534 u90 90) u96 96),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2610 49),Z6236,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3536,(R (R Z6882 u68 68) u116 116),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z768 15),Z4890,(R Z7662 u108 108),(R u15 Z768 15)⟩,⟨Z1886,(R Z5739 u96 96),Z1886,Z1886⟩,⟨(R u40 Z2871 40),Z6490,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3794,(R (R Z6987 u30 30) u108 108),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R Z7030 u108 108),(R u65 Z19 65)⟩,⟨(R Z885 u20 20),Z4918,(R (R Z7709 u30 30) u116 116),(R Z885 u20 20)⟩,⟨(R u40 (R u38 Z1935 38) 40),Z5779,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨Z2961,Z6536,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4258 u86 86) u90 90),(R (R Z7163 u108 108) u110 110),(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5054,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),(R Z5994 u68 68),(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u127 Z3166 127),(R (R Z6691 u110 110) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4550 u96 96),(R Z7289 u110 110),(R u106 Z489 106)⟩,⟨Z1406,(R (R Z5363 u86 86) u96 96),Z1406,Z1406⟩,⟨(R (R Z2505 u104 104) u108 108),Z6138,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R Z3316 u96 96),(R Z6791 u68 68),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z708,(R Z4786 u86 86),(R Z7573 u108 108),Z708⟩,⟨Z1788,(R Z5580 u90 90),Z1788,Z1788⟩,⟨(R u113 Z2727 113),Z6292,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3615,Z6908,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3986 u86 86),Z7052,(R u1 Z36 1)⟩,⟨(R u84 Z951 84),(R (R Z4968 u90 90) u96 96),(R Z7743 u108 108),(R u84 Z951 84)⟩,⟨(R Z2024 u104 104),Z5830,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z3013 u90 90),Z6572,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z300,(R Z4310 u86 86),Z7190,Z300⟩,⟨Z1273,(R Z5112 u90 90),Z1273,Z1273⟩,⟨Z2248,(R Z6023 u68 68),Z2248,Z2248⟩,⟨Z3221,(R Z6714 u68 68),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z550 79),Z4582,(R Z7347 u30 30),(R u79 Z550 79)⟩,⟨Z1478,(R Z5408 u86 86),Z1478,Z1478⟩,⟨(R u113 Z2533 113),Z6174,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3417,(R (R Z6829 u30 30) u68 68),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z734 15),(R Z4820 u90 90),Z7611,(R u15 Z734 15)⟩,⟨Z1818,Z5615,Z1818,Z1818⟩,⟨Z2771,Z6411,Z2771,Z2771⟩,⟨Z3694,Z6934,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4058 u86 86),Z7080,(R Z87 u68 68)⟩,⟨Z1064,Z4998,(R (R Z7788 u108 108) u116 116),Z1064⟩,⟨(R u40 (R u38 Z2042 38) 40),Z5863,(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨Z3079,(R Z6611 u108 108),Z3079,Z3079⟩⟩,⟨⟨Z353,(R Z4414 u90 90),Z7226,Z353⟩,⟨Z1304,Z5169,Z1304,Z1304⟩,⟨Z2338,(R Z6058 u30 30),Z2338,Z2338⟩,⟨(R u63 Z3247 63),(R Z6736 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4698,(R Z7419 u110 110),(R (R Z613 u68 68) u108 108)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5495,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2550 49),(R Z6214 u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3495,(R Z6854 u68 68),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z755 79),Z4862,(R (R Z7640 u30 30) u116 116),(R u79 Z755 79)⟩,⟨(R u40 Z1835 40),(R Z5711 u96 96),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u127 Z2834 127),Z6460,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3739,(R Z6971 u30 30),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4126 u86 86),Z7117,(R Z165 u20 20)⟩,⟨Z1129,Z5030,(R Z7848 u108 108),Z1129⟩,⟨(R u106 Z2110 106),(R Z5956 u68 68),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3124,(R Z6663 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z447 65),Z4500,(R Z7252 u108 108),(R u65 Z447 65)⟩,⟨Z1377,(R Z5317 u86 86),Z1377,Z1377⟩,⟨(R Z2371 u42 42),(R Z6090 u116 116),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3264,(R (R Z6760 u68 68) u110 110),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z656 79),(R Z4740 u96 96),(R Z7450 u116 116),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5543 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),Z6248,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3559,Z6886,Z3559,Z3559⟩⟩,⟨⟨(R u79 Z789 79),Z4894,(R (R Z7679 u108 108) u116 116),(R u79 Z789 79)⟩,⟨Z1917,(R Z5744 u96 96),Z1917,Z1917⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6500 u30 30),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3813,(R Z6991 u30 30),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R Z7034 u116 116),(R u65 Z23 65)⟩,⟨Z889,(R Z4942 u86 86),(R (R (R Z7724 u30 30) u108 108) u116 116),Z889⟩,⟨(R u40 (R u38 Z1939 38) 40),Z5783,(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨Z2978,Z6548,Z2978,Z2978⟩⟩,⟨⟨Z261,(R Z4266 u86 86),(R Z7168 u110 110),Z261⟩,⟨Z1235,(R (R Z5077 u86 86) u96 96),Z1235,Z1235⟩,⟨Z2214,(R Z5999 u68 68),Z2214,Z2214⟩,⟨Z3194,(R Z6698 u110 110),Z3194,Z3194⟩⟩,⟨⟨(R u106 Z500 106),Z4566,(R Z7296 u30 30),(R u106 Z500 106)⟩,⟨(R Z1415 u20 20),(R Z5374 u86 86),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u49 Z2515 49),(R Z6154 u110 110),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3320,(R (R Z6813 u68 68) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z718,(R Z4795 u86 86),Z7577,Z718⟩,⟨Z1798,(R Z5584 u90 90),Z1798,Z1798⟩,⟨(R u113 Z2738 113),Z6316,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3619,(R Z6914 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4006 u96 96),Z7058,(R u1 Z40 1)⟩,⟨(R u84 Z998 84),(R Z4975 u90 90),(R (R Z7759 u108 108) u110 110),(R u84 Z998 84)⟩,⟨Z2029,Z5834,Z2029,Z2029⟩,⟨(R u63 Z3037 63),(R Z6582 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z317 15),Z4346,(R Z7197 u108 108),(R u15 Z317 15)⟩,⟨(R Z1283 u90 90),(R Z5138 u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2252,Z6030,Z2252,Z2252⟩,⟨(R Z3227 u110 110),(R (R Z6720 u30 30) u68 68),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u79 Z557 79),Z4634,(R Z7352 u30 30),(R u79 Z557 79)⟩,⟨Z1482,(R Z5414 u86 86),Z1482,Z1482⟩,⟨(R u113 Z2537 113),Z6186,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3437,(R (R (R Z6835 u30 30) u68 68) u110 110),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z743 79),(R Z4825 u90 90),(R Z7626 u108 108),(R u79 Z743 79)⟩,⟨(R u40 Z1823 40),Z5646,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2790,(R Z6431 u108 108),Z2790,Z2790⟩,⟨Z3706,(R Z6941 u108 108),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4072,Z7098,(R u1 Z91 1)⟩,⟨(R Z1071 u86 86),(R Z5006 u96 96),(R (R Z7809 u108 108) u116 116),(R Z1071 u86 86)⟩,⟨(R u40 (R u38 Z2046 38) 40),Z5868,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨Z3091,(R Z6618 u116 116),Z3091,Z3091⟩⟩,⟨⟨(R u88 Z382 88),Z4423,(R Z7233 u108 108),(R u88 Z382 88)⟩,⟨(R Z1314 u30 30),Z5183,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2345 u110 110),Z6067,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3251 127),(R (R Z6743 u68 68) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z4710,(R Z7429 u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5509 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2574 113),(R Z6219 u110 110),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3503,(R (R (R Z6874 u68 68) u108 108) u110 110),Z3503,Z3503⟩⟩,⟨⟨(R u15 Z760 15),Z4866,Z7644,(R u15 Z760 15)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z5715 u96 96),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2847 127),(R Z6476 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3760,(R Z6978 u110 110),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4148 u96 96),(R (R Z7124 u30 30) u110 110),(R u1 Z200 1)⟩,⟨(R Z1151 u24 24),Z5034,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2116 106),(R Z5966 u68 68),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3128 63),Z6672,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z455,Z4510,(R Z7260 u108 108),Z455⟩,⟨Z1388,(R (R Z5330 u86 86) u90 90),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6096,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3268 63),(R Z6766 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4747,(R Z7463 u108 108),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5548 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2664,Z6256,Z2664,Z2664⟩,⟨Z3572,Z6891,Z3572,Z3572⟩⟩,⟨⟨Z811,Z4898,(R Z7685 u116 116),Z811⟩,⟨(R Z1922 u102 102),(R Z5748 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2929 49),(R (R Z6515 u30 30) u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3832,(R Z6997 u110 110),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3879,Z7038,(R u65 Z27 65)⟩,⟨Z934,(R Z4949 u86 86),(R (R Z7728 u30 30) u110 110),Z934⟩,⟨(R u38 Z1943 38),Z5787,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2991 u42 42),(R Z6556 u110 110),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z275,(R Z4276 u86 86),Z7172,Z275⟩,⟨Z1241,(R Z5084 u86 86),Z1241,Z1241⟩,⟨Z2231,(R (R Z6011 u68 68) u108 108),Z2231,Z2231⟩,⟨(R Z3202 u30 30),(R Z6703 u116 116),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u15 Z518 15),Z4574,(R Z7327 u108 108),(R u15 Z518 15)⟩,⟨Z1430,(R Z5380 u86 86),Z1430,Z1430⟩,⟨(R u113 Z2525 113),(R Z6159 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3351,(R (R Z6818 u30 30) u68 68),Z3351,Z3351⟩⟩,⟨⟨(R Z722 u110 110),Z4803,(R (R Z7585 u30 30) u116 116),(R Z722 u110 110)⟩,⟨Z1808,(R Z5598 u96 96),Z1808,Z1808⟩,⟨(R u113 Z2745 113),(R Z6336 u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3637,Z6919,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4018,Z7066,(R u1 Z44 1)⟩,⟨Z1023,(R Z4980 u96 96),(R (R Z7763 u110 110) u116 116),Z1023⟩,⟨(R u40 (R u38 Z2034 38) 40),Z5854,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R u127 Z3051 127),(R Z6588 u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4382 u90 90),Z7215,(R u79 Z334 79)⟩,⟨Z1290,Z5152,Z1290,Z1290⟩,⟨Z2262,Z6035,Z2262,Z2262⟩,⟨(R u63 Z3234 63),(R (R Z6727 u68 68) u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z580,Z4678,(R (R Z7388 u108 108) u110 110),Z580⟩,⟨Z1494,(R Z5426 u90 90),Z1494,Z1494⟩,⟨(R u49 Z2542 49),Z6196,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3458,(R Z6839 u68 68),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z747 79),Z4836,(R Z7630 u116 116),(R u79 Z747 79)⟩,⟨Z1827,Z5652,Z1827,Z1827⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6438 u116 116),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3724,Z6945,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4084,Z7106,(R u65 Z127 65)⟩,⟨Z1082,(R Z5011 u96 96),(R Z7813 u110 110),Z1082⟩,⟨(R u40 Z2050 40),Z5872,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z3101,Z6624,Z3101,Z3101⟩⟩,⟨⟨(R u1 Z414 1),Z4450,Z7237,(R u1 Z414 1)⟩,⟨Z1356,Z5187,Z1356,Z1356⟩,⟨Z2352,Z6079,Z2352,Z2352⟩,⟨(R u127 Z3255 127),(R Z6748 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4722,Z7433,(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5518 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,Z6227,Z2594,Z2594⟩,⟨Z3524,(R (R (R Z6878 u68 68) u110 110) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z764 15),Z4879,Z7650,(R u15 Z764 15)⟩,⟨(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),(R Z5728 u96 96),(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116)⟩,⟨Z2855,(R Z6483 u116 116),Z2855,Z2855⟩,⟨Z3767,(R Z6982 u30 30),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4172,(R Z7132 u108 108),(R u65 Z221 65)⟩,⟨(R u88 Z1158 88),Z5046,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2171 106),(R Z5980 u68 68),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3151 127),(R (R Z6678 u108 108) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z473,(R Z4534 u96 96),Z7270,Z473⟩,⟨Z1393,(R (R Z5336 u86 86) u90 90),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6102,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3273 63),(R Z6781 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z693,(R Z4752 u86 86),(R Z7484 u110 110),Z693⟩,⟨(R Z1736 u42 42),(R Z5563 u90 90),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2671 u20 20),(R Z6274 u108 108),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3585,Z6899,Z3585,Z3585⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4902,(R (R Z7692 u30 30) u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 (R u38 Z1927 38) 40),Z5764,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u113 Z2943 113),(R (R Z6520 u30 30) u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3847,Z7007,Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3860,(R (R Z7027 u108 108) u110 110),(R u1 Z9 1)⟩,⟨Z864,Z4915,(R (R Z7700 u30 30) u108 108),Z864⟩,⟨(R u38 Z1932 38),Z5776,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2955 113),(R Z6532 u30 30),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4186,(R Z7147 u108 108),(R u65 Z233 65)⟩,⟨Z1168,Z5051,Z1168,Z1168⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),(R Z5990 u68 68),(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u127 Z3163 127),(R Z6686 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4542 u96 96),(R Z7286 u108 108),(R Z484 u42 42)⟩,⟨Z1400,(R Z5348 u86 86),Z1400,Z1400⟩,⟨Z2477,Z6130,Z2477,Z2477⟩,⟨(R u127 Z3295 127),(R (R Z6788 u68 68) u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z702,Z4766,Z7568,Z702⟩,⟨Z1765,(R Z5576 u90 90),Z1765,Z1765⟩,⟨(R u49 Z2706 49),Z6287,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3596,Z6905,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3911 u86 86),(R Z7048 u108 108),(R u65 Z32 65)⟩,⟨(R Z941 u20 20),Z4962,(R Z7736 u108 108),(R Z941 u20 20)⟩,⟨Z2015,Z5827,Z2015,Z2015⟩,⟨(R u106 Z3003 106),Z6566,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4302 u86 86),Z7186,(R (R Z297 u86 86) u102 102)⟩,⟨Z1257,(R Z5107 u90 90),Z1257,Z1257⟩,⟨(R Z2240 u108 108),(R (R Z6018 u68 68) u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3214,Z6711,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z543 79),Z4579,(R Z7338 u108 108),(R u79 Z543 79)⟩,⟨(R Z1469 u30 30),(R Z5404 u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2530 113),Z6167,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3397,(R (R Z6826 u68 68) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4815 u90 90) u96 96),Z7596,(R u15 Z730 15)⟩,⟨Z1814,(R Z5607 u96 96),Z1814,Z1814⟩,⟨(R u38 Z2767 38),Z6402,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3651,Z6930,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4038,(R Z7077 u108 108),(R u65 Z69 65)⟩,⟨Z1046,Z4988,(R Z7771 u108 108),Z1046⟩,⟨(R u40 Z2039 40),Z5859,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u127 Z3063 127),Z6600,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4406 u90 90),(R Z7223 u110 110),(R u79 Z344 79)⟩,⟨Z1298,Z5166,Z1298,Z1298⟩,⟨Z2301,Z6051,Z2301,Z2301⟩,⟨(R u63 Z3241 63),(R Z6732 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z594,Z4692,Z7397,Z594⟩,⟨Z1536,Z5471,Z1536,Z1536⟩,⟨(R u49 Z2547 49),Z6204,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3489,(R Z6847 u68 68),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z752 79),(R Z4855 u96 96),(R Z7637 u30 30),(R u79 Z752 79)⟩,⟨Z1832,Z5703,Z1832,Z1832⟩,⟨(R u63 Z2815 63),(R Z6452 u30 30),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3730,(R Z6967 u110 110),Z3730,Z3730⟩⟩⟩,⟨⟨⟨Z159,Z4110,(R Z7114 u110 110),Z159⟩,⟨(R (R Z1098 u24 24) u30 30),Z5018,(R (R Z7845 u108 108) u110 110),(R (R Z1098 u24 24) u30 30)⟩,⟨(R Z2105 u42 42),Z5947,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6659 u110 110),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z440 65),Z4476,(R Z7246 u30 30),(R u65 Z440 65)⟩,⟨Z1369,(R (R Z5313 u86 86) u90 90),Z1369,Z1369⟩,⟨(R u38 Z2363 38),(R Z6086 u110 110),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3260 127),(R Z6754 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4735 u86 86),(R Z7442 u30 30),(R u79 Z646 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5538 u90 90) u96 96),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2632 113),Z6242,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3538,(R Z6883 u68 68),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z785 79),Z4891,(R Z7663 u110 110),(R u79 Z785 79)⟩,⟨Z1911,(R Z5740 u96 96),Z1911,Z1911⟩,⟨(R Z2881 u24 24),(R Z6494 u30 30),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3797,(R (R Z6988 u30 30) u110 110),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R (R Z7031 u110 110) u116 116),(R u65 Z20 65)⟩,⟨(R Z886 u20 20),(R (R Z4938 u86 86) u90 90),(R Z7710 u30 30),(R Z886 u20 20)⟩,⟨(R u40 (R u38 Z1936 38) 40),Z5780,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨Z2965,Z6538,Z2965,Z2965⟩⟩,⟨⟨Z244,(R (R Z4259 u86 86) u90 90),(R (R Z7164 u108 108) u116 116),Z244⟩,⟨(R u88 Z1218 88),Z5055,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2191,(R Z5995 u68 68),Z2191,Z2191⟩,⟨Z3175,(R (R Z6692 u110 110) u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u106 Z492 106),(R Z4552 u96 96),(R Z7290 u116 116),(R u106 Z492 106)⟩,⟨Z1407,(R (R Z5369 u86 86) u96 96),Z1407,Z1407⟩,⟨(R u49 Z2509 49),Z6139,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3317,(R Z6792 u68 68),Z3317,Z3317⟩⟩,⟨⟨Z709,(R (R Z4788 u86 86) u96 96),(R Z7574 u110 110),Z709⟩,⟨Z1789,(R Z5581 u90 90),Z1789,Z1789⟩,⟨(R u113 Z2731 113),Z6310,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3616,Z6909,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3990,Z7053,(R u1 Z37 1)⟩,⟨(R u84 Z952 84),(R Z4969 u90 90),(R Z7744 u110 110),(R u84 Z952 84)⟩,⟨(R Z2025 u104 104),Z5831,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3018,Z6578,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z308 15),Z4330,(R Z7191 u30 30),(R u15 Z308 15)⟩,⟨Z1274,(R Z5113 u90 90),Z1274,Z1274⟩,⟨Z2249,(R Z6026 u68 68),Z2249,Z2249⟩,⟨(R Z3224 u110 110),(R Z6716 u68 68),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z551 79),Z4584,(R (R Z7348 u30 30) u108 108),(R u79 Z551 79)⟩,⟨Z1479,(R Z5409 u86 86),Z1479,Z1479⟩,⟨(R u113 Z2534 113),Z6176,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3418,(R (R Z6830 u30 30) u68 68),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z737 15),(R Z4822 u90 90),(R (R Z7623 u108 108) u110 110),(R u15 Z737 15)⟩,⟨(R u40 Z1819 40),Z5630,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u38 Z2773 38),Z6414,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3697,(R Z6935 u30 30),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z88,Z4062,Z7081,Z88⟩,⟨Z1065,Z4999,(R Z7792 u110 110),Z1065⟩,⟨(R u40 (R u38 Z2043 38) 40),Z5864,(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨Z3085,(R Z6612 u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u40 Z360 40),(R Z4416 u90 90),(R Z7227 u30 30),(R u40 Z360 40)⟩,⟨Z1308,Z5178,Z1308,Z1308⟩,⟨(R Z2342 u110 110),Z6062,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3248 127),(R (R Z6737 u30 30) u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z614 u108 108),Z4702,Z7422,(R Z614 u108 108)⟩,⟨(R (R Z1550 u86 86) u96 96),Z5497,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2551 49),(R Z6215 u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3496,(R (R Z6858 u68 68) u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z757 79),Z4863,(R Z7641 u30 30),(R u79 Z757 79)⟩,⟨(R u40 Z1836 40),(R Z5712 u96 96),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u127 Z2837 127),Z6464,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3745,Z6972,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4134 u90 90),(R Z7118 u30 30),(R Z166 u20 20)⟩,⟨Z1141,Z5031,(R (R Z7849 u110 110) u116 116),Z1141⟩,⟨(R u106 Z2112 106),(R Z5958 u68 68),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3125 63),Z6667,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4502,(R Z7254 u116 116),(R u65 Z449 65)⟩,⟨Z1381,(R (R Z5327 u86 86) u90 90),Z1381,Z1381⟩,⟨Z2401,(R Z6092 u116 116),Z2401,Z2401⟩,⟨(R u63 Z3265 63),(R (R Z6761 u68 68) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4741,Z7451,(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5545 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),(R Z6250 u30 30),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3563,Z6888,Z3563,Z3563⟩⟩,⟨⟨(R u79 Z791 79),Z4895,(R Z7680 u108 108),(R u79 Z791 79)⟩,⟨(R Z1918 u102 102),(R Z5745 u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2912,(R Z6504 u30 30),Z2912,Z2912⟩,⟨Z3823,Z6992,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R Z7035 u116 116),(R u65 Z24 65)⟩,⟨(R u84 Z906 84),(R Z4946 u86 86),(R (R Z7725 u30 30) u108 108),(R u84 Z906 84)⟩,⟨(R u40 (R u38 Z1940 38) 40),Z5784,(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R Z2986 u42 42),(R Z6551 u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4267 u86 86),(R Z7169 u110 110),(R u38 Z262 38)⟩,⟨Z1236,(R Z5078 u86 86),Z1236,Z1236⟩,⟨Z2215,(R Z6000 u68 68),Z2215,Z2215⟩,⟨(R Z3199 u30 30),(R Z6699 u110 110),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u106 Z503 106),Z4568,Z7305,(R u106 Z503 106)⟩,⟨(R Z1418 u20 20),(R Z5376 u86 86),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u49 Z2516 49),(R Z6155 u110 110),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3324,(R (R Z6815 u68 68) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R Z719 u110 110),(R Z4796 u86 86),(R Z7578 u30 30),(R Z719 u110 110)⟩,⟨Z1799,(R Z5585 u90 90),Z1799,Z1799⟩,⟨(R u113 Z2739 113),(R Z6330 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3620,Z6915,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4008 u96 96),(R Z7063 u108 108),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4976 u90 90),(R (R Z7760 u108 108) u116 116),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u40 (R u38 Z2031 38) 40),Z5835,(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨(R u127 Z3045 127),(R Z6583 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4354,(R Z7198 u110 110),(R u15 Z320 15)⟩,⟨(R Z1285 u90 90),(R Z5144 u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2259,Z6031,Z2259,Z2259⟩,⟨(R Z3228 u110 110),(R Z6721 u68 68),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z562,Z4636,Z7360,Z562⟩,⟨Z1490,(R Z5415 u86 86),Z1490,Z1490⟩,⟨(R u113 Z2538 113),(R Z6190 u30 30),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3451,(R (R (R Z6836 u30 30) u68 68) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z744 79),(R Z4827 u96 96),(R (R Z7627 u110 110) u116 116),(R u79 Z744 79)⟩,⟨(R u40 Z1824 40),Z5647,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2800 u102 102),(R Z6432 u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3716,(R Z6942 u110 110),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4075,(R Z7102 u108 108),(R u1 Z92 1)⟩,⟨(R Z1072 u86 86),(R Z5008 u96 96),(R Z7810 u108 108),(R Z1072 u86 86)⟩,⟨(R u40 Z2047 40),Z5869,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z3093,(R Z6620 u116 116),Z3093,Z3093⟩⟩,⟨⟨(R u88 Z393 88),(R Z4426 u96 96),(R Z7234 u110 110),(R u88 Z393 88)⟩,⟨Z1341,Z5184,Z1341,Z1341⟩,⟨Z2347,Z6068,Z2347,Z2347⟩,⟨(R u127 Z3252 127),(R (R Z6745 u68 68) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z618,Z4714,(R Z7430 u110 110),Z618⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5510 u90 90) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2575 113),(R Z6220 u110 110),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3505,(R (R (R Z6875 u68 68) u108 108) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z761 15),Z4867,(R Z7647 u108 108),(R u15 Z761 15)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R Z5716 u96 96),(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨(R u127 Z2849 127),(R Z6478 u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3762,(R Z6979 u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4152,(R (R Z7125 u30 30) u116 116),(R u1 Z201 1)⟩,⟨(R Z1153 u24 24),Z5043,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2119 106),(R Z5968 u68 68),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u63 Z3137 63),(R (R Z6674 u108 108) u110 110),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z459,Z4512,(R Z7262 u116 116),Z459⟩,⟨Z1389,(R (R Z5332 u86 86) u90 90),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6098,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3269 63),(R (R Z6768 u30 30) u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z671,Z4748,(R (R Z7479 u108 108) u110 110),Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5549 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2668,Z6260,Z2668,Z2668⟩,⟨Z3574,(R Z6896 u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4899,(R Z7686 u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1923,(R Z5750 u96 96),Z1923,Z1923⟩,⟨(R u49 Z2932 49),(R (R Z6516 u30 30) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3837,(R Z6998 u116 116),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3880,Z7040,(R u65 Z28 65)⟩,⟨Z935,(R Z4950 u86 86),(R (R Z7729 u30 30) u110 110),Z935⟩,⟨(R u38 Z1944 38),Z5788,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2992,(R Z6558 u116 116),Z2992,Z2992⟩⟩,⟨⟨Z284,(R Z4290 u86 86),Z7173,Z284⟩,⟨Z1247,(R Z5085 u86 86),Z1247,Z1247⟩,⟨Z2235,(R (R Z6012 u68 68) u108 108),Z2235,Z2235⟩,⟨(R Z3203 u30 30),(R Z6704 u116 116),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z519 15),Z4575,Z7330,(R u15 Z519 15)⟩,⟨(R u84 Z1440 84),(R Z5381 u86 86),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2526 113),Z6162,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3352,(R Z6819 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R Z723 u110 110),Z4805,(R Z7586 u30 30),(R Z723 u110 110)⟩,⟨Z1809,(R Z5600 u96 96),Z1809,Z1809⟩,⟨Z2750,(R Z6338 u116 116),Z2750,Z2750⟩,⟨Z3639,Z6920,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4030,Z7067,(R u1 Z45 1)⟩,⟨Z1025,Z4981,(R Z7764 u110 110),Z1025⟩,⟨(R u40 Z2035 40),Z5855,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u127 Z3056 127),(R Z6590 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4384 u90 90),(R Z7216 u30 30),(R u79 Z335 79)⟩,⟨Z1291,Z5153,Z1291,Z1291⟩,⟨(R Z2263 u42 42),Z6036,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u63 Z3235 63),(R (R Z6728 u68 68) u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z581,Z4680,(R Z7390 u108 108),Z581⟩,⟨Z1495,(R Z5427 u90 90),Z1495,Z1495⟩,⟨(R u49 Z2543 49),Z6198,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3460,(R (R Z6843 u68 68) u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z748 79),Z4845,(R Z7631 u116 116),(R u79 Z748 79)⟩,⟨Z1828,Z5668,Z1828,Z1828⟩,⟨(R (R Z2804 u86 86) u102 102),Z6442,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3725,Z6959,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4098,(R Z7107 u30 30),(R u65 Z128 65)⟩,⟨Z1083,Z5013,(R Z7815 u116 116),Z1083⟩,⟨(R u40 Z2055 40),(R Z5911 u30 30),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z3110,Z6627,Z3110,Z3110⟩⟩,⟨⟨(R u1 Z415 1),Z4456,(R Z7238 u30 30),(R u1 Z415 1)⟩,⟨Z1363,Z5188,Z1363,Z1363⟩,⟨(R u38 Z2356 38),Z6080,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3256 127),(R Z6749 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4724,(R Z7434 u30 30),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5519 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2595 49),Z6228,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3527,(R (R Z6879 u68 68) u110 110),Z3527,Z3527⟩⟩,⟨⟨(R u15 Z765 15),Z4880,Z7651,(R u15 Z765 15)⟩,⟨(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R Z5729 u96 96),(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116)⟩,⟨Z2859,Z6486,Z2859,Z2859⟩,⟨Z3773,(R Z6983 u30 30),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4174,(R Z7134 u116 116),(R u65 Z225 65)⟩,⟨(R u88 Z1159 88),Z5047,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2172 106),(R Z5982 u68 68),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3152 127),(R (R Z6679 u108 108) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z476,(R Z4536 u96 96),(R Z7278 u108 108),Z476⟩,⟨Z1394,(R (R Z5337 u86 86) u90 90),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6106,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3274 63),(R (R Z6782 u30 30) u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4754 u90 90),(R Z7485 u110 110),(R Z694 u30 30)⟩,⟨(R u106 Z1752 106),(R Z5564 u90 90),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2672 u20 20),(R Z6276 u108 108),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3589,Z6900,Z3589,Z3589⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4903,(R (R Z7693 u30 30) u110 110),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u40 (R u38 Z1928 38) 40),Z5765,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u113 Z2946 113),(R (R Z6522 u30 30) u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3848,(R Z7011 u108 108),Z3848,Z3848⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35144 ok35144)
