import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s36626 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8658034801) (lf 101162049536008) (lf 90117)) (node (lf 127005875364007) (lf 119859854393396) (lf 828753596807315494) (lf 127005875364007)) (node (lf 8486466157489704943750) (lf 8855337967672552390696) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876163) (lf 1004392886252634124) (lf 1876163) (lf 1876163))) (node (node (lf 13624369291) (lf 3408183) (lf 765688908372852748) (lf 13624369291)) (node (lf 7315365933) (lf 1117010368419266646) (lf 97863514914866) (lf 7315365933)) (node (lf 8191291231262545068174) (lf 1080973869248479276) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846250187) (lf 1004423674189283364) (lf 16846250187) (lf 16846250187))) (node (node (lf 1237139) (lf 3178857) (lf 7305649324896429572116) (lf 1237139)) (node (lf 64325524332597) (lf 138546787024912) (lf 7748542346939895201862) (lf 64325524332597)) (node (lf 5973385237) (lf 963880277192015924) (lf 5973385237) (lf 5973385237)) (node (lf 16309182643) (lf 105015709335608) (lf 16309182643) (lf 16309182643))) (node (node (lf 8117414157133615890572) (lf 878294296783290396) (lf 7305676355290286866468) (lf 8117414157133615890572)) (node (lf 9224227823600260169882) (lf 900805692213428252) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725987057755) (lf 9150539933640156676168) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615731) (lf 134155384815704) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 1335435) (lf 3326217) (lf 990902974870536200) (lf 1335435)) (node (lf 3825541157) (lf 927843788759089210) (lf 8707691958588081111082) (lf 3825541157)) (node (lf 57729796874249) (lf 837765192095219756) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258149) (lf 105012756414476) (lf 7047258149) (lf 7047258149))) (node (node (lf 3154255887) (lf 3522881) (lf 828739303156154380) (lf 3154255887)) (node (lf 1071961176664227982) (lf 85766202163216) (lf 7674737348549831868472) (lf 1071961176664227982)) (node (lf 7583965257) (lf 1080983764853276716) (lf 7583965257) (lf 7583965257)) (node (lf 1135039063399416036) (lf 909832139229970470) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 12349341844) (lf 3178869) (lf 7748434233061047418900) (lf 12349341844)) (node (lf 93696104730989123407757334) (lf 138546787123216) (lf 9002956974950468698186) (lf 93696104730989123407757334)) (node (lf 48934106587207) (lf 1080963973643763766) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104664576213) (lf 1098983325056270396) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1564827) (lf 1008913529384468508) (lf 6936804524210208047140) (lf 1564827)) (node (lf 68723839311917) (lf 92362466754600) (lf 68723839311917) (lf 68723839311917)) (node (lf 68725718556701) (lf 8855446074954330406990) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727732084797) (lf 747674506507681800) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 11074117765) (lf 3522845) (lf 6051198665889813790732) (lf 11074117765)) (node (lf 12349415588) (lf 131954482479168) (lf 936842187961401386) (lf 12349415588)) (node (lf 981897982089117834) (lf 117653515960364) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986798663) (lf 1004406080929234964) (lf 7986798663) (lf 7986798663))) (node (node (lf 5570207763) (lf 3408207) (lf 8117459182130410602508) (lf 5570207763)) (node (lf 7583834157) (lf 95660598984720) (lf 101162049798200) (lf 7583834157)) (node (lf 131956429430990) (lf 900815587818078254) (lf 131956429430990) (lf 131956429430990)) (node (lf 16040911055) (lf 1004411579963850794) (lf 16040911055) (lf 16040911055))) (node (node (lf 14698111115) (lf 3506557) (lf 8117414150532183326740) (lf 14698111115)) (node (lf 66524279136309) (lf 1117024657037197328) (lf 1098993765584797778) (lf 66524279136309)) (node (lf 66526426882133) (lf 8043735281518988918842) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986667575) (lf 1004418179181199434) (lf 7986667575) (lf 7986667575))) (node (node (lf 303139) (lf 13086654508) (lf 7453376408669798318116) (lf 303139)) (node (lf 516155) (lf 7379481348182792060968) (lf 516155) (lf 516155)) (node (lf 1135028616763703452) (lf 12818571352) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139105067180221) (lf 747687700647411720) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 40133315338247) (lf 3326247) (lf 7748371178268217606156) (lf 40133315338247)) (node (lf 1053944578863022218) (lf 1008919579315667022) (lf 7674692309255023198258) (lf 1053944578863022218)) (node (lf 892941) (lf 1080966172666970156) (lf 892941) (lf 892941)) (node (lf 108807751456828358694338600) (lf 1004396186398179364) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 29139004465157) (lf 3391835) (lf 8707809035685718540300) (lf 29139004465157)) (node (lf 1089973376620322978) (lf 837765192095219728) (lf 936852083566051388) (lf 1089973376620322978)) (node (lf 8929188018558074372242) (lf 9150666020136072118318) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175186128) (lf 105015306551346) (lf 16175186128) (lf 16175186128))) (node (node (lf 121506572230797) (lf 107214597963792) (lf 990873288056700948) (lf 121506572230797)) (node (lf 32439015923739) (lf 1008892084880769052) (lf 32439015923739) (lf 32439015923739)) (node (lf 104575551798932480008470554) (lf 1135023662652096576) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 66528306077753) (lf 115461539430482) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 92370051022980) (lf 138551552344108) (lf 8117513238520078680100) (lf 92370051022980)) (node (lf 56630151028807) (lf 7379535391378320605224) (lf 56630151028807) (lf 56630151028807)) (node (lf 106390194929471083827036192) (lf 111063492804616) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 115457138689183988937637950) (lf 846770192460890120) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 155655) (lf 8657838145) (lf 909830483788398600) (lf 155655)) (node (lf 8486322021408760414342) (lf 900827140072210486) (lf 8707709970787567370278) (lf 8486322021408760414342)) (node (lf 7047028807) (lf 8265096200508301541416) (lf 7047028807) (lf 7047028807)) (node (lf 1892547) (lf 1004396184787566604) (lf 1892547) (lf 1892547))) (node (node (lf 1946263563) (lf 3522871) (lf 6789203536828359393292) (lf 1946263563)) (node (lf 59926403915789) (lf 1080983770423492698) (lf 1098976173398753330) (lf 59926403915789)) (node (lf 1712209) (lf 1008919572671741996) (lf 1712209) (lf 1712209)) (node (lf 1941613) (lf 1062972118612672548) (lf 1941613) (lf 1941613))) (node (node (lf 12282159251) (lf 3309929) (lf 8117306064141126238228) (lf 12282159251)) (node (lf 33538661720085) (lf 1080963973643681808) (lf 9002920943954426413126) (lf 33538661720085)) (node (lf 64327672045589) (lf 1135020364117164084) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306159669) (lf 1004411581171810364) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 221207) (lf 107212853116956) (lf 8707628904894762926116) (lf 221207)) (node (lf 35738222026781) (lf 1134992876326354972) (lf 35738222026781) (lf 35738222026781)) (node (lf 51133398294557) (lf 8855401035659521736776) (lf 51133398294557) (lf 51133398294557)) (node (lf 8255135803) (lf 1062972122370768988) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 7158066364012550996100) (lf 3490065) (lf 114356189265928) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 1008913531397734458) (lf 7748479281151949111338) (lf 57728185999397)) (node (lf 13960290502) (lf 954858784151683116) (lf 13960290502) (lf 13960290502)) (node (lf 7852564517) (lf 105012756545548) (lf 7852564517) (lf 7852564517))) (node (node (lf 13892706443) (lf 3260741) (lf 9002839847275296391180) (lf 13892706443)) (node (lf 3154485265) (lf 1116978477548142608) (lf 7748542339243313807416) (lf 3154485265)) (node (lf 7583965201) (lf 1135030259721961516) (lf 7583965201) (lf 7583965201)) (node (lf 138554573168868) (lf 105014501244966) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 3959660571) (lf 3375481) (lf 8707664924895688933396) (lf 3959660571)) (node (lf 101717107859607) (lf 1008916274136809488) (lf 8707854105766852788298) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 9150485880549023481910) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461525) (lf 1004417079401119814) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1826967) (lf 92369915838504) (lf 828752498369429540) (lf 1826967)) (node (lf 68723570810909) (lf 900812289283031080) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890977949) (lf 9150548947436481200212) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727329235005) (lf 891789696731021320) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 2617319431) (lf 3490079) (lf 7305577262904345001996) (lf 2617319431)) (node (lf 58827831894059) (lf 954873085252239432) (lf 8707854088174666743850) (lf 58827831894059)) (node (lf 663627) (lf 136347495333932) (lf 663627) (lf 663627)) (node (lf 16577781959) (lf 105013293285396) (lf 16577781959) (lf 16577781959))) (node (node (lf 10134659219) (lf 3539279) (lf 7674755338759085572108) (lf 10134659219)) (node (lf 7583637521) (lf 4295327760) (lf 1062950674377801784) (lf 7583637521)) (node (lf 50033618231379) (lf 981880382318706734) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974385) (lf 1004423674591936554) (lf 1974385) (lf 1974385))) (node (node (lf 51129237020685) (lf 3408255) (lf 7453376399873705295892) (lf 51129237020685)) (node (lf 35737953542185) (lf 7379454319987958022172) (lf 129749620686936) (lf 35737953542185)) (node (lf 53332287332425) (lf 963880277192015936) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712130743) (lf 1004423676739420234) (lf 16712130743) (lf 16712130743))) (node (node (lf 1351843) (lf 13086752812) (lf 9002902910864219226148) (lf 1351843)) (node (lf 1564855) (lf 837761893560385576) (lf 1564855) (lf 1564855)) (node (lf 778331) (lf 105014366601224) (lf 778331) (lf 778331)) (node (lf 139104664395965) (lf 846766893925957640) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 9740205152082650513412) (lf 3326251) (lf 8707601870102859120652) (lf 9740205152082650513412)) (node (lf 3020251149) (lf 1135020368882270286) (lf 8707709977384637136946) (lf 3020251149)) (node (lf 100949364644900102929465414) (lf 116553870213164) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315742795) (lf 860290893927120932) (lf 7315742795) (lf 7315742795))) (node (node (lf 10182981059645083369476) (lf 3318163) (lf 1062926485121859596) (lf 10182981059645083369476)) (node (lf 33538930286643) (lf 954858784151683088) (lf 945859282820808764) (lf 33538930286643)) (node (lf 5973385299) (lf 954863182198259764) (lf 5973385299) (lf 5973385299)) (node (lf 7852679219) (lf 105015306682418) (lf 7852679219) (lf 7852679219))) (node (node (lf 103914654638221) (lf 113260637044752) (lf 9003001981259928535060) (lf 103914654638221)) (node (lf 94905178124558541550665754) (lf 783712100559470620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139091) (lf 1135024762163740736) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643749955258445950943288) (lf 122609640210514) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1368103) (lf 107214061174830) (lf 90166933520420) (lf 1368103)) (node (lf 12027736546106405347334) (lf 900812289283194920) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 123709957996704) (lf 14965997576) (lf 123709957996704) (lf 123709957996704)) (node (lf 2056383) (lf 1062942977795899400) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1062952873400696840) (lf 1204357)) (node (lf 31338833174565) (lf 963877534855512118) (lf 8707800042780114944038) (lf 31338833174565)) (node (lf 57729259986953) (lf 9150548923247225389096) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925283) (lf 1004406080392364044) (lf 1925283) (lf 1925283))) (node (node (lf 80999653353768227677749252) (lf 3506491) (lf 7748434228663000907788) (lf 80999653353768227677749252)) (node (lf 91277957943849737030778894) (lf 1080987068958376032) (lf 7674692312553558081592) (lf 91277957943849737030778894)) (node (lf 5436465169) (lf 1008922871206674476) (lf 5436465169) (lf 5436465169)) (node (lf 8389533805) (lf 1004396186532397094) (lf 8389533805) (lf 8389533805))) (node (node (lf 14429905047) (lf 3342701) (lf 6936723450620822208532) (lf 14429905047)) (node (lf 93089501971846011145191444) (lf 109955995140112) (lf 1062958370959065158) (lf 93089501971846011145191444)) (node (lf 134704470319253) (lf 1135023662652096564) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867061) (lf 105015977639996) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 86441664369572614215221262) (lf 900827138327379996) (lf 7305712384087305895972) (lf 86441664369572614215221262)) (node (lf 68723570860085) (lf 9150485866255372320796) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510321749) (lf 8855419050058031251528) (lf 6510321749) (lf 6510321749)) (node (lf 16980598971) (lf 129755190755432) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 2483101701) (lf 3277077) (lf 6980042760) (lf 2483101701)) (node (lf 7046766601) (lf 109964249595968) (lf 8707709972986590625834) (lf 7046766601)) (node (lf 1704137) (lf 1080959575597105196) (lf 1704137) (lf 1704137)) (node (lf 16443547813) (lf 1098983321835044876) (lf 16443547813) (lf 16443547813))) (node (node (lf 927837190347636870) (lf 3211591) (lf 7748479264659274694668) (lf 927837190347636870)) (node (lf 7583686697) (lf 92362466721808) (lf 7748569360841078079544) (lf 7583686697)) (node (lf 62128917192721) (lf 837765192095268910) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449960527) (lf 105014501376038) (lf 7449960527) (lf 7449960527))) (node (node (lf 6107389979) (lf 3506553) (lf 828743701202665492) (lf 6107389979)) (node (lf 7010591510958326464662) (lf 1080977167783411728) (lf 114356189331536) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 954865381221597242) (lf 135804116066455) (lf 135804116066455)) (node (lf 1117027414004498644) (lf 122608834773062) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 4362346525) (lf 954870334661230632) (lf 7453331372673524531236) (lf 4362346525)) (node (lf 12685099164) (lf 981877083783659560) (lf 12685099164) (lf 12685099164)) (node (lf 139103322218709) (lf 9298167936022699835476) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852675792889672658288700) (lf 76972793364488) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4765048839) (lf 3227941) (lf 8707529812508821061644) (lf 4765048839)) (node (lf 90068884532266470469812234) (lf 1080973874818842696) (lf 6936804531906789441586) (lf 90068884532266470469812234)) (node (lf 614413) (lf 954863182198259756) (lf 614413) (lf 614413)) (node (lf 66528037642343) (lf 122605479460884) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12013723795) (lf 3408215) (lf 909804097522712588) (lf 12013723795)) (node (lf 1466419) (lf 117653515894800) (lf 7748524327043827548220) (lf 1466419)) (node (lf 12470512453668838203410) (lf 1135002771931004974) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 8657969261) (lf 1099000916034355242) (lf 8657969261) (lf 8657969261))) (node (node (lf 85837127663781805736280084) (lf 3539327) (lf 8707773011286746021908) (lf 85837127663781805736280084)) (node (lf 12416639145) (lf 819740897712635932) (lf 1099008059235991656) (lf 12416639145)) (node (lf 12691792317210438565960) (lf 1135017065582231616) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16577781943) (lf 1062972121162809418) (lf 16577781943) (lf 16577781943))) (node (node (lf 1351717) (lf 119857706909740) (lf 909817291662245924) (lf 1351717)) (node (lf 1630403) (lf 954855485616848936) (lf 1630403) (lf 1630403)) (node (lf 1827035) (lf 105014769303560) (lf 1827035) (lf 1827035)) (node (lf 1139548161054572732) (lf 990882084149297160) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 5033517067) (lf 3162419) (lf 747674510937079820) (lf 5033517067)) (node (lf 59926403964965) (lf 1080980471888609364) (lf 891810589734125618) (lf 59926403964965)) (node (lf 114912858300615) (lf 131948912050220) (lf 114912858300615) (lf 114912858300615)) (node (lf 8255266859) (lf 909832139095752740) (lf 8255266859) (lf 8255266859))) (node (node (lf 14295408787) (lf 3473761) (lf 9003001976861882023948) (lf 14295408787)) (node (lf 33538661834789) (lf 1080959575597105168) (lf 103361073053756) (lf 33538661834789)) (node (lf 64327672045651) (lf 1135009369000722484) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577896691) (lf 1098983324385181746) (lf 16577896691) (lf 16577896691))) (node (node (lf 121506572181645) (lf 117660831105040) (lf 6789149506826970382372) (lf 121506572181645)) (node (lf 103916399583387) (lf 900805692213329948) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029675210) (lf 1135039055815114816) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 113643749955257345633878072) (lf 1099000918718709842) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 88859811084653856798556166) (lf 1080971124630487086) (lf 9003001990056021557284) (lf 88859811084653856798556166)) (node (lf 113812943986823) (lf 1080956277062369320) (lf 113812943986823) (lf 113812943986823)) (node (lf 876647) (lf 14966128648) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 97862440861704) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 1204359) (lf 3457287) (lf 108857557303304) (lf 1204359)) (node (lf 2751782921) (lf 1116999922186387510) (lf 6936777505910978658346) (lf 2751782921)) (node (lf 7047159881) (lf 9150666016837537234984) (lf 7047159881) (lf 7047159881)) (node (lf 1876069) (lf 909832137485139980) (lf 1876069) (lf 1876069))) (node (node (lf 10470137994) (lf 3375425) (lf 6936804511016068513804) (lf 10470137994)) (node (lf 131403384938639) (lf 1135043458626453624) (lf 846777891995222072) (lf 131403384938639)) (node (lf 62128917192783) (lf 1008923970718318636) (lf 62128917192783) (lf 62128917192783)) (node (lf 110016824881924623630630956) (lf 1004403883113906214) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10738647188) (lf 3457393) (lf 8707628896098669903892) (lf 10738647188)) (node (lf 1499191) (lf 119852807749648) (lf 936859780147445834) (lf 1499191)) (node (lf 134154714497172) (lf 1135039055815114804) (lf 134154714497172) (lf 134154714497172)) (node (lf 112434528969722038816768052) (lf 105015977771068) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1564833) (lf 954870333855924252) (lf 8117369123332002562084) (lf 1564833)) (node (lf 35738221977645) (lf 9298113862040845713436) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510321693) (lf 9298167929425630068808) (lf 6510321693) (lf 6510321693)) (node (lf 16846250171) (lf 134155384815720) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2483200005) (lf 3391773) (lf 1098999263142838280) (lf 2483200005)) (node (lf 101166412513444) (lf 119859854393408) (lf 7748542331546732412970) (lf 101166412513444)) (node (lf 7181393995) (lf 102258474123308) (lf 7181393995) (lf 7181393995)) (node (lf 7986815079) (lf 860278798225293332) (lf 7986815079) (lf 7986815079))) (node (node (lf 5435957257) (lf 3375437) (lf 9002857861673805905932) (lf 5435957257)) (node (lf 4362444841) (lf 1008898681950502928) (lf 9002947957855609290808) (lf 4362444841)) (node (lf 132506252353737) (lf 1135002771930906670) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194319) (lf 1099000915765919782) (lf 16175194319) (lf 16175194319))) (node (node (lf 14698127515) (lf 3375485) (lf 7453331363877431509012) (lf 14698127515)) (node (lf 9076653868811560468630) (lf 1080981565829988368) (lf 990907372917162066) (lf 9076653868811560468630)) (node (lf 1108007568553853078) (lf 1080966172667019322) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121147507) (lf 1062972120894373958) (lf 8121147507) (lf 8121147507))) (node (node (lf 6510092321) (lf 1135014319756378152) (lf 8117414159328276348964) (lf 6510092321)) (node (lf 138551150198940) (lf 1134999473395957800) (lf 138551150198940) (lf 138551150198940)) (node (lf 1135030266232520916) (lf 9298240000213807661152) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139105067245805) (lf 846758097832804360) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 11208417415) (lf 3162407) (lf 6936714439023520940044) (lf 11208417415)) (node (lf 129205167022219) (lf 954876383787122766) (lf 828760193877082162) (lf 129205167022219)) (node (lf 893009) (lf 900822184887795756) (lf 893009) (lf 893009)) (node (lf 66527500509225) (lf 1099000914557960212) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14161436819) (lf 3178841) (lf 936825695286984716) (lf 14161436819)) (node (lf 92487031319405306755432466) (lf 136347495268368) (lf 909830484728037436) (lf 92487031319405306755432466)) (node (lf 133605361361107) (lf 8855392014166615818286) (lf 133605361361107) (lf 133605361361107)) (node (lf 132507192107217) (lf 891817741525762098) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 86322065875085) (lf 13086588944) (lf 945837291514511380) (lf 86322065875085)) (node (lf 136351858475176) (lf 927827290380140572) (lf 136351858475176) (lf 136351858475176)) (node (lf 67626206978123) (lf 963886874261880896) (lf 67626206978123) (lf 67626206978123)) (node (lf 66528440393785) (lf 114362027802704) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 88255274378863047984037892) (lf 131948911886371) (lf 936838889426518052) (lf 88255274378863047984037892)) (node (lf 827477) (lf 819747495453573160) (lf 827477) (lf 827477)) (node (lf 106390194929471084095537232) (lf 105015977410568) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1056887) (lf 801731996492808200) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13624254603) (lf 3375413) (lf 6936741460621285212172) (lf 13624254603)) (node (lf 4094009381) (lf 1008923977362178134) (lf 9002920932959310135346) (lf 4094009381)) (node (lf 114912858267791) (lf 954873077803057196) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906726091) (lf 1004418176631062564) (lf 15906726091) (lf 15906726091))) (node (node (lf 954848892909928580) (lf 3162467) (lf 6272631656766815633428) (lf 954848892909928580)) (node (lf 64324987412517) (lf 4295393296) (lf 9003002003250161090620) (lf 64324987412517)) (node (lf 6241853525) (lf 131948912050228) (lf 6241853525) (lf 6241853525)) (node (lf 16577880275) (lf 1004417078461595704) (lf 16577880275) (lf 16577880275))) (node (node (lf 8117288054694580748428) (lf 131952334995472) (lf 747687705076613156) (lf 8117288054694580748428)) (node (lf 7010609527555859234970) (lf 837755296893321244) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956382669815962) (lf 8855365006862502707272) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905708437688) (lf 14966128728) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 127005338443943) (lf 109964249595956) (lf 6936741474914936373286) (lf 127005338443943)) (node (lf 8486466157489772093634) (lf 7822320299542938452008) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13060808272824844976162) (lf 134155384815624) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 8658067577) (lf 1098976173398310920) (lf 8658067577) (lf 8658067577)))))) (node (node (node (node (node (lf 155653) (lf 8658034785) (lf 1062950674377408520) (lf 155653)) (node (lf 6715398561535624495238) (lf 123158389325876) (lf 8707691956389057855526) (lf 6715398561535624495238)) (node (lf 1646665) (lf 9150485872852442087464) (lf 1646665) (lf 1646665)) (node (lf 1876131) (lf 860278797688422412) (lf 1876131) (lf 1876131))) (node (node (lf 13624500363) (lf 3424567) (lf 765688909446594572) (lf 13624500363)) (node (lf 7315234829) (lf 1135024766928781398) (lf 1098976173398622258) (lf 7315234829)) (node (lf 8781650092566125297806) (lf 1117002666804314156) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846250155) (lf 105014367158308) (lf 16846250155) (lf 16846250155))) (node (node (lf 1237127) (lf 3211625) (lf 7674584206371291693076) (lf 1237127)) (node (lf 31339638464533) (lf 100059853537296) (lf 909835982286176326) (lf 31339638464533)) (node (lf 64327403610133) (lf 1008916274136809524) (lf 64327403610133) (lf 64327403610133)) (node (lf 9224480056519836713138) (lf 1062972119954849848) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 270363) (lf 89620667007004) (lf 7674611236765148987428) (lf 270363)) (node (lf 1548349) (lf 954848888547180572) (lf 1548349) (lf 1548349)) (node (lf 53332555816989) (lf 9298113886230101524552) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615723) (lf 120959097700444) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1597579) (lf 3293453) (lf 111057654333448) (lf 1597579)) (node (lf 2751766537) (lf 954870335869190202) (lf 7305757423382114566186) (lf 2751766537)) (node (lf 57730333745161) (lf 95661806960684) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852630117) (lf 122604942458892) (lf 7852630117) (lf 7852630117))) (node (node (lf 5301739535) (lf 3547567) (lf 8117396131735627300876) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 900805692213133328) (lf 891813887195267128) (lf 8781505959233624260750)) (node (lf 5436416017) (lf 1135026961187029036) (lf 5436416017) (lf 5436416017)) (node (lf 131957302051044) (lf 1004413778718703654) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1269787) (lf 3277173) (lf 801722103438393364) (lf 1269787)) (node (lf 101717107957927) (lf 927851479636181008) (lf 111057654448202) (lf 101717107957927)) (node (lf 48934106587159) (lf 1116992771199598646) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104933028069) (lf 1099000917242314812) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1826971) (lf 1080971123422527516) (lf 7305739405685070168100) (lf 1826971)) (node (lf 68723839311901) (lf 819747494782402600) (lf 68723839311901) (lf 68723839311901)) (node (lf 8389369885) (lf 9150666037728258162766) (lf 8389369885) (lf 8389369885)) (node (lf 70926889558077) (lf 765688905285599240) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 11074183301) (lf 3359007) (lf 6272559594774731063308) (lf 11074183301)) (node (lf 1400875) (lf 136352529055808) (lf 8707800044979138199594) (lf 1400875)) (node (lf 1053955576127045770) (lf 119852807651372) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 6912794663) (lf 1004411578487455764) (lf 6912794663) (lf 6912794663))) (node (node (lf 5570224147) (lf 3440975) (lf 891789699013197836) (lf 5570224147)) (node (lf 7583670289) (lf 3490021392) (lf 1062950674377670712) (lf 7583670289)) (node (lf 1080987069898670280) (lf 927837185984954414) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16040911023) (lf 1004413778987139114) (lf 16040911023) (lf 16040911023))) (node (node (lf 14698373275) (lf 3539325) (lf 846758100785922068) (lf 14698373275)) (node (lf 35737953558569) (lf 1135039055815114768) (lf 9003074072938827055186) (lf 35737953558569)) (node (lf 53332287348809) (lf 9298140900131284402234) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130803) (lf 111063492919370) (lf 16712130803) (lf 16712130803))) (node (node (lf 319523) (lf 107214866432044) (lf 891802892078989348) (lf 319523)) (node (lf 516151) (lf 8855220874082240544808) (lf 516151) (lf 516151)) (node (lf 1135030266232471708) (lf 105012755791880) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139105067049149) (lf 765702099425329160) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 40134926016521) (lf 3162411) (lf 738667310608580620) (lf 40134926016521)) (node (lf 8633913991695749628042) (lf 1080977171206242382) (lf 846774592386596914) (lf 8633913991695749628042)) (node (lf 12249124504285802479628) (lf 1135009369000722476) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 108807751488355205487591464) (lf 860285396368900132) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 46732801187861) (lf 3473755) (lf 9002956940865608237068) (lf 46732801187861)) (node (lf 1089971177395601554) (lf 95661806960656) (lf 8707800054874742849596) (lf 1089971177395601554)) (node (lf 8929206032956583854226) (lf 9298239972726016966702) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16175169744) (lf 122607492595762) (lf 16175169744) (lf 16175169744))) (node (node (lf 88521223348365) (lf 10939269136) (lf 1062930883168370708) (lf 88521223348365)) (node (lf 67623924949035) (lf 1080949679992438812) (lf 67623924949035) (lf 67623924949035)) (node (lf 104576584825608357357961242) (lf 981902372551442496) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528305946681) (lf 122609640079442) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 125355601207458) (lf 107214061076526) (lf 8707809048879858073636) (lf 125355601207458)) (node (lf 56630687948871) (lf 7822257249148155150376) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709890896033) (lf 115461539381256) (lf 123709890896033) (lf 123709890896033)) (node (lf 2056439) (lf 891806189405683720) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 9518673074317735018500) (lf 3162371) (lf 936852081955274760) (lf 9518673074317735018500)) (node (lf 8486322024707295297670) (lf 927841589735833654) (lf 7748542329347709157414) (lf 8486322024707295297670)) (node (lf 4899528713) (lf 8855392010868080934952) (lf 4899528713) (lf 4899528713)) (node (lf 1892515) (lf 1004400582834143244) (lf 1892515) (lf 1892515))) (node (node (lf 1946296333) (lf 3359035) (lf 6936777489418304241676) (lf 1946296333)) (node (lf 59927477723149) (lf 1117012567442522202) (lf 9003074055346641010738) (lf 59927477723149)) (node (lf 5436465225) (lf 1080977167783411756) (lf 5436465225) (lf 5436465225)) (node (lf 7584194667) (lf 1098983323445657636) (lf 7584194667) (lf 7584194667))) (node (node (lf 14429642899) (lf 3342697) (lf 738671709728833556) (lf 14429642899)) (node (lf 64325524299813) (lf 1116992771199516688) (lf 936857581124190278) (lf 64325524299813)) (node (lf 7852433429) (lf 963886874261880884) (lf 7852433429) (lf 7852433429)) (node (lf 68727329415253) (lf 1004413780195098684) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 221199) (lf 878301993364799516) (lf 9002776810074652622884) (lf 221199)) (node (lf 68723839311931) (lf 7822320292945868685340) (lf 68723839311931) (lf 68723839311931)) (node (lf 8389369947) (lf 9150548940839411433544) (lf 8389369947) (lf 8389369947)) (node (lf 16980599027) (lf 1098999268176199772) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1089541) (lf 3522833) (lf 1062963868517138440) (lf 1089541)) (node (lf 57727112224777) (lf 1080966176089964602) (lf 846770194340085802) (lf 57727112224777)) (node (lf 13960290502) (lf 963865983540641836) (lf 13960290502) (lf 13960290502)) (node (lf 827429) (lf 122604942589964) (lf 827429) (lf 827429))) (node (node (lf 11745222791) (lf 3293509) (lf 7305757406889440149516) (lf 11745222791)) (node (lf 7583686701) (lf 1134992876326060048) (lf 909828285704781880) (lf 7583686701)) (node (lf 62128917192777) (lf 1117024657037197356) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 122606687289382) (lf 1957999) (lf 1957999))) (node (node (lf 6107144219) (lf 3408249) (lf 9002812830075578630164) (lf 6107144219)) (node (lf 135802102669479) (lf 1080973869248479248) (lf 1062960569982451786) (lf 135802102669479)) (node (lf 103367511432038939215052822) (lf 9150539923744552026166) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9298276040563618513108) (lf 945864786217418822) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1826959) (lf 878301994170105896) (lf 8707691955289546227748) (lf 1826959)) (node (lf 68723570745373) (lf 927833887449907240) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103053766869) (lf 8265123246295321624660) (lf 139103053766869) (lf 139103053766869)) (node (lf 68726792364093) (lf 909804095508938760) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 4764803079) (lf 3522847) (lf 7453151215494289850380) (lf 4764803079)) (node (lf 90067113590792198824411146) (lf 963880284506996808) (lf 9003001993354556440618) (lf 90067113590792198824411146)) (node (lf 5436432397) (lf 138546787024940) (lf 5436432397) (lf 5436432397)) (node (lf 16577781927) (lf 122605479329812) (lf 16577781927) (lf 16577781927))) (node (node (lf 10403094675) (lf 3162451) (lf 7748542315054057996300) (lf 10403094675)) (node (lf 7583834129) (lf 109955994976272) (lf 1098979471933636664) (lf 7583834129)) (node (lf 63228026216531) (lf 1008901980485582894) (lf 63228026216531) (lf 63228026216531)) (node (lf 62129856946281) (lf 105014769811498) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 51131384569877) (lf 3441023) (lf 9002902902068126203924) (lf 51131384569877)) (node (lf 66524816023605) (lf 8264898035527627112476) (lf 134148204068952) (lf 66524816023605)) (node (lf 66526963769429) (lf 981894675969933376) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577880279) (lf 111063493050442) (lf 16577880279) (lf 16577880279))) (node (node (lf 1368227) (lf 109962102112300) (lf 7748542328248197529636) (lf 1368227)) (node (lf 1564847) (lf 92363272126504) (lf 1564847) (lf 1564847)) (node (lf 778327) (lf 122606552645640) (lf 778327) (lf 778327)) (node (lf 139104127525053) (lf 891802890870751240) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 9740205152083120300036) (lf 3359023) (lf 9002749775282748817420) (lf 9740205152083120300036)) (node (lf 7315234859) (lf 963886881576763476) (lf 9002857882564526833714) (lf 7315234859)) (node (lf 100948774286038799349235726) (lf 117653516058668) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315742763) (lf 1004406082002976804) (lf 7315742763) (lf 7315742763))) (node (node (lf 83418980840616371454885892) (lf 3375457) (lf 1098955282677694476) (lf 83418980840616371454885892)) (node (lf 31339638579237) (lf 963865983540641808) (lf 8707809062073997606972) (lf 31339638579237)) (node (lf 64327403610195) (lf 102258876825652) (lf 64327403610195) (lf 64327403610195)) (node (lf 8255332403) (lf 122607492726834) (lf 8255332403) (lf 8255332403))) (node (node (lf 121506840682637) (lf 113262784528400) (lf 1062930883168501780) (lf 121506840682637)) (node (lf 94905178124558541550600218) (lf 783712101364776988) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003542139083) (lf 1080983764853276736) (lf 138003542139083) (lf 138003542139083)) (node (lf 113643749955258445950812216) (lf 1062964973599031378) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 30239724216359) (lf 900827139535339566) (lf 1062939679261392932) (lf 30239724216359)) (node (lf 12027736550504451858438) (lf 927833887450071080) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 843877) (lf 120959097602056) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 846774590507466760) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 1098981670956531720) (lf 1335429)) (node (lf 22542605918217) (lf 981891933365026870) (lf 8707854085975643488294) (lf 22542605918217)) (node (lf 5973352521) (lf 9150566937645734903848) (lf 5973352521) (lf 5973352521)) (node (lf 1990851) (lf 891789696731439116) (lf 1990851) (lf 1990851))) (node (node (lf 85771370446980) (lf 3522875) (lf 8117369110137863028748) (lf 85771370446980)) (node (lf 96218744414351) (lf 1117015865977405536) (lf 7748479288848530505784) (lf 96218744414351)) (node (lf 53331750412361) (lf 1080980466318344236) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727060930605) (lf 860285396503117862) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12416376981) (lf 3285391) (lf 8707610881700160389140) (lf 12416376981)) (node (lf 93091568025198314593337380) (lf 113254932676624) (lf 1098987168514900038) (lf 93091568025198314593337380)) (node (lf 134705007206549) (lf 981902372551442484) (lf 134705007206549) (lf 134705007206549)) (node (lf 66528305913909) (lf 122608163684412) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1319067) (lf 927831143905607708) (lf 7674647265562168016932) (lf 1319067)) (node (lf 33539064438813) (lf 9298059818845317169180) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725987057749) (lf 9150566955237920948296) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846315739) (lf 129749620686943) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 73733) (lf 3293461) (lf 129749620555784) (lf 73733)) (node (lf 57728185999369) (lf 113262784528448) (lf 9002857878166480322602) (lf 57728185999369)) (node (lf 1663051) (lf 1116988373152940076) (lf 1663051) (lf 1663051)) (node (lf 134156258156708) (lf 1099000914021089292) (lf 134156258156708) (lf 134156258156708))) (node (node (lf 1140957193) (lf 3293511) (lf 846753701665669132) (lf 1140957193)) (node (lf 4362461201) (lf 92363272028176) (lf 936849883469054008) (lf 4362461201)) (node (lf 123709085573321) (lf 95661807009838) (lf 123709085573321) (lf 123709085573321)) (node (lf 7449731119) (lf 1062954526560845862) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537361555) (lf 3539321) (lf 8707691946493453205524) (lf 10537361555)) (node (lf 9076653869361651925158) (lf 1080980466318344208) (lf 8707854109065387671632) (lf 9076653869361651925158)) (node (lf 1108007568553951430) (lf 963872580610555962) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1135041812513980628) (lf 1004423676470984774) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 6509830173) (lf 963877533915988008) (lf 7674692301558441803812) (lf 6509830173)) (node (lf 16912982202) (lf 1008898681950535720) (lf 16912982202) (lf 16912982202)) (node (lf 123709890928797) (lf 8265123247394833252438) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792889672121417788) (lf 1062926485121237000) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 79187223900077411688054791) (lf 3260709) (lf 9002677717688710758412) (lf 79187223900077411688054791)) (node (lf 102816082649227) (lf 1117002671837872200) (lf 7305739413381651562546) (lf 102816082649227)) (node (lf 7315628107) (lf 1080963973643681836) (lf 7315628107) (lf 7315628107)) (node (lf 66528037642341) (lf 1062954525352886292) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14161207443) (lf 3424599) (lf 8707773006888699510796) (lf 14161207443)) (node (lf 32439284441139) (lf 119852807585808) (lf 891816086218522684) (lf 32439284441139)) (node (lf 120410953392339) (lf 7896107279136445759534) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584194641) (lf 860288695843356722) (lf 7584194641) (lf 7584194641))) (node (node (lf 85837127663781805736280076) (lf 13086752803) (lf 9002920916466635718676) (lf 85837127663781805736280076)) (node (lf 136901614297257) (lf 837755296490553372) (lf 136901614297257) (lf 136901614297257)) (node (lf 12691900403601495457864) (lf 954876376337989696) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16577650871) (lf 1098989372571549770) (lf 16577650871) (lf 16577650871))) (node (node (lf 29140078370853) (lf 119859854393388) (lf 8707773020082839044132) (lf 29140078370853)) (node (lf 1663171) (lf 981877083783725096) (lf 1663171) (lf 1663171)) (node (lf 1827031) (lf 122606955347976) (lf 1827031) (lf 1827031)) (node (lf 1139548160517701820) (lf 90166933094408) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 9597722763) (lf 3195187) (lf 8707610877302113878028) (lf 9597722763)) (node (lf 33538124898317) (lf 1117009268907638868) (lf 9002902918560800620594) (lf 33538124898317)) (node (lf 131405666967755) (lf 136347495432236) (lf 131405666967755) (lf 131405666967755)) (node (lf 7181262891) (lf 1004413778584485924) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537312389) (lf 3490145) (lf 1062926485121990668) (lf 10537312389)) (node (lf 33538661834773) (lf 1116988373152940048) (lf 1062952873400926268) (lf 33538661834773)) (node (lf 7852433491) (lf 109955995140148) (lf 7852433491) (lf 7852433491)) (node (lf 16846332147) (lf 1099000916571226162) (lf 16846332147) (lf 16846332147))) (node (node (lf 121508719730837) (lf 119859854393360) (lf 6936723459416915230756) (lf 121508719730837)) (node (lf 138001394393259) (lf 954848888547082268) (lf 138001394393259) (lf 138001394393259)) (node (lf 8191345281055680184474) (lf 1135043453861691456) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775554745) (lf 120959097602136) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 88859811120682653817520134) (lf 1116999921649516590) (lf 1062939679261524004) (lf 88859811120682653817520134)) (node (lf 127008023060679) (lf 1116985074618204200) (lf 127008023060679) (lf 127008023060679)) (node (lf 942183) (lf 129755190755336) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 990889780730806280) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 108858631045128) (lf 1335431)) (node (lf 7046766631) (lf 1135014320695902262) (lf 8707664936990316838954) (lf 7046766631)) (node (lf 5973286921) (lf 9298239969427482083368) (lf 5973286921) (lf 5973286921)) (node (lf 7315726437) (lf 1004413776973873164) (lf 7315726437) (lf 7315726437))) (node (node (lf 85771370446980) (lf 3408193) (lf 7305739392490930634764) (lf 85771370446980)) (node (lf 855780147877691534) (lf 85764859985936) (lf 8707709980683172020280) (lf 855780147877691534)) (node (lf 53331750412305) (lf 1080981565829988396) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104396091627) (lf 860290894061338662) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 101165808402580) (lf 3482023) (lf 6936777493816350752788) (lf 101165808402580)) (node (lf 31339772796967) (lf 123151745286160) (lf 8707800062571324244042) (lf 31339772796967)) (node (lf 1098999269653364884) (lf 900819985864589366) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 112434676543674628493180980) (lf 122608163815484) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1826977) (lf 963859940924637212) (lf 801730900605157412) (lf 1826977)) (node (lf 35738221977629) (lf 8043744272225569259548) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725987057693) (lf 9150666034429723279432) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846119099) (lf 1099008064269221996) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 172037) (lf 3440925) (lf 129749620686856) (lf 172037)) (node (lf 11342758052) (lf 123156241842240) (lf 909820590197129258) (lf 11342758052)) (node (lf 129207314800843) (lf 4295393324) (lf 129207314800843) (lf 129207314800843)) (node (lf 7047274567) (lf 1004393986301149204) (lf 7047274567) (lf 7047274567))) (node (node (lf 82209907356971112272592904) (lf 3391821) (lf 7453376395475658784780) (lf 82209907356971112272592904)) (node (lf 3020234769) (lf 1080956277062172688) (lf 945857082723811384) (lf 3020234769)) (node (lf 1080987069898670280) (lf 819750793988456494) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16175194287) (lf 860285396771553322) (lf 16175194287) (lf 16175194287))) (node (node (lf 12550627475) (lf 3391869) (lf 7674692292762348781588) (lf 12550627475)) (node (lf 1515577) (lf 1080983764853276688) (lf 1062964968028831826) (lf 1515577)) (node (lf 9076798001593970114710) (lf 1135009369000771642) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147495) (lf 1098987173548294214) (lf 8121147495) (lf 8121147495))) (node (node (lf 1319069) (lf 95668450738220) (lf 846766896878944292) (lf 1319069)) (node (lf 16912982172) (lf 783718697629237288) (lf 16912982172) (lf 16912982172)) (node (lf 1008927827197329564) (lf 9298276037806919712880) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 139105067245789) (lf 945837291111350280) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 13355901063) (lf 3211559) (lf 7305649320498383061004) (lf 13355901063)) (node (lf 837765199679471754) (lf 963883580894396494) (lf 8707691962986127622194) (lf 837765199679471754)) (node (lf 663565) (lf 954865381221548076) (lf 663565) (lf 663565)) (node (lf 108807751488355205487820872) (lf 860278799299035172) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 7748434236364146507923) (lf 3211609) (lf 8707800028486463782924) (lf 7748434236364146507923)) (node (lf 102816619585683) (lf 138546786959376) (lf 909830485801779260) (lf 102816619585683)) (node (lf 133605361377491) (lf 8855401021365870575662) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507124990160) (lf 1004411580500721714) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 103914386186389) (lf 95668450738192) (lf 8117513229723985657876) (lf 103914386186389)) (node (lf 1531963) (lf 954848888547016732) (lf 1531963) (lf 1531963)) (node (lf 51133398212635) (lf 981901273039798336) (lf 51133398212635) (lf 51133398212635)) (node (lf 70926621122665) (lf 122609505861712) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 88255274414891845003001860) (lf 131952334995500) (lf 8707800041680603316260) (lf 88255274414891845003001860)) (node (lf 1459221260487163908) (lf 7379517376979811090472) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 106389051217826615441096736) (lf 122608163454984) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1056879) (lf 846767993437601800) (lf 1056879) (lf 1056879)))) (node (node (node (lf 11476787339) (lf 3391797) (lf 7305676342096147333132) (lf 11476787339)) (node (lf 3020201997) (lf 1080981569252753494) (lf 8707800049377184710706) (lf 3020201997)) (node (lf 113813078204559) (lf 963880277192015916) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906726059) (lf 105014367027236) (lf 15906726059) (lf 15906726059))) (node (node (lf 1237015) (lf 3195235) (lf 6567779561946705330196) (lf 1237015)) (node (lf 64324987412501) (lf 116553870114832) (lf 1062952873401057340) (lf 64324987412501)) (node (lf 64327672078421) (lf 136347495432244) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880243) (lf 1004418177973239864) (lf 16577880243) (lf 16577880243))) (node (node (lf 8117414157133615939732) (lf 131954482479120) (lf 8707610890496253411364) (lf 8117414157133615939732)) (node (lf 9224227824150620029098) (lf 7379535384781250838556) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810525) (lf 7896161336625625464904) (lf 1810525) (lf 1810525)) (node (lf 16712122552) (lf 129755190755416) (lf 16712122552) (lf 16712122552))) (node (node (lf 100616656707719) (lf 113262784528436) (lf 8707628905994274553894) (lf 100616656707719)) (node (lf 7896134315035445444742) (lf 7896107275837910876200) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892581) (lf 860268902083624972) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 846777889042399240) (lf 8658067569) (lf 8658067569)))))) (node (node (node (node (node (lf 286725) (lf 8658034753) (lf 1098979471933243400) (lf 286725)) (node (lf 8486322024707362447522) (lf 138551552344116) (lf 7453331373773036159014) (lf 8486322024707362447522)) (node (lf 5436416071) (lf 9298059825442386935848) (lf 5436416071) (lf 5436416071)) (node (lf 1925351) (lf 1004393985764278284) (lf 1925351) (lf 1925351))) (node (node (lf 7453250302387237781643) (lf 3473719) (lf 8707628891700623392780) (lf 7453250302387237781643)) (node (lf 33538124849165) (lf 1008926176385433690) (lf 9003001997752602951730) (lf 33538124849165)) (node (lf 8781650092566125265038) (lf 1135017065582231596) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15772246187) (lf 122606553202724) (lf 15772246187) (lf 15772246187))) (node (node (lf 1499287) (lf 3228009) (lf 7748371182666264117268) (lf 1499287)) (node (lf 64325255864357) (lf 900819985864507408) (lf 909835983359918150) (lf 64325255864357)) (node (lf 7852499029) (lf 1135017065582231604) (lf 7852499029) (lf 7852499029)) (node (lf 2007157) (lf 1098983324787834936) (lf 2007157) (lf 2007157))) (node (node (lf 270359) (lf 107212853051420) (lf 765702102512386084) (lf 270359)) (node (lf 35738222026805) (lf 1008892084880932892) (lf 35738222026805) (lf 35738222026805)) (node (lf 6241869909) (lf 8043744296414825070664) (lf 6241869909) (lf 6241869909)) (node (lf 8389615707) (lf 122610311299164) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1335443) (lf 3375377) (lf 1062960569982205960) (lf 1335443)) (node (lf 7046766629) (lf 963872585778118714) (lf 7453331375972059414570) (lf 7046766629)) (node (lf 99135754527527676485877768) (lf 900815587817930796) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 893029) (lf 990896930777956364) (lf 893029) (lf 893029))) (node (node (lf 5301985295) (lf 3178821) (lf 828739304229896204) (lf 5301985295)) (node (lf 3154485289) (lf 954848888546885648) (lf 891813888269008952) (lf 3154485289)) (node (lf 7584096337) (lf 1080987063388209196) (lf 7584096337) (lf 7584096337)) (node (lf 138554573168874) (lf 945860936248999974) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1946378259) (lf 3309941) (lf 8117369114535909539860) (lf 1946378259)) (node (lf 101717107957911) (lf 954873077803057168) (lf 1062960569982320714) (lf 101717107957911)) (node (lf 48934106488855) (lf 1135007169977516086) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104933028053) (lf 909835989198389318) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1237135) (lf 1116999920441557020) (lf 7674674287159932289060) (lf 1237135)) (node (lf 33538661785629) (lf 837761893560320040) (lf 33538661785629) (lf 33538661785629)) (node (lf 123709890978005) (lf 8043744303011894837332) (lf 123709890978005) (lf 123709890978005)) (node (lf 68727329366109) (lf 828739301008310280) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 90169886736517) (lf 3408159) (lf 6789068428839538032652) (lf 90169886736517)) (node (lf 32438747504683) (lf 138551552344128) (lf 8707809052178392956970) (lf 32438747504683)) (node (lf 1053962173196812426) (lf 123151745187884) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911047) (lf 1004413777510744084) (lf 16040911047) (lf 16040911047))) (node (node (lf 5570256915) (lf 3457359) (lf 8707754992490189996044) (lf 5570256915)) (node (lf 4362412049) (lf 100059182366736) (lf 1098979471933505592) (lf 4362412049)) (node (lf 131956429430984) (lf 954858784151830574) (lf 131956429430984) (lf 131956429430984)) (node (lf 16040714415) (lf 105014769680426) (lf 16040714415) (lf 16040714415))) (node (node (lf 1286173) (lf 3359103) (lf 8707709960891962720276) (lf 1286173)) (node (lf 66524816023607) (lf 756690502258327580) (lf 1062970465587003480) (lf 66524816023607)) (node (lf 66526963769431) (lf 9298167921729048674362) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130791) (lf 122609103208522) (lf 16712130791) (lf 16712130791))) (node (node (lf 352291) (lf 4295327779) (lf 891802893152731172) (lf 352291)) (node (lf 516143) (lf 9150368779262130241576) (lf 516143) (lf 516143)) (node (lf 1826911) (lf 122604941836296) (lf 1826911) (lf 1826911)) (node (lf 139104664527069) (lf 801730896981164040) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 9740205138888510980100) (lf 3195179) (lf 8117306059743079727116) (lf 9740205138888510980100)) (node (lf 3020251173) (lf 1080977173353726030) (lf 8117414167024857743410) (lf 3020251173)) (node (lf 1695823) (lf 109955995140140) (lf 1695823) (lf 1695823)) (node (lf 108807751488355205353373736) (lf 1004400584444756004) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10182981046450943836164) (lf 3490139) (lf 990868890010189836) (lf 10182981046450943836164)) (node (lf 1089973376418857106) (lf 900815587817930768) (lf 9002947960054632546364) (lf 1089973376418857106)) (node (lf 8929206034056095482002) (lf 100059853537332) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1990771) (lf 990896933328093234) (lf 1990771) (lf 1990771))) (node (node (lf 103914654638229) (lf 13086752784) (lf 1098959680724205588) (lf 103914654638229)) (node (lf 94902964506261946789871642) (lf 1116978477548273692) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 104576584825608357357895706) (lf 1080981565829988416) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66527500640313) (lf 1004423677276291154) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1026913085091496068) (lf 95661806960675) (lf 9002956954059747770404) (lf 1026913085091496068)) (node (lf 47834057990151) (lf 8264979106917989695528) (lf 47834057990151) (lf 47834057990151)) (node (lf 123709958095008) (lf 122609640030216) (lf 123709958095008) (lf 123709958095008)) (node (lf 2056431) (lf 909820588183601160) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 103359999082504) (lf 1106053)) (node (lf 1384489) (lf 954863187500105782) (lf 909818391173873702) (lf 1384489)) (node (lf 57730333745223) (lf 9150539916047970631720) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990891) (lf 1004403881369075724) (lf 1990891) (lf 1990891))) (node (node (lf 3020038157) (lf 3391803) (lf 7305712370893166362636) (lf 3020038157)) (node (lf 1433647) (lf 1135026965952036954) (lf 7305757431078695960632) (lf 1433647)) (node (lf 6510223439) (lf 963886874261880876) (lf 6510223439) (lf 6510223439)) (node (lf 8389501035) (lf 1099000915631702052) (lf 8389501035) (lf 8389501035))) (node (node (lf 12282159239) (lf 3178861) (lf 8707601874500905631764) (lf 12282159239)) (node (lf 64325524299797) (lf 102258876825616) (lf 8707800060372300988486) (lf 64325524299797)) (node (lf 134705007206611) (lf 1008922871206674484) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727329415221) (lf 945860937725395004) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 778267) (lf 878304192388087836) (lf 6789203550022498926628) (lf 778267)) (node (lf 33539064504365) (lf 7896107269240841109532) (lf 33539064504365) (lf 33539064504365)) (node (lf 6241869853) (lf 9298122893429356281928) (lf 6241869853) (lf 6241869853)) (node (lf 16980599019) (lf 1099000919389798492) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 872488965) (lf 3178773) (lf 1098993765584617480) (lf 872488965)) (node (lf 3825541129) (lf 1116999922454822970) (lf 8117414162626811232298) (lf 3825541129)) (node (lf 1646790) (lf 981880382318559276) (lf 1646790) (lf 1646790)) (node (lf 16443613413) (lf 1062954524816015372) (lf 16443613413) (lf 16443613413))) (node (node (lf 13892706439) (lf 3342661) (lf 7453331359479384997900) (lf 13892706439)) (node (lf 4362461225) (lf 92361929850896) (lf 8707773031077955321912) (lf 4362461225)) (node (lf 53331750363153) (lf 1135039055815114796) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584211023) (lf 990896932522786854) (lf 7584211023) (lf 7584211023))) (node (node (lf 3959644179) (lf 3424633) (lf 6936804515414115024916) (lf 3959644179)) (node (lf 100617327796375) (lf 1117002666804314128) (lf 1098989367538286666) (lf 100617327796375)) (node (lf 135804116164807) (lf 9150548930943806783542) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135043461982863588) (lf 1004418178912763974) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 8191210140627507527822) (lf 107213658521640) (lf 9002839860469435924516) (lf 8191210140627507527822)) (node (lf 95509714816837451367415836) (lf 954855485616783400) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 121510733455517) (lf 9150566961834990714964) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852675792889672658419804) (lf 936825693675814920) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 2617368583) (lf 3178789) (lf 7748299120674179547148) (lf 2617368583)) (node (lf 90068884532267570048622626) (lf 981894683016511560) (lf 1062942977796407338) (lf 90068884532267570048622626)) (node (lf 761931) (lf 100059853537324) (lf 761931) (lf 761931)) (node (lf 15503777959) (lf 1004423673115541524) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013707411) (lf 3277139) (lf 909804096448970764) (lf 12013707411)) (node (lf 11216124835161132335144) (lf 113254932512784) (lf 9003074058645175894072) (lf 11216124835161132335144)) (node (lf 63227757748243) (lf 1080959575597252654) (lf 63227757748243) (lf 63227757748243)) (node (lf 62129722695761) (lf 1062954526829281322) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 51131384569869) (lf 3473791) (lf 7748542319452104507412) (lf 51131384569869)) (node (lf 66524279119913) (lf 783712100156801052) (lf 1099008059235991640) (lf 66524279119913)) (node (lf 66526426865737) (lf 1080973869248479296) (lf 66526426865737) (lf 66526426865737)) (node (lf 16577880247) (lf 122609103339594) (lf 16577880247) (lf 16577880247))) (node (node (lf 1400995) (lf 109964249595948) (lf 909817290588504100) (lf 1400995)) (node (lf 4362575929) (lf 900812289283096616) (lf 4362575929) (lf 4362575929)) (node (lf 778319) (lf 105014500835336) (lf 778319) (lf 778319)) (node (lf 1139548161054703836) (lf 936838887815544840) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1138699) (lf 3408175) (lf 6272640659568023879692) (lf 1138699)) (node (lf 33538124898341) (lf 981901280086278228) (lf 7453376416366379712562) (lf 33538124898341)) (node (lf 100949364644900102929465358) (lf 119852807749676) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449960491) (lf 891817740586237988) (lf 7449960491) (lf 7449960491))) (node (node (lf 10182981059645553156100) (lf 3408225) (lf 990868890815528972) (lf 10182981059645553156100)) (node (lf 31339638579221) (lf 981880382318559248) (lf 9002956967253887303740) (lf 31339638579221)) (node (lf 48933972369429) (lf 900822184887795764) (lf 48933972369429) (lf 48933972369429)) (node (lf 7718199347) (lf 1062954527366152242) (lf 7718199347) (lf 7718199347))) (node (node (lf 121508719763613) (lf 116559171977232) (lf 1098959680724336660) (lf 121508719763613)) (node (lf 103916399648939) (lf 837755296490618908) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510733373595) (lf 1080987063388209216) (lf 121510733373595) (lf 121510733373595)) (node (lf 113643491687329514818043960) (lf 1062972121699680338) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 56628540203047) (lf 954870335063883822) (lf 1098968476817227812) (lf 56628540203047)) (node (lf 118211393167559) (lf 963862685005905960) (lf 118211393167559) (lf 118211393167559)) (node (lf 876645) (lf 122610311200776) (lf 876645) (lf 876645)) (node (lf 2023647) (lf 891810587452260360) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 909835981346619400) (lf 1597573)) (node (lf 57727112241189) (lf 1008913531129298998) (lf 1062940778773151782) (lf 57727112241189)) (node (lf 7047094345) (lf 9150593959243499175976) (lf 7047094345) (lf 7047094345)) (node (lf 1990819) (lf 1004411577950584844) (lf 1990819) (lf 1990819))) (node (node (lf 85771370446980) (lf 3277117) (lf 8707664920497642422284) (lf 85771370446980)) (node (lf 131403384971431) (lf 1135030264486920288) (lf 846777890921480248) (lf 131403384971431)) (node (lf 62127843434569) (lf 1117009263874179116) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584194605) (lf 1004400584578973734) (lf 7584194605) (lf 7584194605))) (node (node (lf 12416458901) (lf 3375473) (lf 9002758786880050085908) (lf 12416458901)) (node (lf 93091568025198314593337364) (lf 116553870213136) (lf 1098987168515031110) (lf 93091568025198314593337364)) (node (lf 134155184283858) (lf 1008923970718318644) (lf 134155184283858) (lf 134155184283858)) (node (lf 68727329169461) (lf 990896933999181884) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1319063) (lf 927848736091652124) (lf 7748434241857140441124) (lf 1319063)) (node (lf 68723570860077) (lf 8043735265026314502172) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555767837) (lf 8855446071655795523656) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846315707) (lf 129757338239080) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2483134469) (lf 3326229) (lf 134148203937800) (lf 2483134469)) (node (lf 101716168335525) (lf 116561319460928) (lf 891806191687614506) (lf 101716168335525)) (node (lf 6107553867) (lf 1135002771930857516) (lf 6107553867) (lf 6107553867)) (node (lf 1892455) (lf 860277698713649172) (lf 1892455) (lf 1892455))) (node (node (lf 44531361882121) (lf 3342663) (lf 846753702739410956) (lf 44531361882121)) (node (lf 7583834159) (lf 900812289282998288) (lf 936849884542795832) (lf 7583834159)) (node (lf 132505178595529) (lf 954858784151732270) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194347) (lf 1062972118746890278) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537361547) (lf 3187075) (lf 9002839851673342902292) (lf 10537361547)) (node (lf 9076653869361651925142) (lf 1117009263874179088) (lf 1062963868517335120) (lf 9076653869361651925142)) (node (lf 999917328870719638) (lf 981886979388473402) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1135043461982748884) (lf 108864469794886) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 4362346513) (lf 1008913530189774888) (lf 7748479277853414228004) (lf 4362346513)) (node (lf 138551150198940) (lf 1080956277062205480) (lf 138551150198940) (lf 138551150198940)) (node (lf 139103322218653) (lf 9150593984532266614870) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852565098911132447113276) (lf 738671705165299720) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11208351879) (lf 3309861) (lf 6125057699778824273932) (lf 11208351879)) (node (lf 129205167055019) (lf 1135017070347386952) (lf 7453313365971596410930) (lf 129205167055019)) (node (lf 7315480589) (lf 1116992771199516716) (lf 7315480589) (lf 7315480589)) (node (lf 66528037642313) (lf 1062972117538930708) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12013756563) (lf 3490135) (lf 9002920912068589207564) (lf 12013756563)) (node (lf 63225878470707) (lf 123151745122320) (lf 891816087292264508) (lf 63225878470707)) (node (lf 133605092925651) (lf 8855337970971087274030) (lf 133605092925651) (lf 133605092925651)) (node (lf 7584161873) (lf 860290894866645042) (lf 7584161873) (lf 7584161873))) (node (node (lf 85837127663780156267462668) (lf 107212852920336) (lf 8707800032884510294036) (lf 85837127663780156267462668)) (node (lf 16711622839) (lf 85766202294300) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 1080977167783411776) (lf 1794139) (lf 1794139)) (node (lf 9150697582724241866934) (lf 1099000918181838922) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 88253503491431971867082756) (lf 123156241842220) (lf 9002920925262728740900) (lf 88253503491431971867082756)) (node (lf 1728707) (lf 1008898681950601256) (lf 1728707) (lf 1728707)) (node (lf 1827023) (lf 105015306240008) (lf 1827023) (lf 1827023)) (node (lf 1139544861982818492) (lf 1062939679260966920) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 10403029131) (lf 3227955) (lf 9002758782482003574796) (lf 10403029131)) (node (lf 59927477723179) (lf 1135023667417153620) (lf 7748542335944778924082) (lf 59927477723179)) (node (lf 114912858300559) (lf 138546787123244) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040960235) (lf 936853736860024868) (lf 16040960235) (lf 16040960235))) (node (node (lf 14295474325) (lf 3514795) (lf 1098955282677825548) (lf 14295474325)) (node (lf 64325524299827) (lf 1135002771930857488) (lf 1098981670956761148) (lf 64325524299827)) (node (lf 5704933397) (lf 116553870213172) (lf 5704933397) (lf 5704933397)) (node (lf 16443662547) (lf 1004411580903374904) (lf 16443662547) (lf 16443662547))) (node (node (lf 121508719730829) (lf 123156241842192) (lf 7453232293481722200100) (lf 121508719730829)) (node (lf 138001260109995) (lf 963856087936040988) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956933029675162) (lf 7896134315027861192776) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712122612) (lf 122610311200856) (lf 16712122612) (lf 16712122612))) (node (node (lf 100617059377319) (lf 107214866432052) (lf 1098968476817358884) (lf 100617059377319)) (node (lf 118210990497927) (lf 1134999473396121640) (lf 118210990497927) (lf 118210990497927)) (node (lf 843811) (lf 129757338238984) (lf 843811) (lf 843811)) (node (lf 1827007) (lf 97863514603528) (lf 1827007) (lf 1827007))))) (node (node (node (node (lf 1597575) (lf 3211529) (lf 1062958370958917640) (lf 1597575)) (node (lf 57728185999399) (lf 107214866481210) (lf 6936804527508742930474) (lf 57728185999399)) (node (lf 7047028745) (lf 95661001654316) (lf 7047028745) (lf 7047028745)) (node (lf 7852597349) (lf 945860934504169484) (lf 7852597349) (lf 7852597349))) (node (node (lf 10470137988) (lf 3440961) (lf 7453313345080875483148) (lf 10470137988)) (node (lf 1071961176664260774) (lf 783712100156669968) (lf 9002857885863061717048) (lf 1071961176664260774)) (node (lf 62127843434513) (lf 1117010363385823276) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104396091621) (lf 1004406082137194534) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12349259924) (lf 3424627) (lf 7305712375291212873748) (lf 12349259924)) (node (lf 93696104730989123407855654) (lf 131948912050192) (lf 945866979402203210) (lf 93696104730989123407855654)) (node (lf 134155184283796) (lf 954863182198341686) (lf 134155184283796) (lf 134155184283796)) (node (lf 139104933028083) (lf 1062954528037240892) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1269911) (lf 963877533110681628) (lf 8707664933691781955620) (lf 1269911)) (node (lf 68723839311925) (lf 8265123215508996046876) (lf 68723839311925) (lf 68723839311925)) (node (lf 8389369941) (lf 9298276015816687157320) (lf 8389369941) (lf 8389369941)) (node (lf 9298289549712696230074) (lf 1099008066416705644) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 303109) (lf 3473693) (lf 134148204068872) (lf 303109)) (node (lf 101166412513444) (lf 123158389325888) (lf 8707773023381373927466) (lf 101166412513444)) (node (lf 129206509461643) (lf 109955995041836) (lf 129206509461643) (lf 129206509461643)) (node (lf 7047274535) (lf 860280997248581652) (lf 7047274535) (lf 7047274535))) (node (node (lf 1204243) (lf 3457357) (lf 7748524300655548481548) (lf 1204243)) (node (lf 7583670313) (lf 1116985074618007568) (lf 9002956965054864048184) (lf 7583670313)) (node (lf 123159329751240) (lf 837765192497971246) (lf 123159329751240) (lf 123159329751240)) (node (lf 16040943823) (lf 860290894329774122) (lf 16040943823) (lf 16040943823))) (node (node (lf 14698111123) (lf 3416479) (lf 7748479269057321205780) (lf 14698111123)) (node (lf 35737953558581) (lf 1135026961187029008) (lf 1098993765584666706) (lf 35737953558581)) (node (lf 53332287348821) (lf 7822320309438543102010) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147479) (lf 1099000917913403462) (lf 8121147479) (lf 8121147479))) (node (node (lf 15100813469) (lf 107214061027372) (lf 8707709969688055742500) (lf 15100813469)) (node (lf 1564735) (lf 6715398561528040243240) (lf 1564735) (lf 1564735)) (node (lf 9298167940976811344028) (lf 122606552866852) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139105067245757) (lf 1062930883167813640) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 13356032135) (lf 3227943) (lf 7453223273088327909388) (lf 13356032135)) (node (lf 1053944579064422562) (lf 963883583041880142) (lf 9002839868166017318962) (lf 1053944579064422562)) (node (lf 893021) (lf 981886979388424236) (lf 893021) (lf 893021)) (node (lf 108807751488355205487820840) (lf 1004393987374891044) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1220629) (lf 3277145) (lf 945832893468000268) (lf 1220629)) (node (lf 133603213631667) (lf 95661001654288) (lf 8707773033276978577468) (lf 133603213631667)) (node (lf 8929206034056162730178) (lf 8855419035764380090414) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16175186156) (lf 1004413779524010034) (lf 16175186156) (lf 16175186156))) (node (node (lf 121506572230805) (lf 107214061027344) (lf 8707809040083765051412) (lf 121506572230805)) (node (lf 33539064487979) (lf 963856087935975452) (lf 33539064487979) (lf 33539064487979)) (node (lf 67626072629275) (lf 1080980466318344256) (lf 67626072629275) (lf 67626072629275)) (node (lf 70926621122649) (lf 1004423677142073424) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 88255274414894044026257412) (lf 131954482479148) (lf 9002947946860493013028) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 8855256902879259574312) (lf 1630279) (lf 1630279)) (node (lf 106390194929471084095537184) (lf 108864469516296) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1007735) (lf 91266444738568) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13624270987) (lf 3424565) (lf 7674611223571009454092) (lf 13624270987)) (node (lf 7315234853) (lf 1080981571400237142) (lf 9002947954557074407474) (lf 7315234853)) (node (lf 131405532717199) (lf 981894675969933356) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943819) (lf 122606553071652) (lf 16040943819) (lf 16040943819))) (node (node (lf 3691175955) (lf 3309923) (lf 6789140490831622602772) (lf 3691175955)) (node (lf 33538930286629) (lf 131948911951888) (lf 1098981670956892220) (lf 33538930286629)) (node (lf 51133264076821) (lf 138546787123252) (lf 51133264076821) (lf 51133264076821)) (node (lf 16846315731) (lf 105015709204536) (lf 16846315731) (lf 16846315731))) (node (node (lf 8117414157133615939724) (lf 136352529055760) (lf 9002758795676143108132) (lf 8117414157133615939724)) (node (lf 9224227824150620029082) (lf 8043618171436002656284) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555817045) (lf 8043735289215570313288) (lf 53332555817045) (lf 53332555817045)) (node (lf 16712106168) (lf 129757338239064) (lf 16712106168) (lf 16712106168))) (node (node (lf 127005875314855) (lf 116561319460916) (lf 8707664934791293583398) (lf 127005875314855)) (node (lf 8486430125394151096454) (lf 8043681228427855724584) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925349) (lf 1004384090159480844) (lf 1925349) (lf 1925349)) (node (lf 8658067553) (lf 936849882931986440) (lf 8658067553) (lf 8658067553)))))) (node (node (node (node (node (lf 90119) (lf 8657969249) (lf 891816085010481160) (lf 90119)) (node (lf 8486285992611741450374) (lf 107214598045750) (lf 7674692302657953431590) (lf 8486285992611741450374)) (node (lf 5973286983) (lf 7896161319033439420456) (lf 5973286983) (lf 5973286983)) (node (lf 1990887) (lf 860280996711710732) (lf 1990887) (lf 1990887))) (node (node (lf 1155085) (lf 3506487) (lf 9002776796880513089548) (lf 1155085)) (node (lf 59927477723173) (lf 1080983768276009050) (lf 1062947375842918450) (lf 59927477723173)) (node (lf 8781650092016033906830) (lf 954876376337989676) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224444023324234301610) (lf 1062954526426628132) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1761431) (lf 3260777) (lf 738671708655091732) (lf 1761431)) (node (lf 64325255864341) (lf 954863182198259728) (lf 8707773038774536716358) (lf 64325255864341)) (node (lf 6241820693) (lf 981897974504865844) (lf 6241820693) (lf 6241820693)) (node (lf 66528306159701) (lf 891817742196850748) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 270351) (lf 878297595318222876) (lf 765702103586127908) (lf 270351)) (node (lf 35738222026797) (lf 1080949679992602652) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725718605909) (lf 8265105225299742343240) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615675) (lf 1062970471157170268) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1597587) (lf 3457297) (lf 114355115524104) (lf 1597587)) (node (lf 31338833158153) (lf 963877535123947578) (lf 7674692304856976687146) (lf 31338833158153)) (node (lf 13960290502) (lf 927837185984806956) (lf 13960290502) (lf 13960290502)) (node (lf 958565) (lf 1004423672578670604) (lf 958565) (lf 958565))) (node (node (lf 11745222795) (lf 3195205) (lf 8707691942095406694412) (lf 11745222795)) (node (lf 4362461229) (lf 1080949679992307728) (lf 9002902921859335503928) (lf 4362461229)) (node (lf 6510223377) (lf 1117015860944044076) (lf 6510223377) (lf 6510223377)) (node (lf 138554371817700) (lf 1004418176765280294) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1946378251) (lf 3252619) (lf 801722104512135188) (lf 1946378251)) (node (lf 135802102669491) (lf 963880277192015888) (lf 990902975675990090) (lf 135802102669491)) (node (lf 47834326425623) (lf 7822320307239519846454) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641205973) (lf 1004413780866187334) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1564823) (lf 1135014318951071772) (lf 828752497295687716) (lf 1564823)) (node (lf 68723570810925) (lf 92363272060968) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103322218715) (lf 8265105231896812109908) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329366077) (lf 846753699786227720) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1105927) (lf 3440927) (lf 6936642381429482881036) (lf 1105927)) (node (lf 58827026571307) (lf 927851487487967304) (lf 1062942977796276266) (lf 58827026571307)) (node (lf 8634058124478159274122) (lf 131948911951916) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911015) (lf 1004418175557320724) (lf 16040911015) (lf 16040911015))) (node (node (lf 5570453523) (lf 3490127) (lf 9002902897670079692812) (lf 5570453523)) (node (lf 7583834153) (lf 102258474057744) (lf 8707854095871248138296) (lf 7583834153)) (node (lf 1728595) (lf 963865983540789294) (lf 1728595) (lf 1728595)) (node (lf 8855513644349823500462) (lf 122606955724842) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 33537050976269) (lf 3383707) (lf 9002857866071852417044) (lf 33537050976269)) (node (lf 66524279136297) (lf 756690503600504860) (lf 1098999263142838360) (lf 66524279136297)) (node (lf 66526426882121) (lf 954873077803057216) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130775) (lf 990902981514461258) (lf 16712130775) (lf 16712130775))) (node (node (lf 417827) (lf 10939269164) (lf 8707755005684329529380) (lf 417827)) (node (lf 1564859) (lf 819747494782468136) (lf 1564859) (lf 1564859)) (node (lf 794719) (lf 122605478772744) (lf 794719) (lf 794719)) (node (lf 139104664527037) (lf 828752495148040200) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 79791760605864921497911300) (lf 3244331) (lf 738667311682322444) (lf 79791760605864921497911300)) (node (lf 4094009387) (lf 1117005970372755534) (lf 846774593460338738) (lf 4094009387)) (node (lf 44535523106831) (lf 113254932676652) (lf 44535523106831) (lf 44535523106831)) (node (lf 8255283307) (lf 860288694903832612) (lf 8255283307) (lf 8255283307))) (node (node (lf 10182981059645553156114) (lf 3539291) (lf 76972793987084) (lf 10182981059645553156114)) (node (lf 8929061901273685835922) (lf 927837185984806928) (lf 945859281747066940) (lf 8929061901273685835922)) (node (lf 1744981) (lf 900819985864507444) (lf 1744981) (lf 1744981)) (node (lf 7852679251) (lf 1004423675128807474) (lf 7852679251) (lf 7852679251))) (node (node (lf 121506840682645) (lf 109964249595920) (lf 990873288862040084) (lf 121506840682645)) (node (lf 94905178124558541550665770) (lf 1134992876326191132) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733439179) (lf 1117010363385823296) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955258445950943320) (lf 115461539561554) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 125355399856260) (lf 95668450885678) (lf 990882084149723172) (lf 125355399856260)) (node (lf 12027664488512367419398) (lf 9297996775047603634216) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1013431976714698912) (lf 12818513928) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2056415) (lf 93465468026888) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 103361072824328) (lf 1138821)) (node (lf 2751782949) (lf 954870335600754742) (lf 8707773021182350671910) (lf 2751782949)) (node (lf 48933166964745) (lf 8265105207707556298792) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925315) (lf 860290892316508172) (lf 1925315) (lf 1925315))) (node (node (lf 3020136461) (lf 3440955) (lf 7453286323483111211020) (lf 3020136461)) (node (lf 3154468903) (lf 1080987066810892384) (lf 7453331383668640809016) (lf 3154468903)) (node (lf 7583965263) (lf 981901273039798316) (lf 7583965263) (lf 7583965263)) (node (lf 7584194661) (lf 860280998456541222) (lf 7584194661) (lf 7584194661))) (node (node (lf 14429642887) (lf 3244397) (lf 9002749779680795328532) (lf 14429642887)) (node (lf 64324987297813) (lf 954865381221548048) (lf 108858631192646) (lf 64324987297813)) (node (lf 121510330785941) (lf 1080980466318344244) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727597867093) (lf 1004418178241675324) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 778263) (lf 107212853215260) (lf 6936777502612443775012) (lf 778263)) (node (lf 33539064504349) (lf 8855337961075482624028) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718605853) (lf 8265123239698251857992) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599003) (lf 129749620686911) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1409359877) (lf 3195157) (lf 120952453791752) (lf 1409359877)) (node (lf 7046897705) (lf 1135014320964337722) (lf 846770195413827626) (lf 7046897705)) (node (lf 13960290502) (lf 1008901980485435436) (lf 13960290502) (lf 13960290502)) (node (lf 15906676901) (lf 1062972117002059788) (lf 15906676901) (lf 15906676901))) (node (node (lf 13892968591) (lf 3162439) (lf 7674692288364302270476) (lf 13892968591)) (node (lf 3154452497) (lf 783718697226534928) (lf 9002920936257845018680) (lf 3154452497)) (node (lf 62127843385361) (lf 1135043453861691436) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584210991) (lf 1004423674323501094) (lf 7584210991) (lf 7584210991))) (node (node (lf 3959644171) (lf 3449251) (lf 7748461254658811691028) (lf 3959644171)) (node (lf 135801968418983) (lf 1008919572671741968) (lf 9003074068540780544074) (lf 135801968418983)) (node (lf 118211661586583) (lf 900822184887844922) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135043461982863572) (lf 108864469663814) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 2214830097) (lf 900827139132686376) (lf 7305757420083579682852) (lf 2214830097)) (node (lf 139100906021021) (lf 963862685005742120) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103053766813) (lf 9150593983432754987092) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658419772) (lf 76971719622664) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2617434119) (lf 3195173) (lf 666609716570521612) (lf 2617434119)) (node (lf 90068884478223274941366282) (lf 1008916280780783688) (lf 9003074050948594499626) (lf 90068884478223274941366282)) (node (lf 893003) (lf 900819985864507436) (lf 893003) (lf 893003)) (node (lf 1108016365720617126) (lf 105013293416468) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 14161191059) (lf 3359063) (lf 8117477196528920117260) (lf 14161191059)) (node (lf 11216124825265393434640) (lf 116553870049296) (lf 7453376421863937851452) (lf 11216124825265393434640)) (node (lf 12470512451469814947858) (lf 1116988373153087534) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 7584194665) (lf 1098983323848310826) (lf 7584194665) (lf 7584194665))) (node (node (lf 85837127537679366701088780) (lf 3506559) (lf 909808495569223700) (lf 85837127537679366701088780)) (node (lf 66524816023593) (lf 85765396987932) (lf 9003074078436385194076) (lf 66524816023593)) (node (lf 66526963769417) (lf 1117002666804314176) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577781975) (lf 1062960575552520266) (lf 16577781975) (lf 16577781975))) (node (node (lf 1466531) (lf 117660831105068) (lf 8117477209723059650596) (lf 1466531)) (node (lf 96718788228421268288241696) (lf 927833887449972776) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1843423) (lf 122606686879752) (lf 1843423) (lf 1843423)) (node (lf 1139548161054703804) (lf 90165859352584) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 2885787659) (lf 3244337) (lf 6936723446222775697420) (lf 2885787659)) (node (lf 24741897609229) (lf 1008922877850550356) (lf 891810588660383794) (lf 24741897609229)) (node (lf 100949364644900102929432590) (lf 123151745286188) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8255266891) (lf 1004411579561197604) (lf 8255266891) (lf 8255266891))) (node (node (lf 10537312403) (lf 3440993) (lf 8707854071681992327180) (lf 10537312403)) (node (lf 64325255864371) (lf 1008901980485435408) (lf 990895278289256508) (lf 64325255864371)) (node (lf 6241820755) (lf 954865381221548084) (lf 6241820755) (lf 6241820755)) (node (lf 111830139851395719213236274) (lf 1062972119552196658) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 103914386137229) (lf 116561319460880) (lf 9003074038853966594068) (lf 103914386137229)) (node (lf 138001394393267) (lf 85766202359836) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003407855819) (lf 1117024657037197376) (lf 138003407855819) (lf 138003407855819)) (node (lf 113643749955258445145505848) (lf 1098993770618060882) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 88859811120685952419553314) (lf 963877534318641198) (lf 8707854084876131860516) (lf 88859811120685952419553314)) (node (lf 127007486189767) (lf 1008898681950699560) (lf 127007486189767) (lf 127007486189767)) (node (lf 942181) (lf 12818645000) (lf 942181) (lf 942181)) (node (lf 2023615) (lf 945853783786012680) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 936857579513495560) (lf 1138823)) (node (lf 3825541159) (lf 1080963977066709046) (lf 9003074048749571244070) (lf 3825541159)) (node (lf 5436416009) (lf 9298167911833444024360) (lf 5436416009) (lf 5436416009)) (node (lf 8929278100447367282850) (lf 909804095509356556) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9463480452) (lf 3350935) (lf 9002812825677532119052) (lf 9463480452)) (node (lf 131403384971407) (lf 1135039060579942512) (lf 8117414170323392626744) (lf 131403384971407)) (node (lf 44535523123217) (lf 1135023662652096556) (lf 44535523123217) (lf 44535523123217)) (node (lf 8389500973) (lf 860288695038050342) (lf 8389500973) (lf 8389500973))) (node (node (lf 101165808402580) (lf 3441009) (lf 6936741465019331723284) (lf 101165808402580)) (node (lf 93091568025198314593222676) (lf 117653516058640) (lf 8117504252211544850506) (lf 93091568025198314593222676)) (node (lf 120960574963860) (lf 1135030259721961524) (lf 120960574963860) (lf 120960574963860)) (node (lf 112434676557187077582389332) (lf 1004423675799896124) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1319055) (lf 954852741669879836) (lf 801730899531415588) (lf 1319055)) (node (lf 68723570860061) (lf 8265096193911231774748) (lf 68723570860061) (lf 68723570860061)) (node (lf 8389402717) (lf 9150593976835685220424) (lf 8389402717) (lf 8389402717)) (node (lf 16846250203) (lf 134153237332072) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 106501) (lf 3375389) (lf 1062970465587003400) (lf 106501)) (node (lf 101166412513444) (lf 117660831105088) (lf 8707755008982864412714) (lf 101166412513444)) (node (lf 7181295691) (lf 100059182432300) (lf 7181295691) (lf 7181295691)) (node (lf 7449944167) (lf 1004392886789505044) (lf 7449944167) (lf 7449944167))) (node (node (lf 5435957261) (lf 3457353) (lf 8707709956493916209164) (lf 5435957261)) (node (lf 7583686673) (lf 963862685005709328) (lf 8707800052675719594040) (lf 7583686673)) (node (lf 132506252353743) (lf 1080959575597154350) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194343) (lf 1098983323579875366) (lf 16175194343) (lf 16175194343))) (node (node (lf 12550643867) (lf 3219847) (lf 7305757411287486660628) (lf 12550643867)) (node (lf 9076653869361651826838) (lf 1135023662652096528) (lf 9003074071839315427408) (lf 9076653869361651826838)) (node (lf 1108007568553951382) (lf 1008908577555349562) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023543) (lf 1062958376529264710) (lf 2023543) (lf 2023543))) (node (node (lf 6509830161) (lf 1080956280485314600) (lf 846766895805202468) (lf 6509830161)) (node (lf 138551150198940) (lf 1116985074618040360) (lf 138551150198940) (lf 138551150198940)) (node (lf 139103053717661) (lf 9298239996915272777818) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792886373586534460) (lf 801722100888010760) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13355835527) (lf 3326245) (lf 6272631652368769122316) (lf 13355835527)) (node (lf 129204361715851) (lf 954876381639639118) (lf 7748461271151486107698) (lf 129204361715851)) (node (lf 761937) (lf 102258876825644) (lf 761937) (lf 761937)) (node (lf 66528037642281) (lf 1098983322371915796) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14161240211) (lf 3539287) (lf 8117504218126684389388) (lf 14161240211)) (node (lf 92487031301390908245950482) (lf 131948911886352) (lf 7748542341442337062972) (lf 92487031301390908245950482)) (node (lf 118211795902611) (lf 8043735274921919152174) (lf 118211795902611) (lf 118211795902611)) (node (lf 111225898279995991999184976) (lf 1004406082942500914) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 85837127663781805736230924) (lf 10939105296) (lf 9002947938064399990804) (lf 85837127663781805736230924)) (node (lf 16711622825) (lf 900805692213264412) (lf 16711622825) (lf 16711622825)) (node (lf 51133398278219) (lf 1117005965339246656) (lf 51133398278219) (lf 51133398278219)) (node (lf 2039929) (lf 1004418179583852624) (lf 2039929) (lf 2039929))) (node (node (lf 88255274414894044227608610) (lf 123158389325868) (lf 936838888352776228) (lf 88255274414894044227608610)) (node (lf 696393) (lf 1134999473396023336) (lf 696393) (lf 696393)) (node (lf 1843297) (lf 122607492284424) (lf 1843297) (lf 1843297)) (node (lf 1056891) (lf 1098968476816801800) (lf 1056891) (lf 1056891)))) (node (node (node (lf 11476770955) (lf 3309875) (lf 6789167508031340363788) (lf 11476770955)) (node (lf 59926403964941) (lf 981902379597906006) (lf 8707773027779420438578) (lf 59926403964941)) (node (lf 131405666967751) (lf 927851479636181036) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846266603) (lf 945860936114782244) (lf 16846266603) (lf 16846266603))) (node (node (lf 14295408773) (lf 3539297) (lf 9003074034455920082956) (lf 14295408773)) (node (lf 29140480991253) (lf 100059182432272) (lf 990895279094595644) (lf 29140480991253)) (node (lf 64327135158293) (lf 117653516058676) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662515) (lf 1004413779926663224) (lf 16443662515) (lf 16443662515))) (node (node (lf 6936696433977169445004) (lf 123158389325840) (lf 7674593222366639472676) (lf 6936696433977169445004)) (node (lf 138001260109979) (lf 1134992876326256668) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956933029609626) (lf 8265069196502723313736) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905708437688) (lf 12818645080) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 96218610196615) (lf 13086752820) (lf 9003074047650059616292) (lf 96218610196615)) (node (lf 127008023109831) (lf 7600959370658021179432) (lf 127008023109831) (lf 127008023109831)) (node (lf 942187) (lf 134153237331976) (lf 942187) (lf 942187)) (node (lf 1126035162746568894) (lf 1062947375842476040) (lf 1126035162746568894) (lf 1126035162746568894))))) (node (node (node (node (lf 1204363) (lf 3293449) (lf 1098987168514752520) (lf 1204363)) (node (lf 57727112241161) (lf 900827140340645946) (lf 828755795830571050) (lf 57727112241161)) (node (lf 57730333810761) (lf 819750793317302316) (lf 57730333810761) (lf 57730333810761)) (node (lf 860261) (lf 1004418175020449804) (lf 860261) (lf 860261))) (node (node (lf 1171471) (lf 3506497) (lf 7748461250260765179916) (lf 1171471)) (node (lf 1071961176664260750) (lf 85765396856848) (lf 7453376419664914595896) (lf 1071961176664260750)) (node (lf 6510223433) (lf 1008926169741606956) (lf 6510223433) (lf 6510223433)) (node (lf 1135039063399416036) (lf 1004411579695415334) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 12349341846) (lf 3539315) (lf 7674647256766074994708) (lf 12349341846)) (node (lf 93696104730989123407855638) (lf 136347495432208) (lf 8707809069770579001418) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 963870381587300406) (lf 1761367) (lf 1761367)) (node (lf 136905641320661) (lf 1062972120223285308) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1269903) (lf 981891931620196380) (lf 9002812838871671652388) (lf 1269903)) (node (lf 35738221912093) (lf 783718697226567720) (lf 35738221912093) (lf 35738221912093)) (node (lf 6241820701) (lf 8265105228598277226574) (lf 6241820701) (lf 6241820701)) (node (lf 2072701) (lf 738667307118723080) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10000375941) (lf 3490077) (lf 1099008059235991560) (lf 10000375941)) (node (lf 12349415590) (lf 131952334995520) (lf 9002920928561263624234) (lf 12349415590)) (node (lf 1053962173398212802) (lf 116553870114860) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449927751) (lf 1004400583371014164) (lf 7449927751) (lf 7449927751))) (node (node (lf 3422724115) (lf 3359055) (lf 891789697939456012) (lf 3422724115)) (node (lf 4362444817) (lf 1134999473395925008) (lf 990893079266000952) (lf 4362444817)) (node (lf 131955422773448) (lf 7822257252446690033710) (lf 131955422773448) (lf 131955422773448)) (node (lf 16040943791) (lf 891817740988891178) (lf 16040943791) (lf 16040943791))) (node (node (lf 12550627467) (lf 3441021) (lf 846758099712180244) (lf 12550627467)) (node (lf 31339772813353) (lf 1080987063388209168) (lf 9003002015344788996178) (lf 31339772813353)) (node (lf 48934106603593) (lf 9298059835337991585850) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121147447) (lf 1004417079669555274) (lf 8121147447) (lf 8121147447))) (node (node (lf 1843361) (lf 10939170860) (lf 9002857874867945439268) (lf 1843361)) (node (lf 532543) (lf 783718698434543656) (lf 532543) (lf 532543)) (node (lf 1135030266232520860) (lf 14965997631) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067180253) (lf 1098959680723648520) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 891803995751956615) (lf 3309863) (lf 7674584201973245181964) (lf 891803995751956615)) (node (lf 1053937981793255562) (lf 1008919577168183374) (lf 7453331380370105925682) (lf 1053937981793255562)) (node (lf 761869) (lf 1008908577555300396) (lf 761869) (lf 761869)) (node (lf 108807456308923179341512744) (lf 860280998322323492) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 29139004465171) (lf 3359067) (lf 8117513225325939146764) (lf 29139004465171)) (node (lf 837769598262853778) (lf 819750793317302288) (lf 9002920938456868274236) (lf 837769598262853778)) (node (lf 8043744303020015894674) (lf 9298140893534214635566) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507124990160) (lf 945860937054306354) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 103914386186381) (lf 13086654480) (lf 9002956945263654748180) (lf 103914386186381)) (node (lf 67624059232307) (lf 981870486713892892) (lf 67624059232307) (lf 67624059232307)) (node (lf 104576584825608357357961290) (lf 1117009263874179136) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66528306077785) (lf 1062972121565462608) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 125905424130181) (lf 138549404860460) (lf 945846087607533604) (lf 125905424130181)) (node (lf 47834058006599) (lf 9150404808059149271080) (lf 47834058006599) (lf 47834058006599)) (node (lf 106390194929471084095471648) (lf 122608834625544) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1007727) (lf 1062940778772611080) (lf 1007727) (lf 1007727)))) (node (node (node (lf 11476885643) (lf 3359031) (lf 7748398199865981878284) (lf 11476885643)) (node (lf 4094009357) (lf 1117010363385823267) (lf 9002956961756329164850) (lf 4094009357)) (node (lf 8781650092566125297862) (lf 1008916274136809516) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943787) (lf 990896932388569124) (lf 16040943787) (lf 16040943787))) (node (node (lf 5838921751) (lf 3342691) (lf 6936714443421567451156) (lf 5838921751)) (node (lf 33538930286613) (lf 136347495333904) (lf 9003074060844199149628) (lf 33538930286613)) (node (lf 7852466261) (lf 954873077803057204) (lf 7852466261) (lf 7852466261)) (node (lf 16846315699) (lf 1004423675531460664) (lf 16846315699) (lf 16846315699))) (node (node (lf 8117414155484147122316) (lf 138551552344080) (lf 6936741473815424745508) (lf 8117414155484147122316)) (node (lf 9224227824150619963546) (lf 9297996768450533867548) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510321755) (lf 8265096218100487585864) (lf 6510321755) (lf 6510321755)) (node (lf 2056315) (lf 134153237332056) (lf 2056315) (lf 2056315))) (node (node (lf 100617059360903) (lf 117660831105076) (lf 6936804525309719674918) (lf 100617059360903)) (node (lf 8486466154191170060422) (lf 8265042157312772997160) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990885) (lf 860277698176778252) (lf 1990885) (lf 1990885)) (node (lf 8658067521) (lf 101160975794184) (lf 8658067521) (lf 8658067521)))))))
set_option maxRecDepth 524288 in
private def p36626 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x79aa1bd43720f209ac85b54378502099c8424c5f84fe317aa1ac61f0cc150ce0e2806f049550c614e942f8d861afc30b45538a42154a2f4c4b90bd150b6218842d08ee1002987c41d08164c3aa14d429285a113c877542d889a50a2a15c41d0c3e0f6aa14d0d308ba433aa13c7e30ef541c6118821920e150967ef821b2075508e0838536a8430f1c37986f70701507e0c9819d023150760e2807104a1504e0e49412915723a4455541b8326067408f54198c621cb29d5c0c100720c3c27b93a12755505e4748832a82b01040f054138082079aa08c62d0f8e1cb2a07c8ad106b225c41a540d8c0a181c3ce4d238c9a348aa05c0e302a150262a585dca80f1ffc1e754058b8e201c25885dea807218c4265401813a1fda9ffc3d10baa174c20053fd80e2093a438c93510e14fee34a8691195104860e4804303c9047608e819502414fe606c84e4863f0f0c18f481d903a229a9fbc3d100ae02bc20053f58646348a9f9c04127114fc603c844090d7251c43553ef8b8e177c0a793ed91da20e649e8838a7d7041c08f409d8f1a1e2c30b40998132003c04e42078396081a9f4c0790885348e0e58d22a7cf4f9c228844f21b54f9e98d846121914f960958564890717540578482a7c701e42224fada05611847d653e188ba117c86d5333a1ae118499953df913e23ce47a88f2a7bb00fc0648028a7b71e240988368a7b30f1c3cc93d78d6a1fda9e0c5cf0b6617929dfc70101b20b8a0c0c6f10c2e1d14398417f82fe064c0c053bb85f6142c05f80eaa77318840ed52bf8c8601441f5525980ce487e427881d926e207236fc6bb0dbd134626892c0a26300fc04a480d802e0252268cfff101a469c11581c100664eec96286190c0617fc26881db061e0c2c17c9131252a496406682e506da487c0ec90a1102b00fc0b7809c89a33ffc20e93bb0066134495592c50c32215440a88ab07b61144226850b21424afc89893b3807e05c404e53af83822134452890103b60f6c3898660915f1e443fb480d8c5e4b0c7ff803309a2113c95544d189a24afc9dd92c527663ffc20e93b9114a203445786010bfa110c9df8457256513469dd92c5275e4ecc7ff841d2772229440688cb115e18042fe93c109a244c422193bf2566116c85093d5807e4f0e0b88094a7834ecc30085fd08894ebe285850509e644c495f92bb019e4eba9dcc6190c0217f41ed850509e64ee422253b39ffe4eec9628619003e01e4850802d083a4ecc1ed93c1275e4afa9d9cfff00f242840168083243e4ecc30c88ab102a21549e192c30c5e469c9e9c22b26b94f0622f844d27814ebe30085ff09ce13cc9d753d18f961a929e7c22504ca4d729e6c7a50a121c6a9e5c1c1061609b40ee48318376046a408c8a9102220c407253c9812605640b181aca78f0dc40d6490f924e243a9ddc62d25864f1c9dd8631234e00f430c93c50c62469c316827d25854f1e31693c325854f16112935ca787113c23093c1a55601e485053bb909a203445792c10c0217f49dd844f08b24aac9598fff08864efe2328471254618ec9dec04b07d14eee960841d1ffd4ee695f856725754ede40889230e354ed63a9811106694ece13b826f258618bc8d353b1a546102496053afa576159c27153ada566105496041d9806e0714137862b03b14eae314830f03b94ea63a981110a6d4e9e0d981910bba210c4a388ea89a315542b392bb0dce030426853a590a64e8e4898830a743214c408883101d14e7e0c888e1127a21129cec6bb05414e6e3c78574a7334e6413e827b1f654e667cf82831fa94e5e03b8092a72b173c2f4538f87a64e3a9c9c1152723044c0d6538f8d0a020c22140cba53608d490440c9819603240d65385839208d40f04859a70a2162241c6c509050a7e1e5829ea71b17543628486a6e7073c9b948618baa120a40bc81710c122ce47488b2a71720344575389839207929c3c8af270b24d448048bd923622f2431c93510c5001600280010cd6093a9c1c1070359233640888cc920718ec1f4480f901e240a458c6610be61c5a439c80f1161216e42d893710e50a6e1e5829a90cb216c49b8864a70324d442c487590ea219e4938866a6ff07240f3482791e21aa648d88268d4b1aa42fe86a4821304340848028a6fb040c0808028a6f71e3c09c85749a4701741044735819a0b8a397c7350bfe1cba5efcd2306960cf41a48bde9a474dec691833f17e54dee1a0834d17b14de613e827b04ca42129bbd1eb0506418a69bd1f7050641aa62fc28304d248c262ecd3707320e1462e8c5f0afa316a69bd3771a6e0e34636857d18dd34de69b857d1a694dde6349375871a34c29b9c0cd0dee0b8a9b8c195033a05f29b7c1bb26db041408f536b826a04e422252ad88a211849565369832e067c0be53678812107420c9018a6bb07040ec525d8396181c16e820aa31b46349ae925ca6cb422c82c82f921714d769ae91bf05d649aa8c6d18d06020ba417e919ea6bb0bbc182918e93e34d744f882b312f549769b2918da4ba0bd4185918ca4bb46b4178925ca6cb468492882f925394d7e9af936126c736542538b2aa6c3127c251848b165d4d7e25084a5091e35da9aec2b5059625729adc05500b206b29acc351020a04729abc03f01f14d5627484f922b54d169aa90e908be4d129aac46108ba43929a9c1b9079d) (ReplayFast.packedGroup 6 0x54c9f685dea95f06f42f2482b9056239a412c8bf1049529e35d829ea93b1b1414f5497917e11ba466c8cd115152363c28562a90703d408c54818f6651ce49188eca8b722ac423545990d22122a23c81311d5002e00588468323064447f54418c4e5272a18c3ed0a7150ae3c28926a8131ae43705407a72e024c9fec0a705354fbe35d829ca7cb224c47b53e191160da29ebc0d90e020b929e7c00d003203e29e6c9230f6d4f2e1e594a6a793072ca2d53af8c4e4eba9ddc3cb29194ee601f93c8a7570f4ca2c53a78b8e4e9a458c61d11614d4e1e49440a6670f2ca1849518822511a4a7c1b327dd25360e594969297200ca0446238c464f324a4d3e12665251e2e79482928b0ae4a40493d8b9251ca49dc03328551e363c693d6926f0efca03493583824eaa497c67327f9249e2e493e4923718a49e548f583824ee2474c03b2775239631093ce83ab07040ea424d838a0932128c1c504a1093e0e2824e8bbf171c2ef432187860c820f9c1c303e507be0e181ee83e3070c0f8431d87860c721b3c3c106cd0a461e2829083b707040ed41d78382075a125c1c5049507760e081dc85b3071c16c48a3877e4d4a1e7c3bf079d15862e485608acb17242b2446d8b9a11b22afc5c90abd210e45188429143228c45048939146224a444c8a3111120ae451882a832323d40c8483f91ea20fa463c8f5118d225e47a88e4905323d44144857912e215a410c8971041002e474800a904723a441140539236014a48cc91b1231231648d88c4916f246c45b48f9925e23e243ec92f10f9234e49788d2924724f449d48e1927a238245dc93d1175223649e888c90f724f443d48fb928e23ea409c9471025237e4a388de919f251c46748bf928e22fa445c947111521fe4a3887e9227244c49148dd9226237244ac913112921be493886e91b724dc46d484b926a212a405c9351015232e49a88ca8fc325343f0491f92a21f8248ec9490fc123fe4a787e091fb252c3f048fb928a1f82377c91f0ddd23e648e86ee8bf323ec2fc484b91f217e2424c8ff0bf1211e47e85f8832321240c848439096064240cc8470321204e421819080a72064029400b9026002a405c80b00150d961e0836486d30f041b4436b87820daa2b1c5c90ac514a62e585288a57172c295446b8b9a11aa234c5cd08d111be2e6846e8bbb171c2ee45d98b8e17622edc5c70bb54d562809354a90b06e4a425471878e51c29cdc5d1273517a62e785e8a847174ca115457839a515a884c3c72211512e1ea944aa7eb19349fa541583925052a02c1b728095076339941ca7e30f4c9f853f98e024fe29f1c3d327c54f060de93c0a7b70f049ed53e987a64fa29cec3cb27394dee2d7937aa70b010c9c2429d87960a72151c3cb054507860e481e083c707240f144878baa121a12dc1cd04b5097e0e6825e84bb073412e45718ba215c2223c3d3088d11061e98440887f0f4c21f4735839e1cd2240c5d5090111fe2ea847e890b1754242433387920cca19bc3c9066d0ce61e4833889bb0f5426e4381878e0e021bdc3c706f50de61e383788413072c104420583960812105c1cb041509860e6826085bf073c16f42e3839e0b8a272c3d509c9137e1ea84de8407072c10143ff87a20ffa29dc5d30a7514e62e985388a6f174c29b433587920cd2173c1cf05cd0b860e782e085cb073c1724263839a098a200c3d108010ff61e883fc87f30f441fc43fb87a20fea221c3d3088511161e9844489c70f5427145338ba614ca29ac5d30a6917962e785e48af317442bc45758ba215d22b9c5d10ae515de2e88576a6d70f4c9b545e78b9e179aa45c3d12915521e1aa9486a95b18bc9f951e187aa4782a1dc1cd287552ae3188120a753174c9d453bf839e4efa9dac3c9276952a635d86e0908b21140c854a7819e0324a1193f6906723a441980e8a94b041c08c48d591ea2352441c92f1105528e35d86dca94304141ac811ca93f06ec08c41e58406081400685fb03c9527638c83db11562492a4dc0bf281d5266a0b8924a92f0154a448206a92b192c3bb5493837e047aa48c69b0d3a185aa47c05d085952363fb82990359522e02e864d0801522605580a70051521e1e48749020a0cd2a42c5c710121772a41c5b10bc9520615d82bd163951fe27f84f30a164562a3ec78f0b5e1f42a3dc1b1071204a40a854799006152c2ca946928ef06cc47b81511083228c4205475a8ea2ab41608abaa8eb0afc1658bb4a8e704c43c484c90ac551c63c8837a8bc3171c2f0546f8a961504607546d8d6e1ad430b433187920414198546b91de24b6497892ca8d3171c0d985950bb9519e6ae8d65099235aaa32c44f08c24352a31d16909ea4cfaa30c7e30f99503e01d80e9281e0f6aa2fc3d50a3151762e9874f07e614e2a2dd3d70c8e185aa2cc42d086211c4200545787a61a1430b54518b9e51421bec3c706f951560c99453833a045aa28c1bf0bc921a644b8868a89f20c4a26c1bb033a05eaa25c0cf09c547862e885d309b9191e32586470fed0b5e0e382d689c30f5406784e0a2131e441be5105a3c244142779108a3c3141c27a91e0a8930f5427054478c76012ca22c66100d2510e484881f91d2207aa20c105066d0dfe1e3837ea87f0f1c3c8837ea87b04dc0be543b8d0a020c13054398ff21c443d842a187960a820f3c1c90c62)) (q (ReplayFast.packedGroup 6 0x3adc1788e9b05ee38e41e383b1076605bc3e388769c0737340188ea9115618ac7014ea190663734018820d0c56076c42a88ab1d52380e20d83db09ce140427484f909fe38e47528ead1d6e033c37a944b0ace3a842288e032bd305c49ab55e78f8a1cbaaf1cb6f16da0e2c5bb55df8ebe2bfaae9c7cb0769574603b825aab9b03a49d288f49d63104431d804b07d53a5e3f7877a97cb102431d943497c71bb406384ce97b303d41da4bbd906608341e383c905c20b7c9df955d0dee02f47528e391d6e13dc18780390c524e840ed48339066396caf18be307920f2c5f28dcd006257445ec8bbd2bbe0a9c9ae48779d660a247014833aba6573c7498be31d6e3a5c71c8eb10076142cae686e905ae20cc43b55cf878e0f2417082df0bfe00449c455cdab9a0bec7494e979d6e0f1c1e4955d2b9e3a4c1778e972bcb2f9c1ac55e3abc6189c75b55e3aba618ac72d55e181ba575aaecc7c707653ac61e383c9017a02fc16f8e9297c7373475895d91cb600c47548be30796108c11588f517962eecaefc855103e0acc03555dd834e066408f55db8dea512aaecd5d317c6573aaebc1a703320462ae7ceb707923ac45f38aff06b21d8474b4be78fde1dd25f1d5cf17c52f967548dcd08463ac25f1d5cd1d260f1c1e495d71cb60bac17b82f905e23a5c71c8eb71d360d646e695d117ca2f8c07a872507692f967548be50f9213e47564be5878e2f9c1da8173295e3ab42c98be4abaf573474983c90fde574c75b82ef1d2e57563ba8358aba7069c0cc94ab023157361e383c92b9957461158eb0ab9f0f1c1e482d31d26573617082df2aba17fc37b80111c724e2475b830f1cb5572e1ce8936ab935724679838b19d957261c8839d1a5d571e1c580ff0e820b4c19e831f126e21fc44c54eba9d64d72ae2c1cd03960a7237dc6ff0df5570e39f82d306820c72ae0c7870f65075601c81d4ab7f022c0d78152aa230294a8855bd898210c2addc7eb0db9559e0db80a32ace1782adcc031044e18a418295b780d2487c0ed55b582861e6c2ba55598e4a1de2093c7fd2ab10226044812702a556ce094878706d156c63a88338ab5f12fc9ca55ad836e12b42f055ab8e8203fc19055a99106223a48ec88d1239569e31583daab4b51cc3db4fc79f8e08c411191a89f8f40041128fc6ab3b1e1ca4053dd80ee07349ee53fbab3a4fec65255a38e7e0c82ad0c28304fa419aacfd1f304f643caaced3fb0d2e36e2acdd59b25921d8c9a8559b8ebe1d94966436b82520e5c3c3836a829b052c0a6904ea6ef4ddcaccc27d04f643a2acbc1110a75565639e876aa65350a422884612651564e06b80d303594c96992845121d156462698532ab1f05f4a1e813504c156362cb85990b222e62ac5c00d101956261e381370359561e09b837e9aaf2c7c24d8d5690c3097c35e8860890b1b140578484aa9f03fcaa75585aaba4632ac1c0772b0319ec12f551b875e546a1b5c88b06d52c8e24684a7093e2c8a6d1c4a5091a368aabfc137221155f619e8b0aa817442437b87308b1304ac2c4940a83ff02ac0ff82a0aaf703c407b8028aaf3134c29b5569aad204f416f55778c5a1cb20f9c04903e5554e3629552aaeb0a6c0d28338aad34efcab482e0aae71a0c130557181ea05eaab7cb1f1ade0b0c639556d8f0a1ecaab5c89102a155a637f8574aacf11b4ab2c8c511e1558e16993daaac30b4c1b4555fa17202cc809555d819a0b7aaadc1110a7155662ee94730f6152063fe9480aaaf51cc2ef5555a9120a822b9c3d507a615caaa9c0af0541554637b9410aa9f1d0418f554d890650ec092554b823e047407b937ca9e353c4461554990862322aa3d4d702a5224641f8890aa8b00fc9cb5543901e17e2a9fc1f5053a0a6c3f5953eaa8307d4150953f834a0cdaa4ec4d327510496057949c81bf037c092553d901e229aa87c3c72a1d54ee97a850b227d54e6a3985dc90c31a1443055378c920ffaa9ac08f216d54ce9be811eaa6317f43068730aa5f18c40f1552d83c2078c00785fd04bd54ae317937eaa53054c41f889eaa4f53ac1ed5525837605daa91c19727290b6e16d8028aa4323cc2ef54fd825253f2099c133026a00a2a8fc1070a7153f61cb94fcaa3b2384460551b826e50faa8cc3dd0859545e3f187d2aa2b1d2c3fb5513886a5446359846caa1f1e541be86fb8df61fdaa86c04326fd542e3309509901e213aa83c89f11e61782a82c1bb023d540e2cd87fd0bbd54069cd93bf221153fe3f2837ea9fb1e1c1b554fb8cf6097283ec27b20f94e0e2e99382a9f31ecca7bc923113522de45b88f0a9eb03cc0778028a9e705cc08e54f191a614aaa77c0f5023953b6269942299f70cec08e4c4985360a8435f826095ff2bfc62482bf19f553ae42b88aca9d3169c2f254e78f1210d42b254e5814a11baa71c79b0af104960928150a9c3065c0d28116a9bf0f7c3a080ff0a5553760828334a9b7004417154c78d221fec2d1812b0f0a10d43d994c70ac9536641c8844a9af21044a154d5832e069408c5481a902177aa69c1bd0b6a179aa68c1bd2729533e31781e2a99b04e42bb54cb8d5a11b2a64c64d07fd531e44b8940a98b1f1c28e54c382861e6c2bb54c186d6090c14f54bf9052227aa5ec5b5295d52ee06e8118a97304141ac54b7a7be177aa5ac105023552ce03c809aa963) (q (ReplayFast.packedGroup 6 0xf1c1128f191c9e1f1c5ec87328d175894af88ef12c423ba4345822b1ba91a2e383803d0d164d72383c3c71d423aec13695d91da91a2e204862d10aa213c455880f07b62f9427387570e621cbc37a87c51dbe13bc77245f9807a5894af8870505f20c147698ed91dd210240ec820d0bf2215442788ab101e0f6c3898be48bf323947508eba83b30f24af241c783b2071cb1285f91d060be477445f9ac4a1c14af883c90bf239b47438e630dd20bbc7338dc911ea0834af245f9ac4a57c41e483cb05f200f476c8eed0812394c101820d1ea6587a0e3c1d92be21c1c3748903038e39b479b85f904563c922fcd5f11e6e113c2fc8de10cd6585475f41c792061a2c7438df3007a102431d86e9038e012c11596171e3a4e2c42583db07d214142798465086e3e1c7b58f4f0ace57ba345c903081218ec37481c7078e0f241e5868b1b92012c47a820d0406081400b860504c6397c335844f108e39c44598877088523d631d81c7089e39c4b0a8e5f0cd65814423468b8dd20f1c1e483cb0d1608341158203040a17e400b86050cd6098c6e8470783b257c447a8f351d063ba401e88750e0e3d9c10684f303b62154455887307b523d6af888f51cda3b6479b81c1007a21d43838f2b041a1b9c27981db109a215442988ab122624ec38d961b0d1a212a47ac40911ea21d4383820d275e3a1c7b5803d09e657d6a9381daa75f1c1c1068875081218ec1e383c907961a2c73b86e709e64ebc10586050c0e0b9c00f80cd04c638d472f803b038a19aca2d83daa75f10241e383c90796011c00b801905ce3724306893b04c6229472f81c52c151c1e1e383c90796080c10280192bf91a2e01e81c1081218ec0ed93af10aa213c455880f07b62f9432f87070d16212a0ecc1d92c32588cafa55f7809601a247ad5f107920f2c76c8e631dda00f47298203041a3d4c47a55f5abe20f1c1e483cb2c4258947318eed007a57dc3028e53040608347a9935d04e257d27a9c20d0c763d4a729d5f70c0a00f41e383cb002e098c6ea8ebb0456394c138935cabef00f41e383c907960814105820d002e3754729935d04e257dab12c3c707920f2c17082df0c0e00641055621878e0f24b105623abe20f1c1e484092c433b647478f3aac330f1c1e48f971d1e3ba20ecc1d91207240c6f74deb80ee098a481d5f11e6a102c0258e83007a3e441e483cb044609f49ae884d10aa4e2c40f80670166113c7148f4b00f2240c1058de3801a025a481c6050c6a4fa443bc46507d121ce2038f7683b3076443b8df3089e3784b0a88730cd63742439c44f1bc217e437286ed07920f2c439820d0406081400b86051bc611142b3845d1bd521ceb0a803d2be20f241e58ddd1ba2378c204827126ba215445583db08ba11842738deb2c32370a2fcc44f007a586c0e385f9109221cc42b8903041a587e13e935c920757c41e483cb0406081402380170c0a37746f0844308121194481561babe218ec6ee48779b9207660e395f1078e0f241e581d9041a08ac10182051cda3a2c7438047002e18143038635083a098c72f866b089e39c42218465120621ccb0d85f883b357c443b81d91cda3cdc792d61f089e3c92b0fc41d007a57c4b0a8ebf04e24d7442a884f103e203c36783c90796197c31a820b2c3b011c03441d983b23a1c2278e710c76071cb0a8e5f0cd6581442386e52c371bb473b83c9079611742308e7f1bfe1434b0cc56700f2138c22280190c0a082ab02c0330822580602596009ca700cc7294f1d8062104471ec04b2c21076601883c72c0a07642308e5311ea4d7417b82f104e238f475e8e931c0d394e208804b243d0766018841100963b3490f83c711ea076417b82f11c5a394c7498f1cac2f00c420895f3809657cab02d6052c2a3d3c2288ea51c5958561e383cb2c271a140418262ac0b1184227960500ee020c70c5605878e0f2c12d4f53909e203c767c6cf0cbd21de1e383cb1e763a2c7cd803d083a58147678461089e38c47a9807910ed5846456960f904201a2b02c04b2c09583601882f911e9582e31d938b1096240c339866b08ca110c7a75609aa861982b03d5090cbd58161389603a43e4d72b00c81f00d157fe335884aabfb181c17355fb878e0f24747550b8c42542c47a521fa43e01a2afcd21f26b9254630e875f12a157de12d8ebaabeb097475d55cd817e0bdcae655f3903601a26bbcb2326c235dc2488b28abe30f241e58f058c9a01741054efd9dfa3c147bf87611eed3c163b287631f2d3bf677e8f010ebe3c12af7c3c9079610fc22095ed8c0a57ae00b820aaba319e49f14eb788e24e3a759c56727c521d61e383c901b21c0417340018002000c128887505b13ab658f82a9199d3a961e383cb2ba13a861e383cb29f53a6e133835d18c53a4e0b783b0906720ccaeb4e8f8dee0b8272dc62f282520ce4198e5b00863a3ca958eb29d1f3a3c7508eb707920f1caae8e930fd21a247528e9b0f9e0bd43d38cfd16ee3aa61c48cf09d4b3a3c1e383b09d1f3a841e483c72aba3a4c4198e5b00861fa41e5937f0bfa18bc12e8eb31d1e3a940b987cd07653a963448eb70fd20f1c74d87cf05ea1e9c1ae8cf09d4320cc72d8e398086079a701c357023d37361ab877a977b05c4a5948778d0a098a419c877106608346e680311c062154315935c90ef2ef47498ea105f2) (ReplayFast.packedGroup 6 0x7ce31e81f2902f205c4244d4586460b8a6a1c1070a693506040808306fd34d63a99596997f00f40ee45ef818e0bc416c85ef03b9216e01f8f1501f11fd61e38173197d17be438884c85af1fd442681db0bde17ac16b885b03dd1fd69c088710fe934962278e2c99af204c44c4cbf8f920ed265ac7c505ab18b439941ed838e070c1e383c9079633a46778cb505aa07b2658c2b703e12df679281c696d30e2c61d4873914224ca311c4f71cc637fc31188731c6a39a417981c7078e0f2c7528e5f124b0d74492487389ee37fc3118e691cc61fa41e48cb105ea3a2c73d8b6910e60e441ae82d3070a397c68e8d251bd6144c3e948739cd20bd47458e7b16d21fa41e38199034232fc28885131cee15d473f85e501ea350466b87d310e634d41cd8b7c9a830f1c1ce83a916f1335e6a18d450b062dfa65fc3c7079632fc69882b3161d2da601f84e709d213e473b8e7f019e2da2658c3c70c4639a427b8e631bfe3a9472f835d038e0f2c492c28f196121ce2aa87c52ba239fc2ab8e708c4713dc7318dff078e188c7498e348c4737fc43980bf19ae24946a08e8b0dd20bec3114d41878e350266bc3c7282e335c7458d4187661f243e38e7f08ba3a1a66bc3c711d205141d846238c4e00ec1e3871b0f3e0edc0a2817501d639fc9d1862311523a1c1ed8457089a39d473880790cf23a0c221840908e239b2439c3c710e639fc0ba83b096d305c407c47f583de17cc16b44f789ee370c6ff8875078e0f241e582df2aba0b8400f860d0dee098c72f8b69076639dc71a84f50fd20f1c3fa83cb076205d49bd8e7f0a361f34ae88e710aae350466b8245191d2da61e3860d0796098c72f8e8b1cee38d427a81c71cd20c3414783c7079632d46588cb30a360e2c1c48cb90b6e2da26e1c3c7079257ec17085ff1b86504c7184dc3878e0f2417085ff0492370ca098dfa9b870f1c1e482df05c217fc30683cb003e098c3728e1d1e6a142ca0981c70386381c3358dc31c5224ec31e945a9c3b57ec27b8ef11c3a38b41e383c905c217fca094e1d90ea071c7508e5b1c3a381c27995cf041a370c7148049127618f414788a51e6f4e040f84f358c4e13dc1e383c90c4a3a3c778ce8b1c62396c7cd44f78c563cd477882491e6a37ec43a8e1d007a3bb427b4f35878e0f2416f8f2b8022007c04b4f25841e076a78ec017012d3c5600f80949e1b0f6c466c8cd099d3c1e3e586a69de357ec71844f7861e13dc0ed4eed841e071a772c0bd281d13de27b80c1274109261e383c92ab907b60f6824910953b7e14782cc9db3012403447198ec21c626f5c3c7079619ec6f54ed385124d7275fc0672886197a75dc9010cbd394e15482bf1999393e31d865e906705bc04d41e580660f6c40e8066838f20cc0e381e5046a57726fbc67328b250726f9d601121107960e583c9079607926f3cac3183a0acc61d4de1841600349bf4ddd8c0a1a9a676c3c707920f2c12e95ed04b5071e0e38be78c3e18ac74141c7838e20ca5ecc3cb11eb2e7c1598ba690ef181434f487389f239ea383c2cb056e3312102c67927d1071e0e382e90fde081438388730ef6069c0cc88f5023121ce1748aff0c5a57c47368e830812589473188731c6a23d473387651cf521ce05f940f09ce13d439886f51ced1c1e7418e8b17ce2bfc3af8e7a840b071c17495f10fde08143838f351e761dd4af88aff0ebe3cba383c3c907961c1c7cb8be710e608341018359008e37bc780840b2b7121ce01e81db10aa22ac43983db09fe3dda423c50b29351c1e3f787070eea102401e83c915fe0d6410681db10aa207cafb8df70ebe379a383c7ef0eee3bf457f468b8ec22bfa102d5e1038e0ba4af88707040a102c3458e4f034e1fbc29c842d1eee340429089031ecd1a2e205804b007a08acadb42058e0a1a2c01e862d05d257c41e38f35045610740ed8855115624ec2738ea11d7e08145ec884710ed081631695f107920f2c6768f070f8e1ccc1208607040933b61e3884786ba10b46764707abe237bc6ee87050d1657c41e383c907961024423820d0e0e080c10280170c0a098c2168dd106ba33b2423c4092c3600f431681c10fd206841e483cb03b6213442a884f271622ac40783db17ca139c3ab872f0e621f1430386e50c1a1bd4105884b0aea011c00b83e9088a10dc6f045f98c1a1cb2174d6252be217e47418e6d1cc610241748e671b9200cc02588471d160bd473481d9041a37cc3e58e7f0a0a58441ed4df3878e0eca423c5f92c4a398c1748e67078e23d471a82f3108d23d631695f11cda372402580331d06102431d81a70fde14e473d88f50f8a39fc27c83db114a4e2c1f585211cee240e37a80cf0a22512247ace7b2be239b46e4804b00663a0c204863b17b2240c4528511271639dc29083ea85d30f1c17782e91d16211eaec8e688bf30f1c2fc868b05e20bdc38388470c5a21dc1d988f49bab139c1ed4bd9abe2240c27383db08364c3a481c3c907961ccc397860706ae081247ac03d2be23c6478384091e22376478e83db09ce13a439986f51e1921de01e95f10f8e1f1478c8f071e2a102478884f907b63c746ec48478e0e00f4af883c71e763e5c7908e57081237dc025961107b6211c1da8f7f0f9613e47c5484782e605bc7c5845f1c611c1e1e483cb041a08142fd86070e0e3e5c1158df68e0f)))) (q (q (ReplayFast.packedGroup 6 0xa842e785d10baa10fc9e285570afe4fea2abcf510aae3db29e2cca31b6e0aac66f44539ef219742e885d51bfa395472693f108a639127bcc65d1f2e396c6fe4f5f8a1a4ef2775c63d0c764eda6ffc5d30baa18f431d8eb48cbb19747c5865d0fe21b742e785d10baa110421f80170c0a4ffc26087f10dba173c2ea842726be11847af465d9ef24e8432e8dff1dd53dde2e785d12c3137fe27893c510a6244caa486212c0a173c2e895f91eee16e43cf84511e823d5478586e709e637faaa4c4f109ce00d43109549115a215c9e2c0350c4209ec9e2554987b61064aa4465d806e1972742c5d30ba2583a32ec4610cba3a12a9ec7cb0b7d197632e85cf0baa116c2288f3f89823cfa32ecf790d92586c9d084f108a239cc31780432c0a3d0427994350c3a3d149c4875f0832083432e953d07b5586e7bc93a108c2586c22895f91ea9586e7448e391f3958660b985baac2f1c5c3498664ac2318f4024821f03e1583e5998b3b09922ce29e9c62127a5582e2e985d50096012475acf3929163ad2af0c1730b9e174428995e0ac1319ec13056058a1e5162b00c673109557f631e863b2bdf3974a458e6eaa9311447a2549988120f6aa2dc75f2c11390e3e487329c77174c2ea863d0c7638eca458e42a88b173c2e88d931b2e36042c180f5172150d62e985d50c7a18ec751948b1e4d39feaa4846c8ab717dc2f88e7e8323156c2ac8190a8330124a2253f98b9e175425e53b78ba61754755948b1e61478611595f69f6f174c2ea8eb929163cf20a5c5d30ba2052a7ccc65f0d9213027cac5d30baa18f431d8eaf29163cca7c2c0491bd93de622f8f6988a23d227a6c6f71e3703341724ef7842a50d2775c4611d0b11447a84e51a6e63bba715c4191ee937c678582f11d463bdc76e832326e537763e38e6c997f18ac65f4db38b9e174c6c384991b11132e265884a9b4b51ac3b74b9b91a62062278cfb71e9a113c27848e9ac1e2122278c1a90336046447484f11f6e3d3428995fc91d313c427395ef1c563e542e785d11f322e6c7c2862711d205c428785bf1cb63da47bc879f0f963a143738df11e3600f46d2830b276e22a2474cf990c4e13c427395ef1c563e542e985d11ca223a46d983d527f23bac7bc80bf1be2503a6d9c51909e136b62fd8ddc91d30c3c6d944f18ba617442788f6907aa4fe4a2c91e1277a3bac72886e51f3223a47c28b9b9f6e11347a648e985f6173c2e8850b0b7216ec3cf81450c4e1c6ca4c88e889e357bc7158f950b9e1744a2d8f990dce13c47c285b90b763ddc3cf814502e23c6c31384f31ca20c3401d941901d913c6a2d8f991f6e3d345cd855709e236b2a2dcf951f6e3d34a2d95fd889a3e12a2dc5cf0ba2516aafcc7c50b9e174428985b89b5b173c2e88dab0fda3de43ba85451b5957be7db84511e9957b671c87ccabcb17442ea80830d0a111aaf0c7c90b79576606e93a0ab9f173c2e8879f0b7d56e66d18d969be3106c6f855b78fb6177aacbd4f70f5d53263189412a957174c2e893a2a9370db41d85419a9321c6a6d9ce5b1d09367e0d4819b023d2e6e2e785d30ba217545cd8d9f1b6610d47db8f4ca74306a40cd8118973706a40cd811927423e142bf8b9aa7433edc7a68451276638aa7dbc5d10baa3eda6d2c4e70a260f6c3138f989737174c2e885cf1b6616442cc8da501ea2e6a7dbd3f11f1638ac2308f94923b1e2448e95629ed706e440487850b020e74ae594f70f613b6601680b304f638f6afc806a82433de420e8de881d3174c2ea8e2b0c3e3d9c71180e902423dac7da8fb707b622b44108dc51c7a3854a458ed91c093ede0198dc49f6b139c27494591c3d3dae715820d29563eda090ce231c5638cc27f875f024138362e985d10dca1b9c70f814b819e1392090d3a11ed62424455893b1b8903ae317812081d3388c7158f670c3e1fb46fe803b0a020f6c453880f01d238cc3ba875f1ed6083457f830f299e3802074cdfd1c56388c28080e90eae00ec7b3861f07b6229c4078f6b04623712074cdfd00763d9c30f8e230a020f6c453880f115a20d40748f6b041a2bfc0758e112822533c37b8e0105ee382a074cdfd00763d9c30f8e230a020f6c453880f115a208441a88a52702388c3b28e0d1bfa052c07480eb1c22504437b8e0b05ee3804a67820d1f6903ae6fe80eb1bfa174c2e8830905e6380470586f728321f1428b80d909c9052e2e985d1017a030405f8e1f1c161c0427240eb8c5a1cbc39887c50dea1bdc7138e1f1c16052c06082f301d5516e3e285b8a8b3174c2e893aea77b1bd48f053af819e137a9d1c3d527f14e8610694cf1f6f08947004fb58c5e078c11a8dc51c0a18f40248cb18cbe32c40334f9b9c2a522c7024f978c5e54327c5c5d10baa3e1e33c843e9eef173c2e887cb0b713dae30f85d30baa2f9470a948b1c0a18f43308f67883a37127a9c7fd0f6d3cee0e581c904713cd602e94c89297171c2c9870f12963c96a35876a9e2b0d4419b4ecf84623b3a778c05103e13a2e44683689d0f3a1c17c82fb1f693a1e7db830f1f8939fe267800907d539de185828503b939d63e58e6c9ce31e3c2b8493584de24d2736c67b0d4d398e33d86a29cbf19e42214e358e2e1a4432d4e318d0a1112716c5b90b86387609c85789bff0c2c38d4dfba7520b8a6f5c63b08224ef26e1c3230411) (ReplayFast.packedGroup 6 0x21a47db82472ba250d40008e9f1d2a4ffc0238017044a373c018960d109a215445587e71d2201c440580c71d4e3754a2c47e7807e1f9c0d1867b1019000601f84f10fce174c0d185d52916000433d8077101b0984419837c800318ec76d82f90ba25744a1a85f30be21f9c0d183811d8201c44068f0906ba09b4128800110c6213448d480d8b9e17440b783b90f963e541328c43188a160c5a742478ba617547cd41ef8cba13c42e985d503de18f431d8f9b09e207bc31e80e90c763edc31a884927421fb401f8815120e05bc3ba82471d3e20349ff49078c421f9c0d1837f2aba0c8c74f8e911d3a4ffc136830b008e08946e781d711d300c490f4815807e1c5e03b809683df13c442493a101d219740f78e330e2e205475c48b58542560a40ac2150ba257447aa8621038237e4018804900d2206c9c081f103e60a3418c87352b061b94b008ed08e2f1744ae88f5509e218840e081e906461c5c7db87351da21b94339884b1bf2206c11580312bed07be42480e90fda07bc3ba8247a7420c8caae85d50ba6522c3f381a3048e0dfc40a865d09e2371445a8e14848f4e84191955d0baa174ca45865d09e20db438b8e15048e22d6115803112a2388a38bc9212b0507be42493a101d2197427887ed0eea22d411281ef0cf6560c03b828d04c20db466e82470062012403481f109974e0440d42479bd2336c6ed41ef8ba257442788621038252ac0f78ea71d463a4475586e70ce6516a0f7c5d12ba213c431081c1295607bc3af8ec71e8a3d8c6f486730dce00c402488e883df52ac27885d30ba2198448089072702244c38b831906a207cc0f78bb71822304c6e98de5048e132a38bc0cd0fce068c39a955d0dca18342ff837f02de4d5c27387170f3e1a9a45ac6211c0a388c6e282150ebe22d266ece9d1d56336e18595de971f18345c6c5ff0d4d29fe01e95f490934e8407484670cba13c43f881ab1c023a3443488492b060a84490c077007e03340e787ed06461cd4309802903ee5752434c5d30baa57f2424c5d12ba239cc7308673038a1874a558e790dce03344258849120224844348a7f02de4d5c2738e7d0ebe196c38b86c90f3e1a9253fce610ba2574473987e7034639ac1bf955d064639743d2c1c504ce0a3c49740e9a742119c32e85d101d23804ae895f91ce61134740443980ee097a074d3a109e21fb421c87a501d257e453f8eff05d60bf47738f170dee1deca084a7fabf200f43ad8f650c4218b47ba84e907b62294456938110ae29fc3e388e51cda3b2253fd5f91f2a1f9c0d18f1705e23b9c7a6937306fe0c64191867b00ee097c5c68eae81d3197407447a5887213c431093a10cba174407495d10f4a1134a1a803d09de0f6c45288ad114e4e0442b880f171e336c6f88f0b042a0bc49ae8edd04da4dcc76183190cf601dc53f825e99b71744ae8862d0f8e23947368ec2971f50d4310822905d60bf43308edd1e161d5caa847a58ba257442bd875b0f492e3610a8a7f851a07ba45ac03128311eae41088b4887310e43ab93a10cba13c42e880e92ba2089401e862103b6213c4078661286a57e42268f948f4b3d942268f408873156c278862127421d6c316865d0ba203a4ae8803d03b6213442a88ab07b6139cafc87310dca10e422684ef1e8110e631081c11f2a3d2421c884a8eb71444a2c455b844a13c2293c32305c110e62e885d5087210dc68344678296156c2338e5b1ca9119e0a585d50ab617449f8844f1c89052e2ad8e5b0296156c0b885cf0ba216ec0a596050ab613c43f885cf0fda175428987750f4a12ec36d84671ee23d8c7ab875f083256e2233c14b0ab61e9425d84f108ce149c3ad84151e511d6e3d285d30baa1d6a3d2c171008210b4a09809b0bf6005c9ff45278fda144c3ba84f10fe2174c2ea84bb0db6149c3adc3f90bf6504a293cf291e723cf479886cd0ebe366a233c7ed0296144c3ba855b02e215ec27887f107ba10b420486690a4e14847c08f7d09761b6c7ad84670d9a1d6c6cd44bb8fe2173c2ea86dd0975119e7be8dbf09e21fc42e785d10baa1b6c7ad86cd171e35e46ca8d910256119c9d346698cba1fc42e785d30ba217546c58b8d1aea36146c388030256253c24486db1b65156e0a5865d09e21fb46fe80e91c5e186c3348e151c7238cc70687a50eea388c3af86cf0ab51e9671c8e3309e219a470a96051c3e174c3f687751c461d7c29084eb1b5119a60748e2f2c0a387c27887f10356174c2e885d52916381433486dd05421b3ca338e850566336c66c84c919b919a631e861b09ce144c7118e331ece1d7c70686691202248471a46698c7a070c30d884b08a619a470495e51c35156e31d96051c3e174c2738e231ece148432d8a7f12024e2c465855b1095114e0e2861b2bfd052e3f38f7908a657b42298f790cba052c3d28d730086079c6db87aa8f4b389c71787a51c7238ca3d5cf9d1f1a1eac7914db79b6e1e943d48e2f1ae63c7a6dbce271f121e9c78b8d7382de0eea2abc2e30701052e2298f790fe21b7402184f10fda079c0a587770aae1b3c7ce8f030ec232bc1608d728aaf155c2e785d11b6e15fc6dc45579f123e3477f86cf0ec236ea0a5c04303ce1fc40d593852a1a078415086190bfa17fc106814b0aae3e247c68eaf1bda3d943678049083a13cc6568ce3055207922abc1ab0fe2)) (q (ReplayFast.packedGroup 6 0x3c7e623839d18e13c566568c61071631c2658c049114a22b445393811042203c6584f0d9e1a0a0413f90da9e1b42bc14192e29e070a54103801704bd3c063f2837b06fa0a5477dc07f04bd3be614a825c85cf17fc2fd83231b8600641734ef59dea0a0413392429deb4b8c13592268bdf1bb42f74ed98fca1b8238cc61d0e313b3e1118ed892971fe44a54be78c363b3a174cbe705d13bae01c95cc9dcb126cab34eddab42567a72ac4ff1ca930262c18c0899b7188466d4ed3806a3b4a457c3c7115d3b6e05295129ccb04c4a7341fb84ee3992086c10d03f53b4601893d283e7087c0f94ec7820a3c52760c3972b653ae60d995029d6b06fc9f5492f838a24ba451c8091145052e06e814a9d571444aed4ea78ba24dea751c27904ca48ba74fc27904ca489a74cc491014606d449b94bf01753a561d98e91877604dc1c04e8980260054a364e859f8e08841178fd29ccb01bc335824e9cc3106c28083da9cab189c20d83da9c8b159c2224e3b82e603e2064c0c901f138d63a9955a9297152c4a54e0b8b5a382a719c73f063d387e03b8073053d38562ef956508dd382e2698e0a9c1b007c008816b0129382e09c85749c1306eca414e058fd61f94381946c9bff016c1fd44ab895a12ac2498b309bfb19141fe410f8fe61fac2e9810f0a7237d602b81ac8947127c25184a1167d07ee0fd83369be308b47e34ddf85860b2c6324db78a0a142c8b34405880a105c6db4dd58c7a07c26e9cdd305ee0c3c93e4dd3a2ae0be488f4dbf9b7e0be417b914a9b7f447418792729b7336e4944830f224d36e617c82f722d936de20e840b2615101620290290812405a202c415080a406a108c1c7042a08447804db38c8e4d6c1044da38df60b926cdc1cb07a2193404e48cd8a8a23326cacfcf1fe20bc48064d9185a60c526c4c685010616bc2224d798dc208ec35b820a8d7b1af430b46ad81461274356846e9aeb02042b684449ae701dc1304d078fca1f3266ec123033e5302604c12b17c52f960d9815097c706cc0a9491b85820b2c56a48cd900656523adcf552bca3b4236dc235299d1b3618782fb1cc919a63e383ba848f011c2e885d50812576432e80e9048e388c7be844f0beb4fc47a24247848e57649d0875b08ce197430f8047081217d47058e1f1c023ed437680c70a4200f478645f5848e57649d0875b008e102407483dd085a119c02384090bea399473c86db0a421bb406384e9119917d69d084670c3e00f448d88a5115a229c4658821101e17d433491e11bca375c2908be28cd31d5c9d084f90d9a15040b886689237173c2e883db09ce248436646db9b9639e4274893a8beb187c0008be50cb61b3c2fa46cd89d213e47b244bb82de5512123c04707ba57649d0840901d21d6c1239373064610b43f6877b08121b347be84bb08b23d6a366c4bb0fe2173c2e985d50db61b343b28d8b1b2e368c2908f568d9b1fc436d85d31df63c0c77c85210d9a3622483cc070a8a3022434c6f509c92126496876a8fcf1bdc6a246358dee1cb22face89045637d2123ceab0bea011c20680010fda187c31a93a10fce3a9ca2c96050a22139c7578775048e51123f3c52109d20f6c452938b07d6012c6e74635807600f42338e5c8beb546402342479d721d7c7554047808e20540f7c5d30baa57ba023c833008e108c9db4047848e3edc41980310c42000440686350bea336c023830f060a246c0f787e68beb091c7db883304561884000884f101e17d4330480d80621884767827d1216215c9e946358ba6175475a4247906600c411586210002576412393b7084603a449d88ad114e208442b880f27a6197c76782c32c16019a2fac75f276d13ee1d787d0848f197412393a10b9e174c2e885d509ce516448384fb291613bc4908f3289f74e842739459120e197412385cf0ba213bc4908eae85db05bc89840018c7a18ec41980010456205443440018bea18ec31e863509f6246c0008e9f27fe003417682fb05ee3edc0f3886885db18d431e863b00023a7c27d891b0bea197423393a1048e21a4178880c800318f431d84fb12360bb43f38eeb084617d42e985d52916205443482f705f20bc49d080011f6e3c246ff95e108ba3e5240ac1a9033617cea5d846685db17d417582ed102913ee0d4819b023e06a40cd94bb1dd6108c31d863d0bd618d432e84672742000412388691bfe00c427d8fb726e60c8c74f85f310aa4d74143880c8be718d440f884889f7119c43480311bfe3bac21184fb0ebe24ec2f585f3115a22a445388571226203cb0b935c9237174c2ea891a8beb18ec31e85f5276d336e11581da902b119c43445f58c7a18ec40a85f51f6d205627d863b0c7a17ac2e985d1102a241c3ad86f51c76139420c8ee498271c941dd49518e4a16fa40ac41909f6367c31d863d12a219740008247102a37fa4a8c5eb0182503a490c1710b7513ee31d863d09ce13ec7db93bd09d2241a27dc63b0c7a13ac27d89071f2a58149d0491b9db6522c74a49078ba61754753948b1e5921262e985d507f24ffc201961c9067174c2ea8ddf2916373a40ac5d10baa113c9f894348beb1c1431d863d0fda17d2406c03f0ba61754a4593ff1d3a005c41947e78ba6175477a948b1d3117d63ba95df276d011e115960c800307bc07493a108ce197427885d10c6a17d42f5863d0c76) (q (ReplayFast.packedGroup 6 0x11f43d28d41174e2edc1e68ef9ab364b0a77ac39b186a2d9c14a95869d774adc99b83cd060230ea5b4cb6918c73aec1ce838518c53aee62b839118e9375697f929b0ec232ac6398aff056a0cf46198c5503ea4d4a6a0c21b045e480a3d2c6310fd61ddc23987e50f9e3c0c1bf8f2d045e08c4801447d9e2a11f432b82c718e511f65d38bb907162e92239d2ff25361d841178bb6819717f47a080cb08e60a04135847d1e723aec8bf447d81963d042398281050617f43f2823503be11f43d291e121b6218622790ac8f4b3de422c8f0c88fb09ac14082830bfa11643d29119089e42b46b9922488e71b3c2398e9b08f91c36230844f20b91a363f2958716c60e6c638447d8bfa3db4230844f08b241648d88fb5236511ce36789d9041a17f430c87e50c6208d479e87cf188e32b4346870d1a82478422184730d8a11f4430470d8c321b3c4ec87e50f9e32b434691191ba91a36346844f240a402496f863d083a1c34aa18be69bab17f430c84731ae650ec22c93e688e71a3436789d908b2402c90392e5244e012431e870d051e205c6ea40cb9e8217f423980cb0c6246f479c826723123aee03b825f10bb0a5411d40cb88e63d043f287cf0c6608342fe823503be032c42e91e121b6219c13f8d1920e63ecc16182ab0995217610687e510ba346436a82c3055640ac265921090bb077c971845b1ef242da065c235041a0cec2fe80cb04fe099c68c82c3055621746b9907309963eca42ed1fb09963fa2065c20d0bfa186406590111e8a3df431e9231051e3aec79947a59dea35cc78644739e821e9442e84731d3708ec293c5ff0bfa17ec3f28f0106460b8c00c813b04160a541bf44738f4a46f47b686d523b608ec8de85ff0bfa17ec3f987e50fe23be48c48527233a0d7474d8c390fa61ca4179910d10b641a422891d308e635d436382992725216e0b8885a9d370d745b48e9b073a315a7b6cc471fb6318242ecf410c661e9610685fd0fca18c411a81df0f9e217479e86d51eda1e9483a91e121b6425481284511f6542560ef8631046a217479e86d51eda1e943f2820d0f9e41d486d85fd23c2455402485ff083a444c17a830d22a2114484a905106a21cd28a8c20d0bfe1864869927722a202cc39a81e506a6459e38a8713195d455656182cb1875444e997845121ed436e3f28f78a0eb186499b902b009210747bc90db01662b6c561871503c93de638b8f788f4b1f943e785ff16d241d488c911322aa1e9422890f705ea0c3484a8f1b20a1455681f82f5061a3fdc78d8fbca23317f42fd847328761b1c9fe84428f4b17fc2fe8d731f6a444c3d2924f05ea0c3490d8f1b22311e9614787a510ca5842889d32f05ea0c3493b8f1b22a141d699b82f5061a49ec78d91549edb1f943e785ff0bfa1fc490892171eda47849078451089a41cc9098f7900ee097c04d8297026e05ac1be9589064a3fae06882e29ef30dfcac3813f01353db65b482f5061a47f478d911296d3312c5b48c3890bb1f9431887cf03be083419d861901964bfc808841d0092217497186d5017232b47bc81e490bb17f442e92311e8a478496e84510e2e42da7a2cd732876219e85b845125b921761478f33099621740598867216e24bc04b807925b93d067a08f450d9e3d9c10d82311eda0a0413591731e0645fa7b6cfc908b217f46238fdb18c23d5c7b64fdb870a31c27b6d177089e47848ba4f678bfa2ed479c828104d645fc22784591ae646c48f091b29e8b3d042fe91bd1ece3d1436a8f6d1e72099c8c4807704be1b14224938f23a53d167a091bd0bfa18647a28f3904ce4624781807722f6097c31e828d1faa1074b088ebb89964e041618eba899700cc20e80492c22132c0334f459e82476c8de85fd0fca3f6c3e98ba11e8a3fac5d2907523c2474c228916720d147863f284731a82110a8b3c07704be1b145d5938f23a610d45d885af013141d68bd918906fe0a3c0cf829b173d3fae1c28ba69e8b46f42ff85fd0fca3c0c8c48f4505ce2e941ae919c9fb73d047e391bc9e833f6c22c8f409fb71f9431887cf1e821b3c7ed82811f8e32b478a821b0f4e3d5c230941520e93f6e7a086cf0fca18c43e78feb0506306c10d82311fb63c0ca0a943698371a5c60d4feb8d9e17f45da821b04623fac903844f08c248147da906e9fd73cc43188f5705ce311c8098fb905f63faa7dac47327d13d063f286310f9e3ed47a09017a02e0af468c50179a320b047cacbf5074e2f2a7a0cf310c62186497f91451efa00ec28583db114a229c9c0880f1e823e54904863d1e660aac32f4fb58fca18c43e78f311f6a3f1c10d90171e2a3d5c90b9113061a311a80bcfb50fca18c43e78fc7058e195c3f5877518e53f1e5dc8ba1073a2e9a796cbb91f8e2e9409b8f2c9f8f0e2c5d34fb59e822ed47be863125fe3cc48a2803b0c32142c1ed88a51e824e047ca92091e663e6e15b8aac9f2b3cc48a2863125fe18647ab82e7108e49a27bec41d2021211e17d88469ef31c546234f6d976a3d9e1188fd49ec7306c1d08bf09eaf17fc2fe87e51e063d16780837f064603541714f418462404268ccd19074e0e8467c4d199a320e646b84f3d8fca18c43e78f1f9e3e32b279ccf39050209fc8344f39a0b20a0c8de4f33ac224042781c5fd0bf63c0a798c04303c13cb65dc8b4507462e9a794c2950871) (ReplayFast.packedGroup 6 0x3c0c3628acd1a823d5c38987111ece07945f58403092a1f342d884c326693f6e9a887e51a823d5c7ed91549fef1f947edc7130e223d9c7ed8bea9ecf2b3c1658c6897bb18c49a885fb1e620784a0a916b001a43cc81d80b3155a2b0c10c82fb242a370c943421797ba085c31887eb0eee3d9c6554fdb8f9a16dc04c421797ba085c0654f9ba90a4f7c4514f959012541c4514f29a886019a173c0b701723eca10bcc711b4a32ac56b85fb0c62085c11a8c4706760e0c3f282b3036a201461883cf0d8a227c64588f309223ca4173875f0e221c4c2f08cad192632947c9c5b10f993ca66d28cab0c62311c75d8d071e521c446564217988e3cc45da81e1043608c4006903f1fbe085c7de4f79a7d24c6a5eecbdd1ef1024e3f280929f1f1b142604f798c621fac3bb8f571ecf566c2688f638ec24d327abcc731e8b0b2c56c4f4182d2026279ec7e51e06024e0fa82951e2a1f340ba80930762007c03a85569e2b0a543f287f10fd60ecc1dd813702d23c549dd4f338b661302780cc3f192e1c4464a4bdd8d1608d431885fd17ba369436a87e51e060a3436282e71e5a0b2c5618ad90e221c4c5f58f01159d3cb678186c50fca30ec63987110e262fac6348f018f9a16c42d5843f09824f9a5eec0cb1b4a1b543188f010f3e0eec0ba8f2917ba2b0c3888ad897bb0b2c5ee956e9e5318c42fe9337269e11347da932e9e2b3fac1c04f039e060adc15a8ac89e07308c1658ac09e031f945f58ef58f9a3aee0ba80989b7736ec1658ac30e2a2b3a6ddcc3b0e2a31a26d2c6311a831fac3ba4ce19f362e7a65bc23128490b9e90b90f7207e086c05984ca842f0bec6e18ff68197032c17382168f4f153c346cda50bc111ce0fa8ec685cf0b9c31891bb050232dc638863123761f942398cad0fa6311c7b6868d07362d8c6c487a6996f0b9c31885fd196e11848334cb78da647647da87a7889e4742173c7e50f9e0b9c6708281196e32b43d391f4996f1f943e782e719c20a0465b91f49a331cfc3b74ce3889e11748e74ce185ce46ea5f8c2bf05762fc23d0c49b19151a2e3458ac9058e2ab2345c2c905962e9a173c7e50f9e0b9c0ef87a1050209ac91782830d1642d23d0c7e50f9e1e841178f3c996f1e9c5f54c1ba8d617825f5cc750f470b2c56d47a1a5fa1fac1178cad188e1c443ba8caa845f08bc165869115b51a2e2fe90db1ae50b9e17382830502505485a42e78bfa0b9c3458fc7058e3c52345c68b176a113c15692db18621b149f4875988c242d2345c2c70d222ee2173cc71045f1a4463a421781964bec345822f0fca1f3c9a892c906020f3410b8c3b1a32099c1558ef52499085e96483cd0fd61ddc9a88f8f1f261f943e785fd0d56306c13f826721e6493403b8f0304be4854362821717d62fd45f98bf10f461e843ac87e1091e0b9a60dd2c9079a1fac3bb8c732b364d22345c63123e508be06592fb045e1a2c8f94c198e7e245e36b876f125a245a5eec71118751a2e3f287cf26a21a2c68c82c105862c841d38af88d1717fc79e868b05962b6c1ce8ac2923330741ce8c348d1731d461d830d05ea1c448b5928718e60d4c39a422f8fca1f3c06592fb202e08ba23ec2c105860af4559422f81964bec11791f288e70e7462342e792321b5a117c7e50f9e3cc49a8916b061a311c7e382c7045e0b6e90a8219207508be7818f57249a0b9c62b835d250d032e2fe80cb08e61b3c345828104d60b6c3188f39234245fc03b822f04be0a5411c8f6685b711cc065868b04d60a0436785fd0fca1fac3e7877705b63ce48df91a122fe01dc3b0822f04be306414a823885b71fac3bb826b05020a0c3678bdd03be350416d82a708fa08fc14a8c1a88fb3384671847d196d306e91987610d2e36ea16dc6010bfa35bc67c8c1b068242e49198d2100ee35cca6e810d05b535065ee826b05020a0c2fe9099243a01dc75d825e983735c46b7871119f12f763f5877704d60a043678c1b045e2fc460c83450ec22f7491981051e060cda60dc26b05021b3c90e8f0323fe086c60d468b8d9e17f434586311a82468478082391eda311c346829504be020c03b870c9e2b311c786c39d19593c063188d4123422ed410d91711e063db43468c469a8318c4117824117691e9656b82b318611a2e3678c710fca1fac3e78777195a32ac34583cd0f4e3cf48d6468b8d9e311c23ec71106964a72239c0cb0bfa11cc23e8631237a3ce48d58267045e0f348c4807704be0a3414a917b04722fc416184cb1fa911f623980cb0fd61ddc23e91bd235647dc133822f079a1d848c48bf31ade08e414a87a488fb1fac3bb87e50f9e11f41338d411a320b04155868b1deb375475dc295047d375665983a719a11a2e910924f06021a2a6a0c47d04ce1f943e78dd51ec608bc6a08f03244137563f287cf05820af47ca447d8fd61ddc30085ff0fca4bfc94d8761045e11f40ef8aff05de0c1c9349145019a3c6c171810d005204fc1bf82530f4a35bc1538ce08f4b0b041558cce88fb30641608bf288e7032c3f58473237a46ac1e6877b23d61d9463944738bfa1f943f586310f9e1ddc2398dd51e7a2da436a8ebb23c208fc3f287cf16d211f415a87a5073a3bd23d2c7e5189630741d182952b0e2d3a23ec7e50f9e30ec63a8c7307521c445aa91131e52561a239c7eb0c621ddc3f287cf08e6))))) (q (q (q (ReplayFast.packedGroup 6 0x216432f52899faa09ac7e15287850609ac82b527b9d0e3f5a8edd1db1f260a0c14a843920bd486e90d924f9662123459f521b857e355424d8d6c9f27476c13591828d271a4c2458b308f4b0f3c439876e8d270afc24b8d54895712ac34980cb042e17f42fd921b249e12cc363842d17e208d40ef87a497871f947c947a5978618042fd87f30fd606fc3d29423270652940679488a4ef10d4866524fa43612ac21684770981487e3888f250bc1486e21884aaa42f1cfc4a551fd857e35b46aa8d6f036e028c24d880308de55942f04ef5a6ce40c25e1c19f1dea0a6a578d01f081240f21dcc14302720ee255dcbc315760a945784bc385520aec5e148b398020aec59544ab89561a4c065821717e2333411a86c51b4a22cc86d500399f2394e15f8afc916717ec0df88b29b4b2cac15f8d4c8957032c10b86310d2612ac26186c5199b394c58e82a715e112ae1c1833b1a8233345958b3f163a2d040dc82a70a9e2bc47ca86c50955333635582bf055235bc6a68d6d199a200c2a78405095a1b14ad683dd1aaa23ac051949697e32fc44a28aba8f4b1b143f987f108024fdc00b91fc8d27032c10b8da508fa077c11a82bd05560b0c16086310bfa1f943d28af915c62c7c362869306a2514459090030b62169c58a843f0d2a1c4c88947a5842e486c15582c305822b8c36295bc8d271a4c38887a5207e132c90b48b38d8a22ca90dcda5042e0aac16182c10c6248562fe87e515f22b8c58f8b110d8a195458987a5092a2c843e692150b4e16d421f84bf01324f9a90acb11163e2c4c24a865509861a5499a4db79b6e45b2908c2c305822aca86dc4bf08091e96349871126a1085e10b90db0f4a4842909c7eb0ef548461208bdca41f1fe4388876aa4070034a1647a58196085c86d8c7124060d5c65587a5240f0d44629823b03d231c419d87e5052a481c0da8ad6a40f1cfc6388805188e0e0c1e7889d113e220c41f831d2b860b446308381026e050c1dd8b631942162464987290c65480e5ee90db842e436c90152059e5a315419e8c72a407090434551ff8172123c5664ce1900218cc216870507ba1da435688c712610ac667082b105922b028fec05b18924f1c14d48b39bfa0fe400b80ab021e31241b8829a90cb21940f8485f90be22cc95f51e18652082283ad1e10da641d28f0d1f30daa476a86dc21721b6032a8ecc03f02313cf679e841b080e3f2a8ebc1b91f29471e23b91ab80ba0ff28bdc07502be026a8bbc4bf22a306fc9ca4fcd9f9a106c8eb50db9e061b14345823b03ee436c8a886d30d9e4764260917386ae45c6a28916b8c0217ec319942d0f92041c1dd8e090e5d454686d8f030d1608ec0fb86c50c0217ec3f591f30daa476c260835728a23d5c8f5875f23ee1f24a16872f22331434a1150db9e061a2c11d81f70d8a37f484a822f0da61b3c25f91d8845f47cc1178fd4a12b377c56550758d9e476280bcba905922b2a7fbd51f18d53cf67e7840b238511565d58455175122de45b85e09833200460c4ef586e201fc62447a786e2098222ac3df175d08be20891c6842f08bc22a82170c62032c1c187e50fd631c462387a70eee32ac1a5880525961c4479e8cad194a1f340dc88a30af6227c22c95208f4f08bc0658455188e18c46d28cab17ba0d44629873f0f4e3bd456b47a798e232ac19d8c4707062b5c40286ab056606d461883cf0d8a227444f8c8b125a231c051876908de3cf41ee842d194a1e9c6404ef5816e02e481e8ef51f613f6e87a80b320793cf63f28fda845f08bc10b8455019618c43f587770bfe1a2c7ab81df22aa3cf483a8ff7202d41d63458ec71e593fde3f587771eae3fdc9654f3da2aa3c0c3f587771eae1a2c0fa8f3d1e5a405e23090a49e5b0d041a58c4c845f085c22a8631045e40f48aa8d411eae3fdc2308fb093b306cc3d3422f819618c410b84550d1608d40ef89d922aa0cec36886d307063cb41658351158a1cfc80b81b103722a6c56a94bd045d405e16587e5079e227444f892d11e61da438987111ece2fac3e6857b0b62177c56a4f2d9e061d5c2fe87e5159202cc1a88f2d200718042ff9003202e046439a816f22620ec49cb80750701405e0d2937d200b01dc14d4f2d9e5a43d2801c19702d24e5c14d49d98c622762295c3df0a5527663f587751ead115610b863101960e0c3f586cf08aa1ddc6558bdd188e400c80b86cf200627648025017847e1b3c30c8c710cce2b5a4ecc75f09a1199e40283bf0d9e276435582b3036a30c41e786c503ea227c44c8c8b18a6231c2e6873f0cce23ea804c41920693f6e389871119263e4c65644558196085c7ed86cf0c6231c46a08cab06a2314c39f8454920b06e42a78f9488ab20141df86cf067627641c186190d562b5c15981b518620f3c362889f1132322c41488c70b9a23ec3338491014602ec22a846c8ccf199c05186cf017211bc31d841117ce2404482884b121e1e0434c4fdb8d9e2f765da8c71058a2b5a10bc63101961fac10b8bdd0eee4b247ed8cab188e400e1a58c709fb72f7431893510fd61ddc96485fd1fb63c0c8aa8f570d8a0d2c6338ac9093a3cb27edc7eb0eee4d448aa8ff71ead2f765ee8c47207618c49a88ad7016643cc77a8d4119553bd63f287111dea32b25eecbdd207608d490a80490c6218647ed90f301662b0c10693510fca) (ReplayFast.packedGroup 6 0x9361e185cd210a43cc497865f0cca11b42f88639100a230c462824d11061f841b1831c8ca32b5c319cc31056631c219bc111066d0ede7d1907b0822420a0fdcf371099075e9268409246d01ae0e8806b01234de442e8ccc80d7074478181d7048208ec0fa81f700d61b44367869117d64d3c78181e906761b1434986330e0a1c8c8aa8f570e7e10c43b484c11252514443f916b19c2570c2938ac6806b00c401a8fb280d73c0c3628693041a0a340eb81d104760a5424781f5269e07a41208403038217f430c803d26ba213442a8863103e208c45581fb00d64214228845f07b648f4924843f0ace491c274924480d72b24497806b1f663eb4812806f2866130422f843f01220d6c81b85a90b4e0e241db901083f73c0c36286ab03f60d7c059908483f71a4c051886307860cec2e68f03051a1864497846d118622fc4628883122a0d5c7ab88010e7e1b5c3f0831d0ca219c4375884a83af3c0c36281d7212a0a3410681d10c3208ec14a890d0d9e12fc86c92411da6500c0fd490d8d8a074411d81f71bfa12fc815933508224c32349cc6705962b32257d0f31f661044862435f9fd20a547ef41d7895e31dc24e8aca800f075c0038ccd0d8a024c132827d04f21a2c0e8823b052a48c404c8ebb02d245cc92185e72435075e00380930d160b0c66686c505822c4c132827d04f207442fe87e504760a54918809927d23aec0af923d086a15dc58c40078d161254043820d012607442fe8619048208ec19d81e91b7631c456b82b318621b1414a81f519160d7c0028431013213049f48007109e203c0eb844f1fc9075e20194bd047631c41598c3103ea0a54120833b041a17fc30c8f1f1e2a48bc3338664800f075ca5e8cac800b30c43628c8b03a231c4120833b0806083430c866b121a1a640eb884d10aa218c40f8005049a093c1c5800700d23a620ebc1d70d264d72486c90d1222218c42b800526b91a4e018839d1d310d7e56b8c71056630c43628c8b0bfa0d7c7f480b92486026426093e9247a10d4a5785a919410d7e56b8c71056630c43628c8b0146314c0da833b080617f430c86ab0d26122404c84c127d20d7c9ae803100723ef40b8945086bf17341df884d109e218c407892f265611b432f86651186232446285f10c72201444188a10fc2093418e835f079d1a4e64584910d2536ee6dd86cf041a3c0c14686c503a208ec14a8ef103ea09042ff87e5013213041ab945122aa3aec0b881610b6a16cc1bf872f05c236e26ddc20d1e060a3436281d104760a5477882410fca0264260835728a2455475d81610b6a16cc1bf8beb18c61cbc6dd92fe9de33bc47bc869324853de636a91ff20753bc62fe86190da61b3c814924100624d744268863125e4fa498c46938bfa40ac99a803111ca2134431892f1ef11256049868b240e1254132827d03a2333436284bf199a1b146d286931de112569038ccd1b4a024c132827d0d16074416082c30d8a2c4c24a84bf1de321749214827904e02ea321c6431de1481e345809303a24cdc6388ad7056630c41208ad719021b1425f86c51916125c623835719560d4462985ff240e08ec2938c6105c23db41699260a66f3c0c36284bf0d164cdc049535382ea341a48dc91b18dd4cde0e89336895f12bc24a8acca69f31341658ac4a66f3c0c3629095047607dc98dcdfd08094c460d892dd874624da964d34908c2439a944c8e1113540ceac984e2a03b4a24819840720394a26205841b26213a1e0e88e871f7e0bdc7fc43b9877215da0aac1550306055a910c3212b5611bc07d922119354a1e0719478a4430f7429c4bdd8fe61fc40b791310226029c03a81ac976b166c75c93ed02ad2aee5d482c315690ac655d82b1176a2b5c1578c308d1725143458bdca42b1fc43f59451037e04649e5850f2bd14846a4593f7053547be1fe80ab053511f6581834115f1085e16082c31629032e16082c3163d024e23e82170126032c4a2823f0fd609043188777199a07d414a91ef2006476c90882bf067a2c22908cd6f068234828edd1db214e09a491051ef999a1b1416082c316062be458f834123c21c443898b21162a2f0c26051e1a1520a0c96651db850609ac83b40cb8fd62514666823f052a4724318877708624782049c47d042e032c8ed823f0bfe090431880410126333666682c105860aac57151e19b4a101402e8dfd0d8a333416082c3055648528edc945042d474e02c8208a3934a1c9645101a392440417d9190a2e752bc2604da59b4a0b041618b10a2e301e404b4bf1a0d211448e94abb95760b0c15582bd155d25165f889452421335666a82c10556330266accd5054e3532671cce323a611348f74fc180ba081a7c9cfc104363f4a255c05923c111f625580cb042e3e4c98d823b08fa333436281f7052a45c48b98b2b1bfa46028b8c2170956032c98d823b08fa333436284c1199a1b142fe921b23b53e4e25580cb042e4c6c11d82bf08fa17ec66681f7052a4a2405c80b31f264b7499b917103ea17fc3f587750e463c546b8869720d14cde7c78ccca5bb4b746a6531b88fa2fc2965d1eb04d6461223ed07508fa08ec15582c305822b8c14a92cb1f1e4c2e75d94af01314b8e8f486cf23d54b768e39181a51208bc135918708224602965cedd0d9e4b268c4826920d140160539004a56f08c442cc63d2c22)) (q (ReplayFast.packedGroup 6 0x330465d87110a9e56b439f8f249d372bd45718ae50a9e48f2570c803057e37546688cc116d61c442a795ad0b364cda3c1c0050d762abc48c88030d7217f43f286ab08063a6c34e86e309121e0c12086310f9e1f3475d8ae106960d045718cbb277604140b9883095c34f148ed83af04b91e0e00286bb155e246474d869d0dc6122420188030b8e1ae42fe86ab06760d449e28c2d04ba4f349e982bf07322b8456f878315d94f4e65d8cbd19921cfc1c6891ca79b17f43f285af2056341c9f48631212930b63f28c2c9d371aec74d82410c5e1b8c24493c715c60d2c9e64e9b8d760cec1a88e9b0dc64f3424493c6a79b2bd457183a7114653dc07053c7900606dc15f8cd10b2e555c07053c5a7762b8c34c8a9ca7770afc66189e501122daa74dc6bb0c5e1b6411d8d7900ba10aa48cc0050d762e7c00286bb18460d2c0dc86b9184e200c3f58ac10936246434c8b4d1d3630841c28f950a9615146148c2b274f041c7044e9b8d721aec6138ac109360d2c4018e9b0d3a1aec3f282410c621a643e783af16993a6e35c86bb184e2b0424d834b10063a6a24ac92d09293a6e34e86bb0fca1a645a68c2d875e3a6c3e7469983720e6c34c491998460d2c0dc8ff512321c447b58f95185a152c2a28c2929da30aa9c2c93903064f829bdd5191c29276640189d8a6f3176499bc8ef11da24b4491876b0fba50e2414c4a710512f8e5f185daa66b0ebc3e748238a72208c299531b80f6097a98cc2ad1f362eca986cd9d1b061c4c68252cba40e10e49bb52ad9cca49eea8e8edaa40f481c9655249814a24be07f892e90931cfc42452478f0a04ac3d89245a9ae0542921c71515fd4906388870f17a148f61d091d6a46f1b8c3168774a443382c663492f87be1d0449742a5a4420ae41528ccea4432f141538bf2a40f099413e9246a3ff0e747cd51c9976e31cc1568c32a38f3f3c11290309fbb08941078fdc98ef31dc24f848b191146ae8e3823a98ef31fc2468c76a2f33c942ec516b983a0ab45d05101844647a287ac2310432088c8bc50d58e262b7284ec405235608ea84ad37923912f0e3948bc2a0771234589503796360a9c577502b8b5e533280bcc670566309a7facc35056631d2617cc6f056630ba7f2cae7091a2bba414cacd091a2b52412c73f0b9224723c1c73f1239055e25e86e2811306dc051808d074a166470a85df11da23c441c86a90112055c05d40e190060e9c34b87110b2e1eda06fc33b048102860458b568017022c0d780a10ff21c44005876b0ed21034211846f00c3209405d400b8b46022c0d785cd01420f144988929107e20a446388fb01be02240aa80bb08de1e043c180e100c20f840054e9b8c623a6a0abc04b02ae037c070880b2be53f7e47a8aaf177f2efc15c82a515c52efe56482ad15812abe47a8aad155e0a9c55948f591ea0aec16282af184523d647a82bf05522efa7e9c11106713ef639187749f5b42e413d91be9ea754e47a94f7995360abc5a64f3790061c447814f1f90be149c2088dbe9e2b03fc2944f038b363ae41d495a49deb40146244ef184f643d2769c4c11ba524761e1891c9d3351dc2ef4db9896236e2743d18b04d241aa71ec7a115ad36e624c8acc8c7308c4111863890bf36e431cc63910be47d26e9cdd323ba440c17d919297c74fb45f147ab80963ac43d580669b7f3a1c93d4c1992463d4a55dc65518310af680b82bd1575217e17d830f2335190e42f86429b773f4c17c8ff499c30d543bb4c318ffa164c2ee492fa9e211ba48bc27904fe418a488c27b21d5243ea5e86a4921b3334781485d9002245a411c10b09c50a661ab8776800b00143454091801a0ff2002c35f000a18bc11d809103ee0a6436286010bfe17ec3f987f10fd656f435281bf28a2251ca1685a72066508a406cb09057e3482375c39923ad1a662cc86988da3202434cd4b7114502461af80050c5e08ec0fb86c51bfa024486d8da48ce3201c2f04667900e176231ccdb92215149e6df910081230d7c002862d0fd6149c3ba8ad718e206d43628c8b014618bc11d81f518a607dc0f4824106761aac3f58cab100a1cfc31c848901220f3c44e889f1106231c91046398d8a10c498d8c808a4f001431687eb0eea0d7c002862f04761b1434981f70c5a17f47ab8527059618e426086a5037e51444a391550b4e16d43e58acf087e2b4c54d8713086a0e6c96f463985961b14218931b1595149e7ab835f000a18bc11d86c50d2607dc31685fd1592149c26086a5037e51444a391550b4e16d47b3843f18da02645aa8713086a022c86a46338b4e15da293c6c508624c6c6ef44958e261daa1b1d30f1de90d7e6668f030ca10b9e1d28b86800b180c00242cd8b2e325a126d3cd1135024e95690a7089e4272048c3830a4e3db2035c0311c79001e1cd8f9a800b1a2c0498007000a0744048400581261a2c003806b15ae00143628632800b1864049868b041a001c035849508062b5c0e8823b03d2090419d85fd0bf61b1c645829503ea314c126846101261a2c003806b0c32074424a8241047607a42fe85fb0d8e0a340fa8c71041a100c56b833b19160a54629824d000a3e8c8418ed1101a214442785f1121e203c34c86650f3e3c7c333424d81460a34355803526ba2134428884f10c621bc40782cd05ce0934059903b06be197c03785f1049d) (q (ReplayFast.packedGroup 6 0xf5ca8f8ae915d62f0c9e0854707be0eec96944af800a1aec0709037037e4e5436c87eb1fbe373457985e91d3617f42fd91ab2596547c2a38aea87c3002c07080050d721aec2fd86ab0fd63f7c11781bf0bd2373414c890507c2077c2f2810f2a3e12bc5608acd15a22b0c0528547125e0d2c26883511589043e3f583f907fa508ca528019021e143c0ae80f8895f001435d80e1045e06fc2f482990d721faca8f84af2782026447c43e1800a1aec00587eb1fbe03841178dcd120a06fc2f483e10dc61ae42fe85fb2356547c3c1490595b20acc6194783837e179414c87832782169404c843f11f22b345688ad30a8e0f7c21a930291f30acc6138c2b169a151c1ef808b217d1e0e14c84af07ae2b3a257c2b307ae30a21dcc35104150a6661282b3159508be6178ad48017001435d800b0f061fac1178dcd1d5908be00286bb01c2002c47a81bf0bd208bc14c8b111642251c1eb8b148533001435d80e111ea06fc2f482a9198233444a383d7198908be00286bb01c2002c47a81bf0bd217f43f5822f16221a5c1f085e5053218c4965854d0a8e2c5488c8b1685331e7c57c83a70e224bfc9a683bb0a9a4f0458a422f800a1aec070800b11ea06fc2f487830bfa17ec1548cc1011a1a5c14c862d0c621b8c8d584af045e10e413281d68533002c00286bb01c223d4154808d037e17a43c186bb0d2e330435c8cc30f3e17f43f28cb31baa1c4414c86e321ee4bfc7da8ebb265e0ee421a8cc891eb40dc1548cca8f0723d45df8ab28017001435d87eb159223d40058dcd18e5002e00280e118de06fc2f48c650d762b2447a800b18ea251c1eb8c6880171d5c56486b90bfa002c3c0c79f037e2b246338c3b0e5e4f042f283bb01322d542d283a9011610fc63684352159002e0058c3a87c306fc36c9394801706fc2f486bb18461ae400542a58a8e24ba005c71118ca319c30c85fb00163ad41fc8c6b15e2151c987400b938a1aac19d8351189a1cfc1eb8c6927822d541d4800a85331ae42fd862f0db24272070c0050d721aec2eb87810f061e0424480e1000a1ae43f582a50dc618b414c8d56854b001435c878107c2122407086bb0fd648dc1524781800a1aec47c878111f2241415382bf01c2001435d87eb155e2464579490591f2038400286bb0fd62abc48282a91b9a2c7a482c7eb1b9a333a47cc0e1000a1aec3f588f9120a083415691c9183a24747de8c34923b06e44048597296e0d24ae5491986ae1ddc3188240920b23e407080050d761fac55789050566373456c49058fd6373461948f981c2001435d8c7310d623d4564486b8fd637323c1c829057e0a9c7f2478185762efa34cc49319810f86633849b1591038634c83e1054e0afc07080050d762b7234cc3e101c2001435d8cb305522be21f0c0e1000a30ec1f082b315850f8635d8c1c81c3001435d80e1041a23d45df4157874e165c38440e18f06175c00286b90d762abc1f082a9054e2c4c34c8b11092603840ab8b208e7723cc46385d928d254442be8aa1086640ac58c40e185520a9c58987e501c11ce605881ac8e131c4440193788d330aa400286b9054e2c4c05288030fca1aac81d80e116421a7434c8b150a961c4c2c885d911d621ac45f95111db61c242198b19067640ac120823f013218c40f4911304d60a42384c54b086e1cfc48c8b028d331f943558729085a1f341ee857b0b6e38540d98aa0886f200c389859122f1038640186970b2e038479b8941154223cc46385d91db6152c2a28b19162a382c58b43e1800a1aec55787830bae1ae421b8c77000a175c35c815710061d5c00286b90c321aac3f5869906760d2c9028c67159231d463289c51d8e537408680a5036e1c442a781e905a237f477285e111de23ac43588bf052253941f083df18d634d426393d706b637dc3c0873911f11a6600286b90c321a641598acb15b60e74482469990061aac3f58c67159231d463289c5014a06dc388854f1dca178447788eb125a21ac45f876b119a539439f87390e7631ac1ee8c4d1a6a0d4476394dd27ae07a41ad8df7052110de00286bb155e1e0c40186b90fca1aac4148ae10d3a10dc19d834b0482319c5648631014a06dc3e6857b26f510de00286b910522b8434e86bb155e1e0c40187e5086e0acc34c8a9b0e12090431887cf29e61f32384c8030b8e1aac1a88c2d158a2b1c39f8385123a475c569854b0a8a3a9c56784d315a110de00286bb155e1ae44148ae10d3a100c3c186c90c321aac6338ac9138a02940db8709086e2464626470990061f9435587eb0a9615146348c6b0e52041c29c87cd07ba15ec70a44378e7e06dc4018ee50bc210dc47788eb125a22fc68c876b29ca393c31d87092a8520a62eb882895c300143c188030d721aac570834b18ce2b2463a8597014a06dc9bd4ae1800a1e0c40186b915c20acc0dc8adb0b2e0e74a5b893695c3200c35587eb18ce2b2463a8597014a06dc3888e150bbe0f74477892d119a3fda48cc35109a11e0e48c85d7000a1ae435d8aaf0f062c8c57081578d3a055a74dccc1057e2b92570c8030fca1aac3f58f2515c20d2c1a08cc315c6330465d80a30a9e56b408688eb1bfa22fc23783df1c6a331a570c8031d360afc5708dd519a23304388854f2b5a23bc99b892d0b2616044668cc524423322792c80306760d4474d82bf19a2) (ReplayFast.packedGroup 6 0xd447638335066604341688cd7130a2d5430b885d0dee49741d8929c99af1c4c401859501c651a400388ef139221f430b8c2506291db60f8876d22d630ea3b6c80303e21c4c66b8d571ef21654a34876d1093001c477884918991db638988030d6a07c400287e50b2a038ca34800711de271c4e4887d125a51b43b68c25044a0c5a6abcb45174e2e7c2ca839b2631335e1a6834b174d321e0f88c2895c31e040028cab194a324c6388c8716c632ac649854b0fca311c1a58c8f195a1f845704c8f8b2647fa643cc710a96165462380078696001a4dec4b90dc5038635b86b503e2001407089bd056626ea63bc9c5153526f635b86b503e20014070946d056626f261acc67086a31b2617cc87086a323a614cc6918520acc5674c2d9fea2b6a570cc930b223e6c1c18f6d0f9e04dca05485d90ba26fe6168b4f071230e242ec3830d6e1ad43f28ae110ba26fc1cd8984937f1fcc3f287f10fd651b49e481cd039e26fa616c39b070a2d4a612c383071e2b8462b4beb8766318c94e4ae185ba0dec77d837c95831a9c37149e1827e097a4dfc9bf0671277e4ef89e10c2d27761cd8ac2920b241463949c596aa0acc5a648178ff206cc40b49bf833a0e02486c7e50b6e1c843e648c98cea1a82199c1cb039e0cca415c67f08712066a35876c902f0ea42cd8711266e1772403cec1072e04a4ab547e18cea1a8a3c0c6c903e2243235ec6c10d7915760dc878083e31b1435d81f11916173400289db13ba50bc61287eb15ae028c2ae847318e2314c1df81b509aa326c07f87e119560d144038ca5037e17944a393c10b4a32b45b18ca1074624dc0958cd6900f2b5c0da8e3d0f011f863f588068f0320241a285450bc21ab648d88ee8abb1aec0f88ad7184a324c356886b0d8a1aec0f88c8b014600144ed89dd285e309435f87e50d561fac6558473037e31c46299395068a06d4402873f09121e0464d854101fe246c2ae889d195a572c6234781837e4e5424483bf0b9a508ca8f84db0dea0f74650846f1192231445087e1079e1e141c18ae119591c0e5b183a31959190e3fc870f0ed50c864988929118e21fc2378643064115761e1873d0b9a1f94355891b1186206447e846d02461574219863319411ab60f88005184a21ac35d8ad7194a06dc3628e3d1926322c05189db13ba50bc35587eb1956200c2a585e111de23ac45f846f07ba11cca8f8c7118a6326c1a2891a8d2713a48ae466f802a008c04d41f1984a21ac0f8465387522d522e3cac118f6320c2a08c7883e3171c0f881bf0d8a3d5c2f280050d861afc616869322aa194c564866f1ece251c9e085a517d62a6c569839d298d19be35d80050d7e171c35186c30d8a1fac2a0871315a2547c083942309b61bd490a843f15a6444c21a86cf2659194e16591550b8e07c40df85e51eae001436186bf185a1b1434986bb0d46194c7b389470b4a2fac21f8c6d0e221e043488435265d194e35d80050d7e171c35182cb0d861b143f585410e2631aca8f81072846136c37a921510550f9621f911287c703fc29541f18b8e1aec35f86c5000a06fca2886a303e2251c9e085a517d6026421f8691264907c60028c250b8e3d9c36186bf185a1aec0df93950d4624742448f570fd611cc9a7873f0786514440086e50d8a1a4c2e6820d051a1f9435591551e5a1c4c329876b126224a446a88c710fe23ec0f88ad101fe14a4aa784c709920b4456987030b4e1cba0f8c2cb01461ab44e28c6b08da0f8c1f295ab0cde205c0f8491d837e514435f86c30d8a1fc43f5951f2846529426a93cb09b657a4964843f0d9e4c9248dc92d123a1c14aca485d938226fc30b480786ae1c7c3bc45c78b8e246a347d4130475194e329868f10b9171e612886b185e171a2ecc8ef0bb1171e61286bf0d861b1400287eb1eae1a4c6168473269e171c2a28c6b05962b422e3c73f0932201c2e382cb03720d14568867111de24b448e87050ed5171e1e18499100e171c3f286ab159231ac0db80a31dca03fc338843311de23ac46988fb102614a4091855d098e15e46364c2f985e1afc36180050fd63d5c616854b09aa3d9a619c5330c2d30be4038c250d7e1b0c36280050d561fac7ab8693185a126423984d52a3e508c9a78f6707ba136c37a873f185e0d140dc86c50d26126435d86bf000a1f948eb894b07062b845f54c2f959231b40db80a30afa3852616c0e10596271c4e486168a670f541e88532984f044419c93a913af073c1ea87010c2d27564ea89d70c2d309635d868a8c7318e46df491d8e8203fc3f287eb11a6220c48e4bc386962e825dfc30d23d92c8e17d919695c31a8c3e74ac7958e329c2a18c9c958f153c2a38c9895832b042a3853f19292b06646854d19391dbe46789290edd2abe051892e92b344048e3491d8a52553c26382d10e052466a329112905710fc7ed86cf22251f662a285e111de220c49695ab0436346226ac4d528451dc641580ba8edb1dc43ec876c87c31f2439740e192b2255c30b400b9be23a12002c0050016122435d80e107c21e0c35c915126c11e0e3c182bf054e40dc74d88f9837e17a23c1c8f5037e17a4257ccc105522c421f0c00b0912038400286bb22a208ba005c00b07c20a9c15f80e1000a1ae435d85fb0fd63f7c81b8ae7037e17a46e68e9b15e64e542f286d9095e077c56e810f0732)))) (q (q (ReplayFast.packedGroup 6 0x2bac30b83df05ba1bdc56e839906964a9c94681570765022600286b50d6e1fac082833513ae0b4419986bb0bae03843c186b90fca1aac0448e3d15c6330c6638617092e028c39e854707be0b7437b846f196632f446188c1071a234c446852b27b6062466483690f0e33442d38ea707621f42044c7eb020a0cd419980e1000a022433f40a5821e1aec2eb87830d6a1adc35c86ab014a0efc15f82a71bee201456f8e3d15ce256c575873f0c2e17342a380ff07c6246c46b88cf11fa2224494831f2b2a0b443828e0502ae2bd43c2864315da136457441578d7606fc4a390d515d1029635d85d70f061ae435580a515c632ec6618cc7092e028c15240a58d76175c3c186b90d560aa45898b03162e02942a3848b125d006e35d80e1000a055c63b8c1f0035022635a86b70fd653744eb82d103d21ae43f987e50fe21aac15482a71626259405293c905ba2be4586838d048a0a44436888d27b60d9458c81291d4e2a8200dc6b50d6e1aec35c80e1000a176447a8e3d00362abc19d8089057e2b7c56e8ae712b6185c24686bb0dd615742a58aeb19ae2ba2044c6bb0d6e2abc19d840310061ad435c820d0d562b8c66189e713ca32cc65d849b0c2e1cfc34c8089086e2dac6628e0919ae040c200842e8d331aec35c8cc30936279420188030d561b64044843716d62434662401b8d7623d435c8e9b0a9e006c15f8df715ba2b9c24986ea8037153c40186bb0d721aac5718cb319761a64ad683410e7e006c47784951989176635d80e1000a0aa4153903715f22c0c2ec84310e7e0d0440186b916261f943558b110a9e124c6438b1700361cea2ecc73f06821adc35a896312ca185c40184890db210dc58a8cd70e422c5c6838545123615ec2ec44378a9610da577c6b909791cee58a87130e7624c43b541578d76038463b8005183e055a33fc6b50d6e1aec070800505520a9c590896515f2185c1d387110dee0b7433f83b3161a0914919415782ae1adc35d8005155f08fc6f0824082af1aec070800506760d44557848902ae23d45778cd719720afc62f854515d532e657193c71965055e24486b50d6e1aec3f582a9054e40dc590896312ca2be430b81570a96151458a8ac189aa2c5a557c6b5000a2b0234ccae3198632ec34c8aae98bf1bac91e8cb88d33332c34c8cc2955f2abc6634aef98be0afc0dc8aee98bf2b8c6688cbb18be331271ec9e9057e2572577caf515be485c57448f595de0afc47a4df7857e0d1456f409b82b2026a6f8c3d50a29375620e8fae9aaf3a7c8d982672305333e0cf8380985b1a5c0a2808f185931de63b8af3057e333a63bc2a9054e2c7a62fc1b7242d19fe33f825c9893005c0558c48985b02648744b3f9ada0afc59f4c2b800a1f825f5c65526912f76070827d04f645bc5ee90f693bf09f413d905090d754349bb4829812e42523c0c041272d1dbe62f94368edb0cec11b4321926223cc2f08187030a0c82328d21b0dd515f62be8979057e28fa2bec2c10586258a0f8c1f114820afc4bd41f185820b0c4b2410d839a072c0e7957481c30384435876c81c307c4482810d0f0207c400286ab0afa06fc4a393c1272a122432886b90bd2006c14c8c2b185a31dc2a387f90ede277c5f580e103620e8c1a2891b113a24da3b7c1f10afa06fc3c0810d128e179432885e90532001400d8c2b0a8e4f0463b8c2d1fbe04141a8811b1bce0eec289871107524bd2356c76f07c5006e35b86b90fd6135408385330a7251b400d83fc8afb00143b6810d0afa307c66b86b903e208bc6f38f2d185620a42a286ad01c215745f546ad90061ae44e389c918ce2b24626946d0d5a2172615cc6b15a20acc6154c1f86a2307c9ac4cd78fd613542998e8928da4dfc0e5823a990f0294249892e983f5434120495992b208c48e3410d83e2241408681bf03e215f42f48c1f1852153414c4c25819a57a260fc1f1021a06fc2be85e9053230a435c86ab1bce1c4c0878c251e5a307a612c6ab03e215f435c876d021a06fc2f482991852379c389810f26da0cec1a88c1e821f06fc2f486b70d721faca8f85e5012302440874c1f983e319c564849713bd307e4028beb0e7e1dac49888d5183e405c15983e31855307e56683e315a12b860d8839b079d277e6118c6718d64924626429985323192424c7c50d4d15f63c081f10ca104360f8890503e2321c086854b045d04360f8822f03e2379c0868ae1190e1adc35c86b503e200143f5884906760d2c796833329ba308c4e48c6705a2275c30b82dd18ae277c7538c6d0afa3994246927a93bf315c3898c7518c6164c3c39439270a049a424c76d15c2321c389810d000a212464789df0372200c35c81f117d61cfc3b5893111e620a42f04beb983e0acc56249df95c21adc35a80050fd604141a8833513be06e435c87e501c21bdc4148f9525720e0c36c87ce93bf1cbc4ef82dd17d5212638986b918ce2124626873f091a10da42ec1b709361782424c9c70d6e1ad44e486170d721fac0828351066a275c37b82dd17d63a9c21f8c35255d1db60f88fde821b2b8464381f1000a1db46f386b70d6a1f943f5884906760d2c79694dd066604344e48b551d8e185c612925d250e04a462b48498e26200c42e884916a22d5439f876b126223cc2c8948490931c4c4018595109251a242ec7130d6e1ad43f287eb020a) (q (ReplayFast.packedGroup 6 0x13d4a074b3b8c4a187c8f944cb843e132a59cc50b09ea4af2598cb311f7613cc7df4b318a1613d48164af784262bda38dc6e70e352c762a3854d14d52c4e2a08d86961b300c5ff854517f5024604885470a9e303a584cffd083a4ad257ecafd201e10548054afd883a105c9704af7809200c492c81da95eb2bd427484ff26852bd69a684f326751e0e380878295db42540704aeb95d62e0463283931a5d2bae575839f07123162575cb57070e2dea574d0b7246209bc8de4ae7ab26137a571c4f322b52b7e095858317c92b7639f831c95833ec420590c293c351c44f0910895770f442164aaf81b21462553c787025249143d948bb88c622ec4764a619d724f94a7e4a53aaf216fa126c39d049a2b824f9c4890dc5279643e8d90925f1354619491f9006487a466c8030a8a306c466491d85c6184c9be48b7916e38ca48dc1bf06a24db2449c3c10e7e0d04169891f1112224c486ce3311fb06241b448d5836e2352093c70f0a96164c09348f5a852117c99448d78b5252ba46ac08b0b3252c2126c5a3049921ce439920e918710d486448c18116124485748b79d162202459c38f07222e2241ac835121511ce245847286530904194823a911b12446d0486d8e221fe40da834b2b9621ccaca486b8612455a383c7071aba0acc66c42b5962a2ccc15a8ae890bb06e42f048278af216ea406c8270bbd1a36401873d0a8a1a323d2c3ed1c691e0e06c84e288fb1e0c23e8b1e8f071e0c1a5834515ed1e0eabe8afe892b0e8c39f834509291cee3fe8e148d5b0acc4f945e78326179a34cc40b26251a5e25991508d2b0e8c24a468f819e145233fc01300420252338cfff01664282333d00d016642ca190c321091a127c52346518812393a2ecc62d0d3d109645b84248afb20141e7455da4fa0bc48ee4559a366498417c92e48a5342cc22892d889b7443417d919c89b31bdc171449785f244a224ac8050f49122e20c841b201d11ce978841d201910be813841d26610fe632283f887cb0e141cd839d16fd0d961b28335866a0f942a28a4a86cb0d9454943e58a9e0cd20abc34b1a51043e08781570a8e15046a343e3a85a191421643659502150c529433594f2151c527433383662ed2190ca610916293a18bc1b1073654a457042dd8d22444a15ec67d08850a965188991073627e20f8c07500e606b200dc01b01c207c435d89448523108c9bb4245857a22ca0f8c01b1fbd02c6006800f0161075e02b83fc830f00140f140a5a302099413e81d6812330542a18c10811301fc0d6401b81c21fac00d8ccd08e6091404482bf05822d0458480e1057e0b040df9395000a1f842449451068a201466686c5166215f40f8942f0d562bf41cc80a510fa02440c38b390a822ccc4a393c107762d0c55380990d2e54d20c3cafd000a06fc3f086c301c21fac083951f1d6a1354a1194a51666485437a80dd2a1a1c4c18b8bdd1f5902463f0809112362ce2052c89d11862b841e78aa7030e16a42368435167502460df86c30fd6041ca8f9423294a48544354089848a06fc00280e1003615f466681f1285e1fac23986c5014a0b0c0658b1316062be404894510fc202241488b170a82085c4a393c10b4a2c845508b19074e531a148c6950d7e1b0c36287eb020e547c26a9423042e485437a84db0e260f92044c0e10d2a1b0c3628005123a022414a938f0d1e4c92048c2c315f20d0439f8801199a1b1458981bf1b4a024432a8b170a8e1ab2052c245037e0014070801b0afa33340f8942f0fd611cc6b7880d20062c743f0808d052202942a08d5d128e4f046b883bb01320e9c34b90b6814b1afc36186c50fd602946b28713020e547ca1192150dea136c87b843f28c90a4658e81bf272a02343f0848928a21b146aa80a30d7e0a4415282dd0ff235c42d394bd1ad610fc04c927685bb357438980ff0a3e0d0439f87e50d561dac48d89311252230c46a887f08da14a4aa78433098e519c1698579028634e2152c1bf128e4f046b88c2d170d0a460df87e10d861fac0528d650e26041ca8f9423294a485437a950d2b3241aa122c00501c2006c2be8ccd03e250bc3f584730d8a091415f82c116822c2457e8b3f0522152c2a28b3309aa2ce2148c3450582194459f4245800a038400d857d199a07c4a1787eb08e61b14146820d048a100c14882c301962c4c5818b1b15f20a942a585451582085a152c3410e7e0f0c24c85cd10060b0c3f286ab054a246c46188ef11fa19c43338187036615ec2368aa108661564a668b18854b0d0439f849910060b0c35587eb162e0c8426a876b0e26085a148c00501c2006c2be8ccd03e250bc3f584731ade35b44069003163a0a442a5854501490a461a0873f10061b146aa885d11de24b448d876b0e260292122c7eb0036038466684730d8a00143558da526be130c12282c3019619545818b1b15f2153c1a08abb0d120a0c13e90d9282641d2122c7eb0036038466684730d8a15f400286ab1ade35b44069003163a3554401854f0e7e0d048fe95ad07be23bc24a80a481231faca8f80910bc9055e6a7853f1abd043e6b38d490a9a3562048c645012102963f58a411aba359426a942e81130384002920724064dfa00dc0e1000a1fac35c86bb0d6e1ad400d85d7037e17a463b8783021e0fe40528ec706a20414199833501120afc1538e3d15ce) (ReplayFast.packedGroup 6 0x1dea138d46d0db90856179814716d907ee6118c21070a30720edce0509ed07061e3819903423e5c1d983b11cb637da0c1c94908b6115c877412f825e458c27a933a825f1404349403989e238ac0e080391d02119c01d84f10002187c1ed88a51152244c0978eaf01ce3e340c187191dfe08d40ed8f492bca3e2c76484531f11076e01c8e8108a2113c71394ad1f1104be3f881ab0ba217540f4812f00da11047a48451089e01c47138f89116a3b220e0c0391d02119c27381c109ea076c7c6412f80723a04233803b025e070c7c2880a83b74ef47b2418d816635fa01cc18d0d9237b40c7862b007213c42ad80012c0e3b420c6c18d0b9e17540ed84c11eb9076e2e885d508924fc47a441c189fe3dd20c6ce271ed23e2c2308f88831714847584039831a062c01c862d04f2377478b418f883a13c201cc039031709947644039807209ec71340399f1a063c187812f0316060c03b81fb1dce00e443882d906b6070201cc30f007218a442681db044637b20fdc07706da0706b04818c831f062c726827b0976389a0c6c27d1f11062e13c8f16825f030405f812e83071ba4373812f9dce52ac7b2412d8ffa3d4a07ec0fd225613cc89040fd8a1613d493f40e581ca17b42f58865049d03969ae80e5109a17c4431824e81cb07ec9ae405386820b4c39f87870ff21c444868879125224e46c88313241e1da43d887af0072070427e861b01fa223c760836906ce062c0c4818d025a04bc33582711c66224c44288890c6e060c32c822b042a0394416882f11b6165c2a8884b10161bbc2908052830700e49ae8855282e039207ec7110f0e1fe41698341121a24e43d787b10e7e24a43b4861b10f2364490783130072037418f8183126e220c18e8e33042a18f407d818f01fa224c35586cb106a40dc6b686890db940de0df8118906b13f42cd854f01ca20d432f418386820b4c0c1490d90fe222c486502d85a63b0407189e593ca223a470c139037a16a40bd45878b0e24f2468c8e111a140ae393871f0c2d409e1e586c30fed405ea3686e0827b050409e500d891210a2805c60d0e65400e083949e9ffb04e40dd81789feb551c3d84fe58f6253dc2be4fdd82861e6c1be4fdb8e8e50c209ec13d00511e5ea7c83ce8c67050ca7145e78b4e179c31947938f261e5c30b4fc1810211127dec6050d451c6618387189f77010404a4fa5807e3e927dac50f2895236646588d89f5b1d1ca114fa582de52ca5dec03f17793e5613f835d051e50ca368c1b90da13db61e487490fed38c60418e309d0f01747b640219d0e09ec13290868027004c01080969f274d6c1054a9f9f262b0c0478a9e9f27022c0468b4e814302340504f79a0ca0be48494f6d8c9a0ff27b3cc85187a1c4464144d787aa135ca444f579b7e103c2934f3786e655ca74dc6bb273a3a6c14e4f2d8df60b82448c12929fa2244adf4f25a61a3b6c67f87111b013bee77d8a7515321c4c5024efb9db629cc38889fc9dcb005c053820927393b6e38792429d8f1bf437c87f69d7f19dc3534ead9cbe4e3c74fc0a7053d3a6e05382608de71bcc37887f69d1718c43994e898f220e02742c7450e86185a73fd4910e861c743bb4e61a57613cc9624e558e8e1dd2729c4b72811208e3c7878b0fc61dd4392872310460fcc04e4e3d8e4a1dd270ac3ed0909381604381769bef1f2c0bc4de18e3a1dd2383c7470a710ad638382b49bbf19243fb4b33ab922cca6dbd41f02f11a6634c903487f33cd415086c507f136ae07980ef079652240d6813529e932e665c850b1b6d0a8e0e582a290d3147443485169a7f0d449b74b339aa20e1469f4b15a2aa311a10bcb15042e0b2c15f8c92962b2ccc58a4da59b4a2b2c6ef8c8096832d0415f8caa98b736ac6f08c3f070a316a6f0c399070e33ba6d5cc6926ea33d2599cb3305822b3a10bcc69042e35726d0cd97187a31941ce8c849b2f365c67983a11a09365e1cc83a71aa114ae39e85470a5527364e68cf905862be24e6c2c11ca5272e4e589cd0051247630381d690ef17ec43b48fd9586311c1648ba0916f073c080810512390616340843e830706140c188b6863f227444c8883111623f418f4d8b8b6e1f526c3c7e50db90ce63f1877481db041419c40e7848e13c2001c0ed0006039a6bfc04b0d9e186c118863b08223afa6b8c50b17fd35be0178e60967718ac59d46338f1e18ca4a3c1bf128d35ae0198e5499b700c466d4d658f1e40aa26ac74b09a90cde3a983369aab19347e04d398cfa3ed2694c3af2afd06462e4819099af173473f43e395760f8a589d0a50812426a586ccd71626365c29e8d8a812302445864cd988ee37f2663d3e7057b1164663428b8d8a0f4c14582bc8bbb200c2ee4ae984ee2ba2589ccd70a962c4a66bcd7f1b0215146bd428994fa2a242648a7084ef0a2413b4ccb8cfa10fa663c45b0892434a145c021285d0a261458275050e415a13bc27720b209c483c4277851209da661d47f0a0213a48af4cbd889a432265dc58d0b3236aa65cd34109ea45b2659cc2d20b1321e5d38bb7068a2e8a13bc277051645fa363c64508ee1b1a62fc41d1f49316620e840b262930ce85991b704de48aa616c4512361307e14784ca981f43d47ee8f9297ff32fc315803d2a4d2f7627491e4970f189c8fa4b7fa26a13cc8974b7b869e0d1c6264b438182))) (q (ReplayFast.packedGroup 6 0x52ec4a745db9eda1d1c5038a370a7a03fca2385da8cb713a486543d98d920f4c1ea87ad07ae0f64279870f0e16212c480865b2639118e520857b12ca06dc7a48a330922028c21a8f170d1222e44e48462917322e445e88bf11e256dc2364f17a946230a530c023002a025a520c9651186008c00a80971e9228cc24883d3148228e42bf8435219e272604689c894830f4c1ea86331e2e15cc2b88a1d131e067c3c794a7148a090c53048c39482259416189c88bcf2594011801507a6534c2f3898f012a28e404588c29ea716a478b4f4f872e57026f8c7251be13d2636283d107a602bc24345338e8e14ca7a3d33909e64d1a7a2c3d107aa350a7a1c3d50a92153429f8a931f5a29e2797c6b908fd3c5e09c857293d325944e482a913d127b64f682b714e13c46057938c9dff0c2c8cb4ee78bf6181c1384ee186aa52d276fc917236d37066e08ab897872e9c5e18bb697e306ecac4470d8e1a2fc2764cacb058a3192762cb55058a2a6a754c3a3009d0f9602783e51d513abe95c91dd05fa4b92749d145237a0c3c97f4e819d020c2c0f64e819d02443c17a90fa9d030bcc186919e9cf7114496d456f8fee15bc7244e778f7e1fda529ca530b8539363168c1c9c933b1c2714e4597d20acc5e04e338a9e0d2c8eb4e2b8f8236b2713c1b30b063a62710cf9108c238a2702c38b2b8110962a7865908492e562bf85990b222e526fbc46108a23d3a01bc03d006e41726f6c5690f39377622f84511e8d30662cd92dd0746306444d4dc98cea19dc3fb4dc1857e2fba39cc1f10e7124d63158934984f0fcc3a98c269adb30ec56182c51741342631686f50e6533968b2910705f2448a555c39f15553076a1786170cf60a7a608cb1f157a0ae456c4b878f721efc28e4b7f8e92556227ec4fd220d2df68db827b21651e8656b87a1194917e62fe85f896830da406c93a896730c0c280856a8217042c27b4a7f8e3a1c8c30b4935807a53ac1ed49259ec64d22486c1bb1b56046a065d56f1682032c7a248dbaa76140427f914691ab0ea469d48b58a9614f46084895a1d213a487048938ab6437427990ea911338e43be48858ace146243ac2a1273a001446445f78cf617da438d10b05e6466a437c86f044a083c906486fa3a2086c8ba48539636151458b4851947e0b244b1484d9c3e025a405c67925551fd600d86e08cdb46a43af91ac8bef582412e807b054115ae3158a7e8a131f142ec44f78e8e14da266c1b30b06177a245c67b1ae50d1e1a38ce4877b04148e943ad81c21b721b4c7531fa50d861c882d32ac656a4aa7431b80964e2c40584cd1d610b661b4948a85af0d4478240a181422b2a0c6c02d03190b3e340856b088909be2388e8684c738c4092844084a301f423a8440830b15ac0c2424b88ca37aa10ac2f906160c3c88d41ed83da0bdc184926a83db451c178912a83bb04a41cb8152838717f480540bf89160d8a05bc7cb0765013eaf183e511662de2026c04d1c92013c04388851ef606640d080bd1e2205dc05b81471dc257ec43a8f7f0a3251fc1868b72816f22147bd804f010e013405e8f111d423b141ae80b6817b0f1c0cc81a1076237dc1d940b7809a39240278087078e06640d08f1102ee0852026c8851ef63e5c026404f910a3dec0268e5b1c41013605e804d1c4213dcaeb404d910a3dec05e81ed0f8e39ec1318ee1078e013417b83b51c9205cc284404d8a1239ec4428f7b017a3a84762826f0c5600f40ee885110de2134431806f03da098c77081c703861fd472480bf10160144027804d1e5e11443fa8e49017e3a84762826f00de1f1c1c18dc1038e0ef47a186790bb21b24107828f1dbe0b3c12782d7049606d405b866d06360d844098f5919ae226423889371a1102f60f68e7b04c63b8401e862b078e0f2c78883ad0a12224c178828503ba2134438886300de0d7412885ef283a17dc7b08f4305b21bd42868567017a138a1d6c3ad1cf6098c7708f11110a3dec0f6862d007a18ac1e58e212bae560c762835d04da17bc7b086f50a221cca1d6ce7b04c63b8478882f103da00f431588851ef60f2c3cf87c50a123884aeb958316fa3b14429835d04da22542f783ad1ec20514067851126ad142622f8f7283db3dfc73d82631dc20be44428f7b038e0f1c1e595d703da3884ac18ec509ee249478844f7878e3a4a0f6c8851ef60f1c0f685051ee6142427b8f108a13098c770803d078e0f2c284884d10c62224449cec52c2611447a148899f2a071a0f6c2631dc20be401e862b11123c441428509109a114422f8f431ee65854762835d03da17bc2878f60911322147bd83c708be3dcc27bc1732ba5098e43a8f612bf63dfc27b83c707920f2caae82e105be3924306801f04c624d47624885abae1184227845d1c423d0c5de8f7290f30b4c928486581ce1bca41ac5d32a2920be2ff869e905b18bc12047af8a3a391428c45098c5239da281c1c70432372227ec5030a1213f48f64503a3e2140c8f34719894e2352377c41d03c91ba62fd86070e65014e1c8805284b702bc76390328113096c03d80888d971d243bd469396722dfa31bd0f30ec243da2f8d06904da42120c1c459030517b630f8b868ab713a427f90e289771844301869e88a7183c300869e854707341514369a752348a1b3c3cb0d761fda18fc34b073a1c4418a431386a6) (q (ReplayFast.packedGroup 6 0x1d5c58e8545149229bc0a98efb0f9652f410a8697133229b44b78a590e1a022c21a830f2095054e47c86010c261cc401383d514720b8c48d8657148214849a0401d8c26180400e875702a6517c3e4872c82a7007429983d30a2605cc0a9899d0a8a151c4d089910b6206fc2f489a708a6268c38882dc82a714cc0a9801c8623088cafb415382e603741c1857b0dbe0d2c40281b1079e227444f887d107e0c7c49f88870a8a250c5188a8c803b14cc1c1857b07a60f544e9833b02a603740b986df003a0d544d28311113e20fca3d893f145a18cc545431191464c445498947153100760b986df01ba0cec1c1857b0c26007430487350d520d5c104886f13662674443883b10fa262c188488787a60f54a3d893f144e18cc53b486f803a18241048a1d10de553c4c589aa90df007430482090dbe0e0c2bd888710fe20fc44c88a3128621bc49f89811317088c1078fd892870e0c2bd89470b562684542893f836204ac0a846a987062a044d28a19143a06c4aa78887107e05540a8827b0d51054e4e9833b0c261804a2f87c90e5a287ca43815310df0e0c36f8a3114ee2a34509954f10fe22644519311150a16cc4cf41538a66274ca2f87050f92184c300872d143e521c19d8383003a18241ab86df041221bc4408a8302a6553a440c57b1ed628cc49f894311062284aa7931114f216cc4ce486f8af6286c7b58a33142a250c2d988a12622262a0a9c57b07a6221c440887f107e248c44c88a314662a542d989a7025606c40a9845110de26e2519c7850ffe1ec2518c3d307aa18cc2d683b4943f517c30986010f921cb4013895293a714cc309802707a60f545198a1f05c60b9431989d315022dfc3a48a311dc206fc2df4a318a261de24e9c3d1146a1f244e98a31147a290c228909b06064122521c3d107a64524181929e9463180430783d50a4228c4521906108c21a9c8f14a4387a60f54181904d08a2453251ac3d307aa28d45208521264211448714a4187a20f4c9848451218d28d61e883d3146a28f4182929f08a2426a51ec3d107a64704228905a946b180430783d50a4228c4182906108c23c1c8f14a3187a60f549548451213d287e29983d107aa28d45188a1d0a2628e41828a1e94730f441ea927f0a4249ca51bd27908a2425a51ac5331502521c50883d30dbe0cf4844845124a928ce29986130c0205cc0b685b30b5a16dca2f872d0e0a28cc5188a8314f229dc7708a110dbe0cf47b54a338c26009c77082e294630f441ea89e9143a0c0c50fd2530a42495a50ec3d107aa4654290919093d30f441ea91210a424472299c53313d227ee7a289fe93d3184c01389e905c627ec2a38aff140f0d543a4877893f72aec4fc49e987a60f544f449f787a20f4c1ea8d35020a29ac08d8193037e06ec53785bd0a8a15e4a138a728a67184c01386010f92274c396853305c60d5408e45338c2618041e983d50e5a14cc4ff89e993d21484848845124e927a61e883d324da114484649e389ce009c00a83d513c638ec66149e389ce184c3008e428347068c3fb49d38a2623c24e5c13706f1272616586de938703d428b49b193f63d244f149ad86160c248b243e59d520f924c7c6130c024f04399496587361b7a4a9c35505c523c601380151c75238e01180152785231605d825e9187291c25e84351ea62932448c6df11222aec013801d004600544e582bf12cd22f68e6845120c522e6300801526fd22461e8836286271d24189484386a20b8a41ec7e30ef11f6e8b284f526791ece3f187ce8e1715fc95646df817627a22edc3d107a63cba23fc3d107a61ae425b847e87830f042ed89a68caf26c4538865714e508562d3846283db08540f646b186560822354c3d307aa04ac09489d30c66270a31fc3d307aa287c3198a4c8bcf05142df45db952a160c546453b9ef243c2231c3d307aa39c21ecc08b035e0f441e983d50b321c6486790df21822f8c40187fd086a14842748a99151a2a0c53a87472b210f061e0858f0b362a121e0c9a10b02267a098d0f1016640e205dc0bb0d76230a07dd4cb2a3a249a05dcf49146625941e983d5118612442318a3d017628743198a39086a29844e483d107a6432485d84b91462101c86640bb88c628f44b28f491466124446180bb148a179c25c8a3107ae251c51a40bb8176118c51e89651e9228cc011801507a61e1ca57898f012a06bc04585a3072e07748678837086a222c66e8573147102ee2318a3d12ca3d2451988c30262291405d81af131e16cc47c80fa8263259424885e70b6212e407dca3507ae28c205dc57b07823d245198491014617341e883d307aa1e1c098898f011604a41cb889103ba090c41b883d1116237c40986a91cca03ec05d8a3919ba0a742bc87e30a7628dc07f8a0703ea23e44d68063146104c63c3857b07823d245198491014617344a983d107aa3d4c2d98a39146a10d4732813111c6239c46f8843118a24e407d846b08da1f6c31f86b107b21a2436f84b9146214d41ef8a3683bb022c0ee4463948215ec4b28f49146612440db85db148a1ff42ef88ed12460f541e98463147218cc50e88c30e161a24a51470b8f0e1ecc1c889f68bb70f541e98463147218cc50e83c10ba229042bd8965036e3d245198491014617341e58ea70f1e16ac4c787f70af228d40458129032606742ed8a431006) (ReplayFast.packedGroup 6 0x29e2175c2dd05d6267400e82d10f3e2a04309860107a627fc39683a90e2214969b2838b88a24b7a18fc2eb133a16c432d8a7885bb0bac4ce801d0af61d5c36f831f150616c42d58a7914ee0b74292431f85a227fc18f948714210c7e3ff83a307a60f54169833d144e4c44319889f113629dc41f89230f0a24fc17d87b085d700742bd883b0b6616b45418a7914ee27fc36f83d3073a120452e848d086a1b4417591b0803b184c300801d1e8a0c7c1c5899d107622dc4a888b710760f5446280f50a31231654185130e0a27fc2d68a7703763b8436f8a11073a1ab245bc83b116e2a0c36f839d13fd230e27492ec916f1b7c53588b711863d4c53b843514ba3d2423f89f0916f0f4c1ea88b6918729ac41d8a830af6184c30083d307aa29e42dc81b90902387452e877f091a52043998461108920ee1e983d50b6e35945358a770dbe20ec2408a5d086a22de27492d69077184ca5e8a790a962a0436f81bb004e008c00a89ff070a289c69482e3116e0d5408f4609952a14f453a438b803a3d1418f855f07a60f5429988c30716139c29e85b9152a18cc4628a288717230c00e85330716253c53a438b803a0c7c29986091186184c30089511186007418f85330c1220ec50280f5037605dc36f8137071627d241dc613004e20ec17180f503763b8241dca1d10760c2c2898a3892a72a54501839d0dbd254607a84cc918b0e2c36f48c3803a0c7c7a2855f0a6618242db87ad11033d0c29e8abb149d1eb61e88a6f0a8610b452446098dbe26241cc89848abf18242af94bd133214fc0df89910bd225544e489a28abf18241e983d50abe269c53a8f53037a14fc5468a55099217a4229869714d210d486584611025157e29986090af60f4c1ea855f0b8218cc36f838b1319157e29983d307aa3d4ca6888c512861e14440847f129e14fc26488c32196157c46f846109fe1b7c49c87ff0f59253e36f839d13f922067a988c51286114c14488811e9223044f6896e9183114c1ea853f118229424a1ca6d0a7e2932462d4d1037a3d4c1ea85e90966114c144888114da2a24460c691131e2bd2440c3d5086a296453284c90d221144870428987a60f54409869105121184865481387a20f4c1ea88128c1316cc2d8860890274c7c29093068c13269c29986df073a262218fc813063d1336396945e863f0c7c7a2801d0c1229e42a5880314d629e40d981450af60f4c1ea865b150616fc3198a27100e0e5c76087870999196e4b885ab14ee04ac2bd83d30e32022c253894f01ba517c3e289ff06121c32304c3d307aa182454182150b6229dc5358b1d14961a5c4b88a5d011610d432d460992e2182453e80bb856e0b2c05d89ee8c132204045847f14ba0f4446090ab0972101c525431f9e8a00741e9831f1026182453585b10b4a2a0c53b8881110e297421a90ad011625c2443cf4908fe27bc4b882b714f922061d489fe8c13051430486df073627fa409c8130dbe0e6c1cf89c090df1144990484587aa156a41dc9e906122872409c01d0a651ab619e88808caf0f441ea91370a4244f2304c027002a0f542738656863f3d1400e831f0896182429946578a0213a407c913c8c1305141e983d50cae1b7c1c486091445195e0a283d307aa14f436f83890c1228a2225c1450af60f4c1ea8a6b14f23d0c52586df08960e2451386098c6616ea225c6df10120f442408a5d0a02112c53b812b0acb4034713444b83660f4c1ea8633144e04a42468e98863f3d142bd83d307aa112c18f8a7914ee06cc31985ab144e2a0c3c38ec10ffa0e5c40384cd9116037449c945f0e0a1ec218fc44b09ce00741e883d50aca150c18f84cd0c12195c290905b06160c2486385132091195e830830b0612438c289904c8c13008c30783d50c1214848308bff073e09b405d825f20fd1826011860f07a2416c5ff826d073e231483d431f8a86139c18f814708a2195c30486a987a20f4c1ea91c10a42472a32bc3d307aa195c29091cb229a0c2c28993208caf0f441e991c122920c2c28993088c130a145ff431f88a20c7a2b2c3d307aa2a1431985ab14522a541cb8533863e1144266444b9e8a00742258a790dbe11a4266808b12ed112e2998f450dbe112c292ca5d090325c47a482b313dd112e00e85330dbe15942258481099a1494045896a8a4b3d24045895c89030e6c4d8444b8566112c1cd895e8897112c04f8809036604ac2bd83d107a6149474c8489090225aa292c555028a03744a8945e899b0f441ea90ab0a4242c2225c525063e20241df81b3025617244228813107223ac604844b099914961e883d50a461494968456594ce3d24356897c8ac30e8c40481b302563a642ef80dd11da517c4918705146514ce2aa81451e8a00742bd85bf05ba29e436f8435063e11a630986010c1e18241cf89d4863f0f441e983d5259e148496b42dd8dbe123421a81b3025620242ef88eb11be0c7c45f82dc863f20240d983d515021c9428c80dd1d320e6c4fd42dd8aca15843ef852108d1054e21a942a803b3d1429989e30c26009c300801d11e229ac0a98a7305ba1ccc18f82e306aa27da18fc9e9143a0c3c51c42dd8f92278c00e815314e629ac309802705ba28e450382e285bb1f2c4f1801d02a629cc535853311e2184c01383d30e1a0c3c18289e912a6024a0a9c9e3003a29ac29988f107a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ec4ce806114d60adc53c81b307aa007428b89ff01ba1454309860115021cb41b2880308c629dc095858305ba3a641d289ce85bb0f4480642b7803a5142030c01d05de0182144c0f9003a0f549aa40bb81760074a5782891576114a144c01d295e220414442a586aa1b2a144c0bb003a52bc3d640c78a862aec52440bb803a0f544e14061a8a229e200ecf4500c22aec19a8365062e0074309802707a202ec5278f4314de280c36f83c502ea05c42e585b70b5a517c50a82e3152a254c5428705067a1ab432b80c7080e0bdc8d740bb817601847a28abb06ca0c5c29e854314921b7c15282890912176c19042a593f2148c1a48313135d0a262bd86df101206e42ef88f7114227e436895cb054a16dc52a40bb9e8a2aec18b80bb0a8629444e489668177018454880bb00c22aec54884c500c23d1455d836506ae293c5018317003a008c00a84a1056e02542e582890dbd02ee05d89b4856f0f441ea92a10a424ac2030c46911f20074234847f1e8a0c5c011801511c602540a28f531082018416e844b148d01867a283170a7e11a423f801d010e008c00a8095028a16cc7a994d110820adc4b784890dbe10d405183df036a11ac20d806088d30074011801508d216cc04a4469803a008c00a80951e8a0c5c55d801d028a05c47a9884108d214fc225871888d329c44e4896e88970f4c1ea84c9086a14048a643c58cde007218bc6df003a021c2bd89ff0abe29e4404844b08d22a041a58481133a155418b83c515051206309860102e216dc266444b8abe29e44ff801d0af6184c013848108960b8c5088563070a0e6c5138d291339112e00e835516fe172c225899c890329e44ff857b0c26009c1e983d515060e742408a5d0ac62844a4382e50c6629dc2e5899d0b7a2aec2b084931495172e0b8816b1dc1158e2408a5d15760cf452584930da1157e00e83d50abe19bc0b885b3131e330c535455f803a008c00a94bd012915561ce8711069620141e983d503620c5c7f2812302561dfc2bc8a768a6706eca2981768a4727e419e8a08818f180400a938906ae0f441ea9251251a4a4c10a85530a42031c37688d9099d11a6535854b1501114e5358f4314950f1609585ab14ed0a2619e8a14842b101c20d9006803b22e400e40bb858e1b7a01ac3570239007655d80bb042a180430786a7003a00d45278f4314de02ec10a87cb0b6e14cc4d084690dbd007605d8215006a147c00e853d0a862aec1b28a4905120f143e582a50a650f161689487141216fc2aa863f05a627e2144c6010c1e16dc35341dd87461b7a01ac0bb006a23e40ee8453042b0af41e883d51026114487085212189077605d8035042a16c434b81dd078a25bc4b9896b086a0a2423087c51025077605d83d50cb607743548a58878b16c4a5e851f07aa022c2af89990f92179a0eec0bb003a0f4c32d843514da21143e487c50a661c341788a00806b00d405d81dd12de14fc4b3428987a60f5426484ff264100d605d81dd0a460a2400e857b07a616c42d28453006a1c3215ec461089e196a01ac3d308a60af466385cb05a2259c4bd84bf12fe25cc2a38f490d221fec095878512fa257401a9487078a1abc4b0874111f623fc48a8939112e1b5c155956d1e9e158c31085ee8a470f441e9847f12ce25ac29f83df12de16944b98435110d0a264aa89670b6614fc4b741dd8176148c0ee88b70d3e1c6429f9151056e11fc14494bd0b6220ea15bca590b662652144c4bf1e920a242d989a3056e261a144c4530a3e29d422882888e330b744c88a47297a11fc4608a548d3f077442086010c1e0f5432d8719118a113c16e8991148e2254a5e847f0d3d1c661e884c90a421c6416e48b78a4602ec1e8808b116e23142908718918b0f441ea8407217922de5238f4908fe27ac15b8a508d5321143e2844f112907762aa85a5042a3d4c41d808b0cb6077429f8a591e9211fc4f641dd811606bc2bd81dc8a4702ec2bd83d307aa1aa42aa86330b4a08547a9883b035e022c32d852303bb18fc5248a55072e1e1c0ee8845107e1c1422789410f69148e04581af0146172c1e883d50a7e0f7c5118a75217a384c09481dd0a46536241dc9910a7e2662354c0bb0a3e0074309860107aa20ec2af8841086a1aa445b88c514922644a5e81730e66330a462c3d107a614fc1ef899902e6452417b89fc916f0f441e984e705ba0f7c443c419260921064cf85b3128520ee1e8808b0cb610d452683df0e331064861465b87a20f4c1ea90bb0a42432a18fc12b086a385c66b40bb9e8a02ea16eca490b66264205dc31f14f20b7453580bb07ae292a2f3c8f1198502ee47c8a7d017625c218fc2dd14d60bbe2a48abb14950b76309860105ba0e0c18f82ef1502196c2f3899d02e613322f3ca7915061fe41e983d50bce18cc51381290e3225c232dca830ff20e0c2bd85b30b4a267453b8785025625c40d7808b1fea1c444ff42ef85ba0c7c54183830af60bbc53c85b30b4a267453b88870256297421a942b11ce2104adf897085df007416e831f0dbe06e4541838305a20f544ff8a3114ee196c38282ef05f61464ae58173113e267441f8ade8cb729dc5418f6b290e0cf4508431f870615ec1e983d50f921f2c2db85b10b5614644ce8a7914ee03740d9812b057a3a64175c8090dbd0b7616e8a8105d62a0c2d8831f1006) (ReplayFast.packedGroup 6 0x5402355c0830d0a097a354c9e52ac51a7e8df82fb231d19fe0568028824f06dc093466f857e2ad2037c5ad00dd026e095948d25124c4203ac075013519963f587768cc7143c27045eb8cca17ac331402f805e01a2322c6451bbd014602880c68cb70d2c43995ca802b00544864657802a307231fc0151c99185e00a8a7e8c2b00547734613802a5552307c0152055182e00a879284e30054138413d802a04f2304c015202d04ce00a81328c03005441145ef802a39fa2f6c0151d09179e00a8daa8bb70054a9945cb802a1af22e4c01529e916f600a957a8b0f00549ee4583802a50ba2b9c0152a95159600a894c8ac70054a484561802a51b22afc0152791155600a93328a470054a004181802a060204ec0150139042600a81088a0700549be4029802a00a2266c0150c2d0f7e1d1931129ee0f7a25dc4bb04ca41f225dd18304d2417a246c48d1a6d12669c7826319963a7a249c29515d9123613d827d21ed0ed69cd83b4843b071c741821d1ccd068e0d081a282a31ffc0a844278746109a0a9c58b02a512061c18e80817b396c05e447f838e21920c1c489030511be404885c88d73bb428143bf8c5617b21b3c5cf06cd0e163a18de086b701dc79b431f802a0a34009948885470e5c553424d8ffe0932145c7fd1e05072620887aa8323167c65d4139870a22ca086c1252421039600980e512ae004c15989c681f7023c83c40e5854e0aa44b1409f870a0cf443c406f827206ecab84037820e1c1a009c46b002600dc072806f09360a2c4bc403788d600dc0e581cd27de25e44b182c112ad00de23595c5039607349f7809f006e28fa04fc01301f611ac15182cb06b601bc14589b7013e028c0db81c903960734ae2829b0fd61aac3f2819f034a043450b876d10120efc45186d1113e15ec463846f08da0f7421985390aee29ec543874101fe0642151c46b0596073c0e581cd2b8a4fbc14d87e5199e28aa037c06f039607349f78a628027004c235828b151e25d41658a3a8517072c0e693ee81f711ac0e581cd27de03ea094c54b1861048e74483b081f703ec4bc82c5147d03ee163885081cb004c235806f01f603944ba40fb802611ac03784b1093a297a072c49912d1027e4ed8a3f070e28aa037c0af0d8a0a8a028c8d1127900de16180e0804b1d040914013839a072c235829b2b8a065c9f781c9002619fc2f280250b6200da012c46b039607349f795c50536065c00985e50cfe072401285a7006f12ec57640258c0611ac0e581cd27de571430a828b002619fc01281c909c6014484a8cc7006e2742028c6030c221a8a01bc5c90c0611ac0e59553039a4fbcae287e50536067c0cb86150516073c1c080130bca15ec33f87eb021a069404f86ab0c16122429b93f701f60c7c2648037086a282c4b48a2113260f0c07f81af02524e7c49e40378392072c0e68037219648e48e5920b260209a4037820f00a2039218fc67f132e25b45068a57011606bc07f831e81f728944cd8a7b14b61e2421a80fa802752bc0e481cd0b6a12ec0098aec88d726ec4f382bf12b511a682c826922fd118e132827b20f1114e97c91b905f24992225c78f0fa1109e2c78a3287bf1edc3eb87b487b3200c68c43d5957a2adc2a28ab887a71b6437943d1a8de241a1e2c197033e16d41d7817a878318f477b436580760d92060c03b01820d9640883da866b35f469e8d831af60d846934321a8fe330c3ed431799e6352468d8d4b1aa20d8469742ef872e33f2175c1b30b32129c045880c85bb0b741ce839b17310b7668883a316e50af62058409201d031e3a080c6856f1f943e84289883a48d20eec7e30fa1054670294732909048e06388d10b0d031e2648f1481771234385406188061312013c01b0db9008e0dc834b119900761ce834b114500564488f45003a0f5405d802300c251444d080150a2a145c15e870501ba280c54a83a9004e0f0454280c7107e250451986de818f04ac0a881af12ed009e011801d00c2514400a82bd152a02ec4d08a0307520f5428b80dd0a2a1c14309802707a618cc2b88a2905ca521c50a82d31d82223c43e8d910676509a00ac023003a514453780bb004e00541444061856e2aec1b2402380c202ec00e86130c020f542eb853d0a8a008c5398365134a145428b80dd15fe1cb42318a8b12ca04ac1e886df10121592011c0610a8602ec0118abb1321008e030853d0046077436f839b140a0af44fe402380c2150c00e83d502460b7406385150a2e1c1406e82eb14aa048c00e83d5018e1454382851701ba0bac2c1812b17ca20e447682dd0176008c00a83d105de2a5c213897f091212d404a83d914d10bbea02897e85d7160c0d987fd248d0b7615e80c780c214f406342bd803a37c2091c1b3057a0bac09142bd80c214f42eb801d07a60f5428a8a6d0c66118c2b88a230c1220f41aa86df13fa571c507412380c214f400e812308c61c9453641238e0a01842a1801d0c2618041ea87330a2e037415e81230b362aec52a42bd836601842a18a4d151a280416e8bb51e06021c15e412381ba1c141e983d50c6615cc2b88f4d02461dfca438be5106e20fc44589410f62281451795611435018605d801d07a60f544ce806114d6145428b870501ba27fc15b8a7903660bbc3928a830b361ff41d4924714ee18cc5138f4d100e521c1698a1085df)) (q (ReplayFast.packedGroup 6 0x388a000c1211bd2205473e84f10c56011c2e785d5000208ac66d884f101e3e62062c84f0187203c7274069a7f2173c2ea8d771eb501962e885d5089217d201cc0c5043200e46fc80650b9e174c06180691619030e40a8dcb008e1d5c27880e7000200f4a8540398352066c08c870500ca06ac01c96051bca1b9c27580c3043220546e5803d0295030e0d580392c0a3794275831080cb20546e58047035600e427381ef0c52086401e95a71152244c06196051bca1c6c0d48e0900c9030e38282191b8e1464263818f018507be0d580391bf2144c6e38219102a372c31581ab007237e47af8de5008e2d0a073c81509e21e2407340c583de03140f9821f00d3205402381ab007206a42e785d30336174457f811901ba581418c83111c12144c7468f7100d22ffc1ee85210852344c68a8b7504f21224401812b1c4d0c6602385cf0ba60c562a585411a29087e02381f3043e2bfa188c0470b9e174c123cd0d0a8a342a0f9c75703de205402381a903361fb427887750002091c3c481f32976119a0f9c0312a1503160f781ab007206a40cd87ed062a07cc18880c50ee90c5602385cf0ba6139c35e4311808e173c2e98d011a06151457f41f3808e33fa0f7c42309e1063e3138846805f2084017418b8c0e1cc20a5c047288237e2023c1a9033617cc02340e984361b32061c5d30ba2375c9d18de480cb06acae78038808f063c30880e903e6139c02387ad01863a3473c8dcb0c4e00cc1ed88a5115a22a49c588cb104223743d48064818706a40cd81190f5a139c06e80e901860e0c0a587b7007a18ac1ed88a511524e2c46e81ef1ee20c546fc85210316154c43d804b0aa2200c49583eb0c821da20f7c4e70c5600f43d683db115223740f78de50aa6087e3af84f083df139c315803d07b622b44108310808f07cc273818f01d207bc10c804700d337e40348fb68433106427840478c52139c01e83db114e203c10c8069008e13c210cc83309e21d7c1e041ef831e03a42e985d51d1a39bc6e581ef0066522c6b5841b009222b4410821883e7030c0d580390352066c7bb8118831f030c0d580390b9e174473e81f31c9605cc2dd8de909ce087c9db818f00d300c403495a6843f139c6f480310f5a569c45688212bee08ac27841f381d23e041878e7c80d3207403440e9818606ac01c95e12741030e0618815029606ac01c80e91bb6372c6eb83091b8e144c06695e90cba3712074c0c3035600e407484cf029606ac01c865d27423b8c6128e2281d3030c07495d908cd03a62e284f10846030c073821f0002052c31093a101ba1fec074858b0cc22404485938110ae07cc7688319050e39422c5c423043e162c6cf814b0b9e174c1e8835126e61b5c1438eee8b8b030c0d58039099f144c9d040c58a260462061c8150e5a030c7468f231f0209e46fc80c5093713a41f3c41b12690316061881504463a32061c0c31e26030c6ed841b1ad622b441088151cd600c42e985d500d23a74a4583111e1101a60188049042601a2061c30b102a1cb430887191b9635ac45488dd115a208445288cb2716106c01984f30f5601966de86e7035617140f787d70096154c26783e70aa201943ae80c3018a028c24d81b7288e177a396c8150c2239e47b8830b1e1d18460d58039098e3d7cb0286108d9b1074658893a82971b3417a82f305e2119c72c814b1d19119e0d580390b9e174423393a10cba144c4908e008d9b576416886cd0e5a4e823d5c1e90092086610c80688e5b06ac01c95e105a21cb417c8f81035600e40b988072bc21eaa403c1ab0072173c2e8953c8f5713c40008f9d04fa1eac2118ed12a122f9a396c14b1cfa06ac01c95e102963a34278872d1b9608c4000875f0846198448488ab1ad51b363fd86cd08ce39aa3fdce41035600e428985cf0ba219744908e108fe322d460a47db84aa0dfa3ebce790a4207ba3dbc33b1b3d1ed6129829e8f5b101c2058de88d9b1b3479182f11de51eae6fc82f91bad1ea629092be8d9b0be41858ed6843308646e5820f1b9d086610c82231cb918462e885d30c224e8c3668e468f13089410f8dca8edb151c6d3475b8372151439e865a8e333c4c73e830b1f011bd66d682088d9b3dc41878e788c23184472c8e3705f238fa308c6cd1de60bdc746457f8c1a17fc35141ab8b9e17540d58611089a15fa308cf8b0de915fe22b8f3e83571fc436e87f10dc211342ea85d1035610fc2e7845f1c3615fc25e458b8092012c023457f89e2187c2ea85d1087e000436484031cb639cc112803d0cbe242448588ab10ae0f6c47285070a0a03a43ad41ab8e3219ec33c86050c1a18442b181ab0b9e529c278844d1d861db43c487ab1e4e15fc9d0858b01ba052c0b7840301d239cc7858f5504ca1ea4654457f8ba2165c2bf8cdf19460aa459e47ab8ba617542008793801a3c722c5c5cf0ba210246c7858b1b311e2638c8679089a02643b6c65d1c351cb630e86211d191c6637a845d089a3d4237ac5d10baa4fc422e845f1c5d136e27186f50f161f4212dc3c70b9e1e44322421d8d8a17541e5825a8423084410e449789b60c3c24b470b8b2e1b42383c0a9015a16f2376c8a9114e244c40788b08dbf1ae425a86e08daf23a476845ad896223322c7c5ad0889026e2c7809a8d97140c08c46bd9a02340c29e8cfe8d5f016c6fa46ad8286) (q (ReplayFast.packedGroup 6 0x207c245482b897206f40bd85b311b6208e6a382bf1649207e40e837503360cbc171481d83da11a23f8c071295209122b5c30f0ad51bb60dd93828dcb4a74187912c841f09e413d86e520de083c0388245051a42d431086ed1f4e108c3f846ed8d9221647d346e584f209ec85a8071048a1bb4a5482450d3a01c435d827b04f20f2c0728fa70dca100c20890ab102b3cd43268d9b102720d42b146e584f209ec7d380e500e20f2c01e867b048a1e2413c827b2172091436486e4900f03343b447898d3a0f4c3dc88068dcb089437246ed84f209ec85a8225007a0914364867b1f4e1074353862d0dca42e2337c66f17d11b963f885eb9ad61d7c2f588a68ce71e249724463844a088c807424584f201c423186732aa612fc11d8afd048907be2f681ee8ce719cc01e848b00e21a2c0fa86a501323cac694857f05c519ce13c827b216a118c41d8da488c7118c01e848b0d4a1a2c2bf80991e5634a4120862b9a8a08ea234c8db0ad5118e13c827b216a0894201803d0cf61a94351879f0c5a42e47d387f101831d7c27f86ed1ad500f6132827900e20f2c0928463018211a435d93ef1c3e3a1c9118ea30d9200f43158205244a08942048e4f1212112422688ab0132025c913922d2b4e00fc25e85b311b60f4c65a446984f209940608071024a12fc6ab881d1b490306201827908c601c4132922f044a11a435d93ef1c3e026404b8145007e445c9158b39243a188428080c11dd648a4366921888d309e42318071024a10c435284c1297a026220fc3270ed101c640a80711e7211a41338281083e4622319c20b0a4604dcac54469902a01c479c91bd04d645fc20fc82b07d71b741af431b88d2099c13f905680e301c425788150636560c1f48267230e10747e143e9904646ea18dc81506360fa413f841d1f3d0fa640a8822863746ec13f906684bb107c76f41c5809218f411880330c3e2112038c07104ce205440980e51fbe10c411d81c52b06461c21681e9038e0d7c36c84b51fbe1934782948b230a0d4c19593a918ee174c2a9875f099a18b48c541c59fbe204c40a807104ce09fc218823b06be1b64364820d0806039483390571f3e1aacac0867b20ba007c03f825d0632071482d863b009600cc30f8e4f120224249c5881f11560fa41f580671276147c15f82a9086a139c66494490c6507167ef864d1e0a418c26683530c5a31dc3af906a80e32054420958322fe07148dd84031fbe0d7c10686c9086212d47958205236219cc0388fc90476211c8d7863b009600cc30f8e4f120224249c5884b11560fac372831b1276147c8da84e72891211e1af86d9096a3f7c40a8e691026039402e864d1e0a10048db8353275231dc2a9875f0ac655dc8df4841902a4164134917f0d5630b240ac847108209f413c881525f63df4257481584ca09e4ac18815245d211e13c827b108242d441d84ae908b216432f82a91e5121067ef884104760d7c422958310561b72422c35f0d923f7c106840304ca09e49178fe10c4200c442388452445211e04c8fdf1a7e3c12420c27904f642d47d380311fbe08ec310820d08060d7c3648841215621166f98e4e908309e4231827d04f642dcac0807f0cf60974218835f0db20c647ef881301ca193478284cd0fe20d4c3168c770ebe42e241ec3231e0920ee20c87f09073106c9794307860e46fa419c761217120561328815095f12bc15f82a715c9208e20e8fc89043484c370481d882e3f8240ac41d1fc1204e1208fde902307cc105480d83e2025a403c1f309991fee3bd877d0c5a17b23fbc62d0d4d1fc648b8b7c826704cc0c747ed819a00a23ebcb05165a0d1458847b7a40a30dc61d834515fd15d609e85748f5b547c3a147ab857e0b0c67c47a9810a00a23c6c7e90aed011e0238afe855b2b9458882ad15691e26187913a8ef30c3c97a4769899e0b8a223c681088d0f0e09580a30785182e3058576808f011c2a785471a291d76672830f05ee4a0a3a1cac7190631ec2a28c7e8e7304fc396c13b00511c6e3bc874305c517ae40785ea8a6314c4a9b4719879204140c747019d220dea34fc1ed0d3e43fa37dc253027e53fc14f45cd8b4a17921e1c5cd0786151c07f8b9b29bd1bce083811a8dcf016402a818e8daf187428594988d9b03643808d448d7b143c9d746af8ad614049794661a5fe3a4c285856a8cbb03240ac818e8c8f3c8417c8ed48c8b1914277850522bd191657191688c8301fc0c74629861e35c2308c9d70c6517d65ef8bc715fe0d145e5400180021aba2f9c0010c890f4e00083d28bcf000479645d580021ce22e9c0011b9115be000856e8ba3000472445cf80022fc22e2c0011ced005600080148113000404445bb8002409a2c5c00115cd161e0008da28abf00042f341f1800207c22a9c0011d8d154600086f28a4700047c9452180023db2064c001019113c60008db289d7000445744cf80021bea233c0012b1110a6000858687830004ac943198002543a188c0012771087e000878c843300042af41f38002191a0f7c0010a4506b600093d8835700049c941a980024e420cdc0010fed063e00081ac82971fc46064121a042117c7d540e78b6e1472034c0010d5e0ff2032c3a30da1011e68185451a0100e62a18da8800300e403480011eb604846f488151cfa011c315842907ba4edc57b80b500ca) (ReplayFast.packedGroup 6 0x4dfc008800f04f219ecb04820f0d461a9c36c939d09d6067c20fc41f22110aa615f82a888cf1aac155c467048b0a0413f8fb321e641cc0e2c24505560712358d1f904d6482231bd06f050648222dad1f904d241ba12ec6c304b90fa67f082691f4d09e61f48279005e00b42da876f03c2078c00780430bfa098409b95248b6b00b4a6783e984f200bc01682350c6e0fa41af85332a1a001436e44698cca1b721f4c02f005a08d413c8533005a00bc31b876f052a07d411a8e390dba11a41f4877d0b691abe072802d0c5e19bc2bf86568cdf067c0cb8f9702ed09e613c866f1fbd19d62fd82088cdf09e44a294a3005a09e4a67431b8c961ac213cc02f0c6e1dbc18d86ab005a08d4072835f0cc209e423346618dba001400d85610e3a199218dc02f0c6e1dbc14a81f5005a08d4234831b0dba0fa6234802d07d20a0c80880b308fa18ee444803487d3197c1f4863a86371b7418d465f9c7204722dac27f050216d487b830115fd0c6e18d8e390b6a18ee3be80ca8c6f00b411a8f9702390c6e1e6803508fa0aa616182e70f5509e613c82bf055233441d58b6a84f30c6c13c45b5850209fc31b446988d20a0413f90a687d320cc85a436587d2099c13f9076805f00b41b2802f282600141f5402f805a010401744cb83d2071c267832f0ba61332017c02f109911a684c82832535119e433828310c10fa684c826924390f16a45842c86cb396c016407183d2071c0c781090a4500f691f844d249500be0029412805b00b401e802f06ca00bc016803d05020f12017c02d00e2528c017436586ca3f221e2cfd506cb106c23442bd879a0bfc679402f857a3692016c2bd005a00f4038802f2aa640141b28467097a025c04c93ef273a003401f823b091607b41e28f3d1b5a0ff20ebc7e1053900be016803d00e2132c35d8e1f03ae3f248dd83e90c3e08c404b8099007e051401790fe8a3f067c0cb817a83af00b403882bd007a0f2c04c81d71e7a3cd47438125015e122c09b86ec83af00b4038803d057a132c04c81450d76387c04b803f04ce075c28f8fc3230e43e430f80092309147e016809900e21aec072848b026e0c6428f84eb0c96158a28fc2bd1b2d132e0168365057a01c46158e1f08cf1a9426284bf012e02640de85b5024a02bc01f944d08ce122a1b2c365295201c21b2c2bd005a00f4352809929a636942518fcc857b0af40388365273a065c0d2802d0d76387c8ec809688d300f48f58281236d0f561ea82bf05762fbc5f9854517d90f5660883d50572214a231c16b02c2063a1b2c42d086200b403882bd0d76387c04b803f013212d4801948a86370e8455542bd857a08ec34542bd886200b403882bd013200fc0b88717024a45ca15ec31b167600b404c8145080600f423182bd05760d941408fd5001247aa1b2cb3b08063f24017d1b7001314046b78365115a002401742bd8636118c59d802d013205142188403007a11a438b802b09960a047ea91f3046247ac28082bd0ddd132e7e491bd237635fc8d78eb7089e46c2234c463005a026401e8071024a130447093f119c63ccc10b8501240d118e01e910d050243fa18dc02d013210c403880e50d4a30ac2bf868b1c3e07e404b803f06360a4c31f857f0d4a3cac04c842d297a3adc2608d6507da139407384298642085a18dc125053e13040cf81970b6a05ea15ec00906c909e655083ab164109763f58005003619d446486170eed072661582a0805b00b413f803d20ce3e7c0e484231dbd07260728071007a3ce418d802d04fe419c12e8f9f039209e482a8da50d92071213cc03d005a09fc83380e500e23ce418d825d1f3e0724118867b07963694364884120d617ac76f41c9880609fc14681c9048a41520e4c61f080608c413f867b07960a4c14a827920b6072436488411c9e41ac48484291156154c49d84f320c10726025863b0066187c11886a30afe18b483584290cbe0b0c0f281c909ce142c279851f057910a6019890112124e2c4558eb112761b5c28f84e709e60af682084e120c109e620183cb0c9a418c13c86c9108217ac83542798d4a092c3cf80c120d5092e1e5824a84bb00f4016827f20ce417c12e803d005a09fc833905f0daa01c47cf80b9086252a4595424b8aa218fa016c03d07d200f418d90591f9202cc8dd8231005a09e48d7402d805a012c033881b185a4e2c125938e84f3116c8d98eb71859083ea5486a2807b09e401e827d25f63df401e827d04f2083c904807125f60a348088245838a0b0c265420f84fa09e401e92fb1efa09f413c803d04f642dc132923100e20a4c97d8225079602647958245228a0af410786ae857b19848a2424580ee0c440b180590851083e18182f725361f9c93441ed8cde075e15c82bb162100f601e820f0916091403887f1103e02647958717007e19ec9ce819f032e05ec231955304f207b420182bd097a20ec2da8dad03ad118e316884883db4e740cf955304f2118c41584bd0d76067c18c867b01ca11a440e81ed05c61a9c266875109d5207635d819f06320f2c2fd881d06ea066c171875327ee10b2420c62d0f121a9a40fc27908e6207a41dd2d5083a401a40fc03d041e091424580710d7619ec1e580e5103e1a9c275864b099a133c69480988ad7142c2b5481f8c5a09142ff803d00e209e410784630d760f2c7958717007e)))) (q (q (ReplayFast.packedGroup 6 0x7e40fa82950872010c0ef81ef099a032c12d855104b910e60fa8009025e0f343c089cd26fe18c420fc77d0523032c148825b86820d2c12d43cd846a0d5c00d82a1032e06941e6804302310f3611a835700360a8405581a5032e032c01583b104a61e044e6828d00264dfc3098631023216f4067821715ea1c4c141855b21d509768f0825d05f6496c141908886cb0f34a09435b80360e142c142c1858213d428590e28587154c1e094488583414c279904c8523478413e82831df109f6850875f2149097682282832265075e00f81011e6e036c0cd85530ea904be004802b1f2e18bc14680130796504c9bf8011025e075c12e953f053e067c0cb81e527a205e20ebc12f001218bc11a81d6849717cc1fe41e587620eec3b48e88825f00243178e6281871d443a684cc809736fc42f8527009624ec0f288a70586030a010c4a500410296340819a8043129c927400984820d5c01080a527323b7400482911b490026065823b0042029484a8293092607dc0fc81e904820834015840300ce04bc0a2836527322cec0049376825f425476e828d002600ac1dd83b104aa4ddc3af848d0f9211fca2884cd04961ca42a58216814b09041ab82c1047607dc0fc8021079600ac04c815f025e3694052829327063cd41f4412f805605d40b7815f0036387c146801300565294365842d021a4eac008835b19c615dc13e8869042e137c09742c19e8200aa125cb3f0582092a052c403024a3a1c05243e99e7a09f480e43cd8bfa35ca1dbc35700350d964ef90410506443215ec773033509ee15e827b16250af68d4840923450086120835700410aae20181251d0e3cf4132828884ff3cf41b1827b030f2b04211840d1f510086120823b03ee061c201802b0196273415586a50f961f1c15e827f0042251c3898216857b2734015829300ce147410b854d0e26244427e42ab88061a943e382ab024a3a1c86d42ab8526122c1b68067055336fc20e885e854f17dc14e42818cf6133213fc12526be130c25d426784ce1d943b18ef123e9099e336827b214a1d7c854425b96060b0c690424b85862c6a0c3cda5047607dc0fa81f904820d5c0c341c987da13020c3c02b0862006c1468013079610b40c3819f032e069414981190abe0ec41dd88071d11061e01593d1051a004c1e5829f1d6e092c35287c10336019ca0f851d0aee085c19085530a5a1372033c28d00260f2c08981150abe063c1b883b0805f0dc403f9608805b1f040cd402b805600b40178067030e1b72033c25b04ce00bc016802b0392019c13f84390bfa4fca12dc02f2946096c017802d00561b5ca0a827e84b7072401794a283931b5c017802d005650540e4402f805a533c015c02b04b600bc0e4827f8cde0a9a0e4c28104fe3ecc20e90f28057072401584ae84b70724016862f26fe003cac0802f0056096c1f486d5083a12ba133c02b19a9096e0e4802d0c5e4dfc00795811f2e00bc015826704fe3e8c8419043083a1aac11a82bd06c9091668d83411a9d07260e4824529450726122802f039200ac153866f1b490916016824504b63e5c1e6802d0c5e4dfc0078245047e07e412d86bb0551096e122802d0c5e4dfc11f81f9001a072401586d7017e0ff47318124848b00b4317937f00220f2c11a841f005a08d4aa9862f26fe00340e4802b0dae02fc57e8dfd07fa130c14e85f704b621da0e4c281005e09fc12281c90056039487982ab0cc21bbc6cb42ab84fe0a04017824521e600bc122828104fe00ac7d9841d1b49091601681c904fe099c017802b047e091415586af024a3a1c1db46af8c5e4dfc35d823f03f2003c154cf9701ca19ecb0482a909990aae12286bb039200b4317937f047e07e40078f97005603946cb856305560f36a7094a685575824154d455063109160e4823f03f209fc01786d70d5e0aa415583cd15420e9457c41c984fe0a04017802d046a072487982450ddf10747d941c9805a08d41e5862f26fe00440e4841f8d764fbc9ce867b0bee067c353841f09d50726016862f26fe003411a827f04ce00bc01586d70dde554c6fe83b7052e0722377c02d0c5e08d4731829c8daf00ac6d2453180b614c207dc0fb0dae4bf43b192f08daf1d843b292f48dab42d4134922e84f31fcc36e406780ce20e420e82788d873af460f8f1885131b0c1448fe28d8710242058fe68d631a9c3c584cc8cdf20e4141841d216918de2f687768b6b023c0468aa288cf375487342ab98be4292015c02d005650540f1862f08cd09e6135922e81f74a7494c875f252900ae0158279080600b415584670c5e4dfc00785b52b0203ea2dac62f0cde0a849ce87e0855700b40208e5b0e2e0aaa0e2c5d30b8a1a9a07dc6ab0b6a0fa407d8269038a48ba233c27908060914153863701f60a0c0e292fa855709e420182ab0d62019c0e2922f04d64bea155c267050247ec92681c51fd1019e808826b1fc100ae1068279080608fc01580670132119c3b74067805600b413c84032aa6019c3b7938f05550a9e80882831f4d083e9c78cc680cf0104a03402b805a09e4201862f1cb64dfc007802b041e560435583e90b6a019c04680fb838a42d2033c04900ce206c9c086c3054e0a3c07d8aa08d872a74b08808f21691aae133827f20da420c0e28fa2841f00b4317827901ca083c9f7857f0aa9083e1e5802d0c5e) (ReplayFast.packedGroup 6 0x1f04033881084d700041ff4269801a45ec373414b87a2052a101c6e7040509962fd950c83df002411d8f0504fd019e033802a83db002479e83e904ca560c144411780123332086c32f064e08fa033c7c1005d00f60f98522805f07a40e3832b06a6006c0cd401399da065c98d86050a450026009800900ce07b4017812500264fbc7438009007a0434a5680fd851209a407e410d805e0aac9f7403d802600bc0928e8704d5004e08b802f051a004c1e580670d764fbc01e874929461b842e9884119c100f603394a3005e019ca5380a7034a065c08b93ef04021aec0ff812f024a0024146801300560e0c14183b30776157c41890031c120cec36d8323021a0f5401e870105720aec3cd8ed9091207ba141c6bb051a004c1e5827b8d361a743e081d38186066a08bc009005e0a3400983cb128a4fbca538055041217ec30286070c96045c30487751082528a08bc02b001200bc4a294a727de015410485fb03c6192c30383cb022e42540e98009005e25149f794a700aa1bd208bc02f001200ac4a294a7014e06940cb82ed06b2045a133c3cb053a0a7c02a848c8433015410441d38f8208620c3c5bd023100be033802f2945017e02f80fd830e0d8a033c0091289017e141901c809707840f1800d0ce900be015804b0f8219ec004868b00ce0024015804b0f8200bc345869d03c60a34009867b07961aec0cd80c309760d6400580fd0bea52a424487c70f960db41d7809903a6554c15080ab00be370447c81ed049609ea02fc09900be0afc37582671821074e04c802b0f8e1f2c3e0838309e207cc0df85631b8220d41ea91d700bd019eb04801700cd017e5a3808f0b3214ea025c02b005e19ec00483cb07660eec1b683730d4e18bc316804b05720aec57c8b2103a606ec02f9487066313c4607405f95f22c7c1a6871123ea46b410d835922fa0a4c38c404b801200ac01783bb0766094c3528dad0cf61a9c316862f0d760db41468013079606ec02588f90dc207b425b806901fa3c7c2e480ab0dce040c02f40fd97960afc558404b801200ac01783bb0766094c1b986a506da06ec35d828d00260f2c37080fd290e13c443a81a50156012a07ec4890d4a1aec01583b306e60f2c0cd8737005e0eec6e081bb01fa19ec35385ff06da130c38c875305260f54198833b247a2acc5f98bcb036e247a261c6a50d760f2c0cd81bb1b5a0a3400984f106b21d5443a81070156005225dc6bb051a004c1e585ed0335019e146801307961aec34e80671d35124e0db959c85d7028c175448d83e6082207ecbf5057e2afa033c19b03e6030c104400981fa002403393ef294e015405381a5032e0a34009802b00960ec2223c5070c8910e6322850b28c503f6004806727de07e4a53819f0d760a3400983cb01fa3a24a5184cf0ac503f6004806727de529c02a80a7034a065c146801300560eec025c5c9023100f6397840300560e0c3808ed90f361e5423f8489088e137430c85b9007a012c148403da20a03f41328aff08721c3c01e40fda20a191417b80fc88ff19dc23ec795099910e667e82bf16010fce41a874f09990f3639f8341123d0f0ea08851c876f33943ae8b2323d90dc628590ea83af0fcc327406780ce002435d828d00260f2c01581d7294618bc7cb867b005e1f043e587c70336030c2f683711cb64dfc0079609075e10e411a81f90526195c2a988352736146c79a8e31271a0f341db82bf1706357c68e8d5b1aa635646a381af07850ede23e83b6879b0f34349443980560024a5187cb2952554c20fd45109790f365988cb9083a1f5c04682c0876f2a94592808f16250dc6015800900ce075ca51862f051a004c35d83cb0f8252a425a937f001a10b42f988130801049e0db81270fba252a0f7cb2116362be458f8b190b021c220ebc00903ae528a0efc3730765075e033862f1cd9019e0f7823b052607dc0fa81f90482002435d828d00260f2c01583712952528c33d802f03be1f042b187cb099e154c41a806727363cd40eb8e31271a0edca5e84bc876f0a3400983b104a600a404c804486e3090411d829303ea07e400483cb00560eec1d9825506e20dcc1ab86ed29461aec1e5819b171a1d52148ccf51a221c2c6864053966e2bec59a8b0700a62c3a0f7c02b0476002435d81f9051a004c1e581ef29461f042b1883503cd07be015823b052600241e583bb076606ec1b8938303cf10b421884b52915077e35d828d00260f2c34e81ee825f12e437040098012077c0f3812f051a004c01583b72a7e08fc0fc81f70522107c14f87e5000a19942c183cd0dee3a5220fd4e1014e0a3400985c88523273400d829f014e107c1488e3929c1107e0208096876f00240ef8235076e0a72135c28904d640721adc1a5032e047a0f3c00903be04bc01583b107761e441ad953f047e07e41e6829f139a067c05383811f76107ca1094db03cd0f36146801300361afc30b866486b700ac1dd800903be0a340098235053a00141ad43658f32133214ac3cb0be64fda12ed59b1249077e09780090056077c12e8295075e50ec1b294f311e90a5612e802b076608fc129825d03be0a3400981f70b92047212ec1df037600241468013046a0d5c00d82a1034a02ac2af811884b7010438b41df801204bc1e6823f001204bc1e6802b076209541b687810776273414680130796)) (q (ReplayFast.packedGroup 6 0x1a7a3ebc50109d244f23d7c6ef23751eaea0685f28c7f1ee40e9457988be32f20cec19d0c7d04f609e85788f4f0c2465f467582d2057c0c740d181a219d20ebc1d701391e66345939d1fbd111e3f18e0a8873111c21c443f800a23f2052c0a5087d102e06a80d108160b823cbc0a5088910ee3d785190c1a10ec272467d910a1472052c67d01491e3617a830b23251dbe07085c48bb3070c2ec448d8a4212321d5c3ab073e33f23b6c0cd155d1d961e487490ba51d8e9d887618832101c95241d38792074a0a3d0e5028e45823aed44906411d3e092943b1e211d367188fdd2c251cae277933c822f18b408b46fb8bf63ef237ac60d105d1bbe377830905e2449a377d26705ee450a375c6eb089a114483246eba0ba117c8e746578ee6174c307463f832a05da060c41d018117ae20c85ea8c67039432b455f81ca18fa1cbc715072d0d4e0dd855e84e709cc4df429386a618ca114c399045109ce1cc82728057069c01540138526004a309d5c50c250eb600283ac8db700145ec455581ca155236bc0a70df51b5634e869b01ca13320f9c1e903e510964018424872f0e5c81641b383663062365cc271c691afe0dd8db68d6b31a45d682c5159d11f623e8c168b4756342d18b968d5f0c241859134855f2b3c1628c6884d313e427f8268855b0ab415782c519811aae18582f523311a8602f931708a2435a02fc45700bd1a4e100939c8cc735841d48b828c171fe47f242458af2198c3054157848a0cf40ab418d9ffe4a8c96190a1031a4b02340d3b117fe469a33ac0d5031d19be3b68dae8aaf007c09f85568b47167c2d18db08cdb06c43ff87968c2b1ffcacb893685df0bbc675429185220b7467a413982722352176c6150dba1ad417646658cca3eac2278fb28ccb11842289024807315242a780388ca72dc467983a31a090cd619a8cfe8c8b0f042e846378b2e16645c446179bba389202fc45b00bd17be6328c83069630f22b1cc8318ca0d1462744698d3a158c04e883484f317bc79d82790c6e08fa13ccf3b04f211a22f7c6e10bde1b8a234d5bb0c2a11a410f86168c6f07a40e3869d0d361e2431b45ef8d6e03942f74609971e18221b2c1e9038e072c1b243f387e6066a293cc4b0a4e30ea319c2290ca631d2070c00501c118662f680670f72066a220c34d0ab631ca040c081088118461668c908beb165c63a45f1987e3c7c63c45b98ad216e22c1c00501c21b8218ec73f110624b418e82f50ed5137e26f858318fe153465345838a92152c641455b86920d3c57f453b870a1c9471e87e30e8a158c3e7452787462d3a27ec7e50fa508ce40287ff195d08a61ce839b16cd089e27e82292376089c8074229845208cc7e444fda53246841158ffa89e313c427e8ca70a82326227ec4fd0a7a3272278cc9509e23242091c1230775146e5bd8c73068631520f9c1c703e513f62a584f18a8a323226fcc79192a153c64842cd8b220b32261c1a10f1912ee1a98b6f07422dda1c9c39316dd11f62cb847c84e70e1c1cf8b6c82770dfc09d876906f505060a0813f0f3909b66198273210209b4831427384e60a148c244af85c63a5223fc5510e5511f62d18b4a81772f245e78bd5177602ec5e9412d8b3604b2215c74f0c9d075e3a781d688170f1c0c7434797be0d1a02dc05b020e10021f4cb09082e105480043d595d217c4139828523110f462fd86070e550e06341819a86e7118443043478bea2bfc1a7834686cb07f4196435387320e941d38b88865b1a6c34e809d03a50ca63e08ebe85db185c6a042bf83d2071c1058e2b10210aee03f87a68573029c2b942abaa1a0472144c52d03350a0e03f826084ff0e043ca836484d314048b441ef9f5e102c85f41178ba61a8a03ac03f00e904460d6847c80cf17b43ba405f8892433a017c5d30d4100ae0688768803718b41e9873280131544abb40058012019c08b86dd0036001407282828013045c03386e301ca002401781110c2a1b7400286b928264dfc006802b095e0ff402f402b8d6a1ae400287e501ca185425c81ef0056504c9bf800f0766097c22188f50e0218442dc41e582de0472017c11700ce039400486150dba1f9435a81e5005e3f7a0f7c6b50c1e3502017c23b048200bc10541e5801a005c12f88288223045c013806780ce00247ef40fd8002100205ed48f0415019e0728117001200ac03381111f2e18bc05e937f001a003cac081ef0f82079425780fd0be60a242b183ff0d7220d20f2c0e5022e07bc34d81110c5e00ac7cb80bd0f824dfc00684310db2066c0618009001e1b7c0589581002210b42f9941f08021bb40f241ef80560ecc1dd8009022218bc9bf800f2b0200347cb80e503de08fc6d6847f04161c04196883083df00ac1d98009022218bc9bf800f2b0200447cb80bd01ca36b4353847f0c1a1c0417181ed864e174a088c009022212bc120806706a207ba088c009048208ec16b842c80cf00240158e5b047609040f481c702221f04033827f03e605a40af85228223396c11d81e9038e09040049583022e00ac1dd83b302d2057c13482ab095e07b4743883d1e6a3c141c081111db211e40c742ab9cb608ec0f481c704820aac25a8dad0c660ca42ea42abab063b64380883d0855043608687688513092c71583fc85070e142b0427fab1600240158e5b047609040f481c70776) (q (ReplayFast.packedGroup 6 0x1b2e0f481c68d8f10c423c842c85e70bcc21844158d96052a209c31f053d0f9603e8e5e86ef17cc20042f38d8e10b2177c4150832104c20d902883470c9419383770346063a09cc2f32205013e177804f07ca04e2177c3e505de013a33fd373277e145a247ccb326ca11441c582f924bd0f561ea8b2f091e493a054c0a90cfd1b1e2e986c70335030642c82f5233603047e240ed81da0d6243ec54d0a7e36d2215c3f7085521e6026841b083237ba422c84506163cf23f3cd750fcd21be0b381188abb224c27484ff10dd13ce8ef84f323d9149642884ff10fa28dc178852487170e2c85c45598aba15620b3c16702ba063a37ec7bf0dfa37b2144cfb50ad20a2443c47a99ab6331469892ad1aa50fc626083f108f211c43d4488589fe13a47b7487d917a13fc42cc85920d5214e43a885308a521d643e88748dff557439a86638dfe561a1bbc18f06ee198a2c2c2e10d3d075e3f281d680a3161402848818032370a43cc55309c11cae43c850509f21caa429c4f910a506465ca819090fb13e428292f490f73eb49d4835890f33d1c27f84e9267d21d697784ff25f121ce8768451264d21ae2c2859f17390fbe21883ef085921963f187eb07e50fbe1f784c090c31cd4171810102311aae39a802b023119be3378b0c88a71aac229485d9fae0bd47e2485988a247523c6c519277e1a7a2aec78d0ab91aae35591f105e24a12428c85110a7214c17a8efe90a74a0c17891ec90a34bd493182f9236d213e3f187eb0fde0fca426c6791f81102e20582e28cdf00e4337484b8be61332339d1b921fe052482c45798af219cc8ee830d220521262288461265511062208bc2908f058c40645d582d605842ea484598b22bc241dc3cb1fbd20e641d883906960cf4695483d847a001a411c82318f120ee41c8d1d0682357a3b3c8031836200c3b3483995fe33d41a28ce8906b34b419e8d66906700040c78069015200a2417c001031e01ec0144827800a0a6240ecc51192a0d14634415782ae2072320c07b0c81207657f8ce7068a33ca0f8c1f12261161e066858688cf119c20d84191f6116d611f8006814316d4050481b97c22f6c5fd805117f9105e3a284168fcf11d40c7455b8ab63f1a1b8c371209d1f4e0028aca8dc70a3c95b46b79566475c55c46538fce194a1c0cea5070235ca334c5510f7217cc36a455b8ab62fd41cc8bd68b83170422f8461258d1706853845d214515de5aa808b1591156e1d383a11795146e3e594c488ab01048b843bd8e421ca426643158a3214bc40e42ad855a0c521a6c55309b90cce97a84f325cd0c567228ab4848f2fcc1598bc4848b1aec30940eb869a2fa45e6834b180502d657f8315048d002e3e286a4800f1a2c1d1800701ca002c74b877d2426509c3bd87fb0c5a15443a287470cf21a6ca0d811d28a2144c12280b50b81002e00383330746001475a941b023a0d6c0df811f0e32394c6ff80eb00162e9c5db8ba317520d143b143a3875a1a2a1a3c51b190d0296269852d01490cce003831991f21a2a188d457063250ea151c08f011a2a92048cab517d20b2c600402389721a92003d41b023a03742ad95dd0122001c01180e5000a0c4405a82a2862303943be862d284e484c30c85210cf64dcca1f831085472d145d98ba70372202407294270d122ee42cd82a30ff62e9433d837e80471df433487c701ea039401140b581ea008e3be81c30ff5001e2ad8005176e2e9c5d98aad00462d1400380050ab62ab4011833307062d145db8ba71766024408e80dd28362e841dd83b106961e443e588a3113e20fc56f8bb10aee56d47d284d3175e15147ff91d7016a4282011c55b000a2edc5d38bb32bba0d6c08e941b26de1bb407a834702962ebc5d68ba11ffe1c4c05c8022866700142ad8bb7174e2ecc08e8b450666001e5d6854b0b2a001c5d0433389ce3cc45d0839b06964a548d0854f1269087e1f1821e812302443454311974e2e8c5d0809f1749087e409842c8123024435c86dc831b14c4243409186b6207c0c6821f01210636add877b062257741ad855b023a506c9b781bb0dda03d408f814b068e1e641de864d03190246add877b06220d6c2ad811d1e621e64743951f01224ddc5568455217e02cc80c421fab760c44aee938f066620bc1dd821f0dba528c12f86b7002e206a199cd8706220474a0d882f06661f3c3e989030a26209a199c6e30912156c08e80dd000a2ecc5568b45174e2ee404583a3066520beadd80e5020e198452988f4862304741ad8311103d20ae2a18549180d207ea538fde8623073401f80771d4a140c188455b903e04721a6c55b1a9e0d3467944418ab6110461d481f9e62002a123c24715fd10be1ff8017103d105e3a383fe882b10bc20b8415206120a67e784112385207e6f183fe903b146428e852d14a5206e2168431096a1002409c19b0be61d5213ec27d21511fc618592908e5b3c949a340d581aa0dfa372c6e52341198e06882e486f70dec1be82530e590b7616e866319e91f9e3f38d5107522e023c3c5510f0d13be8ac84ef22c11f9e1ce839b17251eae3d583fe8fbb57245998d048d43498417b913a8ce70c2c43545798ce646ca0c1c18312910f56254888c80bf017c2bc86a0832306445cb427784ee0f523c3c79d057919b667a8cef1a2234345b983e50f0e166c336469f8902) (ReplayFast.packedGroup 6 0x174c296881282432e3c6d686d901ca04c408a842d06b2076409080f301de0502090c6d90262122425c84b5085a0a246d6835905b20764798833b01324f3c1dd81210802156c43d875310ea11f4067856f0716303216cc1d9085a04545c78dad01ca1a3c07b8141828222f47ef4141a91e0cac2b280290ba6066c0a08718851336b40ec828910f60b644468fde8263533c336851d1b5a1b6425a84b908ee06ec04c83bb0242156c09888db119519b66d684b5097210b4a6a84770376170c18a81e70f3114a621684772bae06ec29485c28b771d442dd43258afe0c92090cdad085a303c9fa948f040e3ab40904529862a147429485188c6f18b423f41218cda048445486368cdb164433646379fa240e417c8ff28ad340d47f882f91f9d00560d2801488fb1adc2b4863708f91c5e0f9820a8dfb193421646eb83ce08ea074c61f01d118de8eb86368dcb079c2da46c7844608c405990668cdb1bac11288728ad340bc05990e48a5316fc2b48812882b14a457f42f58d3e1de49fa8c0f0829014e2e1866d0b460bd4029413182622bfa2c8c5911a1a167468b45918b22165c68846738d8e19cc0a482f721151b1e8dc82f724c90cb61e4832c8c671a6c31940e9806603a2357c84f125d1ab6ac282fc85c30b84631442b8d8210aa32ec6770df9004e0cf80128c8f073c3f64281839a0a0231ec1cb10810c761a0831c8c67072c3c44071839601c2265c1cf0995188e01f865c81d318f4074453b81ca14ea12ec33b04b90f161e2823e895331d43d18cac893b1e846dc8ad5093a32221d3c2a1054e067c884438d874a09cc1c68b7885c30e641c683a71a75035617180d505c1123e24783a5073631ba247cb6107322e12173c2e718e111deaeb80fc88972d545b182cb153510fe2c68b608727022c567432389fe2f7217fc67b13c253ea174c86b1fba1d3a0a5cad501cf32941658c6e80a31a2c02880b480ff08ec0f481c701e203dc089811501ca10b4a47843105ae16f426088b902490146106814b1f2e014404c86a50f3e15fc14b83510e6a214403f869701ce3e1c060c48f1182030203fc14b052e15fc0a583510e6a044c08a8f9700a21bec35280e5047610c421682e9291e130416b83ed0d8a1b1c0928755031e171403f84530b7a58243568190852f3e5c12040fda83e10b4a5280fc82970e4c21f8393299e0bf417f8359020a40dc17e869f06461de414b87a5181e052a1c9c6fb0afe53541c9862f0c660d7a1c9c0b526b20bfc34f93bf08510bfe17f80b4864b10c421684c108ee0fb440942ff8d4a251c2bf82ff299e0a5c34f85190a3a1e343b685ab0f4a139217fd5d726b2535435289470df615fc5c3878d0c5e18cc0e442978982231a10fc27319d60e4c61d40e78b4e112a05ac005162901ce0028c3e80a315fc352821f1cb6039c0b8803f03ba45c438b8d652a3652f407a944b284605640b1803f012e01cc38c80f5052e02d4028429781ea3c6c01f809700e6058c0b8808705fe114c0898c5d0cba191c31140e7843e3cac72d857f0d4a575c0738297095210fa14bc1bb1cb61a7c17e82e305ca0c94193951b026e173cac1817b052e1712254d4bd0376400c25486af05c634a4a2480b51d4e014600280508d5f0d44a5a44a98d3e210c17e43f18b2222ec2f0430d861a12942538ad6861b2b542548ca4843f1a2c352857f06020c3469481bb043e4da415b817d026a58241f7c29f06bd087e352857f06020c3469480ef01e63e5c0dd815d0f7e0fbc75094fb2c120c7c00b88892706087a1f7c3010d4a057407780f3297a0fc2186c0ef01e63c6c183951b063e19ec98d43079e361cd408285ce86030674a4f40519872310461f8c4300a230da179c48f11821baa0e4c2f3086210b41f781c90ea90bfe0dd80e5231a0bf478d80cd0e6a03cc09b871901521304010830485fb0c3417e82ff060e43fa17fc30105fe443a186c6e50d5e46b418690fc860b1fc47578301060a46ca3f8ceaf0fe24692465c5a3061d0bf618182fd060a451a313d0e5205e4d1c8f386271d9d0fc6072842d07e210c2287c42d086212cc20042898a1e0a22064c0430191034606882de8ef31de44d68bbf220d0c3e8a091b9061e4be20f6c3c903d91de689f8779236d23260fc823a918f00842bc44a390b2121a17dc4a305f52316a6a829e81db03b41ac436f864e0dbc0cd48c3878e0b7a460c30b05e228da45ec6131682223245cc07f105d22de3df81d306b122d62d795d091670f5478248b1883640542049022915f145434784e487ab04941ea43f987f202ac05783fa87ab0f5474385fb23dd0486454844d024122a611186ea8d1f1a3c28e46a18d420c24178911e826304c45ea429b863e0a6a098cbd115622f5c92085930261225611882251fa10bee9b184a9094a2ca217ac2fb0262450417a912485f704c418682fb24c9075e0eb83f291231f14a28488f89fe230a0c3c1bf030d14a61c585288ebf1c44aaf438b87161d7c73d90b48513154c144488da7ee0a82160cb3101660b022aecbff236d0b2646d869f19fd0b1e2ae8528812302441648b2b058e2c42435c1251c623c4220ac41506b106465ca886b03210b5e16b823a81db030c076488b99ea475c68642c985920b146a643d5824a3a1c2aa891d0535008601083d4911307d411d48878c6621660cf819702ed))))) (q (q (q (ReplayFast.packedGroup 6 0xf2c36e869b0d3a186204fcb4f16a2038406a813b013e2d4a297c34b169d12b65ab84ad153514b65b08529894e2a6a293ca9b0f3e06fc1498b5516c2129c38544f39bee349470c44e18e1e2064618411b83360c9c2f340d3a8921384069811a89cb2bfc29f883489af00142e340398cde2c3401c887c84c300c4b01425f839a140c130825f063e173a269c4831e2212d41fc44bb8aa60fcc27243758eae1c440049012821b533c3178e630c5e4dfc00882350cf63a6c35d83cb09760dd4086819a897708d435d862f074e1a9a204d2d325e210242ae44078db211a2102d3670836101a034c3230db23cac04c84b711c24f040de94af297a08142e881611b5a0c84034882306c6001461788b0894b001423b44a19dca582224fd41f037e000424f43f787ee1aba24fc4b7037e52941fd44978a32125c229819a892f147432e8518880f101c80d44779d8a2d12191c0990547243c262428588e6119c151828506450e3e25e869b0d3a1b6407282ff071e2054aa9438f897a0e3c174931a871f12f424382e90e99053e0d7808b029d0c6e373831a85b732dc16d432b8d06097a0a6c19b065620420a4c38f08ed051e0a4814d028d052689f90b302924bba23ec39f171511de64084a518fd0e3e24f84a119490c963818c70861f166418742f9871e0e6c62b421f84e60be4192821e88a714b432486f90ea9110e0ad81a8887f343c3488d10882b13441b18156881f1f943e74323864613ca166c2cd0c211036329910915d510062f983fe870b0e144304289851221421dac39b187d0eae76d916718950d261a485950b262d9a1a2cd471a4e0d146c042f7892e4a2c8fb82f722dd0d2665485a116c10cfe1a4833f1899062e2fd818a871b0fe4435430b90ba0bc41858ff880b70a4c02d437786ee2d5c1cd8c64871707241b1437787320e945c041d786c6075c023405b80b6149a1b9c6ef10e21eba040c56d01010c9662b838f16a90c561b9886685f30e3410f42ddab6a0ed20ebc28903ad0a46310861d0c3647da144c29105e6103c16e41d78d32075c14491e883af075c17c8ff1082249ba187c43f193d0bce6dd903c85bb471498a82f924e10a46206842303ae3fb417c901e85130be494041eb8d3e0df410f41d79052108c2068fca839300143a141398d42464c09c91b2827b008c09e802683230944040938282632c2c0988af282831ff42f0413f97622ecc2c08bb8827b56ec3ba413183d62af205ec005120902ee3e28120810b02640b5880c80ff1db4027405b875612ea011c02300b60214316807f05121ee40118773014901fe02d894700fe0d4405d407f810a016c39287210f72008c03f80bd2bae072205ec3cb0e4a1ee40118324814b03841af83cb0335021604283570175021602d802301760484042835128a202947cb8121042e0d7c05a872b07964efc42987c10649029602d8023024202ec1a8808529aa038410b835f016a10e413482a1277e08d41db408580b6251c011805b0242147403fcf9700fe02ea02dc0230d49014e1d98584804702ec1ab80bb01ca008c34d869d0dbe10c421686d900b6014c11d8f97010a575c0eb408584761a749bf800f1cbe00440068f970802181c32484eb054e021439894490e5607b2042cb8710d2130c2f94053885a366c029405b817610c436c842d00461b7c34e869b01ca1efc029823b1f2e4dfc00695d707e60dda029c42d03ce57c41f9404f91861da2011c0bb08621b6425a808500a61bac1a8842d0176014c11d805d2be22e3cabb8431004612246d6833b0806039405e82d900b6013c0cd852d1c5a15c439580a50e6a069c1a983bb05e60a42052d0030776064416e830f0521013e5c79577067603943f194230d9a16e405281a706a6512c1dd94c3009e21d420a85a308a50296244900301320eec34f8591052209a43134053885a36b405d862f046a1a9c9bf800d08020504317937f00221a9c33b8dad171e0a04a098f972aee10c4011868906760b8c25781310a521afc380832100a502165c79577017610c425a86d9004610b46d680e5010a029411d86eb2be201740cd87530a5a0b6428c851501ea03dc09e40a5971e55dc6d6862f1f2e4dfc28c800d08020c542978e08810b2e3cabb80bb085a10c425a8dad01ca1fa433b84cd0c5e08ec375805d0716145428e80a509a614bc0d3879d06a202f42de80f709ae04fc1298084871702ec2168dad01ca2e3c33b84cd0c5e1bac3f18431096a008c02d8e0914a504f609e85be859b0b342ce8ca886d300146f342d99d5a19e4af5844283db001461441a7813200fc42340bb817607b40d383850f721dcc31680e5085a20ec2e9884a834f2e3c0f6862d0e6602ec0f6842d01ca0da40cc87f3034e57c416c811886d336b432b42f5974e2ee43858bb283db02ec72a80bb1a820d542168d23067207b47ef42d981ee03c43098fde852b1dbc21c4219a94e086414e42898afe1cc20f6c295054105060f68368817710c405d868a82431f2c02840bb81ca1b64090869b0d3a02ec31f83588177048434e869b0db2039405d811306b2076419680c30dfa56c42758586817710b40a081210d3a1a6c36c84b509720394aeb851d29aa533c1ac827b065a030c0e982f50dfa1a4c275878f181e02ea0a0c1210d3a1a6c36c80e5116d04865c79577024104c633b842d2bae) (ReplayFast.packedGroup 6 0x45e6b982bb02f1035e755944b0f161f3203fc7eb0fe60adc08b84fc809b13143e7853b0d3612f4072807f0fde0134002874307ee1eb203fc4c50f9e12f435c80e50d36074c03f853b0fa216ac1f9838f071a51c406b8f35092e16d47cb82d706b1035e3e885ab07e6074c03f87cf09ce035c7cb8707000a121c3a187b7109a21440d5868081af0fcc0e9807f0fa216ac27385190976004406b937f03d61a7c00281c9081103060d2818c80e708f41e581a30046075c04c80d90c5e18b42ff85fd0bf61a9426284bf0f3e06fc4a386c5015e53a42f28075043a4f44060869f064201ca060c4c5037e12fc1e58113279e1f9c78883ff10f608340608467050a00dc1c9852501162b0a060c0a1112601cc0608850847b03641af414784da051a114c4e728921caa112c6cb0475075e06c81a300460a8a0d1c62f032103663178047032101d60d1840a808f008c34e86d90c5e18b42ff85fb008e075c03a8c0f000a03645d482e305ca21e41b7855b08e5075e112800517522e8455681d710f20aa40598113034e119a112cc0f095611ac4ac8005045218e411281a708361b1c5654229800a2b0c1628c3a844b0c2c1798dbf083208940d38fc91f3e028422f81731129075e5d48ba105e610642b440d9800a2ab406680d90eda3cac1608bac80eb17fc2fd88811a89011e011869d0db218bc31685ff0bf6011c1ab8075047607a40e3810706a2027c0eb847300b600140dd8b69287a1aac43780131395075e6d08005187a2b2c641875f1909027e08381e9038e0eec1d981bb200604dc2e780f301de0c7c291407586ae18bc11d81e9038e008c19d869d0db217fc2fd86891e6a0d443aa819b0efe01d40028da1187a2b2c6418c8518ca06d4388861480eb0d8c1c58005096e171c04f80698776016c239404786ae17fc317823b1e56351404c80230c5a01a40b78ebb26160f0c02383b7000a137a034c0990c5e08ec0f481c7004618b403a93c100d2216ca5740758bfe18bc11d8f2b1a8a1e4c01185fb097a01d421782e9077101d601184bd01323cac317823b0c06075c01f80a900e9075e801809880eb07a40e380750dd9011e2fd862d004618bc11d85ff1e56351404c94af06ae1a740b783c30b22400c023842f03ae1cb20c8c241000d051e0bf8147006d060e3e2863682a34efcada9568827b4a3c2269296827738e411e40fd8226067204fd3c1097900de04f803681ab36b4138409f95362d541a48a9b16aa035407082b3169a0f2c07e8b67013e2d945a7805b07760dd41d6409f95362d541598b4d07961294070898306ae0c4c36e86e10efa509c3fd83d3182619ec04f40fd95362d541598b4d079612944a3818316c203f4070898302a204f45ab8b5d020e517409d418396ca0d5c13c40fd8912454429640d581fa2d7401b80d529aa507c0c18b61037e1c645a88741128e2d9c54d8b55036a08a45b28b4f0cb6151c0c88b5684530354114811c8307035408e80fd04e62d7206ac0fd16ba03540c18b6104e714a409e8b6504530d5c252418381aa00dc5a780fd16ba2a6c4a38b6704522d5c0318b4506ae060c5b2422981aa04540c8c5e90895035601b8b4f06b6506c06a8b61037e251c0c8871916ce17a45a8809916c61a94348822916ca1c441a092cd0a26170206ac00701fa2d7454d80d50a5204f45b2863b047a079c2ae8b6281ab2d5c256854301a906465ab803703222d94114d4510a261df20c8c037128e2d9c5a780fd16ba2a6c0c1c54710da2d5209ec54501a903f61688b57085a2d3c08380fd0232575c08e856516c60b445ab833b020e517407089830a4e2d9c09dc469075903f61688b570aca2d8c07e8b65020e51740708983169e04ec9f595dd16aa0d2c2938b6708d2198209dc037169e0b445ab83ed16b203f45b2856516c623e45b08803020e2d5409d83cb0fde0f241e38b4d2af22d445a982730d6620945af413b96aa045419d8037169e0b445ab856516c623e45b0852d020e517426a898303e204ec36a8b6704521c2a09dc11501ee0fd41f6813b027a1444289942311ea1f8c2ba8190827704f4289818281fb00dc1688b5702762d9c0838fdb1f5a1d1ca2e8e550ef6144419d8b4f2bae149c07e42d1806e041c54d8063168a0b445b28357006a1d1c7d695791d561dda1a4c2cb16c50b4601b8a9b169e2d540da834b02a206fc4a385cd16ce0a4c5af85e50e221e142bd860a82a32d84296854f01a900de01b844a828338e4120403796b600dc5b088f916ae0f5c5ad40378bae14b454d81b70bae03542a5853d0a922d945ae8b57006e041c7ed83dd16b2028c09d8b6706921ff439d85df0fbe23b44918e550e0a016c3d8413b9f5a1d1c07089830c0214840cd8b4f277e2d441e38b5516a609cc1d882d31da9035654d89c516aa0d5454d81b701aa2d9c0a088f7114215945b183cb16ce04ec1688b64827712945b380e113061b741ab86891b9a1f8c2cb815116a61fec33d83bb02750d5654d80e116aa11bc5b283550e9212941599541169911be5aa8a9b036e03545b3814111ee2284168c01d169d035623b856516c62d5423788f7114223bc4418a9b036e03844c182b3169a03545b286dd0d361a74297857d070615b442780c316ba2d44aa795ab05a207a41d3456d8796066c275809d03f23a6a2b2c6c9089515761658b5481ab)) (q (ReplayFast.packedGroup 6 0x414a098cfbf22da0014059841d02622b2a062c61f046237ac9c38650809345b400281d10d920314768804922962154455864d0db245b40728e571276139c115826f1d0e3cd48a98479096e11a4228844d20a645a42e181610dd904f61a58c4680934454002862100924592098c023023901be67d91348093084c024841b04c101666a086e080ab07a40e3958b00aa0164231404d81c201bc2db85b10f7e1f2c3e281ad0d3a0134370406f83e601bc28d8f97047501be0ec8131035a07cc07086e1128e12f405e869d0d3604f4303842b00de0d441ab88af0cfe082417f814680df07cc09881ad01c21b844a384bd0d3a1a6c09e842b03b20d5c05e878f00de1f440c986690716209a104ce390475051e434801126fe07240a341938dc212f43f7820908e2001426181930c2d082634e869b09d60ec4327813c83e703840f481c703b206b434d86e10c7a07cc10486d483e71a6c0f481c70dc218f411a81f30c9a07e43e08827017e21141b441d98d3a1a6c07281d90db208443f187c10f721e442b6822504720d943568368844b1a74108950d170d084634d80e504220ef40f9823e842308447cb851c8423076436c869b01ca08e40f481f3038e1b541de82098aa614520ecc69b0d3a1fd407285ed2ab106b636f802301ca10c421685b5078a1b6432695f108d104c60d681312bad06b607080990b6e3cac34e869b01ca06b45c3851b0a2e01bc25d41ad81ea02620c9c30f006d04f607283bd055103269da84cb066d025e12d80991c7205bc0b8816302b254342ff817b007e069c7958097034a01e407a8113060e1c64083877d019208a462d883902790326064837882f704c41e5835e8263071c0f487f30dba04c472d823a82631fcc36e817b295a076410881c707921fbc1e587751dfa091c098417b9c720f2c11282b1044a071c0f487f307961b742da802310f20ab2064c3c70326067c09b80c882ef11949f4413f837656ba03dcd73050605da03bc2e100ee01ea06ac1bb283e05ea03dccfd18960e1c67840778f3e2da41ca83a119d5012e03b811d037601dc770804b070a34a2025c13f037601dc770949f009601ec081835701aa1ba41048c0e81ab04fc3b9813b035a0394393871f01aa183a09fc339009601ec03b835703763b8409b83c70661012e03b949f020253541ab81bb1dc204dc025407b80ee527c08094d506ae06ec770813700f6012e02581e3282a54bc2ff9525067235041d784af054254b203dc07729aa06ec1e3813f1a8201d409f800500f504fe03b949f02020d5c19d81bb1dc20f1c38284d91a52156c09d8005174e2ab45dc81b50ffe24dc44d8923027e0af435d82b3173d04fe5dc877f0f361ec42bd9451027d04ee1ab868a80f734a41ab8077026e0ce41be8383174e2e846df885f076e108c5d4947506ae2ab419d88f91766129c17a407781de03cc03b83570226173c18f8fde80ef01dc0dd813701e60b749b7877d284e50842ab407783760f1c09b80f305ba0b0407a807700f6094c12c958f0e32001c1d7877d02761ba429142dd81ca176a160d36f05810b4609b86ff06f10b060778173058204dca13837c85834dcc38d42898dd2525203ac4cf00e909ce19085191b0109b626e944b2949050e193804e81a7129c21b40bd87961a6c34e80e50db215b443283f9024a554c1c684d30e9e07e40a18311075e1b543e586f905b9027e160915100e62e3c6d682810af61a2404f80bd000a31e46428c830b8e1c3c083826d175203946328827294e155402a80a703ea158c1ef80370b92527a05ed151058201cc353809f171e1b644138765047a0d5c16a877c813f45441608b8f1b5a01cc16882f30db2071400282810bc602f42aa83d507ae09cc5d681f501a61d1c31b881d0ec208d49df809f051230fa069c0050b8e0ba43b980d2817b07b47ef854d017a0d5c3a380d285a30f2c16842f380e60a0436c82d505d239546a183d503da153405e42e9800a171c503877d06ae08647ef42c1a2a21b64072869d0f8a1a6c3df85b10b4e1f2c03382c105d20bcc1f984d685e70f2c44281ec85d30ba436a86f906ce0b42174c7830db207cc1d382d187ae07b2160d1510f96039434e87c50d36019ca5e80990b62169c3df84b70db2028416081f31046224c3c183a7104d0b060508f870db2039436a82c115d60f1c20385530b8e043c449847c8583383c85685531126001461742af928e1d0a11bc32f046d0aa615187d10d4d0a8e33b86b08517001441380bd0a9e08ba115c02303210316310822b1da21044062410d821a5602001c5010f4e4e94001428585ae090213fc27f201240f213fc41b083a4d2a13cc3f3080109ce00282ae84db0014764423d8c0a19ec10c41eb851600da0ebc0e10dba001455686db01323f7c70f8097007e075c1539609024a0a7c0f5819f032e06942e9831b1061075e11e800501c22ab436d8fdf0dc21b7404c89a9026e075c25b94bd03d636b45c785fd0cf6086413f84cb0aa9075e36e86e1013204dc5d48e1f012e00fc5568ba7036a021c3448489176612f44048125015e554c33d863d03ae1bb45d684d3105610cc1f8423d81c208f436e41eb81c21b740f5823d8046001a0f5c0e10dc21b7404c84bd297a036435341d7813204dc79580af0dda10ec26941ab885a11c421841a3881e1b720c6c0ad0b91) (q (ReplayFast.packedGroup 6 0x2c5c6b18d1f17da34cc38a806307220b4c35484ed1fdd0d866b08d591ab634c41b08d1c85874544244804b0b5216cc2bd94bd03760394a4f830b01de03cc0b88173275e0c7c12880a9027e1ea4161837580360dbe03b8314858701dc16340578b5216cca5e81bb0586043c02582e90206015c18542c38b5201be08380e50376527c18580ef01e6057402b80a905e601bc3038fb484db041c29a85390e9609b213bc2c3087a1e72041c11d0b660d540879151297a0a9402585a9037603cc0b8817305ba005c1749505034a082c25f82890efa484c11e84871d16020c13b8c6918d614fc632436799ee14fc67a42898bb21df2105c1a501ca16d4144820b294e528c33d87fa86bb006c033435583764faa1a6c69d0d360a321a5c39d0c150d261a48399074234421a4cc97073a30fa1a0c36d02350cde38b823a866303841f7404f83a6013a098c037036206bc56440b3816604c218dc0b30c8109e60598278830702cc0c143138166101a188c0b3093d046e059811a80eb02cc03a414d81660532187c0b308850c2e059886e81a302cc068429581660a52042c0b3010909ee059827a805f02cc01741678166059a184c0b30fcd0c1e059834c85ff02cc33442f58166118a0e6c0b303990bce059883285d302cc3d542db81661e1a161c0b30f2d0b060598674857b02cc24642ad81661912016c0b300590aa60598656803702cc00d428f81660fca146c0b30c310a1e059847e84d702cc135400981660022125c0b3049500f6059803c850702cc15e4275816618ca137c0b30c79098605986e6838b02cc0e240018166000212cc0b30be5093e05985d2849302cc2e2408981660222123c0b30b1508f60598550847302cc291422b81664e0a111c0b3099d06a605981a8833702cc0cd418f8166063a103c0b30585071e28381c6827704ec3bd42038cbe06420fec2c515b504463f1811083f7008ca5141db853a13ac2fb94a2839701cc3534133816606ec09941ad837e15ca032c59b00c9065634489f281af1f343c780d682ef027c35240c58166072c0e980c503350426059880c81d313fc2808032818b17b41ac4071981e01c410694cf08c20b6a038c071181e0834062821b282a3e82062c071181e0834a0a8fb080e3303c106941520e101567dc8195035a43fc07491450c4a450c23086cf208e1174227825b228244e488b80710dc6444402a823503b501c62da80b301ca03a40d690ff228a1184823845d2282113c89c84592276010469c8079012a05840b5825b00aa076c0fd80c503fa042403884750ba903160749145228611748a08461208e015422791390d9e3c1410591370c0a05dc06241fba9c20a7a0edd3f30bf617f41158206835b001411181ad227d071e2828032835b02cc074914509360f9c230845d089e116489e84e7208e450489c8131227503a67dc8005227e06b408e80e921fe088c1f340e9a99e08d48a180e9222106b627388db0fae13e40d68d0883830ddc61e8cf3073e2dc20d0cd610d223572036c2e3277e006403683e283331aec7c7417b95de131205bc57b17ee2f045fc8c05179a2f6c5f092ad072e2ff42d48b48816705ec1e583c70166584c75084f28167071c0f483cb016608ec7ef40b3abba02dc1e580b31c0e3744230841d1d9a008c41340b3838e0a3c0cc81c11c1e37640598202833300141e383cb03f502de05b8f19078e1fcc0e381e9047217dc05b819903420f2c7658005051e308c610835d07123ba401b824903b508e60bd8e20816f08e404383c708be388405b8f8283831fa43f987ef03821b7405242399c5205ee0bd95d6845704949f4422981722b5a112cd4717f20b1459242138a1609a4283934684071b0c0e34195883644fa0a2c0051d922ea2001c44f0005042e111935c80db042c6fd400380064344344884880073d2c312845d264e4ecc8a780e52646000c020825b247619ac10981452046507c6b788a510c608940ca8503020a01b4127828d051e483411a8202844b01047a58084828b4ecc08e4003a766453c99191d1013205140ba92db050e0c24001421384ea3aec96d421182f6188a104c249100d069e0bd81a682871fac0a140c18fd603020e6c1cd105d07c60bd81f083e70d5c31d41d9a6aa13ba0e8c0e506f506b63e387c5228106ae2d29450829f1e14305412b814604ac21a814f106e22fc46f846d0fbe249a0c9c3570ef9036606c823d0d4d051e0398e6280df14dc29a864907f901ae00286b48093139c3ae403380d645bc0a38fbf00d645bc8b686cf00de00cc31280491cae064c118811d08b2113c22e910f22ae454c8b481ad07b603a44539115101e08d47278c011816452c0d5867d093235520d6c4e702620c820c9c00500de4594035916f1cae1164111915708c224d4829844f09ce0c84134915302633acc2b3860d04a2138c70683c080df459420d8fbe806700cc7df406b80de0124011806b22ae0c8c82981930092008c191905301c204c40028e5708a2117c1eb86a5098a12fc8a991690b62178c238847500ea17c20c9c6a5098a52f4050406b8092116c22484570d4a414c8a99169116a0262024c04922de01ac0a3c46120a501ae024916f08b2455c22791531a721b74024c0491f7e08c48b64049a2da00147df8131221e18840249157084202e4035404980923efa098c1311cb6) (ReplayFast.packedGroup 6 0x1740b98d070dba056c0b2823b04c20394089835306bd017602e8f970476016202ec05900be008c0728113015a01740fb8005004a0a62062c35700b102b6079813280bf3e5c01181a500b252f40d3805f0b0605ec25e80bd015a08ec1b2814d057e1efc9b4405f81ca017c1f2807d0319017ea5e802305f613140d281a71f2e017c0b987bf016a02942ac80cd0285016602c80c501ca3f7c05381a081af11040a782a5067e2e9c19e8ba2818b001c02c80c502b2058c0d440c581ae001c34580e10f32071c34e869b018a0ca43df81bb2b1d071e40f868a834302ac2e4418182ca0c3a06bc05901ea01640c0817300d6035c39541818f9e361c345405980b20ebc072868b1fbe03841d687c104f600b415382670c9612820bbcad5058a2eca0b8c1051c11053e61d8ba108820d0c1528c3680b306ec002814f299e1a2c7ef80e11ada0bf434f80750446216428f86d500b21efc2dd8358829f0c04a0a8f2b000a1f3c3c5879105ca1a7c6b6413f90b20674185410f84d2084c0e3916082170cec0028ad50b2a2b244ee86d081d7001401b40c78226045410840718d361fea02cc05900e2208202cc059018e1dcc127862d01ca1c742b0828c818f01643b9824f0fed01c636c80590c5a01c43b98283049e1ee435340c188e6209a038c0590b6a09d403894ad0db218b43c986a70cee0302038ce5b00b21b6411d824104de19dc141405980b21b643c9877d06720d5c15e80708183090415e85b480e301c40eb40b78f261c5a054c7b90302066a046c08d006d024636c87e0810b0014085408381061a6c34e80e50d72066c25a818103361f44a3e8085012254340ce409183360214072809108ea35d40b39524812354ac006804304f2128a042d3e30082030404240838d3a1efc72d950d02fd00d61db888a805f0ffc23d822a8037514401a802f01e603bc00d88f900df059c02bc31f06bd00be01a801b0206041c02b802f2a19015e01a8113032100d601a83190035012ea5c9036809303840cd40358036527c0838103006a08ec37e850e806b006c47c8035023a527c11a900329aa040c1f182a106bd00d600d81e103c6400c006802f8bf6143a00dc01b295d00961028362803716cc2d480830b66015c00d804b09ad006e0378057297a006c0b9802f05860092017c02f0b6601bc02b85a9297a06ec08f936f02060ba43b0877d10721534272402f8b66006c0ae817300de015ca5e81bb0dd209ac012c0770429006e03785b3297a0bbc01a84bf004a006c1d64025837616cc2d4810f00ae01bc190802f004a52f4024817506920852024d41f297a0ecca924035806a394ca4f810529aa04740378057037616cc2d4810f297a00bc17780910e5e03440bb8321203a10fc7ab823500910246a50949e806b394ca4f81030b5252f401a82e910d60ac2037c0c701d60d5c0378e53012101be063804b01d606eca5e82a50152527c1ab915100de16cc2d4810f027e0c8419d84890dd2070c16d84ab0d7601c405b40a9a97a031c02580eb0fba454403781bb0b6616a408780e501de03cc0b8817302260c2c0548251027e0dd416340eb818e52f4152804b00de015c0dd85b30b52043c08e811f02e205cc081820b0fba0a2427492eb08c242c2063c06f00ae00942d485b30af652f40dd8f25029e34fc08280eb293e0c2c06380ef01e60c7c2a08cd305662c9a0a7cf2502ae031c2a08d8d164e34046c281b5073a053a063caff1b262cb46ce839d036a1ffc1e794f7146501be01285a90b6615eca5e8d831af62c946be81b50f0a01bc6c080c7068a3c941a58cfe818f34fc112406f804a16cc59281b5297a360c02582a51a7a349cae38cfe80af06ec2d985a9021e15eca5e805700de0474a4f833b020a031c0258357066a206c19086e9095601c2063c06f00ae06ec2d985a9021e0094a5e872f064209cc6c18d7b164a21b467f406f80ae06ec07780f302e205cc037811306160c7c413406f8b6652f40dd811f26de040c037804b04161f74859828908c24bca037cf250e5e055c962405780ae0d8c79a82c30b69015e0178362809312fcaa982b4805f527c08182ef0202507c2d485b3297a06ec188826b19b20ba42fd860700960a1c0248216804b52f42d985a900ae00bc801811d0676527c0828025020606ec087806f00960ba41b1406f85de507c03783211abe031c188826b0342357443b8bea818f358434c871119e901be1e8826b06c500966a38d491aa2352c68d80c7004a1d044678d2f1252012c3218d4e805f53440dd94bd0b52015c079815d0b6601bc1aa82d3023e040c087936f005e082c39783631a8e055c730402f837652f42d4805701e605742d9806f06aa0b4c9b7835b02e612fc13681ef0dea0a243aa8415005d07be0dd94bd0b52015c079815d0b6601bc1aa82d3021e0c5c80e817108c207ba18bcd471a9235446a58d4d09921a4499d426da97a181c36084871c620b44136874506c6055c18b42d39e6a09ac2fd937f107901be2d482d300de0b0a169c0ef01e606ec089830b063e015c1b18826858706ec072811301de03cc0ae8167015209de00083fa84db09dc0cd410f8d7a53541234083837601bc13640578b52015c04181070a72350c801874b1f69020e041833b0b5216cca5e81bb021e012c15283570586069412380d1062e0d9c1b0853f1ad2)))) (q (q (ReplayFast.packedGroup 6 0x122400280c500ca4e9c01b406380d60214244800518e631d45d38ac90ff2018c00d80f518de06dc2fa85df11de220c0b88347189a028c8018c6a81471a3410d95aa80c700145648ba718ea01ac04284890d1600dc09880c718de12e425b81ab028a319c636808b00c6028c3b88152818f0014098803715922e9c63a8c7300d60214244868b1d7223ac46f80c7046208b4031868d028a31ac25a8c67000e054c636949d06b1031e0428489000a00dc63a813118e61fe45648ba70d16031c0a28659084a0f7406b89d90d1a1cdc7fb40c7800a12d41758c66818b00140fe8c74816f001460882c518e502be2a584e0810b1a2ca548fde8013051404c80a10776194c7d390b521661b2410680090bd642e2018c0310109002607086dd00fe0022056c34d05d9020e07284b90c1226f203fc35700f707cc0c8406f84420c0c0ea4015802a0262036c0e50766044474a405f83722b2202cc3b518d1006600c87c90cfe016400380190e52017c37b81cf064e00f44a385610b9656f202cc0190e5201bc02c8327046d006607086f700321cc4318805f0f7a00f42168191064e0d049b98359118a0b5a00cc05f0f8e1ef437b872300da1484747836d003101b63e38723039e1bdc13887eb027500661718019277e3fac27b81cf085a0964266806d27561a1a02fc05f054a017c3de937301c20a0c08e405f80be1bdc3e4807b0cfe1cc203dc05f0dee0b8c00f87c902a21f1c2fe8051088a23d202fc0e1007a0c9c197805f0c6220f202fc7c70f921bdc398805f00a20014157934480df54349ac405f8ea60166070803c80af038c0ec405180420262027cc6b18de31cc56485ad18e101260728560802f003400b82dc8043005401083a2802b008400a87c50f8e06ec024804f00a200fc089810880a3513428f85cf0916071a027c021000d01260dd80150f8e1f14010936902fa50f409a9609038d008600a80210f8a1f1c0248e391cb605fa024c04f002a00843e287c70c5a05fc9b880490de206ec07a8e030e61012600a80210f720122027c01500421f1c3e2804f06a204140d3944e809f090402780150042014411d87b9016d0146a8d801500421f1c3e280e500a207dc02b851f294e01fc14f405782260d4a028cef5189206941a9851e809f0054010862d2b06122c69486f711920a0201ec7bd033500d6637876718e5008607081bb006a00840af8015299200f411e87bd0336013c0c7816f29a9013e1ab8351020e1d54325823a807b00d40f28021804200d4a8b803d09fa1b740ac80f301de03d400a94c9037604ec0c5824106a2031c11d831f047100f601080d4806b008400a80351c721afa01ac0210d7e038407780f30482044c00a80f506ae54c4016841307d500b60dd831b04bd008600a87c9004200b4120803502ba03cc00a80ef00421f2401687bb03760d4407e818f063e00f411d4035804200543e4804e805b06ec71c813e804316dc00a8f2b02c24ecc3dd87c9037652f4010835106ae54c4a6484d91a5201ec002823b007a528c092830d098210c409c88b3080a30f2010c0152992090200ac015005a0d7c0708020805b00b408e402180b200b414b86dc802b00d4010802d00b203940288d0700ae005414e4057805a008401a80510faa50ec08e816f11e900d6010803480a30144070802d00b203941538015853e07dc00a40518376008401680590cf6122cac782bb052e05e201ac79109f5008602894a900a2015c2418035005a52f4010805f00de331c37d857f1f2e18bc443406f80823cac72d825b063e103c14f405f860a02d202bc5af1b12049424c405180b200b40288241006a00b47cb8e5b0a65014602c8035297a066401687b30f9e017caa08d8709821ddc0928d89070200143db8092806b53cc016d4bd00ae01bc02883af005a020c056954d006a1f0c01080b501c2046c6e94035806a015c35f40ad806a015c35f8083005a014402b94bd0b5e16dc0b684c1043a10a2041c35f005b01441d7803500ae01641d6804d0f961a7434d808301c200b2041c0e50fd6213c0dd8ffd02f2045c183819f294e10e40f64051806a015c180404f90b206740dd830a806b013c1d7803500b23cac1a882de806b014401a806f00ae52f4002835f016a02bc24e8ed280a3013c0ba8169075e00d403780c500ae0164a5e82c106a2041c0688005066202d408b943b076e18346b288af09e1013e027803500ae1f546c585af02d6014417a8107048e10a2028c1a500ae527a027c04f018a00d40378057297a1f2c028832305f615e405a404f806a015c027851f0fa21e442458330809f00d40378057297a0ebc3e080e10236008c19182fb1ba602d201ac06f018a015c19d805901ca52f4056869d0d3601347958023010604cc1c187c101c21b84147804f091207240878034826702b402c804d1e56077428f82b728fa136c2758381052a529c0f64083815a016401187930d361a7403780e5297a16bc3df93e301c21b8414781d3097a134c19b406f80de020c72d80ad83464d4c36e4083815a01bc02c8057075a52f4011804d097a020c3e586be815b01bc06287f480df52f40378059046a1304aa9835e80df10c41778da480bf1e4499a405d804a10b4413405780ba015c3ea81a301de03cc089806e80af01740b98d070dba017c021816501de015c187405f80b2) (q (ReplayFast.packedGroup 6 0x17bc49b889b1246109c63e805118fe01140ca81b280a306ac04c80a10e5e42e2022cc8518fe0194632402b803a00ac1ab80ca805702d40158045012100f600280b9158900ae01a833b000a00f4015839d114606e444f88f30252085c9d3803700ca013e24481491c2a1272015c035000a2b240db8c7109620cec01e8711003a0d440838c4d242e0f3410b854f1b4a00ac70486cf03d5011600e80b506a2001405d80350676008400c8037026236940a4854f0bc223bc47b892d11422b846268c710caa0f6201ec757006a0014388803d0eb62b441658c9a807b2b240db804e8057007400c8757016a0244388833b000a00f4ade9553024a07e411a802b1c1200dc0988065009e0fb4216402b803a0d4405a80e10226041c015837310be077c11e8755014900f601a82170676001404880cb015e06dc02f401981c2006414e955303f6008400e80c3004613041074035800a052a00cc023003a07d40fb81e9000a008409880370676038436e80b506ae032c05d801901ba04540898067042e00d40a585950a961774a3c8f9b11de062462688832b4500d601b839b091e31342ca854b0bba0c74477401980ae1c1400e80e10dba0d5c0658051016a07d40028021026200dc00c821701c600f402a839b05ce123c6268ac90962152c39f91630d9e00d201ec0b50f9200f200cc01d06ae08d40fa81f903ee0014010803701ca038439483bd008a5354a0f829f0032095412b83b105f200a4281805501b614343394057803a038436e80b5046a00140108037067601ac06282f710be120436780570b323292062c01d01c21b741ab80cb016a07d40fb8005004200dc19d81150226019c10b84310912042c05c80e70e7e034a033c0e501ee16f4078806680d701ac00e835700a2038436e823503ea07dc07293bf2846031406681152aba031c07b8739063e06a2063c0cb016a001410b84f10e264d3423090ea818b038436e80b500420014a6a829f29361de428c84f080d7007407086dd03ea1f8c3d9806b06820824a6a833080d751842bd87b3070600741ab805101c21b7405a823503ea07dc010833b01ca015c08a801301ee085c0028037085a10c422984891126020c085401387621ce40d480130245015e0028dbf05ee217c03586cf194a1b44638403d800a008401b80e1007a10b4229851700ae085a061c781047502ee402880118e102e662682cb18a5024600284a8811b0eac780408ba71e1a14184408381160232030c0610f961f143be80210106028404c827d2132320c5c8839f1a9d020e3e2877d02421f14072807100c2008404c80830142001413e8c828107039403880830fea02e4303809d01ca01c41898090817302743df869b01ca01c434e8561051e0246002801d009a13c2030c40300c20fa42f180730ec602441248531023d01861f480b908060394030869d0db21a6c124884f0392027205cc7c50ef902767ff92c101724aac04e92c30322118422a90a08173027422792c2813b02749d692b3017210c43e9409d8322027405d8e5b214102ee268845110161a8a04ec191013a48040708005083a134472d90a10ce22b2c0f384b50dfa114406482d9255502760f485b4803318d4747809d00321f6a05bc3570039026e16f866305c5002e005809b00461df2041c02311f2020c3be80b6810718b4448808311221a9205bc09b28a1028e092835e813702ec352406b800a1b4c11440678636104a031c6bb01ca528c056806300ce181433d876504320d5c035406381361aec07294a300c61df411e855f032e0ae2031c09b0d761b84a5180e5008e0aa4503835700c5026e07294a30d7602b46d64085987631143858c4a80d7070c3be406781ca02b437087fb008e0d7200ec01d0d163f7c07280e10dba1a6c34e8067065a080406181da80cf019c1ac800680cf007434580e501c202b2031c6dd043219ec3078066803b007434580851fbe038406c86dc803b0a94042868b000a018c00e806b013631ba035c005003a31cc0318c750a9601ac01b80051ada035c40b406b800a00746398c7500c62b240db85930a961c3c04284891fbe03940708d6d01ae0f3438482e1119a31341c186d718d607fc2e49002803b018c002806b176e2ee40028aad036a028c00e81768147021404d868a803b04a447b88a1003a35b2035c063010a1a2c002806b02ee026e25c83d7028901ae05b834f018a018c002854b191e35b2031c00501ae028c031806b010a12243458005018e2edc5dc809b01aa00da04dc0051772026c0848bae81370414002949d2752026c5d840c781460414031806b000a02dc06282c5018e2b44a4e93a915a6026e263809b1c1200da063c00501fa1cf4042868b000a12e400d8145006e04c432c85470d29028e002806304660214244868b068e034405180c7016e03141628ad101fe05dc25c801b028a00dc09886590a8e125207fc1b90fb1031e051806301a200141a38bb717722ebc07f80c7006e042600d80fd82ee1d6c6b640c7810a1224345800500ca4c440bb889d097212dc46981450a562eaa051c005068e018c035808509121a2c063803701462ee406ac065262205dc44f84b70356225c5d581531761028e042868b000a031416280a3262205dc44f84b70356225c566815315a503460028ba3058a2b12063c0f503760d6437940a3810a) (ReplayFast.packedGroup 6 0xac0348489038a4dfc0088143001e394c010833b004a00143808067051601dc8eb80a4804b105c02e400f809601a400480210c5e008c0158b8f1b5a004c024937f1f2e000405883fd097a06f446b93c1004a0ab4190882280030004011802f00950006092867b001200840e5801d001e008c0048001090900ae00481030059004e072957705520b52007c1f92aa5002600e804b00460d5c00780090fe9003e009804a8013122400780050096002400e804d06ae008c01b8c9518f230fc02c8c691c663244729802e801f012c07280090d3a1a6c00e804d01321b64054835700ca2a7c02b803301c603aa004c01d001208d402583bb0c5e4dfc007810d27de008c02d80c0801300240e580688013012c00e823b004600ac02d83bb0cf622cc05f800880d3160c025c01922a201cc73180690046012a034ce632a460cc2025c0a3097d011e10f879100b500be01782ef2952209a017c0130db212f400d81bf29aa507c0239451294a01d413b802f128e0094004402f80ba0094031939d053e02040258183046a39d416440018376120c33c936b000200ba009c06900f61b6402381150016044c0f880e5000a209c006806300fa007402281c106a2013405e81f704ea082407c8c791d5a004c06782c680fb091414e80cd0cf603b4a86823a80d30454089800b00f61b640f8846700d2001401280e5015a0bfc00e803704fe013402b839280f70bbc00e807b1f2e002c1a8804d29524f3c6bc407b80160022035c0390005013e447833280731b3c002801f803e00e4652891b0039007e00e801f06ae013c01c8ca518e232ac40294bd006e06c400f833b188e027c570894700fe227c64985a7107e1624650404f80fe007c2bd8cad067600e4652801d00360d5c56b8131064a32ac6388c4707761c443058785194216943978083013242e200fcc5318e201ec01c8ca506be2b5c0278037003e324c08e80dd00fa01fc2d38061194202640358c8b024a38c4049407f80725144652407d81ba00dc6388cad064a1684988889f107e020c0aa401f8072329463880e101ca06b44a3800f003e32b420993110486094c44c836b18c1013e01c801b194900e60278c7100720a94629807b867a311a027cc71195604f401cc039009e166401b404f8042165c656403d80f6007201cc039007a326c2a2804f195500f601e8c46809f01fc00e4039988e3e6c01c8f0c807b175c1af804f0da2027c1ce8021195900e67cd8021013d00b6005949e80570d4400e4017823a002e00e80ef01ea03cc00d800b06ae0d440898017005a059c18f802b013600e4af38f970046001426f885106d100ae07780f30016044c0168167063e06ec18d832b005500e607a800b004203bc0798113005a059c18f815d2bd2005c1a881bb01ca00e42168001039a1724168807d06dd00e6072805d05e60994142402d802e06ec0058113034e50f41ab80f50036001401080770e5e023416692f88057005c005811306a203bc07981bb005a0224306813710c20df200bc01701de03cc0058181063e0d44015823a802f039407780f30016060418f815b0376005c03e85c90002017200bc17302de3e5c47a400b801605040c9400b83764fac005809d003603d400284f0801703d469f883900721b9401c80f50376005c1f1835b00421cbc07782070e5657a4005889308c22bd201cc03d01ea006c01c8d3f02ae027201ec1bb047e100c9f5803c816f566c12e809c815f038472d86dc814b31d45648c570bea124a014c02903ee184a04fc39b073200da047c3a505f101ae248806a80df0014037408584461aaa040c383081901ae2c6812a80cf0014117406581d20dc202bc0570e262a7a02bc08315b2023c554404388e212f404081850bc60004125403f809a1b7201ecf35004900ae782805c801b03dc006401980560d7a006c065000a00fc006809f00322b646398aff01e600dc033839b09fe199a006c03d003a015c07080f3008608ec00683bb06a21b7401187cb0dc20afc05e841e803300f402b803f013e01ac1b480f3295212240028ac306d20cec070808308ce30f4097801900b6021204fc01d041a0014021803f01e600dc02c8473126a0e4c82c406b8e2603cc033c03d003a010c11d806500ae0384002803f06a2019c36e80230d361b84104826f10a2214c04f84de80cf1cbc02d83bf04fe404c85c8ecf237d00f600e804300ca015c002803f001e0d7c10b80cb0056222405a871301e606fc01b803d0a9a3694011843109662cec033806b0e5e016c97f8461217101ae0708005008600fc00794e904c6082418a86650e1a0e6c76782f1186a423a033c1bf077653a4a28826300a30f8448c403d800a0194021801d06be08ec0f482170196222401e80f3026200dc02b802b037e02d4389873f01760cec3b58931125224cc41f887f11422b745708c71159201441c183bb0b1253a46364051808600fc028866705e24b8a032c0b700ad017e3db809c80af0074021824080a301440079609003a08ec07b835106ae008c05a82172aba22cc0658da50a9a4c3c6ca4051801e0144ac0802b028e4542028c01d002201441bf83790f2a18aa028c19f0661011602280051ece30f46418c851596006c63f8da118ca17bc093875b1ed631e463d8c7d088e53b2022c0051ece30f46428acb006e06bc1d48c650776))) (q (ReplayFast.packedGroup 5 0x2e003801d003206fc19d8001000a007c1ab80cb0036003c001800906be1a5ca74849906a20384042809903ee002c10f804722120744006941e8017000418a4009800a00dc05a805b0776024400487110d9e026485b824d0aed000e00e80070032006c1ab80cb000a007c00986550016007400383570196001400f80130caa00640df835f000245dca748947024a38c410b854d0005003e00e8007016a0d5c065835f01c20a840d280190156029c01282170e26067c14e8005003600dc0df8001023200340079545002251448a8808b00a2442404783148023003407c80cf00b60eec397804e8017016c1dd8008800f00f400580070759002e01580e1003a032c00a800b000e00d411f81f7002e152c08e820306b6085c01180fb0f6a0042005c00b0042251c01740158016032c002802b003a00a40168014805f524c08e8101001a03e2016c947042e06fc015854d000e51448a894e900261f24259849900d602da014c00b00420ec4065802b01c2007401a80170a96085c08e800d01e2104c1298028802f0014015801d002b08fc0fa805e801702d400580cb002a006c0164015801602440658711006a00bc00b8091000a00dc1498131002a04b2017c54b042e53bc016c203052603ea005c11d00160eea015c0e1000e0faa001c003269100a60728028804b03940c3402381ca16f200ac0390013005494c800125f6118400490b4802b33ec00a800725f6025c3ac401581be0072004c009004646ec9708583004a4bec000822715fa005422b844925ee4b6c5de867900aa14242b592fc802b00549704023a5c2009401192fa804b116497040239cb6005622d90b480130094001845d25ee00242018043017d0026012845d25ee000c03c93d500aa00ec3128005010e008c97e800900564ba494c84f507b622b442b806f002a46ea011c0230c5246ea015c02508ba4bdc001807927aa015401d82cf1a721894004828325d213d41ed88ad10ae00b4010802a805b02548078041006246ea015c72f0bf2163a012c00725f5008e85a8015802a396c97d4015808245c40014007800e0004120882d0555004e6d2801d104e001407286bb0026008401f86dd002a00dc63c800100e217bc05080610b3e428a009c82700c60112003c001000d004610f8c5b1b1601da007c0cd0c8e0c6c14d40098a1a02ca000c0090042003c736862f0001003e0078001801200741a8800b000200240108369171e36b4009801d00a606ec09b82390475003e0048021171e36b402580e50c5e3e5c057937f05460124008800f033605fc0a1806c801f012c0118689001200040108dad01ca18bc1518b8f0092) (q (ReplayFast.packedGroup 1 0x419d8005003e0d7c05a80cb0032006c0df800f046a000c201800928a253a44a380990d2e126410b871300d6002c1f090f7207e47dc767829126a1) (ReplayFast.packedGroup 0 0x1d000e00040018357004d000e00e800706ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36626 : (runProg 6 (evenMask 217) (s36626,get4 s36626 0) p36626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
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
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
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
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h34 h38 h68 h72 h76 h86 h88 h90 h96 h98 h102 h108 h116 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s36626 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3269 63),(R (R Z6826 u68 68) u116 116),(R u1 Z4 1)⟩,⟨Z961,(R Z4404 u90 90),(R Z7338 u108 108),Z961⟩,⟨Z1817,Z5274,Z1817,Z1817⟩,⟨(R u113 Z2528 113),Z6036,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3574,(R Z6941 u108 108),(R u65 Z238 65)⟩,⟨(R u24 Z1091 24),Z4688,(R (R Z7624 u108 108) u116 116),(R u24 Z1091 24)⟩,⟨Z2025,(R Z5379 u86 86),Z2025,Z2025⟩,⟨(R u113 Z2743 113),Z6220,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3793,Z7044,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1301,(R (R Z4825 u72 72) u90 90),Z7770,Z1301⟩,⟨(R u34 Z2151 34),(R Z5545 u90 90),(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R u113 Z2958 113),(R Z6482 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z723,Z4124,Z7193,Z723⟩,⟨Z1499,(R Z5138 u96 96),Z1499,Z1499⟩,⟨Z2351,Z5772,Z2351,Z2351⟩,⟨(R u63 Z3125 63),(R Z6688 u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3359,(R Z6859 u68 68),(R u65 Z29 65)⟩,⟨(R u24 Z981 24),Z4482,Z7432,(R u24 Z981 24)⟩,⟨Z1837,(R Z5315 u86 86),Z1837,Z1837⟩,⟨(R u49 Z2545 49),(R Z6082 u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3619,(R Z6977 u108 108),(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),(R (R Z4757 u72 72) u96 96),Z7653,(R Z1180 u88 88)⟩,⟨(R u38 Z2042 38),(R Z5409 u86 86),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R Z2801 u86 86),Z6262,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),Z3842,Z7101,(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1366,(R (R Z4858 u72 72) u96 96),Z7807,Z1366⟩,⟨Z2191,(R Z5605 u96 96),Z2191,Z2191⟩,⟨Z2997,Z6530,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z749 79),Z4176,Z7227,(R u79 Z749 79)⟩,⟨Z1515,(R (R Z5194 u86 86) u90 90),Z1515,Z1515⟩,⟨Z2367,Z5832,Z2367,Z2367⟩,⟨Z3184,(R Z6715 u68 68),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3458,Z6884,(R u65 Z67 65)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),(R Z4544 u96 96),(R Z7471 u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨(R Z1919 u102 102),(R (R Z5334 u86 86) u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2608 49),Z6128,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3682,Z7005,(R u1 Z415 1)⟩,⟨(R u24 Z1197 24),(R (R Z4784 u72 72) u86 86),(R (R Z7679 u108 108) u116 116),(R u24 Z1197 24)⟩,⟨(R (R Z2080 u72 72) u102 102),(R Z5454 u96 96),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u127 Z2849 127),Z6316,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z659 79),Z3878,Z7124,(R u79 Z659 79)⟩,⟨Z1398,(R Z4901 u72 72),(R Z7841 u116 116),Z1398⟩,⟨Z2245,Z5688,Z2245,Z2245⟩,⟨(R u63 Z3037 63),Z6608,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4260 u86 86) u90 90),Z7257,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5212,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2399 u102 102),(R Z5935 u108 108),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3212,(R Z6748 u68 68),Z3212,Z3212⟩⟩⟩,⟨⟨⟨Z148,Z3506,Z6911,Z148⟩,⟨(R Z1074 u86 86),Z4636,Z7581,(R Z1074 u86 86)⟩,⟨(R u38 (R u34 Z1943 34) 38),(R Z5360 u86 86),(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,⟨Z2671,Z6176,Z2671,Z2671⟩⟩,⟨⟨Z476,Z3735,Z7025,Z476⟩,⟨(R Z1283 u90 90),(R Z4801 u72 72),(R Z7715 u116 116),(R Z1283 u90 90)⟩,⟨Z2133,Z5506,Z2133,Z2133⟩,⟨(R (R (R Z2910 u88 88) u116 116) u128 128),(R Z6430 u108 108),(R (R (R Z2910 u88 88) u116 116) u128 128),(R (R (R Z2910 u88 88) u116 116) u128 128)⟩⟩,⟨⟨Z706,(R Z4000 u72 72),(R Z7163 u108 108),Z706⟩,⟨Z1464,(R Z5084 u86 86),Z1464,Z1464⟩,⟨Z2317,(R Z5737 u96 96),Z2317,Z2317⟩,⟨Z3086,(R Z6654 u108 108),Z3086,Z3086⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z4312 u86 86),Z7279,(R (R Z911 u86 86) u90 90)⟩,⟨Z1771,Z5248,Z1771,Z1771⟩,⟨Z2479,(R Z5998 u68 68),Z2479,Z2479⟩,⟨(R u63 Z3247 63),(R Z6782 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3274 63),(R Z6831 u68 68),(R u1 Z9 1)⟩,⟨Z967,Z4432,Z7351,Z967⟩,⟨(R u34 Z1821 34),Z5294,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2532 113),Z6044,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3579,Z6959,(R u38 Z256 38)⟩,⟨Z1095,Z4700,(R Z7631 u116 116),Z1095⟩,⟨Z2030,(R Z5393 u86 86),Z2030,Z2030⟩,⟨Z2753,Z6228,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z550 79),Z3799,Z7049,(R u79 Z550 79)⟩,⟨Z1305,(R Z4835 u72 72),Z7775,Z1305⟩,⟨Z2155,(R Z5565 u90 90),Z2155,Z2155⟩,⟨Z2969,Z6500,Z2969,Z2969⟩⟩,⟨⟨(R u15 Z731 15),(R Z4136 u90 90),Z7200,(R u15 Z731 15)⟩,⟨Z1503,(R Z5147 u96 96),Z1503,Z1503⟩,⟨Z2355,Z5776,Z2355,Z2355⟩,⟨(R u63 Z3140 63),Z6696,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3397,(R (R Z6866 u68 68) u116 116),(R u65 Z34 65)⟩,⟨Z985,Z4500,Z7438,Z985⟩,⟨(R (R (R Z1866 u68 68) u98 98) u108 108),(R Z5320 u86 86),(R (R (R Z1866 u68 68) u98 98) u108 108),(R (R (R Z1866 u68 68) u98 98) u108 108)⟩,⟨(R u49 Z2550 49),(R Z6090 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3637,Z6981,(R u79 Z341 79)⟩,⟨(R u24 Z1185 24),(R Z4766 u72 72),Z7661,(R u24 Z1185 24)⟩,⟨(R u38 Z2046 38),(R Z5414 u86 86),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6274 u108 108),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z621 15),Z3858,Z7105,(R u15 Z621 15)⟩,⟨Z1375,(R Z4864 u72 72),Z7813,Z1375⟩,⟨Z2212,Z5615,Z2212,Z2212⟩,⟨Z3008,Z6576,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z753 79),(R Z4190 u86 86),(R Z7235 u116 116),(R u79 Z753 79)⟩,⟨Z1519,(R Z5198 u86 86),Z1519,Z1519⟩,⟨Z2378,Z5841,Z2378,Z2378⟩,⟨Z3196,(R Z6722 u68 68),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3465,Z6892,(R u1 Z91 1)⟩,⟨Z1038,Z4564,Z7484,Z1038⟩,⟨(R u38 (R u34 Z1925 34) 38),(R (R Z5338 u86 86) u90 90),(R u38 (R u34 Z1925 34) 38),(R u38 (R u34 Z1925 34) 38)⟩,⟨(R u113 Z2634 113),(R Z6150 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3688,Z7009,(R u65 Z434 65)⟩,⟨(R u24 Z1201 24),(R (R (R Z4788 u72 72) u86 86) u96 96),(R Z7685 u116 116),(R u24 Z1201 24)⟩,⟨Z2084,(R Z5459 u96 96),Z2084,Z2084⟩,⟨Z2859,Z6336,Z2859,Z2859⟩⟩,⟨⟨Z689,Z3882,Z7137,Z689⟩,⟨Z1405,Z5063,(R (R Z7846 u108 108) u116 116),Z1405⟩,⟨Z2253,(R Z5711 u96 96),Z2253,Z2253⟩,⟨(R u127 Z3051 127),Z6616,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4272 u86 86) u96 96),Z7264,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5223 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5962 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3222,(R Z6753 u68 68),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3525,Z6915,(R Z165 u12 12)⟩,⟨(R u24 Z1079 24),Z4648,Z7586,(R u24 Z1079 24)⟩,⟨Z1998,(R (R Z5366 u86 86) u96 96),Z1998,Z1998⟩,⟨(R u49 Z2706 49),Z6190,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z483 u12 12),Z3756,(R Z7029 u108 108),(R Z483 u12 12)⟩,⟨Z1289,(R Z4806 u72 72),(R Z7720 u116 116),Z1289⟩,⟨(R u34 Z2138 34),(R Z5514 u90 90),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R u49 Z2921 49),(R Z6438 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z711,(R Z4018 u72 72),Z7169,Z711⟩,⟨Z1470,(R Z5088 u90 90),Z1470,Z1470⟩,⟨Z2327,(R Z5742 u96 96),Z2327,Z2327⟩,⟨Z3093,(R Z6664 u116 116),Z3093,Z3093⟩⟩,⟨⟨Z917,(R Z4328 u96 96),(R (R Z7284 u108 108) u116 116),Z917⟩,⟨(R Z1788 u33 33),(R Z5258 u96 96),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R (R Z2505 u108 108) u128 128),(R (R Z6012 u68 68) u108 108),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨(R u127 Z3256 127),(R Z6791 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3324,(R Z6837 u68 68),(R u65 Z21 65)⟩,⟨Z972,Z4448,Z7381,Z972⟩,⟨Z1828,Z5301,Z1828,Z1828⟩,⟨(R u113 Z2536 113),Z6060,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z268,Z3595,Z6965,Z268⟩,⟨Z1155,Z4712,Z7636,Z1155⟩,⟨(R u38 Z2034 38),(R Z5399 u86 86),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u38 Z2767 38),Z6236,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u79 Z557 79),Z3817,Z7057,(R u79 Z557 79)⟩,⟨Z1309,(R (R Z4849 u72 72) u96 96),(R Z7789 u108 108),Z1309⟩,⟨Z2172,(R Z5571 u90 90),Z2172,Z2172⟩,⟨Z2978,(R Z6514 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z741 15),Z4152,Z7218,(R u15 Z741 15)⟩,⟨Z1507,Z5155,Z1507,Z1507⟩,⟨(R u38 Z2359 38),Z5780,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3154 127),(R Z6702 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3417,(R (R (R Z6875 u68 68) u108 108) u116 116),(R u1 Z38 1)⟩,⟨(R u24 Z989 24),(R Z4516 u96 96),Z7442,(R u24 Z989 24)⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u108 108) u116 116),(R Z5324 u86 86),(R (R (R (R Z1870 u68 68) u98 98) u108 108) u116 116),(R (R (R (R Z1870 u68 68) u98 98) u108 108) u116 116)⟩,⟨(R u113 Z2576 113),Z6098,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3644,Z6986,(R Z349 u72 72)⟩,⟨(R u24 Z1189 24),(R (R Z4770 u72 72) u90 90),Z7667,(R u24 Z1189 24)⟩,⟨Z2050,(R Z5419 u90 90),Z2050,Z2050⟩,⟨(R u63 Z2820 63),(R Z6282 u116 116),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z634 15),Z3863,(R Z7113 u108 108),(R u15 Z634 15)⟩,⟨Z1388,(R Z4880 u72 72),(R (R Z7824 u108 108) u116 116),Z1388⟩,⟨Z2235,(R Z5656 u96 96),Z2235,Z2235⟩,⟨(R Z3015 u90 90),(R Z6584 u108 108),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z761 15),Z4228,Z7240,(R u15 Z761 15)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R Z5203 u86 86),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨Z2386,Z5849,Z2386,Z2386⟩,⟨Z3200,(R (R Z6728 u68 68) u116 116),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3491,Z6899,(R u1 Z104 1)⟩,⟨Z1048,Z4580,Z7567,Z1048⟩,⟨(R u38 (R u34 Z1931 34) 38),(R Z5345 u86 86),(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨Z2652,(R Z6160 u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z446 65),Z3718,(R Z7013 u116 116),(R u65 Z446 65)⟩,⟨Z1235,(R (R Z4793 u72 72) u86 86),Z7699,Z1235⟩,⟨(R Z2108 u33 33),(R Z5463 u96 96),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u24 Z2874 24),Z6348,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z694,Z3886,Z7150,Z694⟩,⟨(R u76 Z1428 76),(R Z5075 u86 86),(R Z7852 u116 116),(R u76 Z1428 76)⟩,⟨(R Z2264 u12 12),(R Z5716 u96 96),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u127 Z3062 127),Z6624,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z864,(R Z4294 u86 86),(R Z7269 u116 116),Z864⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5228 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5970 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3226 u128 128),(R Z6760 u68 68),(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3553,(R Z6929 u116 116),(R u1 Z213 1)⟩,⟨Z1083,Z4664,(R Z7602 u116 116),Z1083⟩,⟨Z2004,(R (R Z5370 u86 86) u96 96),Z2004,Z2004⟩,⟨(R u49 Z2718 49),Z6202,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u76 Z489 76),Z3761,Z7033,(R u76 Z489 76)⟩,⟨Z1293,(R Z4810 u72 72),(R (R Z7724 u108 108) u116 116),Z1293⟩,⟨Z2142,(R Z5531 u90 90),Z2142,Z2142⟩,⟨(R u113 Z2940 113),Z6446,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z715,(R Z4028 u72 72),Z7176,Z715⟩,⟨Z1481,(R Z5105 u90 90),Z1481,Z1481⟩,⟨Z2342,(R Z5751 u96 96),Z2342,Z2342⟩,⟨Z3097,Z6672,Z3097,Z3097⟩⟩,⟨⟨Z940,Z4360,Z7289,Z940⟩,⟨Z1798,(R Z5265 u96 96),Z1798,Z1798⟩,⟨(R u49 Z2514 49),(R (R Z6020 u68 68) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),(R (R Z6813 u68 68) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3345,(R (R Z6851 u68 68) u108 108),(R u65 Z25 65)⟩,⟨(R u24 Z976 24),Z4464,Z7412,(R u24 Z976 24)⟩,⟨(R u34 Z1832 34),Z5310,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨Z2541,Z6070,Z2541,Z2541⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z3614,Z6971,(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1174,Z4732,(R Z7640 u116 116),Z1174⟩,⟨Z2038,(R Z5404 u86 86),Z2038,Z2038⟩,⟨Z2775,Z6248,Z2775,Z2775⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),Z3829,Z7080,(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1341,(R (R Z4854 u72 72) u96 96),(R Z7800 u116 116),Z1341⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z5585 u90 90),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z2989,(R Z6522 u116 116),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z745 79),Z4164,Z7223,(R u79 Z745 79)⟩,⟨Z1511,Z5177,Z1511,Z1511⟩,⟨(R u38 Z2363 38),Z5785,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3165 127),(R Z6708 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3452,(R Z6880 u68 68),(R u1 Z43 1)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z4536 u96 96),Z7462,(R (R Z1018 u88 88) u116 116)⟩,⟨(R u38 Z1879 38),(R (R Z5328 u86 86) u90 90),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u49 Z2596 49),Z6106,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u24 Z372 24),Z3671,Z6991,(R u24 Z372 24)⟩,⟨(R u24 Z1193 24),(R Z4780 u72 72),Z7672,(R u24 Z1193 24)⟩,⟨Z2073,(R Z5430 u90 90),Z2073,Z2073⟩,⟨(R u127 Z2840 127),Z6292,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z648 79),Z3873,Z7120,(R u79 Z648 79)⟩,⟨Z1393,(R Z4891 u72 72),(R Z7833 u108 108),Z1393⟩,⟨(R Z2240 u108 108),(R Z5660 u96 96),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3019 63),Z6596,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4252,Z7244,(R u15 Z768 15)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5207 u86 86),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R Z2395 u102 102),Z5870,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3208,(R Z6737 u68 68),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3498,Z6906,(R u65 Z128 65)⟩,⟨Z1069,Z4624,(R Z7573 u108 108),Z1069⟩,⟨(R u38 (R u34 Z1936 34) 38),(R Z5353 u86 86),(R u38 (R u34 Z1936 34) 38),(R u38 (R u34 Z1936 34) 38)⟩,⟨Z2667,Z6168,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z452 65),Z3725,(R Z7019 u116 116),(R u65 Z452 65)⟩,⟨Z1260,(R (R Z4797 u72 72) u86 86),(R Z7707 u108 108),Z1260⟩,⟨Z2115,Z5491,Z2115,Z2115⟩,⟨Z2888,Z6414,Z2888,Z2888⟩⟩,⟨⟨Z702,(R (R Z3988 u72 72) u86 86),(R Z7158 u108 108),Z702⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5080 u86 86),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2303,(R Z5732 u96 96),Z2303,Z2303⟩,⟨Z3075,(R Z6634 u108 108),Z3075,Z3075⟩⟩,⟨⟨Z887,(R Z4301 u86 86),(R Z7275 u116 116),Z887⟩,⟨(R u38 (R u34 Z1729 34) 38),(R Z5236 u96 96),(R u38 (R u34 Z1729 34) 38),(R u38 (R u34 Z1729 34) 38)⟩,⟨Z2475,(R Z5986 u68 68),Z2475,Z2475⟩,⟨(R u63 Z3233 63),(R Z6766 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3563,Z6935,(R u65 Z227 65)⟩,⟨(R u24 Z1087 24),Z4680,Z7611,(R u24 Z1087 24)⟩,⟨Z2010,(R Z5375 u86 86),Z2010,Z2010⟩,⟨(R u113 Z2732 113),Z6212,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z510 u90 90),Z3765,Z7038,(R Z510 u90 90)⟩,⟨Z1297,(R (R (R Z4815 u72 72) u90 90) u96 96),Z7729,Z1297⟩,⟨(R u34 Z2147 34),(R (R Z5539 u90 90) u96 96),(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨(R u113 Z2952 113),Z6468,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z719,(R Z4038 u72 72),(R Z7185 u116 116),Z719⟩,⟨Z1494,(R Z5127 u96 96),Z1494,Z1494⟩,⟨Z2347,Z5765,Z2347,Z2347⟩,⟨(R (R Z3120 u108 108) u128 128),(R (R Z6680 u108 108) u116 116),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z950,(R Z4384 u90 90),Z7296,Z950⟩,⟨Z1812,Z5270,Z1812,Z1812⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z6028 u68 68),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u63 Z3265 63),(R Z6817 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3270 63),(R Z6827 u68 68),(R u1 Z5 1)⟩,⟨Z964,(R Z4408 u90 90),Z7341,Z964⟩,⟨Z1818,Z5275,Z1818,Z1818⟩,⟨(R u113 Z2529 113),Z6038,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3575,(R Z6943 u116 116),(R u65 Z239 65)⟩,⟨(R u24 Z1092 24),Z4692,(R Z7626 u108 108),(R u24 Z1092 24)⟩,⟨Z2027,(R Z5380 u86 86),Z2027,Z2027⟩,⟨(R u113 Z2744 113),(R Z6222 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3794,Z7046,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1302,(R (R Z4827 u72 72) u96 96),(R Z7771 u108 108),Z1302⟩,⟨Z2152,(R Z5547 u90 90),Z2152,Z2152⟩,⟨Z2961,Z6488,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z726 15),(R Z4126 u86 86),Z7195,(R u15 Z726 15)⟩,⟨Z1500,(R Z5141 u96 96),Z1500,Z1500⟩,⟨Z2352,Z5773,Z2352,Z2352⟩,⟨(R u63 Z3126 63),(R Z6690 u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3378,(R (R Z6860 u68 68) u116 116),(R u65 Z30 65)⟩,⟨(R u24 Z982 24),Z4488,Z7435,(R u24 Z982 24)⟩,⟨Z1838,(R (R Z5316 u86 86) u96 96),Z1838,Z1838⟩,⟨(R u49 Z2546 49),(R Z6084 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3620,Z6978,(R u15 Z309 15)⟩,⟨Z1181,(R Z4758 u72 72),(R Z7655 u108 108),Z1181⟩,⟨(R u38 Z2043 38),(R Z5411 u86 86),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6264,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z618,Z3847,(R Z7102 u108 108),Z618⟩,⟨Z1369,(R Z4860 u72 72),(R (R Z7809 u108 108) u116 116),Z1369⟩,⟨Z2193,(R Z5606 u96 96),Z2193,Z2193⟩,⟨Z3002,Z6532,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z750 79),Z4180,Z7229,(R u79 Z750 79)⟩,⟨Z1516,(R Z5195 u86 86),Z1516,Z1516⟩,⟨(R u38 Z2368 38),Z5835,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3190,(R Z6716 u68 68),Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3460,Z6886,(R u65 Z69 65)⟩,⟨Z1023,(R Z4548 u96 96),Z7472,Z1023⟩,⟨(R Z1920 u102 102),(R (R Z5335 u86 86) u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2610 49),Z6136,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3683,(R Z7006 u116 116),(R u1 Z421 1)⟩,⟨(R u24 Z1198 24),(R (R (R Z4785 u72 72) u86 86) u90 90),(R Z7680 u108 108),(R u24 Z1198 24)⟩,⟨(R Z2081 u72 72),(R Z5456 u96 96),(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u127 Z2850 127),Z6320,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z660 79),Z3879,(R Z7125 u116 116),(R u79 Z660 79)⟩,⟨Z1399,(R Z4902 u72 72),Z7842,Z1399⟩,⟨Z2247,Z5701,Z2247,Z2247⟩,⟨(R u127 Z3045 127),(R Z6610 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4268 u86 86),(R Z7260 u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5219,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2400 u102 102),(R Z5954 u68 68),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3213,(R Z6749 u68 68),Z3213,Z3213⟩⟩⟩,⟨⟨⟨Z160,Z3517,(R Z6912 u108 108),Z160⟩,⟨Z1075,Z4638,(R Z7583 u108 108),Z1075⟩,⟨(R u38 Z1948 38),(R Z5362 u86 86),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2672,Z6182,Z2672,Z2672⟩⟩,⟨⟨Z478,Z3738,Z7026,Z478⟩,⟨(R Z1285 u90 90),(R (R Z4802 u72 72) u96 96),Z7716,(R Z1285 u90 90)⟩,⟨Z2134,Z5507,Z2134,Z2134⟩,⟨(R (R (R Z2911 u88 88) u116 116) u128 128),(R Z6432 u108 108),(R (R (R Z2911 u88 88) u116 116) u128 128),(R (R (R Z2911 u88 88) u116 116) u128 128)⟩⟩,⟨⟨Z708,(R (R Z4006 u72 72) u96 96),(R Z7165 u108 108),Z708⟩,⟨Z1465,(R Z5085 u86 86),Z1465,Z1465⟩,⟨Z2318,(R Z5738 u96 96),Z2318,Z2318⟩,⟨Z3087,(R Z6656 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R Z4316 u90 90),Z7281,(R (R Z912 u86 86) u90 90)⟩,⟨Z1782,Z5251,Z1782,Z1782⟩,⟨Z2495,(R Z6006 u68 68),Z2495,Z2495⟩,⟨(R u127 Z3253 127),(R Z6784 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3317,(R Z6832 u68 68),(R (R u1 Z18 1) u33 33)⟩,⟨Z969,Z4438,Z7371,Z969⟩,⟨(R u34 Z1822 34),Z5295,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2533 113),Z6052,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3589,Z6960,(R u38 Z262 38)⟩,⟨Z1096,Z4704,Z7632,Z1096⟩,⟨(R u38 Z2031 38),(R Z5394 u86 86),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u38 Z2756 38),Z6230,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u79 Z551 79),Z3800,(R Z7050 u116 116),(R u79 Z551 79)⟩,⟨Z1306,(R Z4836 u72 72),(R Z7779 u116 116),Z1306⟩,⟨(R u34 Z2156 34),(R Z5566 u90 90),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2971,Z6504,Z2971,Z2971⟩⟩,⟨⟨(R u15 Z732 15),Z4140,Z7201,(R u15 Z732 15)⟩,⟨Z1504,Z5150,Z1504,Z1504⟩,⟨(R u38 Z2356 38),Z5777,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3151 127),Z6698,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨Z35,Z3399,(R Z6867 u68 68),Z35⟩,⟨Z986,Z4502,(R Z7439 u108 108),Z986⟩,⟨(R (R (R Z1867 u68 68) u98 98) u116 116),(R Z5321 u86 86),(R (R (R Z1867 u68 68) u98 98) u116 116),(R (R (R Z1867 u68 68) u98 98) u116 116)⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z6092 u116 116),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3639,Z6983,(R u79 Z343 79)⟩,⟨(R u24 Z1186 24),(R Z4767 u72 72),(R Z7662 u108 108),(R u24 Z1186 24)⟩,⟨Z2047,(R Z5415 u86 86),Z2047,Z2047⟩,⟨Z2806,(R Z6276 u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z622 15),Z3859,Z7106,(R u15 Z622 15)⟩,⟨Z1376,(R Z4865 u72 72),(R Z7815 u116 116),Z1376⟩,⟨Z2214,Z5636,Z2214,Z2214⟩,⟨Z3012,Z6578,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z755 79),Z4204,Z7236,(R u79 Z755 79)⟩,⟨Z1520,(R Z5200 u86 86),Z1520,Z1520⟩,⟨Z2380,Z5843,Z2380,Z2380⟩,⟨Z3197,(R Z6723 u68 68),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3467,Z6893,(R u1 Z92 1)⟩,⟨Z1044,Z4568,Z7485,Z1044⟩,⟨(R u38 Z1928 38),(R (R Z5339 u86 86) u90 90),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2635 113),(R Z6152 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3697,Z7010,(R u65 Z437 65)⟩,⟨(R u24 Z1202 24),(R (R Z4789 u72 72) u86 86),(R Z7686 u116 116),(R u24 Z1202 24)⟩,⟨Z2095,(R Z5460 u96 96),Z2095,Z2095⟩,⟨Z2860,(R Z6338 u116 116),Z2860,Z2860⟩⟩,⟨⟨Z690,Z3883,Z7144,Z690⟩,⟨Z1407,Z5069,(R (R Z7847 u108 108) u116 116),Z1407⟩,⟨Z2254,(R Z5712 u96 96),Z2254,Z2254⟩,⟨(R u127 Z3056 127),(R Z6618 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4274 u86 86),Z7266,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5224 u90 90) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5964 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3223,(R Z6755 u68 68),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3536,Z6916,(R Z167 u12 12)⟩,⟨(R u24 Z1080 24),Z4652,Z7587,(R u24 Z1080 24)⟩,⟨Z1999,(R (R Z5367 u86 86) u96 96),Z1999,Z1999⟩,⟨(R u49 Z2707 49),Z6192,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z484,Z3758,(R Z7030 u108 108),Z484⟩,⟨Z1290,(R Z4807 u72 72),Z7721,Z1290⟩,⟨Z2139,(R (R Z5521 u90 90) u96 96),Z2139,Z2139⟩,⟨(R u49 Z2930 49),(R Z6440 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z712,(R Z4020 u72 72),(R Z7170 u116 116),Z712⟩,⟨Z1471,(R Z5091 u96 96),Z1471,Z1471⟩,⟨Z2329,(R Z5744 u96 96),Z2329,Z2329⟩,⟨Z3094,Z6666,Z3094,Z3094⟩⟩,⟨⟨Z922,Z4332,(R Z7285 u108 108),Z922⟩,⟨(R Z1789 u33 33),(R Z5260 u96 96),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2509 49),(R Z6014 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),(R Z6807 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,(R Z6838 u68 68),(R u65 Z22 65)⟩,⟨Z973,Z4452,Z7393,Z973⟩,⟨(R u34 Z1829 34),Z5305,(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u113 Z2537 113),Z6065,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3596,Z6967,(R (R Z294 u72 72) u86 86)⟩,⟨Z1167,Z4716,Z7637,Z1167⟩,⟨Z2035,(R Z5400 u86 86),Z2035,Z2035⟩,⟨Z2768,Z6242,Z2768,Z2768⟩⟩,⟨⟨(R u76 Z594 76),Z3823,Z7066,(R u76 Z594 76)⟩,⟨Z1310,(R (R Z4851 u72 72) u96 96),(R Z7790 u108 108),Z1310⟩,⟨Z2181,(R Z5572 u90 90),Z2181,Z2181⟩,⟨Z2981,(R Z6516 u108 108),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z742 79),Z4158,Z7220,(R u79 Z742 79)⟩,⟨Z1508,Z5156,Z1508,Z1508⟩,⟨Z2360,Z5781,Z2360,Z2360⟩,⟨(R u127 Z3162 127),(R Z6703 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3418,(R (R Z6876 u68 68) u108 108),(R u34 (R u1 Z39 1) 34)⟩,⟨Z990,(R Z4524 u96 96),Z7443,Z990⟩,⟨Z1871,(R Z5325 u86 86),Z1871,Z1871⟩,⟨(R (R Z2593 u98 98) u116 116),Z6100,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩⟩,⟨⟨(R u24 Z365 24),Z3649,(R Z6987 u108 108),(R u24 Z365 24)⟩,⟨(R u24 Z1190 24),(R (R Z4773 u72 72) u96 96),(R Z7668 u108 108),(R u24 Z1190 24)⟩,⟨Z2061,(R (R Z5420 u90 90) u96 96),Z2061,Z2061⟩,⟨(R u63 Z2826 63),Z6286,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z645 79),Z3864,Z7116,(R u79 Z645 79)⟩,⟨Z1389,(R Z4886 u72 72),Z7828,Z1389⟩,⟨(R Z2236 u108 108),(R Z5657 u96 96),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3016 u90 90),Z6588,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z762 15),Z4232,Z7241,(R u15 Z762 15)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z5204 u86 86),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨Z2387,Z5853,Z2387,Z2387⟩,⟨Z3201,(R Z6729 u68 68),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z113,Z3493,Z6900,Z113⟩,⟨Z1063,Z4584,Z7569,Z1063⟩,⟨(R u38 Z1932 38),(R Z5349 u86 86),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2658,Z6162,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z447 65),Z3719,Z7014,(R u65 Z447 65)⟩,⟨Z1236,(R (R Z4794 u72 72) u86 86),(R Z7700 u108 108),Z1236⟩,⟨Z2110,Z5467,Z2110,Z2110⟩,⟨(R u24 Z2875 24),Z6402,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z695,(R Z3930 u96 96),Z7151,Z695⟩,⟨Z1429,(R Z5076 u86 86),Z1429,Z1429⟩,⟨(R Z2266 u12 12),(R Z5725 u96 96),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u127 Z3063 127),Z6626,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z875,(R Z4296 u86 86),Z7270,Z875⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5230 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5972 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3227 u128 128),(R (R Z6761 u68 68) u116 116),(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3555,Z6930,(R u65 Z221 65)⟩,⟨Z1084,Z4668,Z7604,Z1084⟩,⟨Z2006,(R (R Z5371 u86 86) u96 96),Z2006,Z2006⟩,⟨(R u49 Z2719 49),Z6204,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u76 Z496 76),Z3762,(R Z7034 u116 116),(R u76 Z496 76)⟩,⟨Z1294,(R Z4811 u72 72),(R Z7725 u108 108),Z1294⟩,⟨(R u34 Z2144 34),(R (R Z5532 u90 90) u96 96),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u113 Z2943 113),Z6448,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z716,(R Z4032 u72 72),Z7177,Z716⟩,⟨Z1482,(R Z5108 u90 90),Z1482,Z1482⟩,⟨Z2343,(R Z5752 u96 96),Z2343,Z2343⟩,⟨Z3101,(R Z6674 u108 108),Z3101,Z3101⟩⟩,⟨⟨Z941,Z4364,(R Z7290 u116 116),Z941⟩,⟨Z1799,(R Z5266 u96 96),Z1799,Z1799⟩,⟨(R u49 Z2515 49),(R Z6022 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),(R Z6814 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,(R (R Z6853 u68 68) u116 116),(R u65 Z26 65)⟩,⟨(R u24 Z977 24),Z4468,Z7421,(R u24 Z977 24)⟩,⟨(R u34 Z1833 34),Z5311,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u49 Z2542 49),Z6072,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3615,Z6973,(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1176 u88 88),(R (R Z4752 u72 72) u86 86),Z7641,(R Z1176 u88 88)⟩,⟨Z2039,(R Z5405 u86 86),Z2039,Z2039⟩,⟨Z2781,Z6250,Z2781,Z2781⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z3830,Z7096,(R (R u76 Z614 76) u108 108)⟩,⟨Z1343,(R (R Z4855 u72 72) u96 96),Z7801,Z1343⟩,⟨(R Z2187 u98 98),(R Z5598 u96 96),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2990,(R Z6524 u116 116),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z746 79),Z4166,(R Z7224 u116 116),(R u79 Z746 79)⟩,⟨Z1512,Z5178,Z1512,Z1512⟩,⟨Z2364,Z5786,Z2364,Z2364⟩,⟨(R u127 Z3166 127),Z6710,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3454,(R (R Z6881 u68 68) u116 116),(R u34 (R u1 Z44 1) 34)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),(R Z4538 u96 96),(R Z7465 u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨Z1911,(R (R (R Z5329 u86 86) u90 90) u96 96),Z1911,Z1911⟩,⟨(R u49 Z2597 49),Z6108,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z375,Z3672,Z7001,Z375⟩,⟨(R u24 Z1194 24),(R Z4781 u72 72),(R Z7673 u108 108),(R u24 Z1194 24)⟩,⟨(R Z2077 u102 102),(R Z5432 u96 96),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u127 Z2841 127),Z6298,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z656 79),Z3874,Z7121,(R u79 Z656 79)⟩,⟨Z1394,(R Z4895 u72 72),(R Z7835 u108 108),Z1394⟩,⟨Z2241,(R Z5662 u96 96),Z2241,Z2241⟩,⟨(R u63 Z3023 63),Z6598,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4254 u86 86),(R Z7245 u116 116),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z5208 u90 90),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R Z2396 u102 102),Z5872,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3209,(R Z6742 u68 68),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3500,Z6908,(R u65 Z129 65)⟩,⟨(R Z1070 u86 86),Z4626,Z7576,(R Z1070 u86 86)⟩,⟨(R u38 (R u34 Z1937 34) 38),(R Z5356 u86 86),(R u38 (R u34 Z1937 34) 38),(R u38 (R u34 Z1937 34) 38)⟩,⟨Z2668,Z6170,Z2668,Z2668⟩⟩,⟨⟨Z455,Z3726,Z7020,Z455⟩,⟨Z1273,(R (R Z4798 u72 72) u86 86),(R Z7709 u116 116),Z1273⟩,⟨Z2121,Z5496,Z2121,Z2121⟩,⟨(R (R Z2906 u116 116) u128 128),Z6416,(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨Z703,(R Z3990 u72 72),Z7159,Z703⟩,⟨Z1447,(R Z5081 u86 86),Z1447,Z1447⟩,⟨Z2304,(R Z5733 u96 96),Z2304,Z2304⟩,⟨Z3082,(R Z6636 u108 108),Z3082,Z3082⟩⟩,⟨⟨Z888,(R Z4302 u86 86),Z7276,Z888⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5237,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2476,(R Z5988 u68 68),Z2476,Z2476⟩,⟨(R u63 Z3234 63),(R Z6768 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3564,Z6937,(R u65 Z232 65)⟩,⟨(R u24 Z1088 24),Z4682,Z7616,(R u24 Z1088 24)⟩,⟨Z2016,(R Z5376 u86 86),Z2016,Z2016⟩,⟨(R u113 Z2733 113),(R Z6214 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z512,Z3767,Z7040,Z512⟩,⟨Z1298,(R (R Z4819 u72 72) u90 90),(R Z7730 u116 116),Z1298⟩,⟨Z2148,(R (R Z5540 u90 90) u96 96),Z2148,Z2148⟩,⟨(R u113 Z2953 113),Z6472,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z720,(R Z4040 u72 72),Z7186,Z720⟩,⟨Z1495,Z5128,Z1495,Z1495⟩,⟨Z2348,Z5768,Z2348,Z2348⟩,⟨(R (R (R Z3122 u108 108) u116 116) u128 128),(R Z6682 u108 108),(R (R (R Z3122 u108 108) u116 116) u128 128),(R (R (R Z3122 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z951,(R Z4392 u90 90),Z7305,Z951⟩,⟨Z1813,Z5271,Z1813,Z1813⟩,⟨(R u113 Z2525 113),Z6030,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),(R Z6818 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3271 63),(R Z6828 u68 68),(R u1 Z6 1)⟩,⟨Z965,(R Z4420 u90 90),Z7345,Z965⟩,⟨(R u34 Z1819 34),Z5276,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u113 Z2530 113),Z6040,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z244,Z3577,Z6944,Z244⟩,⟨Z1093,Z4696,Z7629,Z1093⟩,⟨Z2028,(R Z5381 u86 86),Z2028,Z2028⟩,⟨(R u113 Z2745 113),(R Z6224 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3795,Z7047,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1303,(R Z4828 u72 72),(R Z7773 u116 116),Z1303⟩,⟨(R u34 Z2153 34),(R Z5550 u90 90),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z2965,Z6490,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z727 15),(R Z4128 u86 86),(R Z7197 u108 108),(R u15 Z727 15)⟩,⟨Z1501,(R Z5144 u96 96),Z1501,Z1501⟩,⟨(R u38 Z2353 38),Z5774,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3127 63),(R Z6692 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3392,(R Z6861 u68 68),(R u65 Z31 65)⟩,⟨(R u24 Z983 24),Z4490,Z7436,(R u24 Z983 24)⟩,⟨Z1843,(R Z5317 u86 86),Z1843,Z1843⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6086,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3632,(R Z6979 u116 116),(R u15 Z320 15)⟩,⟨(R u24 Z1183 24),(R Z4761 u72 72),(R Z7657 u116 116),(R u24 Z1183 24)⟩,⟨(R u38 Z2044 38),(R Z5412 u86 86),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6270,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z619 15),Z3848,Z7103,(R u15 Z619 15)⟩,⟨Z1370,(R Z4861 u72 72),(R Z7810 u108 108),Z1370⟩,⟨Z2198,(R Z5607 u96 96),Z2198,Z2198⟩,⟨Z3003,Z6570,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z751 79),Z4184,Z7231,(R u79 Z751 79)⟩,⟨Z1517,(R Z5196 u86 86),Z1517,Z1517⟩,⟨Z2375,Z5838,Z2375,Z2375⟩,⟨Z3194,(R Z6719 u68 68),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3462,Z6889,(R (R Z87 u68 68) u98 98)⟩,⟨Z1025,(R Z4552 u96 96),Z7477,Z1025⟩,⟨(R Z1922 u102 102),(R (R Z5336 u86 86) u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2632 113),Z6140,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3684,Z7007,(R u1 Z424 1)⟩,⟨(R u24 Z1199 24),(R (R Z4786 u72 72) u86 86),(R Z7681 u108 108),(R u24 Z1199 24)⟩,⟨(R (R Z2082 u72 72) u102 102),(R Z5457 u96 96),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u127 Z2852 127),(R Z6330 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z671,Z3880,Z7126,Z671⟩,⟨Z1401,(R Z5057 u86 86),(R Z7844 u108 108),Z1401⟩,⟨Z2248,Z5704,Z2248,Z2248⟩,⟨(R u127 Z3049 127),(R Z6612 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4269 u86 86) u96 96),(R Z7262 u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5220,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2401,(R Z5956 u68 68),Z2401,Z2401⟩,⟨Z3220,(R Z6751 u68 68),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3519,Z6913,(R Z163 u12 12)⟩,⟨(R u24 Z1077 24),Z4640,Z7584,(R u24 Z1077 24)⟩,⟨Z1977,(R (R Z5363 u86 86) u96 96),Z1977,Z1977⟩,⟨Z2673,Z6184,Z2673,Z2673⟩⟩,⟨⟨(R Z481 u12 12),Z3739,(R Z7027 u108 108),(R Z481 u12 12)⟩,⟨(R Z1286 u90 90),(R Z4803 u72 72),Z7717,(R Z1286 u90 90)⟩,⟨Z2135,(R (R Z5510 u90 90) u96 96),Z2135,Z2135⟩,⟨Z2912,Z6434,Z2912,Z2912⟩⟩,⟨⟨Z709,(R (R Z4008 u72 72) u96 96),(R Z7166 u108 108),Z709⟩,⟨Z1468,(R Z5086 u86 86),Z1468,Z1468⟩,⟨Z2319,(R Z5740 u96 96),Z2319,Z2319⟩,⟨Z3091,Z6660,Z3091,Z3091⟩⟩,⟨⟨(R Z914 u90 90),(R Z4325 u96 96),Z7282,(R Z914 u90 90)⟩,⟨Z1783,Z5254,Z1783,Z1783⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6008 u68 68),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨(R u127 Z3254 127),(R Z6785 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3318,(R (R Z6834 u68 68) u108 108),(R u65 Z19 65)⟩,⟨Z970,Z4442,(R Z7374 u116 116),Z970⟩,⟨Z1826,Z5296,Z1826,Z1826⟩,⟨(R u113 Z2534 113),Z6056,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3591,Z6962,(R u38 Z263 38)⟩,⟨Z1129,Z4708,Z7634,Z1129⟩,⟨(R u38 Z2032 38),(R Z5397 u86 86),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u38 Z2761 38),Z6232,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u79 Z555 79),Z3810,Z7051,(R u79 Z555 79)⟩,⟨Z1307,(R (R Z4838 u72 72) u96 96),Z7780,Z1307⟩,⟨Z2168,(R Z5568 u90 90),Z2168,Z2168⟩,⟨Z2972,Z6510,Z2972,Z2972⟩⟩,⟨⟨(R u15 Z734 15),Z4144,Z7215,(R u15 Z734 15)⟩,⟨Z1505,Z5151,Z1505,Z1505⟩,⟨(R u38 Z2357 38),Z5778,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3152 127),Z6700,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3412,(R Z6873 u68 68),(R u1 Z36 1)⟩,⟨(R u24 Z987 24),Z4508,Z7440,(R u24 Z987 24)⟩,⟨(R (R (R (R Z1868 u68 68) u98 98) u108 108) u116 116),(R Z5322 u86 86),(R (R (R (R Z1868 u68 68) u98 98) u108 108) u116 116),(R (R (R (R Z1868 u68 68) u98 98) u108 108) u116 116)⟩,⟨(R u113 Z2572 113),Z6094,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3641,Z6984,(R u79 Z344 79)⟩,⟨(R u24 Z1187 24),(R (R Z4768 u72 72) u86 86),Z7665,(R u24 Z1187 24)⟩,⟨Z2048,(R Z5416 u86 86),Z2048,Z2048⟩,⟨(R u63 Z2814 63),Z6278,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z630 15),Z3860,Z7107,(R u15 Z630 15)⟩,⟨Z1381,(R Z4866 u72 72),(R Z7816 u116 116),Z1381⟩,⟨Z2229,Z5641,Z2229,Z2229⟩,⟨(R Z3013 u90 90),Z6580,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4212 u96 96),Z7237,(R u79 Z757 79)⟩,⟨Z1525,(R Z5201 u86 86),Z1525,Z1525⟩,⟨Z2381,Z5845,Z2381,Z2381⟩,⟨Z3198,(R Z6724 u68 68),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3488,Z6895,(R u1 Z100 1)⟩,⟨Z1045,Z4572,(R Z7486 u116 116),Z1045⟩,⟨(R u38 (R u34 Z1929 34) 38),(R (R Z5341 u86 86) u96 96),(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨(R u113 Z2636 113),Z6156,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3703,(R Z7011 u108 108),(R u65 Z440 65)⟩,⟨(R u24 Z1204 24),(R (R Z4791 u72 72) u86 86),Z7687,(R u24 Z1204 24)⟩,⟨Z2099,(R Z5461 u96 96),Z2099,Z2099⟩,⟨Z2871,Z6342,Z2871,Z2871⟩⟩,⟨⟨Z691,Z3884,Z7146,Z691⟩,⟨Z1409,(R Z5073 u86 86),(R Z7848 u108 108),Z1409⟩,⟨Z2256,(R Z5714 u96 96),Z2256,Z2256⟩,⟨(R u127 Z3057 127),(R Z6620 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4276 u86 86),(R Z7267 u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u24 Z1617 24),(R Z5225 u90 90),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5966 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3224 u128 128),(R Z6757 u68 68),(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩⟩,⟨⟨⟨Z194,Z3538,Z6917,Z194⟩,⟨Z1081,Z4656,Z7597,Z1081⟩,⟨Z2001,(R (R Z5368 u86 86) u96 96),Z2001,Z2001⟩,⟨(R u49 Z2713 49),Z6198,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R Z485 u12 12),Z3759,(R Z7031 u116 116),(R Z485 u12 12)⟩,⟨Z1291,(R Z4808 u72 72),Z7722,Z1291⟩,⟨Z2140,(R Z5522 u90 90),Z2140,Z2140⟩,⟨(R u49 Z2932 49),Z6442,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z713,(R Z4022 u72 72),(R Z7171 u116 116),Z713⟩,⟨Z1478,(R Z5103 u90 90),Z1478,Z1478⟩,⟨Z2330,(R Z5747 u96 96),Z2330,Z2330⟩,⟨Z3095,Z6668,Z3095,Z3095⟩⟩,⟨⟨Z935,Z4344,(R Z7286 u108 108),Z935⟩,⟨Z1796,(R Z5262 u96 96),Z1796,Z1796⟩,⟨(R u49 Z2510 49),(R Z6016 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3258 127),(R Z6809 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3326,(R Z6848 u68 68),(R u65 Z23 65)⟩,⟨Z974,Z4456,(R Z7395 u116 116),Z974⟩,⟨(R u34 Z1830 34),Z5308,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u113 Z2538 113),Z6068,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3602,Z6969,(R (R Z295 u72 72) u102 102)⟩,⟨Z1168,Z4720,(R Z7638 u108 108),Z1168⟩,⟨Z2036,(R Z5401 u86 86),Z2036,Z2036⟩,⟨(R u38 Z2769 38),Z6244,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u76 Z603 76),Z3826,Z7067,(R u76 Z603 76)⟩,⟨Z1311,(R (R Z4852 u72 72) u96 96),(R Z7795 u116 116),Z1311⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z5573 u90 90),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z2984,Z6518,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z743 79),Z4160,Z7221,(R u79 Z743 79)⟩,⟨Z1509,Z5173,Z1509,Z1509⟩,⟨Z2361,Z5783,Z2361,Z2361⟩,⟨(R u127 Z3163 127),(R Z6704 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3420,(R (R Z6877 u68 68) u108 108),(R u1 Z41 1)⟩,⟨Z998,(R Z4528 u96 96),(R Z7458 u116 116),Z998⟩,⟨(R u38 Z1873 38),(R Z5326 u86 86),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2594,Z6102,Z2594,Z2594⟩⟩,⟨⟨Z366,Z3651,(R Z6989 u116 116),Z366⟩,⟨(R u24 Z1191 24),(R Z4774 u72 72),(R Z7670 u116 116),(R u24 Z1191 24)⟩,⟨Z2062,(R Z5424 u90 90),Z2062,Z2062⟩,⟨(R u127 Z2834 127),Z6288,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z646 79),Z3866,Z7117,(R u79 Z646 79)⟩,⟨Z1390,(R Z4887 u72 72),(R Z7830 u116 116),Z1390⟩,⟨(R Z2237 u108 108),(R Z5658 u96 96),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3017 u90 90),(R Z6590 u116 116),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z766 15),Z4240,Z7242,(R u15 Z766 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5205 u86 86),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2390,Z5858,Z2390,Z2390⟩,⟨Z3202,(R Z6731 u68 68),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3495,Z6901,(R u65 Z126 65)⟩,⟨Z1064,Z4588,Z7570,Z1064⟩,⟨(R u38 Z1934 38),(R Z5350 u86 86),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2664,Z6164,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z449 65),Z3722,Z7015,(R u65 Z449 65)⟩,⟨Z1248,(R (R Z4795 u72 72) u86 86),(R Z7702 u116 116),Z1248⟩,⟨Z2112,Z5470,Z2112,Z2112⟩,⟨(R u24 Z2878 24),Z6406,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z696,(R Z3980 u72 72),Z7156,Z696⟩,⟨(R u76 Z1430 76),(R (R Z5077 u86 86) u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2295,(R Z5729 u96 96),Z2295,Z2295⟩,⟨Z3068,Z6628,Z3068,Z3068⟩⟩,⟨⟨Z885,(R Z4298 u86 86),Z7271,Z885⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5231 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5978 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3229 u128 128),(R Z6762 u68 68),(R Z3229 u128 128),(R Z3229 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3557,Z6931,(R u65 Z225 65)⟩,⟨Z1085,Z4672,Z7606,Z1085⟩,⟨Z2007,(R (R Z5372 u86 86) u96 96),Z2007,Z2007⟩,⟨(R u113 Z2727 113),Z6206,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u76 Z498 76),Z3763,(R Z7035 u116 116),(R u76 Z498 76)⟩,⟨Z1295,(R Z4812 u72 72),(R Z7726 u108 108),Z1295⟩,⟨(R u34 Z2145 34),(R (R Z5535 u90 90) u96 96),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u113 Z2946 113),Z6460,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z717,(R Z4034 u72 72),Z7180,Z717⟩,⟨Z1491,(R Z5109 u90 90),Z1491,Z1491⟩,⟨Z2344,Z5762,Z2344,Z2344⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z6676 u108 108),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z948,(R Z4376 u90 90),(R Z7291 u116 116),Z948⟩,⟨Z1800,(R Z5267 u96 96),Z1800,Z1800⟩,⟨(R u49 Z2517 49),(R Z6024 u68 68),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3262 127),(R (R Z6815 u68 68) u116 116),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3352,(R Z6854 u68 68),(R u65 Z27 65)⟩,⟨Z979,(R Z4472 u96 96),Z7423,Z979⟩,⟨(R u34 Z1834 34),(R (R Z5313 u86 86) u90 90),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u49 Z2543 49),Z6078,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z3616,Z6974,(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R Z1177 u88 88),(R Z4753 u72 72),Z7642,(R Z1177 u88 88)⟩,⟨Z2040,(R Z5406 u86 86),Z2040,Z2040⟩,⟨Z2790,Z6252,Z2790,Z2790⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z3837,Z7098,(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1363,(R (R Z4856 u72 72) u96 96),(R Z7805 u116 116),Z1363⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z5601 u96 96),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z2992,Z6526,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z747 79),Z4168,Z7225,(R u79 Z747 79)⟩,⟨Z1513,Z5183,Z1513,Z1513⟩,⟨(R u38 Z2365 38),Z5788,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3175,Z6712,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3455,(R (R Z6882 u68 68) u116 116),(R u34 (R u1 Z45 1) 34)⟩,⟨(R (R Z1020 u68 68) u116 116),(R Z4540 u96 96),Z7466,(R (R Z1020 u68 68) u116 116)⟩,⟨Z1913,(R (R Z5330 u86 86) u90 90),Z1913,Z1913⟩,⟨(R u49 Z2598 49),Z6110,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z406,Z3675,Z7003,Z406⟩,⟨(R u24 Z1195 24),(R Z4782 u72 72),Z7677,(R u24 Z1195 24)⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z5443 u96 96),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u127 Z2846 127),Z6306,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z657 79),Z3875,Z7122,(R u79 Z657 79)⟩,⟨Z1395,(R Z4897 u72 72),(R Z7836 u108 108),Z1395⟩,⟨Z2243,Z5665,Z2243,Z2243⟩,⟨(R u63 Z3024 63),Z6600,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4256 u86 86),Z7246,(R u79 Z788 79)⟩,⟨Z1553,Z5209,Z1553,Z1553⟩,⟨Z2397,Z5886,Z2397,Z2397⟩,⟨Z3210,(R Z6746 u68 68),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3501,Z6909,(R u65 Z130 65)⟩,⟨(R Z1071 u86 86),Z4628,Z7577,(R Z1071 u86 86)⟩,⟨(R u38 (R u34 Z1941 34) 38),(R Z5358 u86 86),(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨Z2669,Z6172,Z2669,Z2669⟩⟩,⟨⟨Z459,Z3729,(R Z7022 u108 108),Z459⟩,⟨Z1274,(R (R Z4799 u72 72) u90 90),Z7710,Z1274⟩,⟨Z2130,Z5500,Z2130,Z2130⟩,⟨(R (R (R Z2907 u88 88) u116 116) u128 128),Z6420,(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R (R Z2907 u88 88) u116 116) u128 128)⟩⟩,⟨⟨Z704,(R Z3992 u72 72),Z7161,Z704⟩,⟨Z1452,(R Z5082 u86 86),Z1452,Z1452⟩,⟨Z2315,(R Z5735 u96 96),Z2315,Z2315⟩,⟨Z3083,Z6640,Z3083,Z3083⟩⟩,⟨⟨Z889,(R Z4304 u86 86),Z7277,Z889⟩,⟨Z1765,Z5244,Z1765,Z1765⟩,⟨Z2477,(R Z5994 u68 68),Z2477,Z2477⟩,⟨(R u63 Z3237 63),(R (R Z6776 u68 68) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3566,Z6939,(R u65 Z233 65)⟩,⟨(R u24 Z1089 24),Z4684,Z7617,(R u24 Z1089 24)⟩,⟨Z2019,(R Z5377 u86 86),Z2019,Z2019⟩,⟨(R u113 Z2738 113),(R Z6216 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z524 15),Z3773,Z7041,(R u15 Z524 15)⟩,⟨Z1299,(R (R Z4823 u72 72) u90 90),(R Z7731 u116 116),Z1299⟩,⟨Z2149,(R (R Z5541 u90 90) u96 96),Z2149,Z2149⟩,⟨(R u113 Z2955 113),(R Z6474 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z721,(R Z4044 u72 72),Z7187,Z721⟩,⟨Z1496,Z5133,Z1496,Z1496⟩,⟨Z2349,Z5769,Z2349,Z2349⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z6684 u108 108),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z952,(R Z4396 u90 90),Z7330,Z952⟩,⟨Z1814,Z5272,Z1814,Z1814⟩,⟨(R u113 Z2526 113),Z6032,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3267 63),(R Z6822 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3272 63),(R Z6830 u68 68),(R u1 Z8 1)⟩,⟨Z966,(R Z4428 u96 96),Z7346,Z966⟩,⟨(R u34 Z1820 34),Z5292,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u113 Z2531 113),Z6042,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z247,Z3578,Z6945,Z247⟩,⟨Z1094,Z4698,(R Z7630 u116 116),Z1094⟩,⟨Z2029,(R Z5390 u86 86),Z2029,Z2029⟩,⟨Z2750,Z6226,Z2750,Z2750⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3797,(R Z7048 u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1304,(R Z4831 u72 72),Z7774,Z1304⟩,⟨(R u34 Z2154 34),(R Z5561 u90 90),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z2968,Z6498,Z2968,Z2968⟩⟩,⟨⟨(R u15 Z728 15),Z4132,(R Z7199 u116 116),(R u15 Z728 15)⟩,⟨Z1502,(R Z5145 u96 96),Z1502,Z1502⟩,⟨Z2354,Z5775,Z2354,Z2354⟩,⟨(R u63 Z3128 63),Z6694,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3395,(R (R Z6864 u68 68) u108 108),(R u65 Z32 65)⟩,⟨Z984,Z4492,Z7437,Z984⟩,⟨(R (R (R Z1865 u98 98) u108 108) u116 116),(R Z5319 u86 86),(R (R (R Z1865 u98 98) u108 108) u116 116),(R (R (R Z1865 u98 98) u108 108) u116 116)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6088,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3633,Z6980,(R u79 Z340 79)⟩,⟨(R u24 Z1184 24),(R Z4765 u72 72),Z7659,(R u24 Z1184 24)⟩,⟨(R u38 Z2045 38),(R Z5413 u86 86),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6272,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z620 15),Z3854,(R Z7104 u116 116),(R u15 Z620 15)⟩,⟨Z1371,(R Z4862 u72 72),(R Z7812 u116 116),Z1371⟩,⟨Z2204,Z5610,Z2204,Z2204⟩,⟨Z3005,Z6572,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z752 79),Z4188,(R Z7233 u108 108),(R u79 Z752 79)⟩,⟨Z1518,(R (R Z5197 u86 86) u96 96),Z1518,Z1518⟩,⟨Z2377,Z5839,Z2377,Z2377⟩,⟨Z3195,(R Z6720 u68 68),Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z88,Z3463,Z6890,Z88⟩,⟨Z1027,Z4560,(R Z7481 u108 108),Z1027⟩,⟨Z1923,(R (R Z5337 u86 86) u90 90),Z1923,Z1923⟩,⟨(R u113 Z2633 113),Z6148,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3686,Z7008,(R u1 Z426 1)⟩,⟨(R u24 Z1200 24),(R (R Z4787 u72 72) u86 86),Z7683,(R u24 Z1200 24)⟩,⟨Z2083,(R Z5458 u96 96),Z2083,Z2083⟩,⟨Z2855,(R Z6332 u108 108),Z2855,Z2855⟩⟩,⟨⟨Z688,Z3881,Z7127,Z688⟩,⟨Z1403,(R Z5062 u96 96),(R Z7845 u108 108),Z1403⟩,⟨Z2250,(R Z5710 u96 96),Z2250,Z2250⟩,⟨(R u127 Z3050 127),Z6614,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4270 u86 86) u96 96),Z7263,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5222 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5960 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3221,(R Z6752 u68 68),Z3221,Z3221⟩⟩⟩,⟨⟨⟨Z164,Z3521,(R Z6914 u116 116),Z164⟩,⟨(R u24 Z1078 24),Z4644,(R Z7585 u116 116),(R u24 Z1078 24)⟩,⟨Z1984,(R (R Z5365 u86 86) u96 96),Z1984,Z1984⟩,⟨(R u49 Z2705 49),Z6186,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z482 u12 12),Z3741,(R (R Z7028 u108 108) u116 116),(R Z482 u12 12)⟩,⟨Z1287,(R Z4805 u72 72),(R Z7718 u108 108),Z1287⟩,⟨Z2136,(R Z5511 u90 90),Z2136,Z2136⟩,⟨(R u49 Z2920 49),Z6436,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z710,(R Z4012 u72 72),(R Z7167 u116 116),Z710⟩,⟨Z1469,(R Z5087 u86 86),Z1469,Z1469⟩,⟨Z2326,(R Z5741 u96 96),Z2326,Z2326⟩,⟨Z3092,(R Z6662 u116 116),Z3092,Z3092⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4326 u96 96),(R Z7283 u108 108),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z1787 u33 33),Z5257,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R Z2504 u128 128),(R (R Z6010 u68 68) u108 108),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨(R u127 Z3255 127),(R (R Z6790 u68 68) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3320,(R (R Z6836 u68 68) u116 116),(R u65 Z20 65)⟩,⟨(R u24 Z971 24),Z4444,Z7375,(R u24 Z971 24)⟩,⟨Z1827,Z5299,Z1827,Z1827⟩,⟨(R u113 Z2535 113),Z6058,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3593,Z6963,(R u38 Z267 38)⟩,⟨(R u24 Z1130 24),Z4710,Z7635,(R u24 Z1130 24)⟩,⟨(R u38 Z2033 38),(R Z5398 u86 86),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u38 Z2765 38),Z6234,(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u79 Z556 79),Z3813,Z7052,(R u79 Z556 79)⟩,⟨Z1308,(R Z4842 u72 72),(R (R Z7788 u108 108) u116 116),Z1308⟩,⟨Z2169,(R Z5569 u90 90),Z2169,Z2169⟩,⟨Z2977,Z6512,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z737 15),(R Z4148 u96 96),Z7216,(R u15 Z737 15)⟩,⟨Z1506,Z5154,Z1506,Z1506⟩,⟨Z2358,Z5779,Z2358,Z2358⟩,⟨(R u127 Z3153 127),(R Z6701 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3413,(R (R Z6874 u68 68) u108 108),(R u1 Z37 1)⟩,⟨(R u24 Z988 24),Z4512,(R Z7441 u116 116),(R u24 Z988 24)⟩,⟨(R (R (R Z1869 u68 68) u108 108) u116 116),(R Z5323 u86 86),(R (R (R Z1869 u68 68) u108 108) u116 116),(R (R (R Z1869 u68 68) u108 108) u116 116)⟩,⟨(R u113 Z2574 113),Z6096,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3642,Z6985,(R u79 Z346 79)⟩,⟨(R u24 Z1188 24),(R Z4769 u72 72),Z7666,(R u24 Z1188 24)⟩,⟨Z2049,(R Z5417 u86 86),Z2049,Z2049⟩,⟨(R u63 Z2815 63),Z6280,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z632 15),Z3861,Z7112,(R u15 Z632 15)⟩,⟨Z1382,(R Z4879 u72 72),Z7817,Z1382⟩,⟨Z2230,(R Z5653 u96 96),Z2230,Z2230⟩,⟨(R Z3014 u90 90),(R Z6582 u108 108),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z760 15),Z4216,Z7239,(R u15 Z760 15)⟩,⟨Z1536,(R Z5202 u86 86),Z1536,Z1536⟩,⟨Z2384,Z5848,Z2384,Z2384⟩,⟨Z3199,(R (R Z6726 u68 68) u108 108),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3489,(R Z6896 u108 108),(R u1 Z102 1)⟩,⟨Z1046,Z4576,Z7488,Z1046⟩,⟨(R u38 (R u34 Z1930 34) 38),(R Z5342 u86 86),(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨(R Z2645 u116 116),(R Z6158 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3716,Z7012,(R u65 Z441 65)⟩,⟨(R u24 Z1205 24),(R (R Z4792 u72 72) u86 86),Z7697,(R u24 Z1205 24)⟩,⟨(R Z2107 u33 33),(R Z5462 u96 96),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u24 Z2872 24),Z6346,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z693,Z3885,(R Z7149 u116 116),Z693⟩,⟨Z1412,(R (R Z5074 u86 86) u90 90),Z7851,Z1412⟩,⟨Z2259,(R Z5715 u96 96),Z2259,Z2259⟩,⟨(R u127 Z3061 127),Z6622,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4292 u86 86),Z7268,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1629,(R Z5227 u90 90),Z1629,Z1629⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5968 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3225 u128 128),(R (R Z6759 u68 68) u108 108),(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3547,Z6921,(R u1 Z200 1)⟩,⟨Z1082,Z4660,(R Z7600 u108 108),Z1082⟩,⟨Z2002,(R (R Z5369 u86 86) u96 96),Z2002,Z2002⟩,⟨(R u49 Z2717 49),Z6200,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u76 Z486 76),Z3760,Z7032,(R u76 Z486 76)⟩,⟨Z1292,(R Z4809 u72 72),(R Z7723 u108 108),Z1292⟩,⟨(R u34 Z2141 34),(R Z5525 u90 90),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2935,Z6444,Z2935,Z2935⟩⟩,⟨⟨Z714,(R Z4024 u72 72),Z7172,Z714⟩,⟨Z1480,(R (R Z5104 u90 90) u96 96),Z1480,Z1480⟩,⟨Z2338,(R Z5750 u96 96),Z2338,Z2338⟩,⟨Z3096,Z6670,Z3096,Z3096⟩⟩,⟨⟨Z939,Z4348,Z7288,Z939⟩,⟨Z1797,(R Z5264 u96 96),Z1797,Z1797⟩,⟨(R u49 Z2511 49),(R (R Z6018 u68 68) u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3259 127),(R Z6812 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3328,(R Z6849 u68 68),(R u65 Z24 65)⟩,⟨(R u24 Z975 24),Z4458,Z7397,(R u24 Z975 24)⟩,⟨(R u34 Z1831 34),Z5309,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u113 Z2540 113),Z6069,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3613,Z6970,(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1171,Z4728,Z7639,Z1171⟩,⟨Z2037,(R Z5402 u86 86),Z2037,Z2037⟩,⟨(R u38 Z2773 38),Z6246,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z3828,Z7071,(R u76 (R Z612 u68 68) 76)⟩,⟨Z1314,(R (R Z4853 u72 72) u96 96),Z7799,Z1314⟩,⟨(R (R Z2184 u98 98) u108 108),(R Z5583 u90 90),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z2986,Z6520,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z744 79),Z4162,(R Z7222 u108 108),(R u79 Z744 79)⟩,⟨Z1510,Z5174,Z1510,Z1510⟩,⟨(R u38 Z2362 38),Z5784,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3164 127),(R Z6706 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3451,(R Z6879 u68 68),(R u34 (R u1 Z42 1) 34)⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z4532 u96 96),Z7459,(R (R Z1017 u68 68) u88 88)⟩,⟨(R u38 Z1874 38),(R (R Z5327 u86 86) u90 90),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2595 49),Z6104,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u24 Z369 24),Z3656,Z6990,(R u24 Z369 24)⟩,⟨(R u24 Z1192 24),(R Z4778 u72 72),Z7671,(R u24 Z1192 24)⟩,⟨Z2064,(R Z5428 u90 90),Z2064,Z2064⟩,⟨(R u127 Z2837 127),Z6290,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z647 79),Z3868,Z7119,(R u79 Z647 79)⟩,⟨Z1392,(R Z4888 u72 72),Z7832,Z1392⟩,⟨(R Z2238 u108 108),(R Z5659 u96 96),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3018,Z6594,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z767 15),Z4242,(R Z7243 u108 108),(R u15 Z767 15)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5206 u86 86),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨Z2393,Z5867,Z2393,Z2393⟩,⟨Z3203,(R Z6735 u68 68),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3496,Z6902,(R u65 Z127 65)⟩,⟨Z1065,Z4622,Z7572,Z1065⟩,⟨(R u38 (R u34 Z1935 34) 38),(R (R Z5352 u86 86) u96 96),(R u38 (R u34 Z1935 34) 38),(R u38 (R u34 Z1935 34) 38)⟩,⟨Z2665,Z6166,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z450 65),Z3724,Z7018,(R u65 Z450 65)⟩,⟨Z1259,(R (R Z4796 u72 72) u86 86),Z7706,Z1259⟩,⟨Z2113,Z5489,Z2113,Z2113⟩,⟨Z2880,Z6408,Z2880,Z2880⟩⟩,⟨⟨Z697,(R (R Z3986 u72 72) u86 86),Z7157,Z697⟩,⟨(R u76 Z1440 76),(R Z5078 u86 86),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2300,(R Z5730 u96 96),Z2300,Z2300⟩,⟨Z3071,Z6632,Z3071,Z3071⟩⟩,⟨⟨Z886,(R Z4300 u86 86),(R Z7273 u108 108),Z886⟩,⟨(R u38 (R u34 Z1723 34) 38),(R Z5234 u90 90),(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨Z2454,(R Z5980 u68 68),Z2454,Z2454⟩,⟨(R u63 Z3232 63),(R Z6763 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3560,Z6934,(R u65 Z226 65)⟩,⟨Z1086,Z4676,Z7610,Z1086⟩,⟨Z2009,(R Z5374 u86 86),Z2009,Z2009⟩,⟨(R u113 Z2731 113),Z6210,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u76 Z500 76),Z3764,Z7036,(R u76 Z500 76)⟩,⟨Z1296,(R (R Z4813 u72 72) u90 90),(R Z7727 u116 116),Z1296⟩,⟨Z2146,(R (R Z5536 u90 90) u96 96),Z2146,Z2146⟩,⟨(R u113 Z2947 113),Z6464,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z718,(R Z4036 u72 72),Z7181,Z718⟩,⟨Z1492,(R Z5114 u90 90),Z1492,Z1492⟩,⟨Z2345,Z5764,Z2345,Z2345⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z6678 u108 108) u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z949,(R (R Z4380 u90 90) u96 96),Z7292,Z949⟩,⟨Z1808,Z5269,Z1808,Z1808⟩,⟨(R u49 Z2518 49),(R Z6026 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R (R u127 Z3263 127) u128 128),(R Z6816 u68 68),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3357,(R Z6855 u68 68),(R u65 Z28 65)⟩,⟨Z980,Z4476,(R Z7429 u108 108),Z980⟩,⟨Z1835,(R Z5314 u86 86),Z1835,Z1835⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6080,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩⟩,⟨⟨Z300,Z3618,Z6976,Z300⟩,⟨(R Z1179 u88 88),(R (R Z4754 u72 72) u90 90),Z7652,(R Z1179 u88 88)⟩,⟨(R u38 Z2041 38),(R Z5408 u86 86),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R Z2800 u102 102),Z6260,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z3841,Z7100,(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1364,(R (R Z4857 u72 72) u96 96),Z7806,Z1364⟩,⟨Z2189,(R Z5602 u96 96),Z2189,Z2189⟩,⟨Z2994,Z6528,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z748 79),Z4172,Z7226,(R u79 Z748 79)⟩,⟨Z1514,(R Z5193 u86 86),Z1514,Z1514⟩,⟨(R u38 Z2366 38),Z5824,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3177,(R Z6714 u68 68),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3456,(R Z6883 u68 68),(R u65 Z66 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R Z4542 u96 96),Z7467,(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R Z1918 u102 102),(R (R Z5333 u86 86) u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2606 49),Z6120,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3680,(R Z7004 u108 108),(R u1 Z414 1)⟩,⟨(R u24 Z1196 24),(R Z4783 u72 72),(R Z7678 u108 108),(R u24 Z1196 24)⟩,⟨(R (R Z2079 u72 72) u102 102),Z5447,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u127 Z2847 127),Z6314,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z658 79),Z3876,(R Z7123 u108 108),(R u79 Z658 79)⟩,⟨Z1396,(R Z4898 u72 72),Z7839,Z1396⟩,⟨Z2244,Z5671,Z2244,Z2244⟩,⟨(R u63 Z3025 63),Z6604,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4258 u86 86) u90 90),Z7247,(R u79 (R u76 Z791 76) 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5211 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2398 u102 102),(R Z5934 u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3211,(R Z6747 u68 68),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3505,Z6910,(R Z139 u68 68)⟩,⟨(R Z1072 u86 86),Z4634,Z7580,(R Z1072 u86 86)⟩,⟨(R u38 (R u34 Z1942 34) 38),(R Z5359 u86 86),(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,⟨Z2670,Z6174,Z2670,Z2670⟩⟩,⟨⟨Z465,Z3733,Z7023,Z465⟩,⟨(R Z1282 u90 90),(R Z4800 u72 72),Z7711,(R Z1282 u90 90)⟩,⟨Z2131,Z5502,Z2131,Z2131⟩,⟨(R (R Z2909 u88 88) u128 128),Z6426,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨Z705,(R (R Z3996 u72 72) u90 90),Z7162,Z705⟩,⟨Z1454,(R Z5083 u86 86),Z1454,Z1454⟩,⟨Z2316,(R Z5736 u96 96),Z2316,Z2316⟩,⟨Z3085,Z6648,Z3085,Z3085⟩⟩,⟨⟨Z906,(R Z4310 u86 86),(R Z7278 u108 108),Z906⟩,⟨Z1770,Z5245,Z1770,Z1770⟩,⟨Z2478,(R Z5996 u68 68),Z2478,Z2478⟩,⟨(R u63 Z3238 63),(R Z6777 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3572,Z6940,(R u65 Z237 65)⟩,⟨(R u24 Z1090 24),Z4685,Z7622,(R u24 Z1090 24)⟩,⟨Z2024,(R Z5378 u86 86),Z2024,Z2024⟩,⟨(R u113 Z2739 113),Z6218,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3774,Z7042,(R u15 Z531 15)⟩,⟨Z1300,(R (R Z4824 u72 72) u90 90),Z7732,Z1300⟩,⟨(R u34 Z2150 34),(R Z5544 u90 90),(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R u113 Z2956 113),Z6480,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z722,(R Z4048 u72 72),Z7191,Z722⟩,⟨Z1497,Z5137,Z1497,Z1497⟩,⟨(R u38 Z2350 38),Z5770,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3124,(R Z6686 u108 108),Z3124,Z3124⟩⟩,⟨⟨Z960,(R Z4400 u90 90),Z7332,Z960⟩,⟨Z1815,Z5273,Z1815,Z1815⟩,⟨(R u113 Z2527 113),Z6034,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3268 63),(R (R Z6824 u68 68) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36626 ok36626)
