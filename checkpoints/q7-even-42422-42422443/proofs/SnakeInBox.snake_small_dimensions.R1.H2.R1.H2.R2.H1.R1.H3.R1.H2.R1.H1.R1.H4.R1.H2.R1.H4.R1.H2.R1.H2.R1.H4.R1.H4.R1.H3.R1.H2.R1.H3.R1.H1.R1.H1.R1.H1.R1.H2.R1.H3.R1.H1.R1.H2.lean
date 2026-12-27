import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s32313 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473761) (lf 9002956974950468698186) (lf 57349)) (node (lf 1319057) (lf 837768490630152216) (lf 1319057) (lf 1319057)) (node (lf 12322920488879339913230) (lf 134155384815652) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8855513644349823500462) (lf 1098959680723976212) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 79174032212100) (lf 102265520603160) (lf 79174032212100) (lf 79174032212100)) (node (lf 102816619602099) (lf 8265105201110486532124) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798001593970114710) (lf 15838576735) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130743) (lf 120952453562404) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570453523) (lf 1080971124630487086) (lf 5570453523) (lf 5570453523)) (node (lf 66524279119897) (lf 123159932829786) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103322218715) (lf 74773770502152) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056891) (lf 828755796904312874) (lf 1056891) (lf 1056891))) (node (node (lf 10537361547) (lf 702640708586242064) (lf 10537361547) (lf 10537361547)) (node (lf 118211393151111) (lf 1008926169741606996) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906676933) (lf 101164465455116) (lf 15906676933) (lf 15906676933)) (node (lf 3260709) (lf 891820483057057852) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1204363) (lf 3441009) (lf 8117540285406610391122) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 113255335444504) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1089990970954113218) (lf 122607492366386) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8255332435) (lf 134150351650836) (lf 8255332435) (lf 8255332435))) (node (node (lf 11476885643) (lf 878301993364799516) (lf 11476885643) (lf 11476885643)) (node (lf 33538661834773) (lf 113261777895476) (lf 33538661834773) (lf 33538661834773)) (node (lf 48933972287513) (lf 7969624018563054534664) (lf 48933972287513) (lf 48933972287513)) (node (lf 113643749955258445950812216) (lf 972888576092618788) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 46732801155093) (lf 1008913531129298998) (lf 46732801155093) (lf 46732801155093)) (node (lf 137451504287914) (lf 8265042163909842763828) (lf 137451504287914) (lf 137451504287914)) (node (lf 1827035) (lf 8117477194329896861704) (lf 1827035) (lf 1827035)) (node (lf 137455464202462) (lf 11409358890) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 85837127663781805736280084) (lf 119856431841296) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259970569) (lf 1004384089891045384) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 8117459182130410602508) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522869) (lf 972892974139195452) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630814725) (lf 3391869) (lf 9003074078436385194076) (lf 4630814725)) (node (lf 1053937981793255562) (lf 109961632350236) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327672078421) (lf 1004421476508172344) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727597867093) (lf 891803990382395428) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1140973579) (lf 12080930868) (lf 1140973579) (lf 1140973579)) (node (lf 93091568025198314593222676) (lf 138550679928886) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 136354476007624) (lf 74770817515528) (lf 136354476007624) (lf 136354476007624)) (node (lf 16980599027) (lf 120953259130916) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237015) (lf 1008916278633300040) (lf 1237015) (lf 1237015)) (node (lf 1515681) (lf 9298167918430513791028) (lf 1515681) (lf 1515681)) (node (lf 942183) (lf 666609714691473420) (lf 942183) (lf 942183)) (node (lf 3293449) (lf 1098976173398392882) (lf 3293449) (lf 3293449))) (node (node (lf 990879889489035404) (lf 837748701165731856) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12175328519692063694914) (lf 1004411577950584844) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943787) (lf 765693303332306964) (lf 16040943787) (lf 16040943787)) (node (lf 3260741) (lf 118760409858116) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208302727) (lf 878297594512916496) (lf 11208302727) (lf 11208302727)) (node (lf 11745452199) (lf 8264952078723155656732) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151126) (lf 1004423676336767044) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461493) (lf 945853783786012708) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1187857) (lf 14631329882) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 13825114190) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 97865662087176) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68726792364093) (lf 972868784883204134) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 48929945329673) (lf 138551552344148) (lf 48929945329673) (lf 48929945329673)) (node (lf 11953940565910645915652) (lf 1117002666804412488) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925283) (lf 1098955282677268492) (lf 1925283) (lf 1925283)) (node (lf 3473689) (lf 7969876246530466807864) (lf 3473689) (lf 3473689))) (node (node (lf 1269903) (lf 1080949679992307736) (lf 1269903) (lf 1269903)) (node (lf 14832722061) (lf 14966489108) (lf 14832722061) (lf 14832722061)) (node (lf 1135039063399416036) (lf 6789203541226405904404) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359063) (lf 1062957271447568452) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 155655) (lf 3162467) (lf 129756465823826) (lf 155655)) (node (lf 319523) (lf 981883680853491736) (lf 319523) (lf 319523)) (node (lf 999912930287337614) (lf 1004410480183771174) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13577380161132323242088) (lf 8117450179329202356244) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 109960827576454) (lf 13086916632) (lf 109960827576454) (lf 109960827576454)) (node (lf 102816619585683) (lf 9298239962830412316700) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526426882133) (lf 1004423677276291154) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781943) (lf 891820483057057828) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 107214463991860) (lf 14161191059) (lf 14161191059)) (node (lf 12416639157) (lf 131956428636256) (lf 12416639157) (lf 12416639157)) (node (lf 139103053766813) (lf 107761266884616) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056831) (lf 972870983906459690) (lf 1056831) (lf 1056831))) (node (node (lf 14698111123) (lf 79170474541072) (lf 14698111123) (lf 14698111123)) (node (lf 8486430125394151096454) (lf 1117015860944044116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274567) (lf 972854491232043020) (lf 7047274567) (lf 7047274567)) (node (lf 3211559) (lf 990899676335603772) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 3539313) (lf 990907373722501202) (lf 1597587)) (node (lf 819750800901554310) (lf 136347495596056) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8929206034056095482002) (lf 14966734898) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662547) (lf 8707809040083765051412) (lf 16443662547) (lf 16443662547))) (node (node (lf 1155085) (lf 927848736091652124) (lf 1155085) (lf 1155085)) (node (lf 64324987412501) (lf 123157382692916) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526963769369) (lf 666607514057605128) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905775325369) (lf 852004) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 83418980840616371656237074) (lf 900822190994817082) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 4094124085) (lf 963869282075836468) (lf 4094124085) (lf 4094124085)) (node (lf 12987084341976450695256) (lf 9127657480) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8658034801) (lf 8117540263416377835562) (lf 8658034801) (lf 8658034801))) (node (node (lf 86322065875085) (lf 138548129792016) (lf 86322065875085) (lf 86322065875085)) (node (lf 119310502125705) (lf 122604673794056) (lf 119310502125705) (lf 119310502125705)) (node (lf 13282196222757368004680) (lf 118756651761676) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522871) (lf 990910671452045372) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000375941) (lf 3539325) (lf 10000375941) (lf 10000375941)) (node (lf 2885984269) (lf 119857237147676) (lf 2885984269) (lf 2885984269)) (node (lf 64327403610133) (lf 778300) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329169461) (lf 93462515236900) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5301723143) (lf 13087719478) (lf 5301723143) (lf 5301723143)) (node (lf 134702591025301) (lf 123157785346106) (lf 134702591025301) (lf 134702591025301)) (node (lf 50033349713947) (lf 945830694041714696) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846315739) (lf 134148204068900) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838921751) (lf 1117002671837872200) (lf 5838921751) (lf 5838921751)) (node (lf 581699) (lf 1008908577555513402) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 7969660049559096819724) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408145) (lf 134152364916786) (lf 3408145) (lf 3408145))) (node (node (lf 778273) (lf 8043708236831480463376) (lf 778273) (lf 778273)) (node (lf 14698537163) (lf 14966423564) (lf 14698537163) (lf 14698537163)) (node (lf 1941613) (lf 9932406804) (lf 1941613) (lf 1941613)) (node (lf 3293511) (lf 134153572876356) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208417415) (lf 107212048072720) (lf 11208417415) (lf 11208417415)) (node (lf 16040452263) (lf 7600896313666168111132) (lf 16040452263) (lf 16040452263)) (node (lf 119311441748119) (lf 1004418178912763974) (lf 119311441748119) (lf 119311441748119)) (node (lf 1117027414004498612) (lf 1098976173398310948) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1224996691971784716) (lf 16107462768) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 135802102669479) (lf 136353267253326) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057755) (lf 7231952413996934955016) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672121417788) (lf 7969876236634862157862) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 84628054144109948558278664) (lf 1117010368419266646) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1630279) (lf 9150548940839411433544) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 91268860657676) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 7969885253729721565240) (lf 3440925) (lf 3440925))) (node (node (lf 1826959) (lf 12214255640) (lf 1826959) (lf 1826959)) (node (lf 15906414733) (lf 122607894986788) (lf 15906414733) (lf 15906414733)) (node (lf 7584211023) (lf 7748434233061047418900) (lf 7584211023) (lf 7584211023)) (node (lf 3490135) (lf 120959567364166) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138821) (lf 3342691) (lf 129756868477016) (lf 1138821)) (node (lf 1400995) (lf 963872580610506776) (lf 1400995) (lf 1400995)) (node (lf 1728595) (lf 1004418176765280294) (lf 1728595) (lf 1728595)) (node (lf 1657395039200706664) (lf 108861583835156) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5033271307) (lf 123158389325848) (lf 5033271307) (lf 5033271307)) (node (lf 8929061900174174208146) (lf 113261375242286) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53332287348761) (lf 1099000919121363032) (lf 53332287348761) (lf 53332287348761)) (node (lf 66528440393833) (lf 990899676335603748) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14161240211) (lf 1135006073083625524) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 138554572243056) (lf 1531963) (lf 1531963)) (node (lf 16980353181) (lf 9002893888271801679880) (lf 16980353181) (lf 16980353181)) (node (lf 909407) (lf 1098971775351881770) (lf 909407) (lf 909407))) (node (node (lf 8043618171440365453450) (lf 8264843985735028801552) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 48933166964805) (lf 9298167937122211463254) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911015) (lf 7305793435686459179020) (lf 16040911015) (lf 16040911015)) (node (lf 3457327) (lf 13288128572) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1409359877) (lf 3375481) (lf 1098993765584797778) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 1008926169741606936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933972369429) (lf 1062972119552196658) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846315731) (lf 9002983966861419020308) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731940491) (lf 1008895937198424092) (lf 9731940491) (lf 9731940491)) (node (lf 31339638464533) (lf 102266795671606) (lf 31339638464533) (lf 31339638464533)) (node (lf 136904298930391) (lf 7453151213295266594824) (lf 136904298930391) (lf 136904298930391)) (node (lf 1121531563521802424) (lf 990907372917112868) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 99516339626131) (lf 981891933633462330) (lf 99516339626131) (lf 99516339626131)) (node (lf 68723570860061) (lf 1135006070466052148) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450662432) (lf 8117513223126915891208) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3187075) (lf 1062942977796407338) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682645) (lf 7600869285471334072336) (lf 121506840682645) (lf 121506840682645)) (node (lf 110514207752328) (lf 1004418174752014344) (lf 110514207752328) (lf 110514207752328)) (node (lf 8255283307) (lf 134149814779916) (lf 8255283307) (lf 8255283307)) (node (lf 3359035) (lf 1098999263142838332) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 3473791) (lf 1105927) (lf 1105927)) (node (lf 7315218445) (lf 138548935098396) (lf 7315218445) (lf 7315218445)) (node (lf 64327135043605) (lf 122610311200828) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676543674628493180980) (lf 972870983906312228) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 11745239183) (lf 13423370312) (lf 11745239183) (lf 11745239183)) (node (lf 134152566751380) (lf 113263120072776) (lf 134152566751380) (lf 134152566751380)) (node (lf 138003542139091) (lf 1098953083654012936) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846119099) (lf 7231889380094826070054) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642887) (lf 1008919579315667022) (lf 14429642887) (lf 14429642887)) (node (lf 1630403) (lf 9298140900131284402234) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 76969840771084) (lf 1876163) (lf 1876163)) (node (lf 3522833) (lf 990889781536456754) (lf 3522833) (lf 3522833))) (node (node (lf 516119) (lf 9298140877041540218896) (lf 516119) (lf 516119)) (node (lf 14698504331) (lf 122604942589964) (lf 14698504331) (lf 14698504331)) (node (lf 8389533805) (lf 1062930883167944724) (lf 8389533805) (lf 8389533805)) (node (lf 3359055) (lf 8707809066472044118084) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1122313) (lf 1080971122617221136) (lf 1122313) (lf 1122313)) (node (lf 1974447) (lf 8265042150715703230492) (lf 1974447) (lf 1974447)) (node (lf 135804116164807) (lf 14966931530) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147507) (lf 972878680487821348) (lf 8121147507) (lf 8121147507))) (node (node (lf 9731956873) (lf 16912769148) (lf 9731956873) (lf 9731956873)) (node (lf 1107986675685277862) (lf 15033172052) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 68725718605853) (lf 828737105206640648) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245789) (lf 129753513033766) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 84628054252200188107194376) (lf 1135026965952036954) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 98531217821732469624815622) (lf 981897974504915022) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258149) (lf 93467883945996) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 12348883000) (lf 3359007) (lf 3359007))) (node (node (lf 2214830097) (lf 688152) (lf 2214830097) (lf 2214830097)) (node (lf 129755929673868) (lf 122609103093796) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175194343) (lf 7231952420594004721684) (lf 16175194343) (lf 16175194343)) (node (lf 3391835) (lf 9002956972751445442630) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 134155183489116) (lf 1138823)) (node (lf 1368103) (lf 963880277192015896) (lf 1368103) (lf 1368103)) (node (lf 102158438002440724053245970) (lf 1004410480452206634) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255348851) (lf 118757188632596) (lf 8255348851) (lf 8255348851))) (node (node (lf 10403029131) (lf 10940022812) (lf 10403029131) (lf 10403029131)) (node (lf 31339638579237) (lf 138550143057966) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332287332425) (lf 630578718649188360) (lf 53332287332425) (lf 53332287332425)) (node (lf 70926621024345) (lf 13288128548) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 46730922074131) (lf 927848737836482614) (lf 46730922074131) (lf 46730922074131)) (node (lf 138001260109995) (lf 8043618184630142189620) (lf 138001260109995) (lf 138001260109995)) (node (lf 778331) (lf 8117459179931387346952) (lf 778331) (lf 778331)) (node (lf 2056415) (lf 891806191687614506) (lf 2056415) (lf 2056415))) (node (node (lf 51131384569877) (lf 109960827043856) (lf 51131384569877) (lf 51131384569877)) (node (lf 48933166964745) (lf 9298276037806919712880) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108016365720617126) (lf 882782499758440460) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3277107) (lf 14764703804) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2483134469) (lf 3506553) (lf 9003002018643323879512) (lf 2483134469)) (node (lf 129205167055019) (lf 95667980976156) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327135158341) (lf 1004411580903374904) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007157) (lf 1098959680724336660) (lf 2007157) (lf 2007157))) (node (node (lf 10537279629) (lf 1135014318951071772) (lf 10537279629) (lf 10537279629)) (node (lf 64325524299813) (lf 117659958689846) (lf 64325524299813) (lf 64325524299813)) (node (lf 123159866687688) (lf 8117233999950018412552) (lf 123159866687688) (lf 123159866687688)) (node (lf 8389615731) (lf 990910671452045348) (lf 8389615731) (lf 8389615731))) (node (node (lf 98966516703378) (lf 109962102210632) (lf 98966516703378) (lf 98966516703378)) (node (lf 8389107741) (lf 8265123228703135580212) (lf 8389107741) (lf 8389107741)) (node (lf 123709958062240) (lf 8707836055084459556872) (lf 123709958062240) (lf 123709958062240)) (node (lf 3293443) (lf 11945869362) (lf 3293443) (lf 3293443))) (node (node (lf 8117288054694580748428) (lf 8264952072126085890064) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663051) (lf 1004400582834143244) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 972854492306014220) (lf 16846266603) (lf 16846266603)) (node (lf 3350935) (lf 7969885260326791331908) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764852231) (lf 878287698908119056) (lf 4764852231) (lf 4764852231)) (node (lf 7315365901) (lf 7600869292068403839004) (lf 7315365901) (lf 7315365901)) (node (lf 1761367) (lf 1004413780731969604) (lf 1761367) (lf 1761367)) (node (lf 139104664576181) (lf 828760191729549348) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11745222791) (lf 1335380) (lf 11745222791) (lf 11745222791)) (node (lf 30239992635415) (lf 123158724870216) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003407790235) (lf 93467615510536) (lf 138003407790235) (lf 138003407790235)) (node (lf 70926889558109) (lf 7969822193439333613606) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 48929945346069) (lf 119859854393428) (lf 48929945346069) (lf 48929945346069)) (node (lf 11953940565910847266882) (lf 9150512912042392404040) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1892547) (lf 945832893064970252) (lf 1892547) (lf 1892547)) (node (lf 3293461) (lf 101162049568824) (lf 3293461) (lf 3293461))) (node (node (lf 1319063) (lf 900805692213133336) (lf 1319063) (lf 1319063)) (node (lf 14832722117) (lf 1004403881905946644) (lf 14832722117) (lf 14832722117)) (node (lf 139104396091621) (lf 9002758786880050085908) (lf 139104396091621) (lf 139104396091621)) (node (lf 3293523) (lf 8707836088069808390212) (lf 3293523) (lf 3293523)))) (node (node (node (lf 9740205138888510980100) (lf 1597464) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1466419) (lf 981870486714220572) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 14967046232) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 108856349261860) (lf 7986667575) (lf 7986667575))) (node (node (lf 720655664502898824) (lf 107214061338670) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1515577) (lf 123159664394326) (lf 1515577) (lf 1515577)) (node (lf 68725718556701) (lf 9127297032) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105000128748) (lf 8707836071577133973542) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 6107144219) (lf 1135030264486920288) (lf 6107144219) (lf 6107144219)) (node (lf 127008023060679) (lf 981902372551442516) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564549) (lf 9002776796880513089548) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 9002956965054864048184) (lf 3490079) (lf 3490079))) (node (node (lf 6509830161) (lf 16107044888) (lf 6509830161) (lf 6509830161)) (node (lf 1695823) (lf 122609640030244) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 882786895388966932) (lf 16040943791) (lf 16040943791)) (node (lf 3318163) (lf 115462277578826) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 118761349382226) (lf 155653)) (node (lf 15100813457) (lf 900818886352863256) (lf 15100813457) (lf 15100813457)) (node (lf 131405532717255) (lf 1004400584578973734) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974385) (lf 107762072190996) (lf 1974385) (lf 1974385))) (node (node (lf 900799099506311300) (lf 109962102112280) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 100617462112403) (lf 8265123215508996046876) (lf 100617462112403) (lf 100617462112403)) (node (lf 1777753) (lf 15839518828) (lf 1777753) (lf 1777753)) (node (lf 16577880279) (lf 6979813412) (lf 16577880279) (lf 16577880279))) (node (node (lf 10134659219) (lf 1135014320159031342) (lf 10134659219) (lf 10134659219)) (node (lf 1405154423445291032) (lf 131956025983066) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 123709890977949) (lf 1062924286098374664) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056887) (lf 882798990016872490) (lf 1056887) (lf 1056887))) (node (node (lf 12550643867) (lf 9663873040) (lf 12550643867) (lf 12550643867)) (node (lf 127008023044231) (lf 1080983764853276756) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443547845) (lf 882782497342455820) (lf 16443547845) (lf 16443547845)) (node (lf 3309861) (lf 13153894460) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335435) (lf 3457393) (lf 972892975212986450) (lf 1335435)) (node (lf 127005875364007) (lf 117653516222488) (lf 127005875364007) (lf 127005875364007)) (node (lf 981902380672499858) (lf 1004410480989077554) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7718199347) (lf 7969939277134040809492) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624369291) (lf 878304192388087836) (lf 13624369291) (lf 13624369291)) (node (lf 64325524299827) (lf 12080283700) (lf 64325524299827) (lf 64325524299827)) (node (lf 66526426865689) (lf 8117197971152999383048) (lf 66526426865689) (lf 66526426865689)) (node (lf 113643749955258445145505848) (lf 14093533220) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 46732801187861) (lf 1080971125167358006) (lf 46732801187861) (lf 46732801187861)) (node (lf 137451504287898) (lf 8855337974269622157364) (lf 137451504287898) (lf 137451504287898)) (node (lf 1827031) (lf 115457848393736) (lf 1827031) (lf 1827031)) (node (lf 8658067577) (lf 129753781469226) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127663781805736280076) (lf 123154966773776) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57730333745161) (lf 122604673597448) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807751488355205487820872) (lf 891789699013197836) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359031) (lf 115455700910140) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 1099008059235991656) (lf 9463472261)) (node (lf 1053944578863022218) (lf 113260167282716) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51133264076821) (lf 1004423675531460664) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727597867061) (lf 11140382756) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3154255887) (lf 12080144436) (lf 3154255887) (lf 3154255887)) (node (lf 101716973740181) (lf 109963645616186) (lf 101716973740181) (lf 101716973740181)) (node (lf 1794139) (lf 882780298319003656) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 1062970465587003428) (lf 16980599019) (lf 16980599019))) (node (node (lf 3691192343) (lf 1008916280780783688) (lf 3691192343) (lf 3691192343)) (node (lf 1507488) (lf 9298239976024551850036) (lf 1507488) (lf 1507488)) (node (lf 843843) (lf 7231790286609372577804) (lf 843843) (lf 843843)) (node (lf 3326217) (lf 115460666966066) (lf 3326217) (lf 3326217))) (node (node (lf 270363) (lf 9297996761853464100880) (lf 270363) (lf 270363)) (node (lf 12175256455500754599946) (lf 1004413776973873164) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846250187) (lf 828743699055018004) (lf 16846250187) (lf 16846250187)) (node (lf 3293509) (lf 120959433146436) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355786375) (lf 878301992559493136) (lf 13355786375) (lf 13355786375)) (node (lf 11745452175) (lf 8855247889082935050268) (lf 11745452175) (lf 11745452175)) (node (lf 103367511432038939215052822) (lf 1099000917779185732) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135043461982863588) (lf 972875381952888868) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9346855575561) (lf 15033172003) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107957911) (lf 119860592590926) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956382669815962) (lf 7748434226463977652232) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419804) (lf 1062940778772791334) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 48932092846101) (lf 981902379597906006) (lf 48932092846101) (lf 48932092846101)) (node (lf 15369576645) (lf 1135017065582329928) (lf 15369576645) (lf 15369576645)) (node (lf 1990851) (lf 6272640659568023879692) (lf 1990851) (lf 1990851)) (node (lf 3490073) (lf 8707746009480191049784) (lf 3490073) (lf 3490073))) (node (node (lf 1826971) (lf 1134992876326060056) (lf 1826971) (lf 1826971)) (node (lf 15906463885) (lf 1099000914557960212) (lf 15906463885) (lf 15906463885)) (node (lf 1957999) (lf 801722101559345172) (lf 1957999) (lf 1957999)) (node (lf 3408215) (lf 1098986069003403332) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 155659) (lf 3195235) (lf 134154512400466) (lf 155659)) (node (lf 352291) (lf 1008905279020367896) (lf 352291) (lf 352291)) (node (lf 1071978770998050958) (lf 1004411579695415334) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1657386792662171752) (lf 882786897804951572) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 109960827576452) (lf 117658683621400) (lf 109960827576452) (lf 109960827576452)) (node (lf 6863008549520194945170) (lf 9298275991627431346204) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48934106603545) (lf 1099000918718709842) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577650871) (lf 13153894436) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013723795) (lf 963877534721294388) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 136354475212896) (lf 16711622839) (lf 16711622839)) (node (lf 16980386013) (lf 7748515291257270468616) (lf 16980386013) (lf 16980386013)) (node (lf 1007735) (lf 990885382684377130) (lf 1007735) (lf 1007735))) (node (node (lf 12550627467) (lf 85771570872336) (lf 12550627467) (lf 12550627467)) (node (lf 8486466154191170060422) (lf 1135030259721961556) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274535) (lf 76972793757708) (lf 7047274535) (lf 7047274535)) (node (lf 3260711) (lf 107759119401020) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7158066364012550996100) (lf 3277173) (lf 8707854110164899299410) (lf 7158066364012550996100)) (node (lf 1035927981531652258) (lf 138546787287064) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51133264076883) (lf 1004418177570586674) (lf 51133264076883) (lf 51133264076883)) (node (lf 16443662515) (lf 9002956945263654748180) (lf 16443662515) (lf 16443662515))) (node (node (lf 1946296333) (lf 107212853379100) (lf 1946296333) (lf 1946296333)) (node (lf 33538930286629) (lf 131953475846196) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526426767385) (lf 6789068426640514777096) (lf 66526426767385) (lf 66526426767385)) (node (lf 136905641107641) (lf 15838576676) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 83418980840614172431630340) (lf 927848738104918074) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33539064504349) (lf 981883680853753908) (lf 33539064504349) (lf 33539064504349)) (node (lf 12986944728738600517664) (lf 129751499767816) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8658034785) (lf 8707836073776157229098) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506572230805) (lf 6641611572038928285712) (lf 121506572230805) (lf 121506572230805)) (node (lf 119310502109321) (lf 1004410478170505224) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282196226605860044872) (lf 120955675049996) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3211577) (lf 1062968266563715132) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (node (lf 7315218469) (lf 123155772080156) (lf 7315218469) (lf 7315218469)) (node (lf 64327672045637) (lf 1826876) (lf 64327672045637) (lf 64327672045637)) (node (lf 112434676557187077582389300) (lf 882798990016725028) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5301985295) (lf 12483584058) (lf 5301985295) (lf 5301985295)) (node (lf 101167217918100) (lf 131953878499386) (lf 101167217918100) (lf 101167217918100)) (node (lf 104576584825608357357961242) (lf 972852292208590856) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315707) (lf 1099008059235991588) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159251) (lf 113262784577614) (lf 12282159251) (lf 12282159251)) (node (lf 614467) (lf 1135009369000935482) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 8117234002149041668108) (lf 1892581) (lf 1892581)) (node (lf 3440913) (lf 945853785262669874) (lf 3440913) (lf 3440913))) (node (node (lf 221207) (lf 981863889644453904) (lf 221207) (lf 221207)) (node (lf 15772278987) (lf 1004418175020449804) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930667) (lf 945837291111481364) (lf 68727060930667) (lf 68727060930667)) (node (lf 3342663) (lf 7969939303522319876164) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355901063) (lf 963877532305375248) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971407) (lf 7600959364060951412764) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804250415303) (lf 1004421477447696454) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135041812513980596) (lf 101159096746020) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1224996691971784712) (lf 16107724912) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135802102669463) (lf 138552290541646) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332555816989) (lf 7305739390291907379208) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852565098911132447113276) (lf 9002893904764476096550) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 84628054252200188107210772) (lf 1135024766928781398) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 47834058006599) (lf 8265123239698251857992) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315726437) (lf 7969741114352389636108) (lf 7315726437) (lf 7315726437)) (node (lf 3473693) (lf 8707755016679445807160) (lf 3473693) (lf 3473693))) (node (node (lf 999887088542466190) (lf 12482723864) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 15906611341) (lf 14965768228) (lf 15906611341) (lf 15906611341)) (node (lf 7584210991) (lf 7969795161945964691476) (lf 7584210991) (lf 7584210991)) (node (lf 3539287) (lf 13288407110) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 134154915053656) (lf 1204357)) (node (lf 1466531) (lf 1008908577555300376) (lf 1466531) (lf 1466531)) (node (lf 50033618231379) (lf 1004421475300212774) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194349) (lf 8117459186528457113620) (lf 16175194349) (lf 16175194349))) (node (node (lf 5033287691) (lf 136350381572120) (lf 5033287691) (lf 5033287691)) (node (lf 8929061901273685835922) (lf 11677630510) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526426882121) (lf 5460866824533992112136) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528306077785) (lf 107759119400996) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14161436819) (lf 1135014320561684532) (lf 14161436819) (lf 14161436819)) (node (lf 33539064487979) (lf 138555109113976) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135030266232520860) (lf 7453376393276635529224) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 115457138689183988937637950) (lf 107763548586026) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1286173) (lf 98965710602256) (lf 1286173) (lf 1286173)) (node (lf 57729259987013) (lf 9298167939321234718810) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 107761535320076) (lf 16577781959) (lf 16577781959)) (node (lf 3506479) (lf 108858631045180) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2483101701) (lf 3424633) (lf 9003074072938827055186) (lf 2483101701)) (node (lf 1400875) (lf 1135026961187029016) (lf 1400875) (lf 1400875)) (node (lf 51132995625029) (lf 1099000916571226162) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315699) (lf 990873288862040084) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537246859) (lf 1008913529384468508) (lf 10537246859) (lf 10537246859)) (node (lf 64325255864357) (lf 109963377180726) (lf 64325255864357) (lf 64325255864357)) (node (lf 136903762043081) (lf 81372987424776) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905708208312) (lf 115455700910116) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 99516339626117) (lf 1008913531397734458) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094074909) (lf 8265105214304626065460) (lf 4094074909) (lf 4094074909)) (node (lf 123709958095064) (lf 9002956938666584981512) (lf 123709958095064) (lf 123709958095064)) (node (lf 3195139) (lf 828760191998033970) (lf 3195139) (lf 3195139))) (node (node (lf 121506840682637) (lf 810727103401459728) (lf 121506840682637) (lf 121506840682637)) (node (lf 972888033719779464) (lf 1004384090159480844) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7315742795) (lf 8117513225325939146764) (lf 7315742795) (lf 7315742795)) (node (lf 3473723) (lf 129749620686908) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1543577607) (lf 3506559) (lf 1543577607) (lf 1543577607)) (node (lf 4093943821) (lf 6641611578635998052380) (lf 4093943821) (lf 4093943821)) (node (lf 102762974726248130400632900) (lf 129749620613180) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 112434676557187076642734132) (lf 990885382684229668) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 13892722831) (lf 13825761358) (lf 13892722831) (lf 13892722831)) (node (lf 134152768102548) (lf 13422461000) (lf 134152768102548) (lf 134152768102548)) (node (lf 138003542139035) (lf 765686707470549000) (lf 138003542139035) (lf 138003542139035)) (node (lf 9298289549712696230074) (lf 8707628905994274553894) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429905047) (lf 1080977173353726030) (lf 14429905047) (lf 14429905047)) (node (lf 1663171) (lf 8855446063959214129210) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 882782497342259212) (lf 1876131) (lf 1876131)) (node (lf 3178773) (lf 9003001997752602951730) (lf 3178773) (lf 3178773))) (node (node (lf 778255) (lf 9298239956233342550032) (lf 778255) (lf 778255)) (node (lf 129207314800843) (lf 1099000914021089292) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091627) (lf 1098959680723779604) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162451) (lf 9002956971651933814852) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13745036271621) (lf 1135014318145765392) (lf 13745036271621) (lf 13745036271621)) (node (lf 16174669969) (lf 8855337961075482624028) (lf 16174669969) (lf 16174669969)) (node (lf 118211661586583) (lf 1004421477716131914) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147495) (lf 101162049536036) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731940489) (lf 16913031292) (lf 9731940489) (lf 9731940489)) (node (lf 1107986675685277846) (lf 16107044948) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 68725987057749) (lf 9002839845076273135624) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067180253) (lf 134151559610406) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1269787) (lf 1080987068958376032) (lf 1269787) (lf 1269787)) (node (lf 118211393167559) (lf 1135020364117213262) (lf 118211393167559) (lf 118211393167559)) (node (lf 7852630117) (lf 7748398199865981878284) (lf 7852630117) (lf 7852630117)) (node (lf 3408159) (lf 129754720993336) (lf 3408159) (lf 3408159))) (node (node (lf 6509830173) (lf 14362001432) (lf 6509830173) (lf 6509830173)) (node (lf 129757137682572) (lf 516132) (lf 129757137682572) (lf 129757137682572)) (node (lf 16175194319) (lf 101165002326036) (lf 16175194319) (lf 16175194319)) (node (lf 3490139) (lf 972886378143219782) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 15838576744) (lf 1204359)) (node (lf 10847144912193109418018) (lf 1008916274136809496) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 102158438020455122562727954) (lf 1004413778987139114) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679251) (lf 120956211920916) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476770955) (lf 13087506460) (lf 11476770955) (lf 11476770955)) (node (lf 31339638579221) (lf 100067638165556) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526963769429) (lf 7231754255613330292744) (lf 66526963769429) (lf 66526963769429)) (node (lf 70926621024313) (lf 990900775847247908) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 46732801122323) (lf 107214598209590) (lf 46732801122323) (lf 46732801122323)) (node (lf 138001260109979) (lf 7600959377255090946100) (lf 138001260109979) (lf 138001260109979)) (node (lf 778327) (lf 891787499989942280) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 111062083518506) (lf 2023663) (lf 2023663))) (node (node (lf 51131384569869) (lf 113259361976336) (lf 51131384569869) (lf 51131384569869)) (node (lf 57729259986953) (lf 122606687084582) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642343) (lf 9002893890470824935436) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309875) (lf 852028) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 1062968266563846232) (lf 4630618117)) (node (lf 129205167022219) (lf 98966515908636) (lf 129205167022219) (lf 129205167022219)) (node (lf 46734814781461) (lf 1004413779926663224) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867123) (lf 765703198936973348) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10537246853) (lf 11678277678) (lf 10537246853) (lf 10537246853)) (node (lf 64325524299797) (lf 123157516910646) (lf 64325524299797) (lf 64325524299797)) (node (lf 136354476007638) (lf 8707529810309797806088) (lf 136354476007638) (lf 136354476007638)) (node (lf 8389615707) (lf 118754235842596) (lf 8389615707) (lf 8389615707))) (node (node (lf 98966046916740) (lf 109964249694280) (lf 98966046916740) (lf 98966046916740)) (node (lf 516155) (lf 8855419039062914973748) (lf 516155) (lf 516155)) (node (lf 843877) (lf 9003001974662858768392) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 972875381952970802) (lf 3350935) (lf 3350935))) (node (node (lf 990879889489084564) (lf 8855247882485865283600) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 58829979639883) (lf 1004403881369075724) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726091) (lf 9003001976861882023948) (lf 15906726091) (lf 15906726091)) (node (lf 3547567) (lf 9002902928456405270596) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 9663963152) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 810733700471226396) (lf 1433647) (lf 1433647)) (node (lf 48934106587207) (lf 14966882372) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104933028069) (lf 97860561813540) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892706439) (lf 1597524) (lf 13892706439) (lf 13892706439)) (node (lf 65424633258023) (lf 131954818023496) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675210) (lf 7969759126551875895304) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366109) (lf 8707691956389057855526) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 48929945346057) (lf 123158389325908) (lf 48929945346057) (lf 48929945346057)) (node (lf 11953868501719538221060) (lf 963880277192114248) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892515) (lf 972854491231846412) (lf 1892515) (lf 1892515)) (node (lf 3326229) (lf 1098979471933276216) (lf 3326229) (lf 3326229))) (node (node (lf 1319055) (lf 963856087935844376) (lf 1319055) (lf 1319055)) (node (lf 15906463941) (lf 122605479100436) (lf 15906463941) (lf 15906463941)) (node (lf 16175177957) (lf 765693304540315668) (lf 16175177957) (lf 16175177957)) (node (lf 3391829) (lf 9002983993249698086980) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9740205143286557491204) (lf 107214061027352) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 32439284441139) (lf 1008892084881096732) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191327264458147414166) (lf 14967079004) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130803) (lf 491556) (lf 16712130803) (lf 16712130803))) (node (node (lf 1204243) (lf 963877534318641198) (lf 1204243) (lf 1204243)) (node (lf 31339772813337) (lf 131955757547606) (lf 31339772813337) (lf 31339772813337)) (node (lf 12839366271999406669852) (lf 945830694041911304) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105000128732) (lf 801734196187250730) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 6107127827) (lf 1117024662070427760) (lf 6107127827) (lf 6107127827)) (node (lf 118210990497927) (lf 1008923970718318676) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564517) (lf 801717703512834060) (lf 7852564517) (lf 7852564517)) (node (lf 3522847) (lf 972878681561825336) (lf 3522847) (lf 3522847))) (node (node (lf 10805813393) (lf 16643981336) (lf 10805813393) (lf 10805813393)) (node (lf 61028197556295) (lf 122610042732580) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911055) (lf 9932603412) (lf 16040911055) (lf 16040911055)) (node (lf 3375457) (lf 118760812511306) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 120960372670546) (lf 286725)) (node (lf 1843361) (lf 98961684070424) (lf 1843361) (lf 1843361)) (node (lf 131405532684431) (lf 1004403883113906214) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946281) (lf 7748515297854340235284) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 900799099506311300) (lf 109964249595928) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102816485367955) (lf 9298140883638609985564) (lf 102816485367955) (lf 102816485367955)) (node (lf 53332287348821) (lf 16376389748) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880247) (lf 129749620326436) (lf 16577880247) (lf 16577880247))) (node (node (lf 10403094675) (lf 878301994975412276) (lf 10403094675) (lf 10403094675)) (node (lf 11511308765289750364184) (lf 136354072559706) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 16980353243) (lf 1098953083654209544) (lf 16980353243) (lf 16980353243)) (node (lf 1056879) (lf 891806189405831210) (lf 1056879) (lf 1056879))) (node (node (lf 14698127515) (lf 810727101253746704) (lf 14698127515) (lf 14698127515)) (node (lf 8486466157489772093634) (lf 1117012562409111636) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 134156258156740) (lf 891789696731414540) (lf 134156258156740) (lf 134156258156740)) (node (lf 3326245) (lf 945863679390810172) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597579) (lf 3482023) (lf 8707836095766389784658) (lf 1597579)) (node (lf 127005338427527) (lf 119852807913496) (lf 127005338427527) (lf 127005338427527)) (node (lf 1089988771729391762) (lf 1004411580500721714) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577896691) (lf 8117513229723985657876) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624500363) (lf 900809546141335580) (lf 13624500363) (lf 13624500363)) (node (lf 29140480991253) (lf 117659824472116) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769417) (lf 630578721601978376) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775554777) (lf 14496235556) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 83417800140907063963435012) (lf 1135007172595253302) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 137451504222362) (lf 9298059832039456702516) (lf 137451504222362) (lf 137451504222362)) (node (lf 1827023) (lf 118756383326216) (lf 1827023) (lf 1827023)) (node (lf 8658067569) (lf 7969939289228668715050) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127663780156267462668) (lf 131951059927056) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 119310502125765) (lf 1004393985495842824) (lf 119310502125765) (lf 119310502125765)) (node (lf 13282196226605860044900) (lf 111060070252556) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3424567) (lf 1062964968028782652) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (node (lf 8633913991695749628042) (lf 10469670940) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327403610181) (lf 122608834625596) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528306045013) (lf 972868784883023908) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5301739535) (lf 13087703092) (lf 5301739535) (lf 5301739535)) (node (lf 134702591025331) (lf 12482936890) (lf 134702591025331) (lf 134702591025331)) (node (lf 51133398278219) (lf 891787497707962376) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 1098999263142838308) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838675991) (lf 1080973872671359048) (lf 5838675991) (lf 5838675991)) (node (lf 1597507) (lf 8855401025763917086774) (lf 1597507) (lf 1597507)) (node (lf 843811) (lf 81373255860236) (lf 843811) (lf 843811)) (node (lf 3293453) (lf 118759201898546) (lf 3293453) (lf 3293453))) (node (node (lf 270359) (lf 900799095949033488) (lf 270359) (lf 270359)) (node (lf 12175328513094792527882) (lf 9395757068) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250155) (lf 81367887282196) (lf 16846250155) (lf 16846250155)) (node (lf 3342661) (lf 13154189380) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208351879) (lf 837759150552727568) (lf 11208351879) (lf 11208351879)) (node (lf 16040452267) (lf 9297969746852769595420) (lf 16040452267) (lf 16040452267)) (node (lf 119311441748167) (lf 1004413780866187334) (lf 119311441748167) (lf 119311441748167)) (node (lf 9298276040563618513076) (lf 990889780730806308) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10035172900632860393480) (lf 15033720928) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135802102669491) (lf 123159127523406) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810525) (lf 7969795155348894924808) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 107763280150566) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 48932092846089) (lf 1008923977362178134) (lf 48932092846089) (lf 48932092846089)) (node (lf 13490495621) (lf 8043744296414825070664) (lf 13490495621) (lf 13490495621)) (node (lf 1990819) (lf 747674507984289804) (lf 1990819) (lf 1990819)) (node (lf 3375389) (lf 9002893914660080746552) (lf 3375389) (lf 3375389))) (node (node (lf 1237135) (lf 11677319192) (lf 1237135) (lf 1237135)) (node (lf 15906611397) (lf 122606686879780) (lf 15906611397) (lf 15906611397)) (node (lf 7584211051) (lf 7231925398996240449556) (lf 7584211051) (lf 7584211051)) (node (lf 3424599) (lf 115462009143366) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260771) (lf 120960775323736) (lf 77978150488493595035746308)) (node (lf 417827) (lf 1080962874132037656) (lf 417827) (lf 417827)) (node (lf 1071978770998018190) (lf 1004413778718703654) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1657395039200723052) (lf 8707745989688981749780) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1138699) (lf 117660831105048) (lf 1138699) (lf 1138699)) (node (lf 8929061901273753084066) (lf 98967723868206) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53332287348809) (lf 1004423677678944344) (lf 53332287348809) (lf 53332287348809)) (node (lf 9150697582724241866934) (lf 945863679390810148) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161207443) (lf 981891933230809140) (lf 14161207443) (lf 14161207443)) (node (lf 16711622837) (lf 138553498501216) (lf 16711622837) (lf 16711622837)) (node (lf 15101304989) (lf 7969876220142187741192) (lf 15101304989) (lf 15101304989)) (node (lf 1007727) (lf 93465468174378) (lf 1007727) (lf 1007727))) (node (node (lf 14698111115) (lf 6641530507245635469328) (lf 14698111115) (lf 14698111115)) (node (lf 8486466157489704943750) (lf 9298140915524447191126) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6912794663) (lf 1062926485121630220) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 1062957271447273532) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 3309941) (lf 9003002015344788996178) (lf 1089541)) (node (lf 1035923583015338118) (lf 1008923970718318616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933972369477) (lf 1004421476105519154) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880275) (lf 8117540251321749930004) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887580933094851559428) (lf 963877533110681628) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 33538930286613) (lf 136351522422836) (lf 33538930286613) (lf 33538930286613)) (node (lf 103972048106303450790821912) (lf 666607515668217864) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 136905708437720) (lf 16375513124) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 83418980840616371454885892) (lf 107214866645050) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4094124061) (lf 1008905279020630068) (lf 4094124061) (lf 4094124061)) (node (lf 106390194929471084095537184) (lf 134149546344456) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8657969249) (lf 8707854088174666743850) (lf 8657969249) (lf 8657969249))) (node (node (lf 121506572230797) (lf 6862999522521609830416) (lf 121506572230797) (lf 121506572230797)) (node (lf 118760746303684) (lf 1004411577682149384) (lf 118760746303684) (lf 118760746303684)) (node (lf 13282196226605860028488) (lf 9396092940) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3277113) (lf 1098997064119550012) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 4093992973) (lf 131951865233436) (lf 4093992973) (lf 4093992973)) (node (lf 51132995510293) (lf 122609640030268) (lf 51132995510293) (lf 51132995510293)) (node (lf 112434676557187077582258228) (lf 11408850980) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 9731956875) (lf 13087752250) (lf 9731956875) (lf 9731956875)) (node (lf 134152768102578) (lf 136351925076026) (lf 134152768102578) (lf 134152768102578)) (node (lf 104576584825608357357895706) (lf 74773770305544) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250203) (lf 6789167522324991524902) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642899) (lf 963883583041880142) (lf 14429642899) (lf 14429642899)) (node (lf 680003) (lf 8265105217603160948794) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 9002677717688710758412) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 9002956961756329164850) (lf 3457297) (lf 3457297))) (node (node (lf 221199) (lf 1008885487811330064) (lf 221199) (lf 221199)) (node (lf 13893197963) (lf 1004421473555382284) (lf 13893197963) (lf 13893197963)) (node (lf 7584194667) (lf 972858889278357524) (lf 7584194667) (lf 7584194667)) (node (lf 3162443) (lf 8117513256112264724548) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13356032135) (lf 981891930814890000) (lf 13356032135) (lf 13356032135)) (node (lf 1071952929991475342) (lf 900805693018800156) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311441649815) (lf 1004423676470984774) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135043461982748852) (lf 882806686598234148) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1224996691971768328) (lf 16644333688) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 135801968418983) (lf 14362001492) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605909) (lf 101164197019656) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792886373586534460) (lf 108862791794726) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 84628054252196339615170568) (lf 1008926176385433690) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 56630687948871) (lf 9150593976835685220424) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852597349) (lf 8707610877302113878028) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 118759604551736) (lf 3490077) (lf 3490077))) (node (node (lf 1318945) (lf 13422362648) (lf 1318945) (lf 1318945)) (node (lf 129757137682628) (lf 122608700391460) (lf 129757137682628) (lf 129757137682628)) (node (lf 7449731119) (lf 9002812830075578630164) (lf 7449731119) (lf 7449731119)) (node (lf 3277145) (lf 129755660517446) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 14764802140) (lf 1335429)) (node (lf 6778429477) (lf 927851479636181016) (lf 6778429477) (lf 6778429477)) (node (lf 63227757764691) (lf 1004423674323501094) (lf 63227757764691) (lf 63227757764691)) (node (lf 16175186156) (lf 7969903248337021779988) (lf 16175186156) (lf 16175186156))) (node (node (lf 5033385995) (lf 136352529055768) (lf 5033385995) (lf 5033385995)) (node (lf 1482805) (lf 131953073193006) (lf 1482805) (lf 1482805)) (node (lf 48934106505241) (lf 630578717038575624) (lf 48934106505241) (lf 48934106505241)) (node (lf 66528306077753) (lf 1062957271447273508) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7748434236364146507923) (lf 837769597188259894) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550600218) (lf 7379508373079091216430) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826911) (lf 108860778528776) (lf 1826911) (lf 1826911)) (node (lf 2056439) (lf 108863060230186) (lf 2056439) (lf 2056439))) (node (node (lf 33537050976269) (lf 100065222246416) (lf 33537050976269) (lf 33537050976269)) (node (lf 40136939708425) (lf 9298276025712291807322) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 7748515293456293724172) (lf 16577781927) (lf 16577781927)) (node (lf 3162419) (lf 14093533244) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 990910672257384536) (lf 4630585349)) (node (lf 3959808043) (lf 1117015860944044056) (lf 3959808043) (lf 3959808043)) (node (lf 64327672045651) (lf 122607895019576) (lf 64327672045651) (lf 64327672045651)) (node (lf 16309182643) (lf 8707854076080038838292) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321394720901) (lf 1080953531236483100) (lf 86321394720901) (lf 86321394720901)) (node (lf 64325255864341) (lf 113261912113206) (lf 64325255864341) (lf 64325255864341)) (node (lf 136904298930377) (lf 7748299118475156291592) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905573990584) (lf 1062964968028782628) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 810733704834072708) (lf 1135009371618508858) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8389107765) (lf 8855401024664405458996) (lf 8389107765) (lf 8389107765)) (node (lf 1013431976714764448) (lf 8117540244724680163336) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3219847) (lf 101167015591986) (lf 3219847) (lf 3219847))) (node (node (lf 121506572181645) (lf 7896017190651223769104) (lf 121506572181645) (lf 121506572181645)) (node (lf 118760746303624) (lf 122604942032908) (lf 118760746303624) (lf 118760746303624)) (node (lf 7181262891) (lf 9002956940865608237068) (lf 7181262891) (lf 7181262891)) (node (lf 3506491) (lf 1099008059235991612) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2617319431) (lf 107212047581200) (lf 2617319431) (lf 2617319431)) (node (lf 7315365925) (lf 6715425576528734748700) (lf 7315365925) (lf 7315365925)) (node (lf 102762974726248130400632852) (lf 134155384815676) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104933028083) (lf 1062942977795899428) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11745222795) (lf 13826023502) (lf 11745222795) (lf 11745222795)) (node (lf 1499191) (lf 117661166649416) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 7231889363602151653384) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072701) (lf 828753594928267302) (lf 2072701) (lf 2072701))) (node (node (lf 963870385950048390) (lf 1135020368882270286) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1728707) (lf 9298239979323086733370) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 891789696731217932) (lf 1925351) (lf 1925351)) (node (lf 3195157) (lf 882806686598266936) (lf 3195157) (lf 3195157))) (node (node (lf 86441664369572614215221262) (lf 10469212184) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129206509461643) (lf 122605478903828) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175177963) (lf 7231871355800711905300) (lf 16175177963) (lf 16175177963)) (node (lf 3227987) (lf 8117540277710028996676) (lf 3227987) (lf 3227987)))) (node (node (node (lf 40133852274697) (lf 107212852920344) (lf 40133852274697) (lf 40133852274697)) (node (lf 1974417) (lf 9150485866255372320796) (lf 1974417) (lf 1974417)) (node (lf 135804116164759) (lf 1099000918181838922) (lf 135804116164759) (lf 135804116164759)) (node (lf 8121147479) (lf 1098979471933243428) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715085) (lf 878301994572759086) (lf 10805715085) (lf 10805715085)) (node (lf 1107986675685179542) (lf 16643981396) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 53332555767837) (lf 882780298319200264) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664527069) (lf 9002956955159259398182) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1946378251) (lf 1117015863829921888) (lf 1946378251) (lf 1946378251)) (node (lf 127007486189767) (lf 8855419053356566134862) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315693637) (lf 7969759128750899150860) (lf 7315693637) (lf 7315693637)) (node (lf 3440927) (lf 134152767569976) (lf 3440927) (lf 3440927))) (node (node (lf 2214797329) (lf 14630469656) (lf 2214797329) (lf 2214797329)) (node (lf 1062970471896088716) (lf 778276) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175194287) (lf 7748461254658811691028) (lf 16175194287) (lf 16175194287)) (node (lf 3244381) (lf 8707836089169320017990) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 16375513192) (lf 1335431)) (node (lf 10847144907794593103878) (lf 1117002666804314136) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 133605361377491) (lf 11409285162) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679219) (lf 9932963860) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624254603) (lf 878297595318222876) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864371) (lf 102266661453876) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332287332377) (lf 7305541231908302716936) (lf 53332287332377) (lf 53332287332377)) (node (lf 66527500640313) (lf 108858631045156) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 29139004497941) (lf 963877534855512118) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001260044443) (lf 900818887158333492) (lf 138001260044443) (lf 138001260044443)) (node (lf 778319) (lf 9002902895471056437256) (lf 778319) (lf 778319)) (node (lf 2023647) (lf 118758665027626) (lf 2023647) (lf 2023647))) (node (node (lf 85835946946058649289785356) (lf 9664364560) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 57730333745221) (lf 122608834625599) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500755017) (lf 108861046964236) (lf 66527500755017) (lf 66527500755017)) (node (lf 3326259) (lf 15838576700) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 9003074076237361938520) (lf 2483200005)) (node (lf 837765199679471754) (lf 100066027552796) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 64327135158293) (lf 14966784056) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306159701) (lf 801731996492808228) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 702640716170477700) (lf 13087653934) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64324987297813) (lf 131953610063926) (lf 64324987297813) (lf 64324987297813)) (node (lf 136354006221000) (lf 765686706262540296) (lf 136354006221000) (lf 136354006221000)) (node (lf 8389615675) (lf 1062968266563715108) (lf 8389615675) (lf 8389615675))) (node (node (lf 810733704834072708) (lf 963880284506996808) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516151) (lf 9298140896832749518900) (lf 516151) (lf 516151)) (node (lf 942181) (lf 1098953083654569992) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 990889780730888242) (lf 3178761) (lf 3178761))) (node (node (lf 990879889489084556) (lf 9297969740255699828752) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 50033081278475) (lf 122604942229516) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906726059) (lf 1062926485121990668) (lf 15906726059) (lf 15906726059)) (node (lf 3178821) (lf 111063828348996) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9597689991) (lf 10939924496) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594852366) (lf 7896017197248293535772) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 65426781003847) (lf 1004418178778546244) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104933028021) (lf 891810587452260388) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13892968591) (lf 14362894422) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730989123407855638) (lf 136352864600136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191345281055680184474) (lf 8707628889501600137224) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366077) (lf 882796790993616934) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 18143619751945) (lf 131954482479188) (lf 18143619751945) (lf 18143619751945)) (node (lf 11953940559313576148996) (lf 1008916274136907848) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990891) (lf 76972793561100) (lf 1990891) (lf 1990891)) (node (lf 3375385) (lf 107764488110136) (lf 3375385) (lf 3375385))) (node (node (lf 1826977) (lf 981870486713761816) (lf 1826977) (lf 1826977)) (node (lf 13624713357) (lf 1004410478975811604) (lf 13624713357) (lf 13624713357)) (node (lf 16980517101) (lf 93468420816916) (lf 16980517101) (lf 16980517101)) (node (lf 3424597) (lf 990899677141106756) (lf 3424597) (lf 3424597)))) (node (node (node (lf 110510650499207) (lf 107214463729688) (lf 110510650499207) (lf 110510650499207)) (node (lf 92487031301390908245950482) (lf 1080949679992766492) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798002144061571222) (lf 1826920) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130791) (lf 115454224334884) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422724115) (lf 981891932828155950) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136309) (lf 136353804124246) (lf 66524279136309) (lf 66524279136309)) (node (lf 12839492372788973043740) (lf 972852292208787464) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139105000063196) (lf 7231952432688632627242) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 6107389979) (lf 1135039060579942512) (lf 6107389979) (lf 6107389979)) (node (lf 127007083520135) (lf 1117010363385823316) (lf 127007083520135) (lf 127007083520135)) (node (lf 6778560549) (lf 97865930522636) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 1062950674377801784) (lf 3178789) (lf 3178789))) (node (node (lf 1319069) (lf 16912449560) (lf 1319069) (lf 1319069)) (node (lf 43435743043599) (lf 122610311200804) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911023) (lf 945837291111677972) (lf 16040911023) (lf 16040911023)) (node (lf 3408225) (lf 129755928952906) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 90119) (lf 3539297) (lf 14093713490) (lf 90119)) (node (lf 303139) (lf 963869282075574296) (lf 303139) (lf 303139)) (node (lf 1071978770998051014) (lf 122606687060006) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 70926084186217) (lf 7969876226739257507860) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 109960357789828) (lf 113262784528408) (lf 109960357789828) (lf 109960357789828)) (node (lf 133603213615283) (lf 9298167905236374257692) (lf 133603213615283) (lf 133603213615283)) (node (lf 48934106603593) (lf 1004421478253002834) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577781975) (lf 134148203708452) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013707411) (lf 837768497676632116) (lf 12013707411) (lf 12013707411)) (node (lf 1405189058262892568) (lf 138553095848026) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 14832853149) (lf 7305793433487435923464) (lf 14832853149) (lf 14832853149)) (node (lf 1056863) (lf 11408998442) (lf 1056863) (lf 1056863))) (node (node (lf 12550627475) (lf 900799095143333904) (lf 12550627475) (lf 12550627475)) (node (lf 7896134315035445444742) (lf 1135026961187029076) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892455) (lf 9395732492) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 972885277557686332) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335443) (lf 3506545) (lf 9002984000946279481426) (lf 1335443)) (node (lf 127005875298439) (lf 123151745450008) (lf 127005875298439) (lf 127005875298439)) (node (lf 1089990970752647314) (lf 1004413779524010034) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846332147) (lf 945837292588253204) (lf 16846332147) (lf 16846332147))) (node (node (lf 7453250302387237781643) (lf 900827138327379996) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987412517) (lf 119858847760436) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332287234073) (lf 8707493781512778776584) (lf 53332287234073) (lf 53332287234073)) (node (lf 136905775554745) (lf 14764703780) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 83418980732527781374738436) (lf 1135014320695902262) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1126002723126591642) (lf 9298086853637220974644) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843297) (lf 120955406614536) (lf 1843297) (lf 1843297)) (node (lf 8658067553) (lf 8707809052178392956970) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127663781805736230924) (lf 136349106503696) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 110514274869385) (lf 1004400582565707784) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960349040712) (lf 115458116829196) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3506487) (lf 1098993765584617532) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221568645) (lf 3506557) (lf 13221568645) (lf 13221568645)) (node (lf 4093992997) (lf 117658213859356) (lf 4093992997) (lf 4093992997)) (node (lf 48933972254741) (lf 122609103093820) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528305913909) (lf 1062940778772611108) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5301723147) (lf 12215148598) (lf 5301723147) (lf 5301723147)) (node (lf 134702322573461) (lf 119859250413626) (lf 134702322573461) (lf 134702322573461)) (node (lf 67626072694859) (lf 9127100424) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980598971) (lf 129749620686884) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838659603) (lf 1117002669690388552) (lf 5838659603) (lf 5838659603)) (node (lf 565315) (lf 981886979388637242) (lf 565315) (lf 565315)) (node (lf 942187) (lf 7748299120674179547148) (lf 942187) (lf 942187)) (node (lf 3375377) (lf 129754318340146) (lf 3375377) (lf 3375377))) (node (node (lf 270351) (lf 9150485859658302554128) (lf 270351) (lf 270351)) (node (lf 12175328519691862294538) (lf 9396019212) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15772246187) (lf 882786895388770324) (lf 15772246187) (lf 15772246187)) (node (lf 3162439) (lf 129755526299716) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355835527) (lf 927848735286345744) (lf 13355835527) (lf 13355835527)) (node (lf 11745419407) (lf 819740899725983772) (lf 11745419407) (lf 11745419407)) (node (lf 135804250415315) (lf 14966898758) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135043461982863540) (lf 97863514603556) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1224988445433233416) (lf 15033983072) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101717107859607) (lf 131955220676686) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555817045) (lf 828737102253850632) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658288700) (lf 7748515307749944885286) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84626873552489231146975240) (lf 1080981571400237142) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1026930679425286276) (lf 8265105225299742343240) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8929278100447367282850) (lf 7305658327697637818380) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 108863999754296) (lf 3391773) (lf 3391773))) (node (node (lf 1826967) (lf 12080021528) (lf 1826967) (lf 1826967)) (node (lf 14832672909) (lf 122607492284452) (lf 14832672909) (lf 14832672909)) (node (lf 7584211047) (lf 97866467393556) (lf 7584211047) (lf 7584211047)) (node (lf 3473751) (lf 118760544075846) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1106053) (lf 3309923) (lf 14496366680) (lf 1106053)) (node (lf 1368227) (lf 1135006070465789976) (lf 1368227) (lf 1368227)) (node (lf 8781650092016033906830) (lf 14966636582) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657395039200723048) (lf 9002893894868871446548) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 2885787659) (lf 123156241842200) (lf 2885787659) (lf 2885787659)) (node (lf 8929043885775664726162) (lf 109962840309806) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526963769431) (lf 1062972122102333528) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 972885277557686308) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 1008913530995081268) (lf 12013756563) (lf 12013756563)) (node (lf 136351858475188) (lf 136355548954736) (lf 136351858475188) (lf 136351858475188)) (node (lf 139103322218653) (lf 8117450172732132589576) (lf 139103322218653) (lf 139103322218653)) (node (lf 974959) (lf 1062942977796046890) (lf 974959) (lf 974959))) (node (node (lf 14698373275) (lf 702640712344371216) (lf 14698373275) (lf 14698373275)) (node (lf 1646665) (lf 9150593984532266614870) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 1098955282677465100) (lf 16040911047) (lf 16040911047)) (node (lf 3359023) (lf 1098986069003108412) (lf 3359023) (lf 3359023)))) (node (node (node (lf 872488965) (lf 3252619) (lf 1062964968028962898) (lf 872488965)) (node (lf 1035927981061849222) (lf 1117010363385823256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 64327403610195) (lf 1004423675128807474) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880243) (lf 8707836061681529323540) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321394720907) (lf 981891931620196380) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325524332597) (lf 138550545711156) (lf 64325524332597) (lf 64325524332597)) (node (lf 123709622509769) (lf 7231790284410349322248) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905708437688) (lf 972892974139195428) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 83418980840616371656237060) (lf 963877535123947578) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8389107771) (lf 1080962874132299828) (lf 8389107771) (lf 8389107771)) (node (lf 12987084341976450695200) (lf 7969939270536971042824) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3162371) (lf 9003001993354556440618) (lf 3162371) (lf 3162371))) (node (node (lf 88521223348365) (lf 7379508356586416799760) (lf 88521223348365) (lf 88521223348365)) (node (lf 972888033719779464) (lf 14966390792) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1925227) (lf 129751768203276) (lf 1925227) (lf 1925227)) (node (lf 3326265) (lf 1062970465587003452) (lf 3326265) (lf 3326265)))) (node (node (node (lf 882786900221427845) (lf 3441023) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 7315365931) (lf 136349911810076) (lf 7315365931) (lf 7315365931)) (node (lf 64327672045589) (lf 122610042732604) (lf 64327672045589) (lf 64327672045589)) (node (lf 112434528969722038816768052) (lf 945849385739436068) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9731956871) (lf 13423108168) (lf 9731956871) (lf 9731956871)) (node (lf 1098979476296319124) (lf 138550948364346) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 121510733439179) (lf 1062924286098178056) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250171) (lf 765703200144965670) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159239) (lf 981897981551394894) (lf 12282159239) (lf 12282159239)) (node (lf 1614019) (lf 8265123232001670463546) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 747674506507878412) (lf 1990885) (lf 1990885)) (node (lf 3490065) (lf 972875383026942002) (lf 3490065) (lf 3490065))) (node (node (lf 188431) (lf 1134986279256752144) (lf 188431) (lf 188431)) (node (lf 15772377291) (lf 1004423672578670604) (lf 15772377291) (lf 15772377291)) (node (lf 8389501035) (lf 990873288056274964) (lf 8389501035) (lf 8389501035)) (node (lf 3244363) (lf 945863680867319876) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7305658333200028598407) (lf 1008913528579162128) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433745) (lf 7896107269240841109532) (lf 1433745) (lf 1433745)) (node (lf 135804250415255) (lf 1099000917913403462) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 12348489764) (lf 2023543) (lf 2023543))) (node (node (lf 9731956877) (lf 16644595832) (lf 9731956877) (lf 9731956877)) (node (lf 828762948696850582) (lf 14630469716) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 51133398294557) (lf 7969822176946659196936) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245805) (lf 118758396592166) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 84628054252200188107210760) (lf 1080983770423492698) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 98531217785703672605851654) (lf 9298276015816687157320) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258181) (lf 7231889365801174908940) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 120958627840056) (lf 3522845) (lf 3522845))) (node (node (lf 2214830105) (lf 13825064984) (lf 2214830105) (lf 2214830105)) (node (lf 120959836651660) (lf 122608834625572) (lf 120959836651660) (lf 120959836651660)) (node (lf 16175194347) (lf 828743699323617300) (lf 16175194347) (lf 16175194347)) (node (lf 3359067) (lf 134153707094086) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597573) (lf 3260777) (lf 129757136912476) (lf 1597573)) (node (lf 10773348927598900822020) (lf 109956800512024) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 102157552558725185994768402) (lf 1099000915765919782) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1990771) (lf 115458653700116) (lf 1990771) (lf 1990771))) (node (node (lf 9597722763) (lf 138551552344088) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286643) (lf 136351119769646) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526426882073) (lf 6272523563778688778248) (lf 66526426882073) (lf 66526426882073)) (node (lf 66528305946681) (lf 1098986069003108388) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1220629) (lf 878304194132918326) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 9297969756748374245422) (lf 102816351084699) (lf 102816351084699)) (node (lf 794719) (lf 7969885227341442498568) (lf 794719) (lf 794719)) (node (lf 2056431) (lf 8117459198623085019178) (lf 2056431) (lf 2056431))) (node (node (lf 51129237020685) (lf 102264245534736) (lf 51129237020685) (lf 51129237020685)) (node (lf 57730333745223) (lf 9298240000213807661152) (lf 57730333745223) (lf 57730333745223)) (node (lf 15503777959) (lf 7969876222341210996748) (lf 15503777959) (lf 15503777959)) (node (lf 3195187) (lf 14496235580) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1409392645) (lf 3473785) (lf 8707854113463434182744) (lf 1409392645)) (node (lf 102816082649227) (lf 1135030259721961496) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995624981) (lf 1004410481391730744) (lf 51132995624981) (lf 51132995624981)) (node (lf 9224480056519836713138) (lf 9003001981259928535060) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731940485) (lf 1080971123422527516) (lf 9731940485) (lf 9731940485)) (node (lf 33538661720085) (lf 12214501430) (lf 33538661720085) (lf 33538661720085)) (node (lf 1117015867454570696) (lf 7969660047360073564168) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2056315) (lf 1098993765584617508) (lf 2056315) (lf 2056315))) (node (node (lf 85771907383428) (lf 1135014320964337722) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723570810909) (lf 9298122882434240004148) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709958095008) (lf 972852293282758664) (lf 123709958095008) (lf 123709958095008)) (node (lf 3285391) (lf 9002839868166017318962) (lf 3285391) (lf 3285391))) (node (node (lf 720662262378037388) (lf 8043591143241168617488) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 118760746287240) (lf 1004393985764278284) (lf 118760746287240) (lf 118760746287240)) (node (lf 16040960235) (lf 8117540246923703418892) (lf 16040960235) (lf 16040960235)) (node (lf 3522875) (lf 108864805060676) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4764803079) (lf 734172510832263184) (lf 4764803079) (lf 4764803079)) (node (lf 7315169293) (lf 7379508363183486566428) (lf 7315169293) (lf 7315169293)) (node (lf 102762974726248130400518164) (lf 1004411581708681284) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905641320629) (lf 1098971775351734308) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13892706443) (lf 688163) (lf 13892706443) (lf 13892706443)) (node (lf 31339772796967) (lf 119860189937736) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407855771) (lf 7453250292487068925960) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732084845) (lf 101166210285606) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13745439023113) (lf 117660831105108) (lf 13745439023113) (lf 13745439023113)) (node (lf 1613893) (lf 927851480038883400) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 9395535884) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 12348522552) (lf 3277077) (lf 3277077))) (node (node (lf 1319067) (lf 783712100156669976) (lf 1319067) (lf 1319067)) (node (lf 8634058124478159274122) (lf 1004393986301149204) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980484331) (lf 7748380189865518874644) (lf 16980484331) (lf 16980484331)) (node (lf 3277139) (lf 972885278631592004) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9739988966106397196292) (lf 1335320) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16107552912) (lf 927827290783072284) (lf 16107552912) (lf 16107552912)) (node (lf 135804116066455) (lf 14966997074) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147447) (lf 107756703416356) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715081) (lf 927848737299611694) (lf 10805715081) (lf 10805715081)) (node (lf 1107986125593821334) (lf 16912449620) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725987057693) (lf 891787497708158984) (lf 68725987057693) (lf 68725987057693)) (node (lf 1139548161054703836) (lf 8117540261217354580006) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3959660571) (lf 1117015865977405536) (lf 3959660571) (lf 3959660571)) (node (lf 113812943986823) (lf 9298140911126400680014) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315693605) (lf 8707628891700623392780) (lf 7315693605) (lf 7315693605)) (node (lf 3473695) (lf 8707809059874974351416) (lf 3473695) (lf 3473695))) (node (node (lf 6509830169) (lf 15033171992) (lf 6509830169) (lf 6509830169)) (node (lf 129757137633420) (lf 1826852) (lf 129757137633420) (lf 129757137633420)) (node (lf 16040943823) (lf 9002839851673342902292) (lf 16040943823) (lf 16040943823)) (node (lf 3293533) (lf 1098987168515031110) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1597575) (lf 3375473) (lf 134156257230956) (lf 1597575)) (node (lf 10847144912192639614982) (lf 1135017065582231576) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 133605092909203) (lf 1004403883919212594) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986896979) (lf 129752305074196) (lf 7986896979) (lf 7986896979))) (node (node (lf 11476787339) (lf 878300893853155356) (lf 11476787339) (lf 11476787339)) (node (lf 33538661834789) (lf 109963242962996) (lf 33538661834789) (lf 33538661834789)) (node (lf 66526426865737) (lf 76974940848136) (lf 66526426865737) (lf 66526426865737)) (node (lf 113643749955258445950943320) (lf 13556596772) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 46731190542357) (lf 981891933365026870) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816283967642) (lf 8043681235024925491252) (lf 102816283967642) (lf 102816283967642)) (node (lf 1843423) (lf 7748542312855034740744) (lf 1843423) (lf 1843423)) (node (lf 1958111) (lf 120957688315946) (lf 1958111) (lf 1958111))) (node (node (lf 85837127537679366701088780) (lf 117657408552976) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 48933166948361) (lf 1004379691844468744) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642341) (lf 7969885229540465754124) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424565) (lf 16375513148) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630683653) (lf 3375485) (lf 1098999263142936668) (lf 4630683653)) (node (lf 1053944579064422562) (lf 102265050841116) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51133264076869) (lf 1004418177973239864) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727329415253) (lf 91263491948580) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1171471) (lf 12080021539) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 136351656640566) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1117015867454570696) (lf 828737101985251336) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8255135803) (lf 1098997064119549988) (lf 8255135803) (lf 8255135803))) (node (node (lf 98966516703364) (lf 981894683016511560) (lf 98966516703364) (lf 98966516703364)) (node (lf 516143) (lf 8855446060660679245876) (lf 516143) (lf 516143)) (node (lf 876647) (lf 666609713080860684) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 1062947375842558002) (lf 3211529) (lf 3211529))) (node (node (lf 990878240020267148) (lf 7600896307069098344464) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 58829174300683) (lf 1004410478438940684) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040943819) (lf 9003074034455920082956) (lf 16040943819) (lf 16040943819)) (node (lf 3195205) (lf 115461874925636) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10134560903) (lf 13087408144) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567594819598) (lf 8043591149838238384156) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 103367511432038939215151174) (lf 1004421477313478724) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905641205941) (lf 11945787428) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7600842263877932630150) (lf 14631067738) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407757334) (lf 138551887888456) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675162) (lf 7453286321284087955464) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329235005) (lf 11140562982) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 31337759285257) (lf 136352529055828) (lf 31337759285257) (lf 31337759285257)) (node (lf 97926681115941660810297348) (lf 1080973869248577608) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 1062926485121433612) (lf 1925315) (lf 1925315)) (node (lf 3424537) (lf 7748515317645549535288) (lf 3424537) (lf 3424537))) (node (node (lf 1269911) (lf 1008892084880637976) (lf 1269911) (lf 1269911)) (node (lf 15906611403) (lf 1004411578487455764) (lf 15906611403) (lf 15906611403)) (node (lf 16980484325) (lf 8707628896098669903892) (lf 16980484325) (lf 16980484325)) (node (lf 3490133) (lf 9003002007648207601732) (lf 3490133) (lf 3490133)))) (node (node (node (lf 110510650499205) (lf 107214597963800) (lf 110510650499205) (lf 110510650499205)) (node (lf 92487031319405306755432466) (lf 1134992876326518812) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798002144061472918) (lf 15838576703) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130775) (lf 118753161871396) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570207763) (lf 1008913530592428078) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136281) (lf 138552827412566) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101305051) (lf 990866690986704904) (lf 15101305051) (lf 15101305051)) (node (lf 139104597410012) (lf 101166478721066) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 10537361555) (lf 1135043458626453624) (lf 10537361555) (lf 10537361555)) (node (lf 127008023109831) (lf 1135024762163740756) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443613413) (lf 7231952416195958210572) (lf 16443613413) (lf 16443613413)) (node (lf 3195173) (lf 9003074058645175894072) (lf 3195173) (lf 3195173))) (node (node (lf 15100813469) (lf 810743593928343576) (lf 15100813469) (lf 15100813469)) (node (lf 12322920488879339945998) (lf 129757338239012) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040714415) (lf 972858889278554132) (lf 16040714415) (lf 16040714415)) (node (lf 3440993) (lf 134153975529546) (lf 3440993) (lf 3440993)))))))
set_option maxRecDepth 524288 in
private def p32313 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8ba115c20f045508c6107823084870844121428b84260a2a147c213051d10a61aa842888470d542114229841e08a21c5c35107151206291848088ff148c23f447d8a4611f2149c21305250a36109828c8523084c1484245842209121c6c35107190e261a88388870b0d441c2438786a20e1a213c355084d11e6291847888f7148c23d44e38a42138a26fc52109bd137629084dc89c3148427045358a3e14d2299c51f0a6514de28f8536a2670d4489950fb86aa43ea873c21121cd41ee291907aa13b084c84e514182d644fe3ff875f906a1d7a116c59704591dce3b981d4a27b00fc1af513b8f4e1fa640287e88f4b20d43d24dd9830606da416c64f06be1f0c4164dd59baa376289cc263013e090289bc5d30bb2159a89ac06100da0eca899c06d0b2e0e32898c2130d8e1b0414940d581b20354015435f868e0d7a897c559003e429a896ccff0c293b9e773842f089211147024ee79dce10f421c8e069dcf388c2288fca9baf1b1428486fa884b0d542124dd59baa375c2288ee69bab10f421c8dd4a25710f47e6512988a210f47e751278e56146c89184130fde1fc442688430ff61f8c89390ce8ecb05dc28d912308261fbc3f8884d10861d943f181a1224f07142305125900e06843b7c7bb0edd448e0be86bf0826132a890c6c70641447e11c8320a1eb43d47468dc7086e3a42298c5170a610d9e0238366a23b148c28f84b6a237128c24d8489145933fe2f885ef0acd32b63ff8833906a20ca651c51703e613d42964c93995a328c0cc819b1925328e65c8195194532b66568c99032e33fa88cc061222f0114040511584c208fa889c7950f7944467078fdb08623f4a887ce371fbe10ec81646f78e2a1bda775c347007e04ac86b835e884b18d42124dd99bb23bd421d8eea9f4f2f8c645843b18c53e3e7008fa708763e3a212c113084944361a985c70acd442e024808aa21304242135107802e007c0405105a1f243f2881c045026e440600d8080a1ff148c28f84baa1fb018411750fb8a42148c21050f98b2a1644390427d841a09f287bc355021210927d0c6c706453e167c283ab1f4134be6978d31086234d2697c443086e34ba87ad0f51b9610cc6e750f5889a10ec75850f386aa1092878c58900ae16a403d90ef90321d063fc87408f8f0114043478f8f8e1e3a12fc0c304bd43b60fd851121d143ae3638324a1d3060c0de50e78b8e029412150e58e46190c37350e38412015411050e18ade16a27f9c5fd0bf2159a256c45b09590d6e1a3835a9f733fcc7eb839b1f713fce1d083951fe5437e2558b66a1bb125c248849516d9436e1d0856f06bd436638a86b28f871fe43e147598ff21d6286bc7c50eb71ee43ad4d3b9a6234ec21c8d0ea1ab15542ab86d2a0a3165c82850d38e2e1c5411182f703ca09b2868c717044a09b2867c49b0a5943361028342a19717ac19f80c304b943262f585d10c19431e28b872d0a5d43168548720a1870d44292852307191e5641d87948a73147c1028538a183034c07c50bf8ae615d47e450bd822610a216ec33d05b942ee39f87bea17300d41ae50b786a2019c06e838c845b083c0368269045942d62428491145542ce2919057005605fc0f550b1909a1e3a857c5170a5e067c856c7fd0ecf210c3b350ab8f8e1f42854c6c30d82159a853c20f045941461079050a14b1b1428486fc8817149406e840a9007201440150a38d9e42862f78720a13f14843688720a13b18d4089828e838318942b3867d0cd106fe0df81d70381426e2b88216a133163402d8370a12f01e484ac77f0e7f20f439f509381e60202848c6c70e41423e0b5908d8fc221343ae508b800a1ef2844c6db089e1942843c1930259421605e81a9035e07aa39bc73710561942841c68b02a60bca840c0190022021283fc6330da20a4283ec43d01fe04b283dc68b02a611f283cc1f303aa14b43b8884d0ff541de09687578f0220743ab50758ec6201441c413f8b7a159c0128242827304fc00981388117026c05e40898116003c04450738a3e14e2838d06702690ff67fe83fd1fd941be04d8261048141b609a802120ce03d405e5067820a040c0f540018b1600042d48787a0ce1e1a205c5ff08151ebe3d78e4ca0d714942ff840e9ca7093c729504984260b1c82450698a4a102a3e6c78d0f931fe43e447c7909a207a398c83b0f99001639887c680030014000858b0439419e41d8812a0cb0fa475547af849e39ea09ec02102791cee39d87ae8faf1cdc3eb48158b521cd639a88148f331cdc3cc4797869e0d9a3c4c789107a1e5a831c83d0f114186083813ca0bf1ca4350505d90761e1a82dc0ed20b320043a6c8250e99415e0a681510055053e0a7814b00554156362818509bd414e06180eaa0a301b4117504f8f62213441f466d8586041c14746678cda153c333504d893a126c2428a2ea093041c315828e9ceb07640ef81bc9cb7076c0f081bc9a2f0e4c1d0839d1a2d396672c8e5b1ce939a68248e69052e0aac72f4e699e720a6473d4e5b9cb63a1c14c8f409cb339641578297055639a2825c1830645396e14e82b31cb539d68258e599cea0a8c15c8e589ceb39d414f8f36a09739ac79982a71eb5412679a8e6f053e3d5a823c04902794116216843f1c4934fe8229047005e00cc69f5047a08a32a401c8c92a08b00c401b803d1929) (ReplayFast.packedGroup 6 0x5ba919d09d24660a3291bc6bb0dd1460e8c181a6a46b1c54342868b21ee137a919c63309bd48ae0228082909313cc0fb922a8f431e844245231820e0a2a917c15308fd48b62799162a4571274914c52d2247448c373522783ea476a893c727224d48961aa835309b9488e0c181baa44319e416e521f87a20634270521da2fe068a8c0c1770d7a46040d1521b8ebe1dc28b1c5d122c5486602480bc899705e4265480b8e6a202a90bc5a9242b1cd43df5211837e396c0de921101f1484e03187c6a423011403e91d6a41f419c09d520d808a436c015520b808a482686d8080a40f448c2965205819608cc8e052038b8e41a28b7c6c522dd48061bb8408a39707cc24e811f2396328a8ffc5f323fb177430a51fb808a04ea8fcc2471aad47de0c28503037947d62a6855d0cd147ce12b8e7aa3e31f943ff51ef8d86090a8f6c2551d4d47ae6d58f9923d3094c75351e78a1614da8f2c11f033d478e10283eb0a6d47863f887fca3bf031407451dda3320d7a8edc5e9018a1d428ecc0b5216546ae0bb91aa8f1f1e3c30651d782fe060401551ab866246aa8eac1850379375e6eb81bb23a718a487b47778e9a1dda8e8c81f0c19473e0c190eaa39b14c48e5d13f02e147262c18668a37b17ac06187fb100242c43a68823219646f407451c78e2a1bf28e2c6830e410ffe2f683fea3871b2c191862f8c5e1c828e0c5ed04b946fe0fe90e8a37b094430651bb8b5246e639a877ea36f200c29851b58d8a140437e51b3818617ac3a85149a29203a28d8c0c301d146be27b87270a5d46b60bb91ab8d7a0c528d4c5bd047d469e2c18796a34b08d418a51a380ea03aa8d0c6c5030a45ba8abd1570c19467e0fc8075094e4676298913f02dd466e2859158a3331e143e2519780ea129c0769195a0b214c28c9d0b10e8d46460a782f4a31f032c200518d89ee457a8c5c6d109c5462608f816aa2bf07cc05590d122be20040e691878e9a03a21b5c48d06d6461633c814908c5456e2f4915aa3071da43af816a8ee71d9c3b951818dd245fe3b78848a2fb095c6b8517b82fa1afc18a4d759aea095c79551478346451c074517980c2429a893d1270a5d45de0c284e0a2eb10f47df51738b2e0e2a8b8c1e101f1133635d84cca2df0f24270515f83e6457a8b6c3c90815458e392916321a1454e35e883b0bd608d440f90b10f62454c12e516b83fe143429b5169831e1b44270516786e610228b2c11f0341184638d847e8c171844382860aa2c71ff4400882b10461ba4386860ca2c308d412e450f8a1e45528afd0d122bb42b40d1515b818a0ffa8acc2030a6d455e8a58530a2ab07fc29b5153839a0c528a8c1790d76104c265514f89fe10828a6c52f2297200c41351498fa21d1a8a3c74d0ed51f5e3eb87c0a28b1aec26551438a5a449e374912390561ff288ad0d120b203aa3bcc7c30ef144460a2816aa20b20343fd50f18e721fea86dc05d00be07aa006c00d0ef1416e82d90d090530754408475181d218343a88828a19f17cc20650c9808602f400c8080a17315e441650af8be61852850c37308fd426e06280eaa1131c9c842c4f70a5941e60ba872e8f6f1edc403506f822618d4148506d809241b23b2c4ef0ec9214e024908490a3145c83c484f8cea449a426c39b21e1212e1079104908707cc85748419dce444241ec72b219d20ee39290c8827f084409f45738ae6422241ac519224520be01a90da904b1b0c8504805841e445212fc33f04bd1fe61a390b88fe7081c84d47bb842241ba12ec33f04b914be28b852e86e30d241b842df867a0b7a10fc209043d086e104821a843b082410e4221841208821e2c34b0789085e103821684ff083413f435d868e0d721acc34706b10d861a3836088330d3420c436f86920dba20bc34d082d133628c84cc87ff14741ff47758f761dd23dbc7bb0f6d1ea63dd87a88f431eec3d047518f761d420eac80503a91f7e40287de8edb20143b647b9900a1fca3a7c8050e9d1d8e40287628f0b1ee43c247438f721d0a3cec7b90f3900363fc800c8fef1fe43fb47458ff21d123ecc7f90fb1208e41288228f2320943c847dd906a1f723cfc8350f3d1f9641a87e49057210c42047f190861fc23edc8430fb52036426880c8e73213439c47ef909a1fba3f0c84d0fc11f4642687d08f6321343d847a3909a1e8a40ec81d10551fb640e87ec8f5b20743d647f5905e1fd23e7c82f0f9d1eae41e87aa901320ec404472f90761cba3e9c83b0fa51c4e42887129023214c389480f909e1c4a406c84b0e25152640685489017202c2a44809901215223bdc8110a911de6407854883ab1de40ea47778eee07523bac77b03a91dc63ba81d48e731dc40ea400d8e720032399c73300191cbe397800c862b0cec18a44cb8a32132a22fc51b08bd118628d846088c7146c23144018a3a10021e1c34b07850f1e1a583c687830d2c1e0441b869a106a296c5170a5914a628b85288a57145c2955045888e411289cc21122710d9e1a78366a1fb083c87e510d84224432876c0b921d944261aa9108a1a307e486340d981b2434285ec635217941fe109907ea1330d2484c50558a124152207c525081d08f6108823c84830844120423f842208fa26dc52109b50f5e1a983d68cdb084c33644098a4a1022203c525080d1036292840c88430d54210422f841e)) (q (ReplayFast.packedGroup 6 0x147c29184a921b91a661ab85230a4a17245e8856f268a4d7c5e68bb3105a4d8c9a0868f0d3a1a645dd82c926b20d7c3de905d24922e7c9138bc122662edc98c82d5061d489e3e28743244d492616481e70a461c742928045061e492417b806122664d82924c57f2491489e91392d0a6834d7c5e68bb326c62f449a2856f268220643e1935906bd4d8e216935317954d861d68086905b2ecc9af8bcd17a24d142b7871d17a61ab4222869326c20a549b1935910594d8e29185210c2e186c5e5810908514d865568bbd05722ed25d9d35f179a2f449a2856f0e3a2ecc01f844706be1f143e0875b103a4d845e986ad0d264d8c55682bb17794d8e3499363052a194c096833917794d865d98bd126be2f3422393610d1e00fc9a2856f06be1efc39a9340a6c32ecc01f93450ade2f34223835f0f7e1cd49a08bb3007e4d142b78bcd088e0d7c3e2875b26c61c6428f852303c61a745dd9361052a0b14095812d177a0c8c2548497065a2d329b0cbbd26c22eca9b2c49716654d8e291852101f603fc07e8bcb177218d421453618afe199c33486f50c5218ac5e78bcb1772066407f82a102594d7e5e89359268a15bc28f852309761a3c9a0935d90324d6e3e1835ca6a7148c2909352a6b301045da53578d5e43fa9aac62921f54d4e0848422a6a31a3c25d534f8d5612ea9a6c35521794d2e15e8216a6931a3c87f52278f7e1cd43e287430f7a00142c4931f00ae169c9138078a68f2f048998bb6a68b148c292838f07420e4c5cf8bc12687018c1c353418ade148c29292a9178244cc5db858b0b520e3c1d0838700c62e7a99fc7270dd929e62748a78a67b1b440c78324a2e701b48b949e38a2e13cc320883d195a1a824eec9dd13c6277a99dd2150b4d4ce634e85a8a2e3075c8b852bf8ada4afa99bc05b04394bae04892eaa66b151c20d53338aba090a998c71709b51f663ec879aa65f1c6c30a532d883200241b8532b8d8a136a994c26124994c9e12a8d8ea64b06142715323854e379a990c2571a554c7e2c4839b00ae0dba98ec2e1045d4c6e36386f8a633162c91d53178b120e6c2d453159d76095c6dc53138832193c22c93118d1e12f2987c6610df149a63459268a61b0e141c68063076d4c2e01c8033193549261639248a0c7418c3bf53098f2a1df2983c1010c46106a982d2c310214c0e37a93018afe19aa97fc16100f54bf635586668f3b09fc3ce877aa5f7042409b52f98a9a4bde2ae8662a5eb131420d52f182be4bc2979d05d04394bc61d08eeaa5df0d7c3ebc7d708314bb634a864ea5d713141e352e9876a1e5a973c5890b4d4b9631490f2a5c7085c8cc835ca5c3157412252df8566085a96ec03506be42ec03c52db806a1f143df87430e6a01ec17f90e0a5b31d0496852d7820e0a4a96ac14524be41d683a816aa5a715fc37a8662a59301049648216a5a3015c03d52cf807a057c93f52cd8aba1992965c00f003604ea8dcd1b90b494b263bf8735255147768ee8216a58f171c05282448ae74a642b952c5901616a28dbd1b90b4d1e9e8db87a6a37715c48dd87f2a587147406581d4a56300f4158815f25614b06232806307154afe34984490c9d4af63148662a577044c31a8292a57318ac146529ba536085a95bc1b5208d4ad637a8666a567026c11e52b182561d5c3f952af8736162402b837086cf160c1b352ad807a4aae0958757042d4aa61c9858921c14a9e23290f6a54b188c0808418a547042409d52a18b064a7e1d58366a53b01142c183ab0f2d4a6e3279299903a1e0294bc61d0c9d44ee89d8462a52b18a48845293a0b249ba948c06104514a3e2f5860ca4db125c936528d86761af4406528b8aae0e24944c41f090118be319862ea50f1af437452859be63dd415e8e6e892719d4249869e87ff032c1ff512389d21aec39381f3235e0cdc8915283817207ec0de5281806615ec159927f80f649f684a821686b7015401a807b21760d6a93dc18f0da2137a914c727245147360fb8075239949e606680cf005549de1028536a4eb07fc29a5273840641ca938c1f923bd49be0fc853085bf19e40a482dea35b0ce411a91aca4db051433a8460a4d709e431c82d0a4c713dc57b525b8afa0d7a8c0c33123010a0e0a7802b05060bca92cc5e90c19286624184a50952123c23c8a18a2bb07cc0bc84eb22ba14b286fc2ff24b1410e17f81430cee0b7a7bfcf7f1efa1a5c8214f7f8d261a747bf4b7b892e128c5bd4a2da1ba28d450d84931459437686e90df171d287692d8a2909322872930d26124c535260cc819b1a9149862539260a4d3054c240519d83ee46724f1c4e913c5499e35d9126a4cb07dc0b75263a4c62da42548a18a4c7123c2488a1ca4c312942468a2ea4bf19d435052598286496292ec17f036d0436088810d03d52d86253849d16c1496e252849b142d496639581f70952467292bc18303d549560c18324879f06141e784e0a40709042fb9202a4a717fc06e840ca44305249105251809a04ea927c09b2499485e90b835ca49b16f412051a18a0a4682925c1831f4149263158668a3a320348e85247818a07c4922d1af2487416407451db8e5a07e48ed47778eee03a2920c1f90a2e03ac3a3874d0e7220040ac8530a47f010c05e50f18a2e12440a290f10a6148ce9198189051548f62bf8664a477015410f523980ea) (ReplayFast.packedGroup 6 0x4a6a5bed299042d04ae5be85890b1604ac637869309061c743568ba514512df638e848302561ab45d28b7c97af302c030931c825716242c5812b16534d54608412b974a147c2918bd702562cb42488b2882572f5c60a8ba5183604ac11047558e7e1d52095c58b0b122eb41d18583174a120c29d85870066085c3c187590e8201ec606800902562f8402692e8983728bc2c4858b0a82161c9af8c0b21fa018498e82d5184a0884080827d0f361d64095937117c22f2488c80b9027104ae01e812a97af30545d28a2f0b12162c29d82c904422f5c01e80ff255605845d6935f008e302c622806104a602040798bc8982b315c5d2853b180e08825fec1b502712e962c4858b17fa31bc9aa8ba5182210b462b4bfd8b12162c217844917fa30425d2c5890b164d54608842b26e231b41f38bc8945f16242c58ba518264dc45e48a2f18223054215842d18da0f9c62b4c158b1616245e78ba518261a7438e86b315e9301e020839d23b928be5178bfda6a62f825f7cc252266300a517cba50b12162c6098bcf02c61c74359869d0a3e28d42918a2f090a28a25d2c58b0b122f3c29d851f0a462e949138bef175a2ff460884b9180e03fc21d92f09823148c2928c11226631a25fecbfd17c12fbe5d292270b122f046348bfd17ae306c60a853b0a3e148c6138c57185e1e0c3e18bef06bd30be60a853b042e0882613c3ab0e3a4a84357911c983716242c5843b087a315c9508c6e982b00f41104ba58b1616245e78bfd17ae2e942c48c66974b162c29d85870a4614842929133070a430c5e08c03174a0e3c1d2801b01fa057c62b8eeb0876108c6084c0d8a4614941c290c3071e014403d4bad8a4614945d6913317492ff62c482210a3e148c5fe84b9180a01040198c57074a4a745d64c05871e162429d82170f061f0c6028c0798ae0e946334c058a760d725fec51f0a461c7435784ba97e331145f2c5230a4a2f7e8998c06979f148c2928c39226630125e4c5230a4a4d1a5ddc2c321b92dae161810706b7012409d435980824772110c5230a4a2f7a10dcbe126e231f49a9821b17f22ed41f183e907d62fc45f68bfd0ade10cc1ac87bd20ba1f4c9b78be726da41241ad82e117ca162c110871903c6493c192469981360902110d04905c22f9416a821304b6438c1108ba300a203cc88393a086b72f84824936d26e22ed438c81e703c61c7417a83250b7a1eea10dcbe118fa2f241ad869907d6086c62182ab18a1086e1f483eb18c201049a98c890ae22d94646842d06be1ef482e83eb18da1c640f18c51053e30bc9b69049064a0b5417085bd0136090410d8c148d334dc49c88bce86b72f2463e857117c24dc45dd869907c62dac1ad8c0d18b20104219835f0f7a417461f8c3b188e0a7c61382472092306c16a85bd0136086c1204c3f8556311a5b5cc7d0ae24d4c62e804106ba1ef482e8b6b18fa4d4c38c81e3189a0a7c615936d20920c9416a82e10b7a026c60882410b16086e12d821a96d730fc1558c4c96cb1aac87f435b898a4dc45dd869917c2147c29185210a4a4dcc9cf909316d62d949d19133268631e42488c5b181e0d6c5d753a398f2116c63353438a4614949a1509380920eb41db806321254e86024871903c6041c9b6802b01360c929cfc433273d4dce5dd8bc917c24dc434c8049052a43fc355813b020e2f0e5e18299055630825e1cc35053e307a5ddcbc917c24d4c9b8804d07b60fa45e18bcb26e62eec87f47cb8e861f2a5ddc2950d562eec09d8299020e2ee29cfc42b18bd4dce5e6842b26e549fe02a927ea6cb4e7c9b28a0aa73f123c2548a0697934e7c9b88bc907d2316a9cfcc7d0ae24e7602092e28d331a645df539b80c24e660219092a72f1484292809d07ad2ede025879694df4dc428f85230a422da45378b6516ce1cac5db5395872e0e4c62f5393a6e22f2282dc1f920b54e4634c83e5177d4e3e08086230f394e360108011026d4e2e27884f71701438690a90e0a713186c3275387852a04ea9c2c045220204ea9c1c3a10ff14e062c5805504394b6e1d092daa6ff16f41214bef871e12e25efc58b0b122f948998bee97af148c292858b0b122f5c8998bde98cb147c29184b8981b148c292858b0b1230348998c64a6fb4d4c63b4bc18a4614945e05195818a07e48ca80ea98af148c292858b0b1230248998c5698d74d4c62e4c138a461494609913318d54dee022937980c2021a637c5230a4a305c8998c6ea6ef041c1484c6d8a4614942c58589182a44cc63653758b7a17829b9c4c50a422bba9b8cbf704a6312a9b7c4c5260d4db63158107058e0a42618d049186130ee623829f181a30ec61382e120912df69b7851f0a464db45be536f8a3e148c5bd436f80b616341b744198c4610629b6c49117114d5e38e82f926ad2dee2548b7a80b30164397536b828a07dc248872726d34504296536780c6430a9afc5230a4a4d7a39bc7370f814d7e03183a7070d4d662ae8428a69b147c2908a7f170e13ac5c553458a4214949a0c0a50b8e0f5a924c62b0521032600c80bc818f031c064872ea44f148c290934ca38300641eb50dd820e04ea519c01107ad27764ee90dd146213dc51950dd89d613c451b4bd1819647025e0c3a926852e36291852109d213cc5bc4b7f8a4614845bf84e717192ede0bc88429767452c307482d8d1e))) (q (q (ReplayFast.packedGroup 6 0x1c5c8344a298186490c8684a258ba21c943064401818a17a42004a218c56198a50cc09b0485285e0fd80b9218120be0fe83428fbf10c422484470fbe318a416c485106a478429547ed83e606823ebc1f303451e6e30e827c8b5f0e4c89e411982324e4a20cd35518ed046608c93551442150c1f383dd18f6106463b84c518e1106663b85230a42116c2158b78844303fc97a41198442150c1a48053272a1e6c2b7811926e22f8410d935308321f5c5e68bfb191e321c61682070082188c2d788090f7a0d722d7c5af0b664e5c63947d7883204645f0935326e21e6c2b782210a864e543eb8bb917962ed49b186230202116c02092ee8faf106408c8be126a608842a1879b06d20eb45f0882d0a864e54607834926f61fb45f38bf9105e116c3118101085a1f5a3f6c56f00820d743de87c50f7e1f4c3a1873525521fb49688bb1174e116c95247ed8d1e2f8421f87ed091206d4537482d8ade150c9ca8c0f0692147c2918a17105a4dec95488190f8620bc020835f093a122c5b3482f97462fe4216882e942f150c607836927360eca3f6c42d087e322220cc54306d2088408c8be1181e41241709353075a1c74359939518f2148c61e869d16d2116c63b41198f3608842a1939506d2289450b83ad02321062256c2c5051d046691381190ade00fc1af87c10fda150c1b48a19095a31da50cd2270a3e1c7450c44198a860884512879b02324e542b78a291dd610641528c28945303ec5148a2e8833150c1108a170f3604649ca856f007e0d7c3de87d317ce03f49aa84189433286450d4419854a2fe422d8418945f03fc07e8c2a9453148c2908629085128965128a17942e303c110939b179a2fec1298c4e944b04641108543272a0da41d6851f0a46289250bc1190442150c9ca83690a3e148c1d98a17144228965ad849116b928861108c78942f08842a18369076604649ca8a168f371e6c3efd35518b91e6e3cd85430442317c22d8119272a148c5ad854306d20eb23cdc22118be150c9b88be1177e2fb49a98c5d08b615c462f8543272a303c1b4851f0a464e6c5d583b300662d9c5ad849d09362132327c62b0cc9152601e9077042d08862a48c5b0a86193c1cd879b02322fdc1108b6518791e6e2a1864f0736086c6418bf704aa312a327d2a1175d15262a493928b6b497c3f088308b3b0ac410b45498a860d5c607836918ca4e6c1d845458e56457220ac41517ce0adc6104415854a0a845f543bf8136098411e411b898a4cd497541198232046c1df9355082a0adc158854518ba30dc2188b6518bd15169aa843b189910561df9355023615c42a1851f0a461054223843b190e4d4496444158232316a1dfc11b007a15c410381190a860d2402985230a42149420a8c0918c60af421e8c5d06aa42f421190fb184603ec010801b0aae185c2ae83d718b20efc5d590fd05aa429c13e87990a9209842da8c18882b046c01e85710232045c2a185230a4211441c98fa7182e0d5485e842321f630cc07d801b0aae185c152841504fa0b5411743bf8ae2081c1a48057042e1df4002872f10120efc98f4415a6b61e6a08dc11902362fb42288c008237046c9aa8bf88237046421d8bec823304642a790fb0b0631dc21e8c848233046494f8c79089210c463b9355190904662a1854507ce2ebc08b8d3f07b20d5c5fb8057073613941a48053040e15c408c92d1109a1cf43a1873f000a206c3bf931f06e2169c10b84890cea1ca415e82b70562046c350872f10721f7c229841510120efc62341198ae2081c02981610242046410b877d0efe1cbc39a85a90d1e43fc6398091179915162ce854518f516769aa8c7b089e32122a2c43718ed150e2928523181e44cc63342218ae20ac49588009259d04ae4fb89f3090a27c2093c43d0c9d031e02180f30109014e2c3858b0b1204ac0298bad26ce08842a18127018d150e2c3858b0b12014c5d69367180a4d9c5eb40538b1616242a18c0b00a6031c0958221053e2f922a1c58b0b12014c063812b0a4614948998221024f0a7c622405380a62e9424185890b161c740938bcf0d66059434e8a28824f014c24185890b161c7409381610a8631bc356869313f5150e093812b0c56150c15b82208a87162c2c4812b052a161c291852517be302c170828f00364c72093c5890b164dc45f08bc9020e01249c3812a80a704ac2c4858b00a631bc11082b917e1031e291852517dd014e2c4858b18262d942c4858b0256079c291871d0a4a2f3c5948c6f00a62f841108299173a44cc17a90491805014e2c4858b179e057c2c4858b165231bc609859d18ae0e8401a8b9b0a76150c2a2851f0a4214949aa90ff18221a3c21d80ff06be289c5108a250f7a1f143df80c70eb61d0c39a812700f616b40bc84eb00a61cb4428459d8b12162c2c38a2f0b3a30165e78b9d8256162411082ab18892ca609582b30441167609585890b1608845b28c6f0572312a095c5890b16161c0958c130b3a315c5178c0b16522eb41108033180a3192594c3ab008e4de2517c5230a4a0e941c2459d8b12162c606859d08a210ec5948c6e8b3b28bc2c4858b0256304c2ce8c6f0d5643fc609459d981a00fc2ce82209737148c2928b9d22662e6a2cec53b0b3930362c4858b0256304c517853b17c208849a98b650082304463784390b3b477429d85410b3a) (ReplayFast.packedGroup 6 0x277c0918a0a96c32d845c484a116d94e8e0a993a305ed4f9617f93e4a39b047c27c8727093a47329e9c6bd065e212285dd3d30eb9223628b90bb11194396321872b21c94fa6275817910a14f9e2e0823ea75b051433a84a306024eb29f2c72327c9299e08e812114cd4f960f784a3023e190483a53e3823e2a8a8c4c1ef23114f861d583eca7bf19649eec7170df20fac37d53db850e412a9ecc21305ed4c3698683aca6d31c9c9b453d7803a0e229eac107256d4f4e0bc8738a7a3155c2ae8600a533050c94c5075828619dc83a53cf831609029e6c727023a13dc8e653cb8e564f260a1939ea78f157c30053c5896a49ca9b4c1f7093a0484279936893c707dc4f153c38b6e17829e0c58f07614efe107821305e14ef62e08698a39b07bc29687ff0ffa1d7c3b391cd02d54396872852ca7771c5c37c53b9907e1b9a537c5fb14dd4ede1438322a76b1c8c32086a0a76744fc0b44e0d9c5210b470653b18a1a45629d7c71f20ce04da9d6c1210c8e41d29d5c049026d1e263c4827ea75311f423c815107114e9e1aa835108f14e962cd8808a747084c1aa86350acd4e8615d8ebea73f12740fb811f2282328a9cbc38d00d60bda9cace9d072a3a4a9c8d05708fd4e3e323864315ed43963ff87fd106620ac350870b21c91f5e3eb852aa5d711fc9758478a70f027c1205383a01e3f041c98fe6a6f304845224a538242047c529533f83ee050c99f47ed82ee1d9c3f641a1a2fe06829b9c64915594dbe32186411545481e9039286a6cf104c80553638a221bf29afc11f03494d6e2849176a0eb41d435053518e5614c29a3c0210036037a9a1c4af20e54cfe8a0852aa6773c841d08f12a66f054c17b51e7840a479a99ac1ef0e4613dc2549323a40e4cfa597c14908c129f65978a7d14c52cbe08e811f165d29f60908a7c8ecb047c3b2531d8286051455c530f86161aba985c1f703ea268a97ac72b161d2eae5d58ead1b920aa472f47d7a15a1f5a3e5c057255e1f2c03c52f19b5a1a546d852ef993e36b41d08d928f931f2490852ed8e4e13cc2964d1583ee3452975c14d084d2efe0108181177d2ec65d88e8aa5d3050c8ce52d585023e82967c1df05ed4b260a18c0889b7138426d818921e51e9e39587a6a58719d423147a783ee1e9a821c72d0a613ee60a1816a8f4f410c25487a69a2f3ee468b4e8987420e6c744527d998e3a2c1d08ea880ef49f403b52ab8b1246ea954c04106c14a7683381548d4719dc17f86a29a2b1cb468a8530a5370dcc300529982ee486e90d816aa517043c0f546d78dae2032944c18f030e109a933c15305e948be419869ea44f006c041521d894e49ba908c58d266d47de0ec90729e2b3c4c78a839519b147760868426834f05e490e9236834b06940e181a682e31c5c987416d82e207140b651cd839606828d7d15500da17fc5eb51979d8e333c1d08e94a31b27b408e8a40a30727e4587849715f545be4fc8af3093a2c228aecea51d160e7c663515580da429a87dc06921f534f602a8eec9a2f34dc68b8d0c9a3b347469e83931a21454e035846d071528765b08a1c8583048432382c0a2a3090488fc0110032021a88ec06100be0bda88cc72b03ee12a429840c9801e03223e4c78d0f92426287dc2e7045d43c60188cc2a1c74504298419d82d6072c0ce50cf8cf2423e8478462a187041c14750bd8d2a40f285dc6bf2209424e01080bca0ef07bc8c15055821a10a2826c6ab09813e9e16181b69ddb00d403c8deba1761fe2410c83310413456400860990461822683c7c318353346085828e991f018c1c44c8da0ba4e02644d33b06b9321e07e879a990720c43504c7380320902637c34d271d31b624b92d498d307dc8784c6183ea465a60cc6831831317e2b692ec96cf10cc5b3482d89ce20b2603c56f180d278e39189e298bb13a49334c59894e473262bc56f2591314615892ce90931c9c4244c4d865e454a427c48f109d22360f9888c9653446c5944a2983f228a25c6c0f3247d167601e859c844310dc11045af8ade16ba5bfcb8d16fd311619f92c296c312a45b04c438672463261fc4ef22a120f628b883c984b15f46124c3b80824c2a61cc68325110f3e28383ce986f07fc8fb4c2f83e646ba615c50522dd1b3e367911e9853034c8674c278a424152612c04106b9308e2c4858b1dd9306e2b79382983315942b1905700560dec23f4c1783f6484260ac3cd01ae1022609c06307521f1a608c56f181f010410b4c0d8d1648ba605c62b058a19a24f1c49b13c5302633b82dc980b140c8aa4c03830a137a5f8c2b1056a334231bc71b0e2e18dc67f441d8d9210725f7c06b070d10760c2841d0a0e137a5f6c01b029a4a2a5f2c5bf07ad2f7e283842697af163c1c44bcf8e36148c0a8847f1797019c0f54bc9979237ac14f8dcc97930adc1508e62977f04ec0dc4ba583f6033c0f54b9d977e2e745d2839b1f892e765ce8d08977f2efc5ce8d06977f2e947db4bb187263a625d6c0fd0a912eae5d582a5057a3d225d5d3231c412e961d083951fd52e7669483931a292e6e16181ba971f2aa454f849915452de6317829096d3083c1a8859721512236275852c9117222c446856696cf13149b784fd0fea1f525adc49d09ea38b2594d04d146a41342458b8e857f09ec15f4a6f8bee159a517c4ff079214dc0eb81db09c2)) (q (ReplayFast.packedGroup 6 0x94c6bb4e4b8ae20e6c02b8f2a968b2d149714d758e2e17049f39443279d356e6ba8e5104a2356a5a2c1711dba45c439f80e10e2e1be41628fa104de4f9c1c7829528a250da3b2cb0f149a2b2c5798afb168a27e4581832d0ec91cfe72592730e36392ca30873e9d3b1c5ca15473f84021cfa742c7170e364e4490f92ea8e7f392c39f85c902e2178c38d942701f243040678bd71cf311fc5168fe715b22b6c4f694591d09395e1298da89c97392c9714e4f83e607dc4ea4e4b861a1cfca2e4e25993a0e4c6524da187420e547fb473f8e7e16dc0b883b504de08042c790c10c01361621884432059359e2248441085e38926b1ce4b049a354a6aac253048e358a64bc247192d34ce72b8e4b0872393a5bdc44b086634ca39fc483071e16dc2e48171052a038438b85e322e23b747b2865d0dea4a0c8cd826f04020d0c5bd80f909760b241d283db22721164270873f19261f2e4ea8a4b1d0a293239fcd3f0f9634fc39f8e9d1e3209246d147cb9b421f2c6c28d55033629145258a4989ce29226aacd551ace512a6c2ce791e0a09246c24da18f96368474d82491e2d4b8e1008342a2771c5c37d400d80b600327f0ceb11b9e10f47624f6582e21c5c137820121821bec1f28f649dd70d441a783b09dbb164410094569da33b9c75f88411dce3b262168eb69beb15e4764417184ea05c26f8cdf11bee10e46fa4cd581fe10ec7754cbd85a650c41664171a2761c5c0b883e70df905c60b880b7017244ec1c7829501c2516c13793bd040203bc9d78ed1197a510466a4ed1a87200cc9718ed10ae215dc7f04ed1a89e3b741238ed0a8b708b41d84cbd9982333c1278cbc99ab3354971c57d25c5335667a824719a950e674594391d8f15d42b78ec6a87334f472153df8ae215dc2be8fe0a7831644853513b81ea05c42db83e9233644ec2ff8343061a2dea89dc3e902e209bc7b24f798b1646ea7b2c5b7278218027afcf5f08a210ec7bc4f5f9eca10f47af4cdb88763ada5aec61d0ca1251630d865092832c2c4fb8abb22762be249cc413023e385a0b8c27502e1229650e8f6c82e305c4a2f919b01ea038413787170dfa0f9c28286f90cba4f7c4528295277a516c50e8b5d19b522962c8945682e302dc05880b928be466c07a80ef0e2e1c7c2ff9203278e05c41a1945b0dfa50e43cb82f9061a1414a318a1d03d605049308945110624e44a088a50e5a4e7aa33c7170df205c432c8cfea09b1c5c1a1904d0df151967ae8ced07423dc2a31c027042644840c854618cba1ab2a2fd45f07d602e48cd83e901ea0d0c1868a1d24c240345698ad909ea2902a2fd45d0cba4f72a2ed19b0981516e1a1904d27b9516656e8ad309362b62a2bc26904560c241a1533ba8ae4cec66c5457a8aa091c93e545599f23e6c1d08f82a8a3514412b945384a23932a28cd570496325ca23824b1ac5513e02a8f2a9aeb092c6ba544d8ad615d47eb544780aa511aa25c5711e5551262bb856b1d75511e2bb8f2aa12f37340af8e709e5700cc84b82169c833cac1238faa99b740447f38cdb1c823f0266dccdb0496332a5aecbd716ba006c2134d6780ae01546b35445807e114485c5443858a1be2a06c63528195106020943f807a32baa1ec577042d1cfe02b80790e7a1cfc002877f06e214ec10b8ea8a7f315c46284e418aea00d43fc93f90f8a015c02a8785042e3902a1cc7170df205c4a1c543b8e2e1bf2a1cc65914dd1f5e0f987d69d0b1cb40fb91568f671ecc3c88bd09b1b363478782491d0950de6d78f9d049a3c8aa1ac71f0847043421153a9846a2f425d9d0430b422eca5aec71b0b1e4ea479b4a358e3e4772513ce250872382250eca1d16ba286c513849f146950ce23f8a2ca297452c3055431820e04daa17c3951b450a1e9e78287042629ba143c287279d4496892852ca85b1cb48ab4b5b823e2d6a89dc675028a44ec96451e583de4792a15c6fb059206fa94dc3eb01f1446e32e86ae96f70ec41db929b0975288e5bd911b1446289aa14c0b1016e053a9e7d121279e3e82a13c1d903ca03e2603c445180d117e33a845ea84b19dc89d8c08a3570d441a783ae92eb1af40bb81a08dd31c5c0c38975064d06860d086e88f6f30bc3db91aaa837120ca0d464f8afe193a94dc58f25351cce39a8732a453190424d84f32451508e02d821ea2cb13e48b250858e4612a484253cd860212a49e65421820a04daa0fc3730901507632c82d0a8374e4451654198826388aa0bc2b71c4150567b886931ee9504e7b69411a0261a54807540f90561b8aa06c113084d36e6021808296c30e04037419d83de04740ce4b5d943a2d8425584a316b9367e6cf839b1b71502e0ec82f49eb734947ad8f6c8faf05dc3eb520789ee481a7d3c1831f4e0c8a4bac71f02164a2a4a3c4a909562502449c94712ea129c44954098ab6158430053c786a24f1aa03cf49053e3ab2a02ce7b1e720a9c7cf54038b1e0e32a00c62b051d4f1e1a993c727ff034c20453fd819e01ba9fdc57718a13f9e6928fe70736403a5a2c6750cee2d12930cd251f820e848074f5b82be386279bc58f07093cce1508f369bdf3d6c6f782a91e6528b69308a2ca7234e9c9c853f98aea3bb29e3c559278d4fde04c809703d54fd602580bca7e7003c00880dea7e3019c1c453ef8b8209029f6c0a103d5288e2478a22a7d7) (q (ReplayFast.packedGroup 6 0x4dbc55754b3a81a49a2a58c41324d909f6080827ca6130404984827ca53b4a740f553d787de4f5c1fb549da93a0b32a57d40d252a0b326fac56f1be94e76108939ca95b41ec828528b981a3a1474e414b82964a2ca3bc68105e53f468eb81b69c1b419c8fd420b841638bc7ec843b2049082e706844708623f42047c20b011e1cba006c20900194c8e00c947696fb15ec5be89449e9b1c9c991441b81fe10f430d841a9bd33d346f684391bd13d36228843b1e991fc62768834899713bc26547e38fe21f8a85dd0bb02d506362fe8720831306340c45471808651c2a55c6c50df952a6185882ea94f0c2486654a58c4e18a460154a1831e462c21294a0a947063ca50c6d10645527e1d884c0a93b154c2b286628bf717ec1bf840ca93706ac09b548186a615fca404189831200aaa4cc40708121c6c0f28480a92f078427154958d8a138a8c5c18f2315524e1868342a9231b243668566a91f17cc834548d8d8a1beaa45c0d3081952260268796a90f1c6c2018480a90b00540138136a907098474254818b76159aa3fc6130e414b061d492c0a8fb19fc356546f80c651baa3dc01b026d51e602383a722f951de0088080a8eb0af47c45473808a4bea063c063018d51c604e802aa8df0e9c043427d8c4609f296dc5b3078d48ee2c580550f7a4b6c82e923aa8db410c8f88462a58f4f9c9639068a8d7195432d8a6ea8c71a04390546180da518a9cac67f0d5d3a26a308e89272951a64c9807513cd518e2cb8388a8c3333466183931989517e343847e92ff18bc1464909921225844bf8647122524269b9895f0c8624229b9c64126e518b6318862d0e41517634187210c621202827c4351d193ac621c8eb0862b413c18a545b8c4e189439041a383e20ce405581a2a8b31aec27686e2a8af04c409980d4988331040f5508d823e122c0b5908d08c1514e33e867b0acd51462de8a18a8970c344175443a26e19ec32a86aea587051424b92c2a88303742ff9391081548e60fa9238a8731b14360871509661ab432d92eb06f242a2a1bc72d24dd1a7e1b992528c1f1ca493787ff100220cc411869f0e1e183aa1ac2f9219950c632a86aca85719fc23f5409896a14ca9edc133017606fa9ebc5bb07ad4ebe2c98720a71f4e3c9d753c787e60fbc9d9c5810f2d40c6219844b20614ebe5568af50c922c4a9d1c5a115554e76107826ca723439c13648218a1a49d2249c5a10bd62084249535b90661d2a97bc03d042e1d5c09252c98afe4bdc2f052678c52108271cce391fc5487e2ad93d6a35f152c2aa85e0a31f021402e806308192086410860ea2fb018c042515583e20ce405581a6a29b16e42f04bb38e2e1852097c7291765046608c8c7c825315f421d80ff2559000e0978003025143d65808b0d09e2292a524c4f51491213e273884e9d8f15f476350a185fe4b227f5c5ed231d2fb63418bec9f1300cc3f94f858d964f6a768c6c526b53a7634592669d0b165c8aa4c39829a30e21e7c6cd079d1e76106879c9aeb16448d74d738e5614b26b7c1f72765033e06792e2850f004c00d8086819f35cc14385f51aea35bc0674d8d82e236326b9c613050f033c143826f1aea35be0798c2b82e250da594d3a320f525064a08fb7072e3f124a0c39d07223faa3e5c0a1062e043c0c84765802a0074043471f9f0e413473f4287819e0a1c8cd871b0f96518488f826f249a03cc50e8f64850f1f2c2db82f9019e178c1c7927300fa01fc1378201061a0c249e380f301e22ca438f86f507ca0eb41b483730bbe141428882871ae650d45a282d104f20a543b289410e5a30ac55b8aef148a2b1419e888d0cee2bd2615ced1209a210238fc5fb0b6e1c5c38f871b0df63a743308659050e159c09f8023004e30ac0aa81eb28c60f2426d4c2b86e6428497581df18552ca62db80710e2e18049e894090b1e0eb41f286fb1d0a0b149e793e71eca2ca46b74f659d4a36a41248f1c9d0721047738447085a38aa6c5ce831b1609247864f19a1ce0fba3e5d19b0f963c1618684c09af33c1c1248d869ae701149d74d5980c24f023e5cf05019e120c2db8071052a0eac1378201061a0c2407887cb0cb21bd416282c90a6e4f3c1f784bb27ce35cc6ac8d6e9ae71c7c2348a3509aa07aa6acd0f5071e41346b18df91f1210dc7c247cb819e03c4137830d0612080478287170df614443e54d339ac635cc699824d1ab210e46b04d7384a6091c6b984391af11f2e38b86fb019e0ea43e583df08111f2e38b86fb019e01fc1d584830b9201c414a85e327a24ebc8cd8505146a1f2c6b7caf1156e27c486f8af48f970e3c6b787cb1e3241347b28d61032a374a826c57d27393c6678c81951c053c666cd8d431b2b10f46ca4d6f9f1e3c647c2843d1bf1353e6a7824d1c75358e6b78d629c7340c421d8e389fef091c1298d709adf091c1298d6e9e0709247814cdb9eca336c6e94f65887211446e54f19887211446fe40ad832e04b400580ac9e2f00fc0208dc89e0b03cc067c275019d080e10190c09dbb16441154e798e5a45343064d5b89162be25a2cb2913e22bd42548af08e7f49a425d40cfa5c6033c32e87170e7e1be20b8c171049645f20b8d4531aad033e5a2873f02e2033c1378d752336130450e8d5a819f0c3439f8b45040205c4a1380f92182033c5eb919b0bc61c6c8268e789aef) (ReplayFast.packedGroup 6 0x16bc2c4877889271ca4249557183de07d442c530586a20d5433a9304a96b07e4a5a489586a60d54406928d0d762252aadc0871739151605585448f6f08d43db555586a20d5433a86772ab554ee28d851912c51f6e06280c30fb524661a88355123249a44a6486386a20d54431540f86a20d540a281432ae14c1633b9570a3ef0d441aa88f524d223ea4bbc35106aa237493488c892d317b4982495fa81e1ff243dd55310f5255e2188fcc929310ac7024943867e554c47f489592da462c499488b8bd217ac3edc9511e5a23fa243c7db2a761f6c4458895110a121c44448958916125449d488bab0a257c24195548fb7222c24193a723ee22544ab87db128612a44a44957869e0d441d68884912b120c9d38895094e12ac4bb489589064e9c44884a51129222eac0896512ae120c2b185510abe156444584a3094225a449e9555a78a5552ac0c9570ac615442af85592b01561e28888b2ab0b125c2448888ab073cb447c495f92be122c44a553bab06256ca9d8888ab0712142458890ab03127444551f789060d441aa91f708f5343e0f187208a6b0d3c1aa85351a1e10dc2268fca9c2b0b2409d4535869e0d4c1aa8e071c2a388c71684c5086614d29b0c2f1003e0d3c00b835126c1303e2be8c0eaaff1744808557daaa623e2aa5c183063d024eaa2943680b3024c02c453592b2552c912954112c2075c29a88a69c630ae415b8e30aaf714e428951ab8e4e4fa268bc13b2aed1f6e1a7835107590bc61a783511a2e46aa177c28105e20bbc38a87da9ad735ac12c8ee0aaf31cb40558842a35746ac4684deb9bd601eaa11c58d284555de1a783551dce3f6cabace310876409aab9c7150df155c6493926912d555be19e833f11e955b612091ceaad755a4012834f0a2202e49eb55698a0a552aab3c35106a64ffaa4ac35306aa5252741c4831d05490e0fc80e8a3c307e4921852e987f13dc0f98727090a30fc8f0852caacb0d441a9953eaaa709bcaa95563869e0d4c05c851107e95586174822eaabf07e473c555d86a20d540a181452ab724849348964a50f1724306486b8ba24a1a431c86324d221aaaacc1d70685555e88c8854aaab441c8d5497baaaa25dc396897aaaab1ca43958972aaa70d3c1a89107173a0ec44685551914249a4456554f8156491aaa6c30d2199325e64c8c971929552e1a98355265555262f4942c914f229c27c84f712b5229e45584f3116521d64558875114d551e25993a78cfe4e9aaa2c8010e9a49c2aa1c25924e1140e2819540825f129409751938cfe12c49d34faf86624a1a796c5ff06a20d4c06e840e9d87077c0ec81ba9c6740a421d8e329ca70d441a985f3081d34c68108fd5087240e265accb51f5e3c2c1258e80996b32d47298ec29a1f0d3c1aa90211faa10ec7164cb5848e09547964caf846a464a43ac875071e007c1a7801710b2020c03a8cb5195e343c21d8cb8995f10dc2198cae996b0d3c1aa8cb51a6211346855541830a4892a9fc5f3080d464e938919317a154de0fe9536aa7712a4248953b12be19fc4ab553d86a20d540a181452a6954ee2418491274e255a835c0dd20d554e618f9537973620baa9ac91b24d2255aa99c6c70df54ee635d8c3f0e4619043f793b8aa6305fc09881baaa5f18c421050758c82128c83a552d896651f2a95c1fd037543d67ba8ead05563e7a524ca4921e954a63798720aa4f549c25584a51415549e59084a9140554961ef9068aa47197c35a55219c4210ec805512789ee07cc89343f981460f5a1e2c3f90789547e2db85b90e415476254814305fe49929e6c7e525850cde19b93cc96530de43458b289e9b192424e8f4caa3718a4335551985660aac7d655159552126c5514f4d89e63d32506c49b2a29278653e89e102462832a8bd50313f154564f884a915e9544e32f8584a95b102ca565511836a49d2966c54d2599543e99b950d822641eaa85ce8f1d5e10ec6e655098562111c1ac5507829a53d29efc629084d3b1e38d86b287ab035c1ea4e95a7be3b1c74a856b1d25541632a865b0acd42f685e903aaa072c3c1808aaaaa03292c52784a913a953fe33f868b061d53f670784411c1153ee120823d29f3171419154f78b2619fc1c654f58cfe11f2a79ca21059553c601f835c883f0d441bc814d08fa107c2b354ef807653b62b7858b191153ae2bf8a2087ab0f5483443598afa0d62a74c1f309d614baa73c51107ed4d460fc9350a66f1a2c99b50e18742438460d54e586e6522a99cc58b267152b6a569132a1df43bc2d454e3a63e1f349c045c7814a171c12054e18c5a109aa6fc5830cd54b6696c8782899f18a42678426a71f0a549c741a789e2069a963c23d01ae4b1aa6ec54d0aba19aaa6dc1bb07ce06daa6cc0fb084d471629191c4a9af18bc14954d584ce429aa69d24b06461b2c33540ed874e0d9a073c0e7038e03b2a68c33d02861dd23edc1df0645115e29684570fb61ff2a67c4b50a7153361ef840aa76f1b2c9db54cb8d8e1bf2a64c54b0aae19aa639c22b0452155463954c7866a458aa62c0a923b5452e8a590d0a98706147688509214a0f8c0de51dd81ba18b48ee54c18c721beaa5fc5110dfd07160e280e8a7db08f404f93eca97b0c2474e54bb861a197435a54b986161a0435954b7894e14c2a5ac72d237a50da7afc4d1084137c67af8df0a6df))))) (q (q (q (ReplayFast.packedGroup 6 0xd541a98937231625c4243834506a249a4140896b08263f942308f4306da051c3ce486d890e095475f484f882611840e591448fe31fc440785630aa2198c0e188ef090e0d3c1a98355109e3f248059013086610ec80c958b10da1c8c439892b12a2462c294894f0a261ff40da882b07e21724a2c487386a20d4c1aa9499097521b61a8835306aa24dc4aa918b293225c4209896a909f1fc440788ef090e19044aa89791e5a559cab2890310e652d44be47f1901e23bc414916b0fe120a640781c311de00a400b835306aa20a4320893712d6225c8c5916b12e204dc49c88b89053203c2b185510cc600a41a7801706aa3f24805843b0866562c80c850d026d203e0e188ef06a60d54446892d12c2462c39189590a321aec43488291296213c407895a905325841aa8353038624b48c589590a3221b4407c80f105121b64ad848711de25841aa8353038624b48c5895909d214a428c87230ff61aec446886910da2032434c33f2af920a68b588aa901f0d541a981c3125a462c4ac817909e21aec4778723111a2224a9e81ef101e252cabe833f12d1203e0f7953d06a20d4c796840911f202fc19f88288fe30d441a9835508b2526448c895511524f9444347ef86a20d549348927090e14344bc889711ee07dca0782ff22811ed633b87ee8a531cac29446bf869e0d4c1aa8fbd08723fe228bc3531ffd1336605882e899707b41a1431586a20d544979269122d0c4e38a86fa8387070c8b587b51135070e18987b511de1afc45988ab0c82229c39186bd09960cbc91486e703860c52265c7b52aa608d444e43138d7e145caa0831312b625b427684cc8627145c46d954111de1afc2b185510996198c1888029004a157c32084f30fe2554c14982451ea63cbc1898fb08fdf0bfc4f1451789ca23bc35f87230d7a0cec24387ef111a256c28b88fc8fdf139428388ef0d7e133427286bd065e190439184870dce21a442344cd8d7e23bc32087f10d7a158c2a884cb0cc60cec1a8955512da248428c817d0fde133448089732aca254440783fb1fdd203e39186bd0676121c4078833276a248e17c882e9203555439184871116203c41993b505fe22423f7c6410e461af43f7883f065e1b9a3f8c8ef0d7e1c8c35e833b090e0d441aa92692a761fc4446895b11fb213c4a58869102221b62f6957c90d3200c294484f890e3cb4ab3956511f221a44ae94370bd644123f8c35106aa49a4a9d88ef0d7e1c8c35e85630aa2132c331833b06a6190442789652aaa25b43f884130f7240047f8881107f6222c4a8956512e5213e35f88ef0c820d441aa926905aa1c8c35e884f12c605f419786e7107e554c3d891a523ed213ea9d86bf11de0cbc42786750c821c8c35e92290dce07e441f886d2aa64a34ab388fd0bda253a35fc4cb0f6a22e435f8851a2d625e235fc4cb0f6a22e435f88ef260a258419d835106a6145c395890112e2139c47b87fb101a178c428840712a92406477872b0a2e132c3da88b90d7e4c1419d84872a82240427289550a521fec40688518bda2142480c4cb0f6a22e41a98355264a1c5c1a8840691ef20f40fb88968d7f0d4c1aa86b70d7e4c944b847b589961ed44794851aaa6240a3dac1930f6a139445384f109f2256491281d70a6d1ed647b87b5111120a6243835106a60d54428895b145e5264203953b0bc620a23dac8f72afa54f40f78177235a1ed43b68c45034623ee4a5956710d123de19888ef0326158c2a884cb0cc600a41a7801706aa190409b8f8e899755a426548b78a2e0d441aa8c6929a25542265c86109952236477835106aa23da438cd932b02369a430c34f06a6142c87183ee905b1c6c24047919aaa353a265c4cb06a60d3c2ee83ed0a220fc4012801704ea02f2265c8ef06a20d4c1aa897b099625744b9896f109e259c3c89553120217b4a4c89528f230d441aa884f12ce49a449186770d7e145c273833b090e0d4c446880d116e1fec41e81f9293255ac43844cb92f6121c265895912da1e444a78f2d2ace23f4a5a886c8f231e4485885e92aa623f406591608f2317a424387fb103e328ca1b88af10da4a1cab144cb92f60cec477835106aa146435f882d2aaa256c445880d10221c4c40f87b90f22218447d892124d2259420984ca91f714644bd888b11de5554406881f0eba256c24388fb11220bfc0a191888997132c47dd58712a20d3c1a983ed0b924962433c413165d2186796956711fe21bc11a90ca905b25ec41688612ace219c2f4959090cf219c46d48f78cea19dca9a486792f61afc28c833b11de121c42784e70a521fec406867712ed218635f8519067623bc434884f10c619dc430880d0ff6555a430c5e90bd6219c7968860905b05f435f8519067623bc24381f9286e1fec47b8675105a23ea47bc8f711dd23ee40685e90bd6560c4a548f7890e50dc3fd851911ee564c33b880d0bd217ac4a68f2d11f5564e24394b52aa647da47bc487286e201c3fd81f906a20d5447b9595101a19bc24081410eea030c0629592ab2b17a42f5959392323cb48fb48f7890e50dc3fd8677101a17a42f5955306a20d4c1aa949911ed56462f5955311ed54e60fe81832a71563e1a783551f7e1144805558d826e047cac2958b9c06562621c8e20ab0b0d5470b5581887236c2871c025002e143c8cd80bc8ef307dc87145af8ade) (ReplayFast.packedGroup 6 0x234443c8025090e050c91c81f50ec21d34075909b017e394c46a435382f6131c47588c906a609ce19e8025001a121c1a88c2904e6235445e851d0196140c12293c511ba21e447381450cf249940fb88db0eba1d7c3f087390ffe219c0b992ed11c25254479450386a2007c1a780172ab62342263c0711dd6131a264c0711dd5131e468807106291156209958482f70034185817a88a72e7444243bd890e4d821a2c67910cd0096012838f003e0d3c00b83512ab500961a28025110a0d4e1a78351220e0ec21a2c2f925c5009617c92e300490c561a78351173900968838024848b551c0064025890e0bc417c802502f70034aa9817a828f07641a1402585f2554c4178147004a003425a84b32ae2121c466885f11ba236c47388c9117a226c28d80c302ee13d4a6888070a55009601281470abe554c122801f002e020c1a78351119a234445e82351e290bbe3d5877e828f0be4aa9834304020bbc0a3885f018622f2177c00d02f70d0c0ec912f04bd051e17c9553028e20bc0bd90cd115655bc48d814311ce0d541a9918b11e6121c8d588e084bf1a0417a42318e4e14b20e1c0c30ee6068a0bdc2f9028e00341aa835323161a3c014834f002e0d4409b81c3052a43341de851302f6047c7048e131c66315c6e7417b890e00a400b8137028e0d541a9918b219a144c29a800d068608040f695531172227445788b302f6216497684b30ffe1fec45687e52162104c0a284610e1e19e412f88a104320bba0e1c2f9028e0d541a9918b06a2070c9348231024200a400b81370ac6154433588f3069e0d54324958b1c5508c6489889f121a242c61f90cd121d070e2b182f9028e15443358029002e04dcaa9801f069e15641aa828f046237540e182fb05ae227c6f4811f1bc9070e2b18029051e0be40a385510cd6005c09b892711422414324811f1bda0a646e94147aaa600942af86c70686075c1208324801b0d1444d88db038600349258315028e121c2b180290aa2005c1a883550cd204ec147873f2aed0c560e18183001a492c288953683870d1443c845303ee23bc3958147001a070c243835106aa24b445184552ad2144449884e7107a1ffc3af8833124605ac08b8535097611647618315090219dc38a94c10d410d1647784530e5621e400681c3090e0d144968ca32ad21ffc49887e508aa4e7c17f94b10629115643c81c30286051418a434586aa0d4c8c588ef08a61cac43c84872aa60d1422a886912b254f447c93e90186032c47d445591de114c3958879028e121c1a78351239601c4a4f82f0868b554c43c81c311de0be417f8301068a2322229c879028e00340e188ef090e256c49989432aba55a44b6845310de07d43ed845506da0be417f83010686248448781d725a91156aa981c3028e24cc00680250abe55b4459436d8a320db2229c147001a55a44b681c3126643b4459817910f2256c08f81ef2ace254428c955d1286121caa988ff0402032c1a182f924350ef61de84e709ea22ba1dec8b309de25b21ddc0351bd50db608f90ba82f700a400b813710e9051e430800d828e003445c880f0ac615443318029069e005cac68896801b00344288147901e070c0a3836d09f20eec0bd814706da203c27c916b115d0db60a3880f11de19041b6417b91de158c2a88663101e1904276901911de158c2a88663101e19040a38029069e005c1aa817a828f051c40788ef0c821c8c00687f10a3a158c2a8866303860d441a983551266250caaa918b12da51647f7883f112a0fec7ff43bb86a60d548c5850311450db640785630aa2198c014834f002e0d5480c817b9f92402c286843b026e56220a3c80f11de1904391800d0fe214742b185510cc6121c1a88353028e05ec4a195551242224417f93b510623ffc7f783fb112905ee40788ef0c82051c00f85592aa608c486685630aa2198c28b85b3101e070c014834f002e0d441aa8fc91fde402c85f8ef3087608242c68e2102760b0c14a8c6f1e91051e0a3835106aa49a4414414786a20d54934880f11de190400685630aa2198c0e18353126625948c5936712d90036aa9800d090e23bc40788f309e614a43fe882b0ffe20cc0a3872b0a4e158c2a8866306da05ec9da436d801a0db40e182f9068b44bc46682ef118905ee1a8835524d21c2c37386e3097621b2006c1c3119a121c477880f11e613cc29488030e561fc428e835306aa462c006833d0cee554c0bd88110d7623820bdc5ed117900361aa83532316247caa985630aa2198c0a388ef0e5623cc407848709e614a43fe882b28b21aec3fd87d10ffe1f7440188070fe2147400f83450ab20d441aa956f046223d42f680cb07fe3fac40883bd077619bc33a86710ce62474240887f028207dc3ba84c902f6114c22a8ef50aea00fc006436d890e23bc40788f309e614a43fd90b10ffe20cc0a387f10386158c014835306aa0a54aa9836d051e131c47a89172316247c89188a1240a552a263c67705fa4ed21b6c2950a4e0d441aa9269101e158c2a88663090e00a400b84bb1a2d051e477872b0a4e1fc428e880f0386121c1a7835106a60d5432086470c8a18f44848937260a462c4b884e70a521ffc40187e50d7e0eec0a38927067a219c4b5836d0872131c7db83fb10210db61aa8353038624dc8c5880f0ac6154433188ef200a563c3f78512828f)) (q (ReplayFast.packedGroup 6 0xd4e1988974866f1c9c90342db83de459216cc4a71a290b0618082c084f711246c2421583de42120d0c3f70a0e0f5a00ec55b034208d4108801d1e0d008e1238f22803b007401180b9042219148fc8d7083ab034c834401d90ba0074011882f05f207f4a6181a10ab60cfc06188df046a0ca428c817d118213243398877118e23b40fa814303aa1dc43c9825d0e0a121c254850f11c905c63968352804b12a488c82ff090e1ffa011c89902e200748cd82150426084400e9121004600540128864842b008c00a80e10342009605e8024834f07cc863417182e2156c11a81a082e305c40d0c2130422007489088ca82e32264196817104ea08041a182f9034e068447241a7842239241098efb004e00544638309118204d41528dda8343084419682131df6083c76782d911d21cb443b939f11b105c6108801d0ab6008c00a80bd02e200944588857034222d40d385dd042235dc72a41a7803a08442ee8d8c834317ac396878f2195009600e855b04b608441968d8d0bba09da00ec1a70aa6158400e82750bc2009447885d10d7609ea012c1a1034e154c2b0801d04ea1784478821304220c8435b954b004a156c2f587250ba21aec2ad833f0426083c6298ee31e7e0b6c46f8899101a13c441f9236834308540d088c6842b069c2a98561003a09d42f08337124a08542e8827a866f23c42a98561003a09d42f081a70426174413d85630ce60c24a4e427b8ab608443738f0e834f007413a88e88343084c107821106420c7c38a92ce810b07f48ea401d8ab6096c13b808503421634472801d002a217447881f90e4e069c13d88ca834f2174109802304220054012954b11be02f444c81710156069a13dc0810d7d0856492832f1229068635d88f0810b21742c688e5042608440fc88f10d7621dc042867311da12a40d088cb004a552c46f85451131068635e922911b1021647886bb10ee1634472872703f202141c786030ab6084c107821111820cdc34781a1119608d47678efb1c923c3413d821526321e1c2d641a18d76084c0118211002a0094aa58321063e237c05e88990d6e05cc2788171023a068219bc8c111e2156c2b282130aa608444768665066e190c44c8f112a961b9e11a88ca810b233c042885d00ea21da042c58d11ca23c400a801d010a008c10886e7017a325c3228cf88dcf084c108954b002a007404286bf125221942ad81f920a6416439394b711011afe2ad8211065e08d4669458d91e245ac00a8023017a1aec10881711b1a49dc29c858d09fe13941f288df28aa217444c9155119e1c8c25a88ec8d77084c1088339065e232caa588988ce7512c109830d290a0b2a2b1c563120e0cbc4884563866a0ca449a455b9176156c137885c8ab7156c45d86bb0ac6234c138867311d11aee2ad88bb0ac60844469827111d23c1c73d82490496476a339c2110c8a476c12782551c991916108824d04a639322adc55b11c917b672f8e6f053637222adc8bb04de49dc45d85ed0b1a191400e85630ab612bc1c683b107ca0f9c1088c2a8c8b158c2b28027003a156c2999073076a13fc0ec81db071a109c9ce871b08f917b62b1921f0aa600543cb858d173a233a2c6c01d002a02022b1c0dd0bfe4e722afc7e3106915667d88e81054e3cf22a8c7250ba21b9229ac72510d500960c780248a3717e413645178dda1c04375450389524392264c309105d131e38a95590645121e33b81430ebe1e94419816b21421a8408b926a88ab11948b9445386460c7c1dec5c50d310d56006912c86a31a94390434fa1160d72193c58b0ae216a218ac71b0d59094633e8598848b3b9c4208e832ae905ee222842f1f9903ae220843f08563f4a041c4ef09f213d45c940299b0e3e640cb8dfa804b084c10886d1064d007e00f8cf507363e2a00fc3950726340200bd171036d003628184c901060094006868f003e0d3c00b835101d600a40438ce919d632fc62b8cf08053554c8978251005209140bd40eb84a200a4075872d010600940068487061a0c2c974890480530ef4041800d0a0612d4487830d098e0ef40068503096a09144b2851b12b603ac4458083121e250c1288603004a121c2a8855f069e0d441aa80290cba17844bc87250ba23ddc7b58f6308ba10ec44a875d02d900a61de800d0a0612d44ad8083121e0094014834f002e0d546f8944b026d09461de800d003e0d3c00b835104a2224425a808708a50946041887d001a094442a82f1861a4b8a128c0eb090e52d443d419d8af20d7a041c87901d600942439553010607dc82187ff0ff61ff440088070ebe42c43b388230e5a0bc40e781cb03a2050c0a2959523ee52d441d825d22ae218ca07824f04a217240ce9563116d0bc62438025098e4672041c08305e20a54014801702761562178c879090e0bc4038800d274e020caa9912f11ce05ee0758025001a121c39692e9233a05040a2891d0616097a041c00d090e020c25a93c5220e0bc2041c01f002e145c0bd8083002e00a414a813b062a221429a893a82f7005c28b801f02f6115228bc487003e005c17892730105115614a800d0052005c8c984b522b224f4442893b0276145c0908455127d15664ad853582420094006834f06aa385c6f986ab2b15145e27f84b886a707e48d942738e5a1de20bdc087062903ae263817b11d62324139885f06a6) (ReplayFast.packedGroup 6 0x150c4508c0126aa0b245fc843117c122862a188a105923212450c4150e3a2f840b081190d59227e38e86390d591f7e3ef889f18c62f8c21693531915227e3ef8445085e31ac5ee45438d1e10540ee871d18fa1ab402993550cca2fe445381610862150a332c0332375150e0ee8a04882b0e8c63e41e7806649fa08cc1dd18fa04640f38f88852f282c2428a0683d3155c33441e7a12a08620eec1dd082a0a540418c7b03ce07a45fb8c4b056e2f849b88665020e04e40da8bb8843718ac98041e9882a0a540418c7b03d22ea45d18ba7056e2e8408392b726e22e7a0f4c1e903ce077420a8295010631ec10d829726e22f845b28c2d27aa2f3214bc1e703ba147c29182b7269e313a10dc1e703ba147c291934f17f507a663e81e7082a0a540418c7b04362f9c453862b022e4c0c0f4856b17fd086e63e83a303ce04640298415052a15c40f481171142086c14b85a91026417498c82d504aa30c214bc51f0a46288a0f4cc7d0746150c029851f0a462f8442a8a2321dd079e0f38c0118aa0adc20a8c3317c6041c14a808318f64adc9b88bd283cf079c0f442198066015403d41e9882a30845f582bd17b6041c14a808318f64dc495b8bbc83cf105414a808318f60ae415d8be717aa041c9b892b71769078e010824283bb086438e86af052e148c0f481e70a3e07740f18b450976310210cc297082a307c0f3871d0232086417a9049113d105614a841505420a7c453c08318f62f849b88bfd1769105613c8415052a22865ed808318f64dc45fe8bbc852f0a5c4508c01055e2faa450c29705660aac62a429782320a5c17c889e852f0be438e81e704320bd414b86af21fe0be438e81e704320bd414b88a10d62228e28f852316890a5e17c904917862f9c14b8bea914332441598bfa82371cc43e9811a913f227c4508bd905562f6a450c2b1056e30d244fcbe917aa0ab45f547198afa0ac438c4135808a04d244ed35907ad226e2bd82a716b91c669549199181d14862d08a4e82fb303c2be91992551020e041817d0a3e148438c4895968a31e238cca4515e213ac57740838e32020c27288950df9226663e8119112f48ec60d4895912a4d5463b889707d24e4a44bc43318b5225638c84e50df6020e0be8083112a4d32041c51f0a42020c44b84e709da2a1a44bc5210a3e020c54284f3150522560be851f0a42225453c8a7a912b147c290938a912317a4396915b21561832446c0c50bd217443a84525807a46ea28ac011004204ea0bec1e309ca07740de81bb0176223444a8b7f189602a494185210a4a05f427984e7090a2ddc44881f9018a225c44c85150a612266395944b1729225e38c81e30a422cf4194889916a105f60f184e503ba06f40dd80bb111a22545bf8c4b25061c6444b84e9139e05f459883291696226686e832282fb14945b980c503f205f4417451590021d34921417d83c628ac0a290b503ba06ec08b87190a2a0be45cd888b06461c245a5817d2435225e38c81e30a422e1c19a832f1656226c5a348959896223444c889509ca07740f181bb0e32147c19a832f113a1314276889716924d1492a489d8e32147c0f1852116722d3c44dc4c9105e3e143368322913313940ee81e326fa06ea44bc51f03c613940ee81bb188e1b7c19a8c75165a0b2441748958a3e148c2908b911726104c5c54891939613cc4e8488d89ca07740f181bb26a606f405492830e321bf42e483e30bba0fa444685210a4a31c462d8c77098a10cc5b88b8323b6272a446c1e309ca07740de87190dfa0fa41f181bb26a6147c2908c7118b631dc26284331701222e0a287788a87015402b85429113109c31486c10df51e2633c9221098e118c31187892421221e2ff852523b91e463c88ecf1aca092471f484f8e4e467a3dcc8470f7221143f2884e898f19e459742f38612131c0a382f2910b051ca3b48818baa176c2b3487f8bae177c3f1487d8086482232fc65f0cae159a43dc87b141a2bd424e89fa90f727dc58584a315e121e67428c0c90eb041c163813a90e74cf414946838d06053423d486f81564912436ce2d208a3822435d069080e076c83984b509620e2a0d1c76703451ece11a87b3235921a60358bca90cf13c48aa48658a1e12ea284c1fd030a309c2848dd690c7036c01548618c524a247d0485f9d0a102ca30485d83f24452341c479181a1a0c1474859a4f60f848c548578e361aba2d6c04d254516ae2d6853b0b55215601892fe90a3163c9d747cd8f9a48422afc55f06890036006950490830034a38483f801a52420c4c00d031120d60068fd0905300348ec480f801a475a3f8c00d28711fbe00694428fc70034a2947dd801a515a3edc00d23211eae006946a8f3b0034a33478f801a50a23bac00d14dd18de00686368ee7003460b4771801a49e2141c00d05051d860068ff28e7f0034906470b801a44da382c00d19fd1c0600690c48ddb003485941c1801a0702375c00d2151053e006814e8dcf003482b402b801a00aa2b3c00d0acd1afe9b28aac804f18c42688428802b009c00a813a8d770f240ea41a183420fc226fc4df27ad19ce25d83b4866f07cc19b4535865e14d20bdc44102f519960228e148c8b07dca5b46438ae24b7a2c6c6311ebd158e2be8df48a8b15c42ce44878cf650c21eac5f707a90356006825b0ab60352056c0370159))) (q (q (ReplayFast.packedGroup 6 0x27f41808b1297fb053c44f4bfb863a343a5fcc06f101d2fde455862f05a12fae31982cc926f24dc489c913056638824c8c1f513212fa62dd906897cf0bfc4ca4be3809a4eca5f0cfc922ea380a485c9f7121627ca5eec9a700ea2b725edca0505ed2f66238851e97ab0284121441f9832107c61c4a5395921af458649ff8e561c8c5cb49d794a6275c09189fe97a722ac3344bcd944e38da5aed50d21051c7628f871d16b91f663ec92a4979727b456c8a4116b62b4a5e1cf5d0d2a3f225e0c7e30d5904562338114977b16ec0534bb9918e1782414c0af10512ed60f5810b12092ebe46386d297534c8c9264ba78afe4b342f04ba58bbe175c5024561915648f22a9c5610aa617825d1c99505f6260a4bcc01912f12e8631690f2973f0f34834450383ee140a5cdc06904512e5626d8420972715c497b4b91940a147a5bccb791c4a0e84a174b8787620edc259940297071f7c1174b8183e607c44d14b7f8a3e1f7c502822e96f336446cc839b19351a0e84e868296ef113446d4b7191b611448874b658b722d76365856696a347143438566969f1c8c4334b4b89824e5425c4b4986f216625a3c1f71e992cbe6cf8ca0950f003442b4a8590a242da4a1c9431976058c69c4a839efe42f253cc43b08a236d2537c10d21e528ae6a18d4d0872351a513c4470892110c7ef4a2390a20e22506cced1ee20e6c7b34a058d121a142b349e3831213824e8c2430aba0a4a4e5c5c30a3d26266b7864492ff1a9c28f497d87460e5c64e497b8b7a159a4bcc02102a90a9e1538d7c92ef3a3c6e6844d1d7125d6464811492e749dc25d49718c5e19b24b7c46f02a925b6354851e92d7033c9e14969a08a3ea42268dfe92bb0fa41f181d512b9259e232838692c733e44b18f9a92cb197c499c7e30d5d007e00f89331f01258e1cd8f9092c34bc46c0495da8c22e724adc6fb0e2a16643754959876211b41db4955927a1c5488d49538136114c11e4951813202f24a7c68d118d25366a08d831b1e35ec6438451222606724a5c5952ac1250e0b2815f1c5d250631782ed118e159a49fc15f13b924f632e86f8927707840ed81ba92731c5435741b3836606b40f5453b806a015429d49379226372229dc0791dda1cf429d92f2926b0ac495649339f260e8467b490992123e7a498c46d070d24be2b78c88925b1acc35a857f0fc524ae083802a925303d407781ea88bf121441e91f108bd249e2c1951a924b2494493898502462602493c11f02422632492c989136604744c749219242357c2b58d5c924315c42bb8dbc923f07840f28114923b20fc481423b847600aa48dd527155924663738480922f0ac415a8ebe922b042c0aa491385620ad475646e18dc21b7c80f49118af600f49a5441788b6131439887d325b6002c20b490f8dce11ea486cea520260a9c7a2490b891a12444f64909857a37ea483c2bd1f592416317828e89b31364481c5c307ad135e26b8d0e92030c7412148ff9ede3d5c3708f7291fb3aac75386e11cf51d4e3628190823703fc0cb803702361d4c09642218c3608821e8c771005610a4058818907a2029a14cc8fd05620a646f348fd9be60a9479a418b8316061c01548fb92824e0a366c77101f1103e99e940c87a7522c8c742f387a61b34a4b840e85030a0417948f9a21a16f41f848f7874a115228bc64109f2145a47ac0d504d923ce13085c680d301a403281ea91e30e841ac48ef80ae0e6c0af803100f523ae02f807d11d3017442548e7862e07aa472ce9d084923862bc913c91bf1ac446ec1a903d5236e46d88dd1c56112c70248dd886610d470748db944e38da46cc0a103d52356340930e91a707f46ec48d18afe4c04a6e86250c4e232c2f048cf8cfe12cc359486990d2233c0b281611b85233e65f8163195121a684b8cca80a7014c43448cd80a6482243ec05310f9214602988509197014ca3f435180a60d42464c05312fd231e029951e918b014ca7048bd80a654a245dc053253922e6029920e916f014c9f648b580a6535a0c6c053031922ce0298e0c8297014c0a5442380a6108a458c05328b922be0298b78915b014c9fb462d80a618b2455c05328b522a602994629147014c5d248a180a64242317c0530c5d227e0299256821b014c086473f80a61cfa44cc0532415225602991c290a7014c86d484b80a6214a412c05310491f7e02990f88e43014c425470180a61c0238ec05321451ac602990708a87014c833452380a641b228fc0530e4107ae02981ea8963014c3169054825704ac2588af109222bb2258c49d1ab510662059202882b014c434838883bb014c10786ef0bae43e42b34083896251f2029c41518f243fc347805318fa2f04633808303ba315c5fb441598fa020c1ce841517ee020c0ee8358882b020c1ab87df085a106208cc49d1665020e62d808318f60f9c9c94053975e150c08c805326ad046638e854305f2014c358851f0a462252029cbf70a86046420a80531132316a029c03303ba01342c18797071e31e463e80531141105608c841518f22fdc0ee90ff18fa2f8434780530a49105628f8523071e12e463c4119882a2fdc2a181650231150e5fb8baf0066150c0ee8c7d00a643fc44f8c6491434d248dd489f871e1a3c8dd454398f22ebc61e88a3113e150c38e88a117c20b2435648a19142229e0b089f09143) (ReplayFast.packedGroup 6 0x1ff440087e51056208c2a889fd0d66196c454866f0cfe1f8c4f889e913e60dac263814928da0d144f7841106d20bcc4fa4551866a15445124ab9a9721acc5d1867f00ea2ae41588ccaa0eb2a7c4f682fb29722aca729d0751552279c551882f1ca628ea844c26f151941d6800907513ee27c441789d5027213d40918e2ca10b20bc4ea5075a1b23b1c17d907105f622a455b882f1ca628f22a8c70d0aa141ce25382fb20e352e455d506d9326279c833c0751a49415e2f5942ca0ab0c045ee4ef59dea2b72800d001208b27b456c849d15a540067ff849993ee12644f84fff8942129c5784ff993da0bec5594ab985f601d45608abb15721c9c0a2898881a303449c3491b8d6a229435a891b143a3f927f9c10f06493fc669c8cfd04aa332a7f2d5191cfe0abc75f491b923650445564fd382160a427e8c28f213a541a513cea51b52094c7cb4957943a30a24a4c775080d21b6822886d08862522436d04512ae21b24b4c9691f0d10fe21f8a269c1f15747074fcda2621bea7decf39054a37ea7d9cea3087637227c9c32f19153e2e15c94169213242473d4f85a3d236aa7c0d103119b01140d881ab11993dde7548dad04ae406a540c4a313e5277e540848b13bd3dbe259942a989f03cc625cc4b189d3dae2aa90fd0a35336e66d8e8a9ecf04ac7cb442f9d2e3a3c2178e8c9ebf2ebc0db4f4d8e5a1c945c54f438dde2e4279fc5ff28053cf6752825720213cee6d382531d453cd61308c2a9e5f36ac75382491e3d3cb62ed8c769e4742dc28d4f158312138a787d4ad1d093c365568a9b05fe279a781d4b3097511ce373847d07521202234c47308d20eb277dcb490dd52dc644088db8be21662447cb7111b6113c44746818d021ab277aca9f060227b2779c57f118e1bbc2f044d789ae257a775d16920dd3b9ea00810b821e042c0f54ed3955a4e8c54f4ecf919e04aa741c2fb157d3a06ac58e1693974f4445545bf8b7e272a2e1c5bf0b8625b273bc72903ea4eb272ac2a30572397a729c13916b52e0e4548b829c77007438041198916046271bc5c50b8225fa638c681118d18463088c70832b3e646d581951c3538ce6db81951c5938be5a884ba9c57033c45e4e25862e4b8414948f98aaa15342ae88f89b3317146cc82429c2b1c543564e138866409a707c54f0bc1383616994eb05950cde5268b1116120cdc5654e098eea1032703c7150e2e16621a9c1ef023e13e41a94e05940a1f6a6fcc013220123ae00c88ea83bb177c0ee488b8922222a3dcc4ed0f7101661a480589bdb1c8c6f64835803a20d26f4c1ef1bd125ae13a896a93ff1ca44ff45f783e64222179c5f705e512b631584ac910b0c2c4424df58082496a440c01d110137c62ec85d3003a159a0e1c1f103850db60f7836c894b1294a0d4ded85fe41d26f5c18329a537a60a2908c9bcb13bc9dc4b29965230323b9c01d0ee50a0e9df82828f3b00743ce4dd788163a12292c58b0a49373e3828598979b037c0f5443f887e2f32513cdcf144e53f26e7cfd51fb6113c7034bcd888a2f3249bc93725092dde7ae8df308a23dd24a3c17d1f81224e15c82a31cc9223e21b8b771fa5220e2aa8019214d18d631a928920dd1f6e9df87da894b224c4a3888f094a220a6e1c483286536f600e87709b3f0a1418f4bc9979237fc73f82a51e75366618c82d096e3443c5b8912b11b5257e08688c48a5f1c9c4af852e9b23349c7e183a12029361633f86b28e17176438586eb23892d465a8851e866f0cc419b4721841e1c5450287209aff1f8c5e08d7b8dde147a6bbc0af016a00aa5d7c185175d20a60a888289ae31b1428f47ef8fde25526b7c131026600aa5d7cd0f03062eba6afc1fb017203e2381c14503ee4e7c08f8703211d35762ea85db19111fbe3f7867d2235356e2f785f10cbe215a6aad3371d0a49a26a7c615215e2f9243cc879266d353677b90351d7231947ea4cf599ea3d540af8df88f1f03d4494878f1735350e1cd8cc69a832b7c56c84f71481345e0c484dc823710dc08d4d15a4c62912681c319235134066c18f031ced33fe8268e7a99ef45ac25d4cf183be029c0a74ceb848e39ba643c6a7190d33a62ec85d30fc624cc37788ca99bb15fc3314cd3968a3d9265dc14f005607ac08782f6993b0ea41284c9b8afe31da64bc2d11bb20a4a648c9ed15be2acc54f8ad915a6050c9b44c8b8e4e450a2d1c56f26ba168a644c8d11265321e463865e990b150c09b4c7d89ea13cc5284c7b8f1e509a63cc019071931de455866298eb19045694c719162517c2b34c6f808e51ba5a4c687169131ae77e8d7f049239b2634c51327ad318e00e8c6280ef00cc03b4c399872391a620cc41199d30f661e824b04aa3b3a61fcc3f1d551ebe3d7824b04aa3c1a633c5c71855319602094ec98c7003437c4c419882337262dcf2104963aa262ac5432755314e12a8cf8989f36bc75582531f39312e6258c451aad312e12b82591cf5311e2a585570cc5311612a8d869883091c6814c3f9e46091c7ce4c3d9c76093c71f4c399da6091c7714c359e263a2c1258fc6986733641258cc69863171411f4c2d8b8a147a614cea52022095c6d44c219cde360412b8f72976b0c5c5da4c1f847a25e445b4c1995b227b42488ad49263014c49881ea982f3e3468183a11f6530060a9868b17f72fec0f54bff955e)) (q (ReplayFast.packedGroup 6 0x341c3c64ca1825e328444182151d4a3e5c1238f1c9943287c1f492e3025e0a5410a8951143e3db413b825b24c20edc05485c9194227b44cc8add15b2261c56d94371d3a476c7778d250ffe2b54a7193cc99433aec8268fd6983351346b59315183232841d08b6e9943365c12c8f869833328412c8cfc96df48ec3fc4b6d93f627dc4c189d513de4d440559544943f4b8c10a812f143e2d6644182f2943f254413b825b025e085414a8b5928923a946928eef201e00cc50f821696b340ec69c8ef91d7a2be67c48a1fa0c64e024ecc9d91fb1286e26194d8942b17fc50d495192a21acc33e867b11024cba4e3c2712499261e50f89ec92a30854097895111063d9450a80a9025e254413a821504e220bc57c82811d0a03249e086150b9217741f18fe7080e261c4e38ad915862b7c6a08a4126161cac8c049c796b22dbc5b689c7248e29d23dbcad9151e2b0c56f87b714810bce1798e4104aa092c78442f385e63af24a8c21512a2289a50dc0dd04d9254650a8275042a20bc0648a1b07d2012c1ee83e712a22ecc85784e114463f9c5208ad9201a13ac56b494395760bfc5854869928609544344a1b825e085450a8275105e3db4138834303b2286c38d86130be64ef43ce82f512064cec50fcab305fe2b7250dc60323fa185492783eb267635046a64a15825e286c1db8215076a28542c0861304e200747b28343235216f40eb93b70ace164c42888a11a063cb41664a1b876e012c13a801d025e20bc1f480c906c61854485879d29e632f250ac2151851276612a8f86930f261c4ec8a1b142a491c50f488384c23154140823f110608f257cc275105e09c40648228920727dc4c189d513fa553c4f7409d813a240a485c049122e04c4059802a892b306448584a7092a2be2639c47d168931561308c7297ff147c428868c9747003ca3d4b5ba4a609da55ccd631a0127ce01a803f1955239647292ba922f4eac9c68105020624a490c48c1809214f629e808a8ca74b8c13b464d82160a4a323c365016e013a29ec0f501de315222fc6530a7a193222bcdd72265085610a887a882349648558400843b17443928866842b3614095412f9572230410a8275043a04bc4c189e713f627dc0fc872b076e0ed45ad835706d22624138928b13e627c43238ba308ae117c48b81230822104c33389d5184e27d25d1c4f521092d761388e8491832ae43228f5a90ef0ae47ab460981de148a10ac21d025e2ae45ad951717462ab455488c113ce3c340fb8215105e28ec43b8b5d154a19d40a28609065a0d0c54e81d704021b1c875827704ca51b411c83691722160c1d94877905e28ec78688c10c120cb41a18a9d03ae0804363931b21d609dc1328ba50a3d18264178a3b13ce2a8c09c811f1bfd08564f3951717fe2ab443b85d103ee1cac27b821506724cd464588010d2a1c343044ba396b62ae46ba882f13aa0ccc5d182b11cfd2d76945868b1d3a420c5ae92490d8e09a428f4d75843a2d6c55c8301105e293c199811d174704e46ff4b5b9eda2ae610e887a94cf10040629148931326244fd82fd13d126261808e82914b5454556421d9d8e087435988198cf619f42a8c8810c2908762a8812f10322aa4555821d13ce3b1c35a88ab105e2a8c51d813916b6047c43493031bfe09544a14877905e28ea10ec68f071e3dec6778e710cca08742c48ed91ed252e482848198aa243647638819105e04e443b89f113aa0ccc0918dfe90ef22a4417813905f621a453382ab1bfd20662a88f6c8c1f383c98045519d9e04ba249c09b091b09949f7436b9dfe3dcc1258e6e85e739441278e7e825f183c27282f3143a0dac5568aa9153e279c39581f70a5a20043a6812f04ea1542097c9e7155207dc54f8aad143a2aac7698d37025e01d42f5908913250dae1b582f3143a3f94179860f09ca28742468aad15522a7c4f381f71eda35cc249880104ea1d342a8c99304e201d48298a8c891b0bcc50e848d0aa23db2249ca1d0925123650e8ef51ed90dae45282f38d6a262430784e505e62e3c55489e703ee0dac13a899300ea14ac1388801151a1d34829436b93ce4b8c4c980751746332a179c8191312183c272848d157227dca5c86b313d219fc4f982f313f209d44c181f906d614aa179c87705e64b8c4c14ab9a1b23b1c17d8ab904ea22a4833899495730bec83894b9157a4b8c4ca872d1572318437a8f3c891b41cc4fb848d1b0a27ca4c4d0751031246e7fc8a9e903340047b64645905e04e2307c819123642347298a1d092609d4836891b1032394c8468a1d0aa3124c138855113f627dc13a898326a220043a681f913ca46c405590848aa309d482a8d24892718e42498aad1552279c7698aab0e5607dc322812f0ffe1c3c91744938c72124c2a889fb13ee27e417e85a10c1e27a484589828aa318e418095031d062c2c3458e9d181a2d7484181f71aea492482187fd100220ac411855111422ffa249c98913f627dc4fc89f30b42183c249898304de27924c4c3012a062c2c57e872d028a20bc527811d13124b8c82a508d90323bd4729c8a5103342347298f6d0d6619fc60c421d80660c9c02a858b1026206482e8741043a52d403c508d9ca63db47298ced07463dc2845c26f25152e8e03a8aab0e5a31841298cfc86d71ffc3f2918506d23f9a179c1f921b23b1c31c94370ffe) (q (ReplayFast.packedGroup 6 0x3f8a685c7171df52b166858ac51b41378631690f69a2343cc9a38a6e994340c4688417b95662b7c5208ca113d903ae075817a9b43413c74b4d119f9e10d47f14d0b9d8a3ac47484c33a07e3f7421c902896f72dec68584351a212cae59884e9165503ae0758da1089630ca6d0c0eb1c263f6a59ec4e709e62cf268acd1515e134c683d8b448c634cf4a06863082f734c40bd8fdf085a40b2318c321063e18c49444d9ba00a406421c8fc29b2b07dcaa444dd830a13726c5cba30451232636388c89abb10d47df440f881e223a449d40d267a41ba2acc8930ab12b1622584331d6d0cc657b8331158934769e88bf699eb00ec6ab4cf19caa501a449c8931d8a0a7c7a94ce78e2a1c6c5a84c79a4a6414450a4c41942a41448354c33886a3f2a207c40f257530b6428856697cf07d46f6490997ce24225f5c315120a2eaa5f3cf8b1d5a0aec6e4421582a61a2c10a92688ea708ac3ef86c7045608a45cd87df0032006c3a94345a3e20d125c3ce392252389c21c8e0a957334746d08fbb07363f8a480c0a11201078e2e2831903c622d253ccb5913e520fe41f84e294574e3c9b78aac93e728ac53c8d951b3521be27c8a4a8f731ee4a2c441d83c20c7a1e7c1f910dd0ad61e7841d0acd0a6e14d82b5053a378a14dce0105363d024b2c6eb0df1250e02981eb013e00aa481c05727f5236604f88d88f3b092c6ee470b8026424a291c8ad24310f562358bfe86ab0f5463c412fa19a04ba17ac4b9144612020a3cabb15520bec4fb412f85ea051c09782f506aa00746748d5c86ab04bc1aa827105ea148c615870b0c29148e4178275019218548578b870f3a246a1aac12f05ea00742918ce906aa212649c86f886ab007432a865b06a9148e17a85230fdf1abc42b88188a4720bc09c88d104e2180c291861528ca3b54385d3bd1895051e0a3825e8cf70dd41bf84b88bef171c1f745239eb23d5467383a11cd504be17a8be7025e1abc33d867d110104be5f3852305ea09d400e8d5b0afe04bc1a885b912ca09441b486b70c72512c13887ef052a3aec4a184b906fe240c42485f713e64cec38545f7a49e4cec2fb494385ea09d400e8d5b0afe04bc1a885b912ca09441b486b70c72512c13887ef052a3aec1c78375120621242fb870b852a27cc55c8791209a250c3858e6c93e74934681938d059517de054891719ea39b42fb8e728a47519430189f30a452f9e17a801d1ab618525b7cc33188121264d489a31316267419c88488f9b05443e64b6197d639423e6c0db16c10dbe3e6836e956b30b450c479d97662e748578a228a4751946f042f585ea130409742f585ea148c3ce801d131217542ed8343140a502a54cc1e519e11b2652782ff14790bd617a879d076e184c36484ba9287362c5b78cc08e1739cc2fb824d1c991b261d8870b1c1a20bc2ed86c885eb1e7429183b11d7637c42ee80a906d2184c13a8271068620bc0ec81db01920f8c834838d0b26240c17a894317ce17dc57482ff156917de93887470e9a1f444008e831fd617dc54c4e7394860ce45754df18f3a0ec4309801d06f61c2c4858e0c8e1700741bc870a8d9317749c685d5076200741b9837916a231a436488808a47148c1c786031bc133ae76c8aae995f22ac37788511be1148e3ce8271249e0e3c3018caf068620bc0ed89f30a4633ac76649f3905e184c138924f122e27ca736ca4b06722c324f9c603195e3b345fb8247110239b4739858713e624ba6f0cf711eba3b5ca778d808e3b166438e4915922a239a3cec79d18950a8e15182bb1bc12f9e5f389a69db71c542cc4ed59d9a093c76d4ecd9e023bf476a8ecc9db73df47b18edb1dab27cca764e6b9eb2339c7aa8ed5006a53b2657ce6b1eb23d546328ed48f3b287c25d8e9d1dea09c413a8989105e18549de90af1766245c14a80a9071e0d0c3ce81d7064a33d475a8cae9dff4ef430a4ef584e218549de836a930307e40f989809d6b0ce41978a3e9b8b3ad421d8dd099eb240c67a904d1982057c6e24ed9867228ea767cf5d209a39ba657ca99159e26a45758caf16193aee2418a1e9d07290c7f58a3899e7490c93880c3152132ae67982bd195539c657689f1092e2bd2729c62d0841394616692d705a526264c48f0c9c8320fc2894dd781be150a183cced02c237ca177c30705de085a6cbc5890cc92d664cc80ab1481127e24f8b5899df2b6c2e88ade96b32b4c4f684a315b9127e5ac84a1093e27ea5accb5913e132869f28adc983311d45374befa8c22fba5acc4ab15e92a16085828e943f433409749d98b064af24a8c37b00dd21a62ff906b01ba4e4229dd133150a146a26bcd251d4a4044a238eee842b135c0f5412f9942254410a812f0a76287c2c086b50cba0fa44ec453b825e0a5410a89510a76328435a865d10d2548c4ecd3751ec921a61f583b724c22b6456f8ad309e63ae48268fd48a7708540978b5919421a3c10a89d90a763064808453b842a2544650868f025e276493088690a763fc24ecccef1ef63b647b0858b21c114ee14a904d0a763af2434c9d91d1d14ee329825b05e60a5401a904d0aea39fc72287f900aa14ec3e280e10e8601eca25910b10d1328610a8ca1144d361650282f497df3a741c28bef0b260bd26bad24d1ec935aeaa48a4296df15bc5b74d4d934a260c4d1899b1a734c2caa44d07a702) (ReplayFast.packedGroup 6 0x251a0cac195173d0cde0df91bf0a2a4dfa033cf1104923a1a012c02523ce009403391af1c1e09dca5390cd24ee45ac1ef83e507d6102c1bb9103066d0dde25794a7219a0ec41c68ba3066f0b44473824c832b0ddc41f402580ce0074012858107ca0fa425d824d110606549ba402584ee0fe40338483071e21dc14a85c91a722db467f8d4d2616009419b832d0156360c1f593dd1b6654cc1898d71159213ac5634d839b2641346ab4d6b9b0641346a84337949635ac526402593fe39cc7369549004a0cdc1408abc9b673f0c8268ea68d931b244ea4d4b83be079471c4b77a2764f0a52ccd4b1b7610f46d9482d852623d489d8e0e87f307f425d8067003a0fe41f583e9017602cca9886e700560dec52c83b106120dec0fe953111d621f41689223030a22d4a06882c94b30b4c52c827687f307f400e83f907ca0d948df900700323f8a1fcc067097620bc18481fd003a2ddc9ed8085037e396c73a83ef2a62401c0de88890b760dec80083f896ef00742888e0f1fb23f943ee827694b300743ee884a80cf2ddc1878067095e49dc102916b09fe0f941f5850b027209dc7078fcb14b22a8c4f98cdb04a63e3c9b98aae94b34e3c52c83331c023e3c08e89f094b339dc4c5406789762964033870b208e43241f483eb076211944478eeb92122a8a52cc06707c62ddc187801d017602cc0fe814f09761a2c52c81a91dae212c76c82671799296625d80bb07d20fac0dd8183101e51441bd8e6b00c23fc2033ca5900ce172409c84bb09063c3413b869f1fed29665bb830f09761a2c033848314b222f4126826504ed29661f283df071e1724786827719fe102c7758a589e1b04e44844eeb86722aba033cb77061e07f425d81530d16019c0df8e5b010a14542a192511112507c9eb4889a212222470740678d16054c28885071c1e3bac28a91091d62507c934806701be098c1264eeb83fa234c0db81811fc52dde866902907d60fa41f1882f0e16411c49b84bb1546223c5bb84651dd63c32814d0cd003a40a425d90310bbe44ec1899533068635c428f81d90dd60de4240888900423f8a818d0cd105e40c281fc58120774dd41265031827224dc557899315562aa46218a3aa05b44eca9988aea053433425d83e5071e09dc1578aad19fe09344b0826104a63a744c48e6e99ff33fc7c14be199b641345f0502194b60ce45985007901e06f209ec01102794006a43840c9ff31c2c8234eeb89763bac8414ff7805229665308a6314b22604aa44ff3851e3fcc1464ff1837e02ec0dd880f06f60ec2685c1fd037607840c18fd3175506562eb913b1a1500a601481949dd73bac25d4feb8206120269cc9fb15d22c3c69c8b0a9c17041c8618e0b05153f9646689591d613f8e9bf824c9fbf2c2c7eecabb05fe27da764c4451d913f6e2de93cf235111de23b81ea91cf09dc1a0826504c63f5c4b4868d08de239a7ecd25d192d3f5e0f1851e9fab058c0b28cb29f9f28ec1968a9c9f9750342108427266e099c0864fbd848a2a8a718c5bd23524e1c54293ce930307dc4c04d79851e0a3408790ea849b09347fb8d788a031404a46426b84d64e1a126cd571c9a093473d4bf99cb639d45fc81bc90ef1a7c25d42af90ee43d415782b31cf537be1d683b700c6445a34bd4130d2e505243bd0f510ee39ba34bc6970d3a407269dcb6506492f0e5e18fc496f72dec69d429b853637ba4d0c10b0515241e4838e31274237324cfc98b134226544d38983133e104c33b8de895032a0457e848b13f52a062448a809f770de423c4f8b87363fa2483cdff120e39fa74bce97089e10d470b4f599f2e3e6c3498f9e9db3102c7428ed88b6b125c33a81450b6a118a01bc037007a355a014cf5900513e1e74b9005087a386a74bce21201610dc80c4e939c5a40e421e90209b43403480984352005218e00992268ac736842b18e970ada3a4a41fc863081906260c4883e928f251c7524b9f8056218c5cf4f7d82fa3e0a7bdc2511c753dc63798b5110a24c32524ca491a293c2678481be9ed3380c70e83a119653d8e70182bd1f9139ae735830e9ec3019c06f4f598332066c6a24de79f7a0adc14f8de69cef29345278a4513aa39dc5234f038e1a39e263ecc7d1a293bae9348eeb1e052e162748b849eab0dec41a4f5383e614c27a0cb13161613dc5274f2d83ee0092685cd0b16a11a8639586a097b318b45ec4f1d8586528a784c13b020a06f2780c035007e32a2715cce71c553bf67588ba29df701248239061020a0c7a77ac9cb0cd13b66204840701b64f025e6c06905ce2f3276bc5150276053c08382f6873f49841cf839d074634221cfcfc5073e34a2687c2e305ca0c6c68781ea85430a846e4441d803a0f24704841d21a91b7e36f8b7c95332a6417b4b9993fe1c9c3968b989cab395428f486381ae218a76ad01d1f920e846964ecd83f25522762c90926ee33c24b4c10b116921b64368968952317ac2f48a909d7f339c23e4ebb9d5e10e475f4cf199e25012758c1b1035607aa748c30b09813a0e99b889320f539ae25d9337112649a272ac7df0c012f6688484d117b2378271cc0a70dcd389e7e2900708724072116d051045a2e42709d00d2026112c7e04e0d8dd61bea336d2310cda382e3199254863707ac18d8fd29be3053c17b4ded88ca394a6f1c6c52a5d36862b1857b0ae2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x94013c6130bba326c2ee804f004e0eb4031837b008602021bdc04f04e22ea41a080270a72184c6f7841d264637e418784d305ca232c3178f5f20fe0dea269cbab10f21afc7b2445782fe06ea20ec04f05a20c240138539264637e41a0861304e2493445a862f075a4cf403180810086325c1bdc3ad11020dd46344027809e37e41bd91fb009e09c4991924d004e49dc18cc3eb0499009e013804f06f609c4991924d075239aa013c04f06f60c3c16a82712646493430983411bf20ea424185c9071e45e417482e100c24e6c2ab87df1ebe2eac0408aad005a10745e680df09b208541f784d3004e0c6422b87b91a66283c5048de5140d0c665568a6514ba297c18c8a5a8f732eac22b8cdb1a6627cc08f82491bb5115e81089b30156253220ec5570a961074a9f437b809e09c4991924d06f6445c475824c86f7013c184861317ee22043098df905a222d41389291264649341d485990e2a495418dd0c90499025e184894e809f247402781fd061e0ec430982711d0a025c22b868b06e625641bd93370a2a147c06f862f0635115e67b83b6812f0ec448e804f04e23a1430981fd061e115c345837312b20dec99b851f0c5e0c6c7af809701bd115e48e804f076e120c2e484bb180a24245568aaf154a2a9c55183198e464dcc33a87b8809f247409c891d061e0edc1d8804f24ee12ec1bc888116ba4cdc309862e809f247418783b707620e3c00e83eb009e17542ed83df140a2cf425d845709fe09c4027801d0c26232c6f6894317c20c645d58bd897c32f649c78a9900cd2f665f08aa295330ccc19a8a5092871b4c8d48633153124764a1891d058649dc1db83b109760de4440861317ed24764a19277076e0ec400e82d1123a4f6c0fe84bb06f6242c803491d85a2250c48e899f8e164eaa48ec2d124ee176c2ea83b7076200741f784bb271a0de41b98ce7123a232a4a1c3eb076e0ec44a182c3009e267c67b81fd1ea9267e1f589430586013c1ef85db07620c2414a8369076e0be41c7801d133e2cf6257837906f6119459e499f84f2120c2128be118f9250e1f585db0baa0ec41848295076e0be400e82d10682184c138899f19ee04c409981ab1285267e1d88bd9022e0fac1db85c9071e00749c6924d194212bc27f899f1922291452889d5147a2f9c5274c91815632446998d6a933f267c4ce4ca189760de47208b5099232bd457b8b4f15dd1af635e8f9298fb27c457a8ab715da4c74a12494392b2250c1264c738b720f54463418d8d12063251fc333065228fa619cc3305922d02619c57f061e2e9c2eb8f4304ca09a47354b418afe0b1496486ef0bae50742b384bb0d0e063259bcaab15422aa46ca89e689232cdc2488b409833231c72a4a81950239c2437cc7d10de2c32600c12b1a9650aa5fec00d0fc606325ccc42d1b952dde39186e2969b41ec9cb4a13969a122c5094b6d82764a8c7f54b3d8312144a595c77f0e6a16ac594cca118652a2e39487251515247e136891f11e92a0e1ba8e0892f70ec4742812e92bb1fcc2b891b68f5b1d04004807a860b1eb41824941a71a375c09b492b96562cf45a084ed1671246e0268cbc911b1c9444645038602140a21fc483087d241e082949a91cf028471248df81b64802457c527173109ae2e0826a89b3028c26c4889842624aa3c4c21112f505260a4878890e7246c648441f8a9e107a41fc38f12b920b60f8914683870cfc0e1478f841e1e3a38fc21312811c0e02488de8b5f0d242d744df89221c0a19bc2f9150504fe67595331f9d019e0338d8e804b0094439853911ce0d0419b858107d22ddc26f85bd22724dd45cf83132a6635c437d86c126fe04fc4af938d01423eec0f58b4512f2241c184883e89bf0cdc211c3e904990cde473834110e60094211833728a237bc1db922321910cde439842311ce0d040128b9f066e440c1db433790e6239c1a0842304ee09942de9139066e0c241688bf703c63f5c4b486fb046e0c5c8d781eb0d1a306434f84de884700942118bfd004a14e443d8f648847239c19b83090682009429c827710e600749ed95312a72108c059802b226a20b46f782d0884754c40df8e75010a401c444913511ea1c6c6398f64866f239c1a080250a7209dc1878b6d0b7a44e4130826508462d1419b4423aa1e30044579336866f09dc5b6826504c216f489c83370272239c187834110e600941c789070e3e177c1898d711652108c0758aa28e3f241c675871e96db0cdc09c88e7004a14e45b68bfda1920eda5b6c30f16da3a0c6694b6d861e0b845d588a51ec90cde473830f068221cc00e8b6d0b7a44e419b80bb01662ff4a284b6d91ce0c3c1a080250a7209dc439801d1a9a3a0c5a28def0a72007448381bb02fe06148068e1316da2cae5958b2c9a9b0d0413382e905ce09a40f5817f16da383c5d74d39960a13ac5854b9fa37e06f40c0937e96db177c81686fb21a61baa473c025143e239c1698ac7905e440a473c02511ce1a5c556487387ca00946f78ac7004a2db4184834107be09dc205853907d60f9400e82d1173e21cc2eb85df075a3dc4132824c90e709dc20591af1c1e144c1db83ad261a4c8c6fc887305260fe4238918a973f0fac2888e0f1fb12db650f8f8105a52b1e012853907d60f9441f8def1211239e50f9385126d20fe4528a2687f312347eb43779c26) (ReplayFast.packedGroup 6 0x7c10092cb027612e428a801502724a8c376810316da034c17a93f118fa152ca44933a8407032c1c7801f04021f1c3b28287223e1cfc48392771e0a4b2a065c38f003e032c101838f01960e7a101c08700c623ea065c26f003e4ecc3cb854d192230ac6148241093e0c3428a401f81960044024826f003e35d46b5904500220124137801f1aea126400880491ffe35d2065c539003f35ac0658045009209bc02680130022003c08b820105f204e4101830b27624304137848304ea09cc00f858f071109ce13a89ed15b62acc56c814304e5080e09c8275061e12f4260868b02a6080c6028c3716f21202065cd6b008a0124137804d0022003c17c8309061a0b24099849f1aea13041018c05003e27b45478ab315a62904568833f028605ec065850106da2b5a602c203144631f46028c2a9ad735ac022804904de0134008800f040209d46c190c10b1e0e34235824d27de227663e851e8b1f15542c9858f048230ac8d788bd1139360e0268045076d35d66ba8c289ad7011402683b082cf07dc0b3913f218d345651d8aa313ce2a94553811f082637f2296c1f702d21d7c3ff852d04621cb458849198cfe2462437c86f1a29353682c80e69a93022450f4d3d88da01aa69dc511037d34e67e682d09a6707c44464d1185d208aa685cad913da2b745598cdb8e563cb2650c1ef11190fd687383f4992f3b8c6838f8c87f30fe4a7d4c0584ea466c10191af1809324605c89169917090411e85c5209531f62e2824098e730141d848b79cea43a445b48c99192352471948c99bfe36240cb8fa8811f4eec46486f880f301e4047873c9537268454281830d962a6c1924c6983064aca632c09b24051ba6374802a986737247088e1d1c9632ca00bc0b903f6005a602c389095e0e325f3c39f17ce4134774944f1a192f9e7478e451a7a332a5f0cd2d203a0e6c7f74bd99d2e3e1a035c06b02a92f561cd8d9c90f30b8c43c4b87a66e054c43cc87903d5087e2c5821e883b4eec20e4b79a2124f444624b3d9b7a3ac2217cb3d1d7610ba5a6cbd504d92d069c394f9116d1ea63d48a9e967b3b242174b2b90a20e2a576c72d16152b1669c8a4e953b40546938fe91c963a9a54dc69912a615745424a658dde2ffa51fcf7d1cf50cc61988a44940b28fc7e749f3a67a4c6c28949d19fda34ac7558e4b203525963d78f9c92b339ec7cd8cf91c963e4244bcf831f3633e476f88971ead253e2c19488929b007469d494384b233020f4c54b03d1247636284da862f0284085831713a122766b893d690f3028418b93331fa51fae67384808bdb042c2f647b9a7b232ea2b1c56305a11ea61998a408e6f07cc82b46d79fb64dd22f6ca8527a2241214cc2990bd91a1654c8cea8d0745cc1368a151e6d19e62bc87368147044405144d58e2a3bca00fce8916f2094c00f40a38146135444e466da06e40e436e8fa88ac707ac08588e68543379c72f82a11cf5157e7cc8e1b056e3a9a29dc6050dad0ca61948335159d142684f82e52945137e2c9838c89a71c9c29840e5839e039220ec6f91db6259216ecc0d0d05013e6ab8db1057a3512013c027003a013c2bf86ab0d4e0b743778487075a0dee4638c2c85bb009c027818d861a2342027c0272a5a009c0c6830b06f64e146fc804f062a2fac5d08fbc809f009c0c694cf06160dec9c2804f0b92120c1d486a905ba09dc9298909166d0b762ec82710c264a447bd418d804e013c1bd83b70d520ec41b484b50966120c17c830b05ba045c09c8515083a063467883f90cd910764f88ab715da4c7498590ce85bb009c18583b106d20edc25a84b30906013c1bd82f91dd624240c6c9e715522a9454d818d263a19e48c285090fd62a9c3d484e70abe0b7454e8279249506364f38aa9154a137c51d404f804e54b4013804f299e0c2c1bd93851bf21a3c2e482f9071e04ac775818d1c1e09dc879828f111e2eaca668b36831b09c43099291174224144478b8719b637545d584e50a4a1072027c027076e0dec35484b509660ec417c838f0616013c09c81fd09a6063470791af04ee42dc2a1813b06b6003c0de8f3f175d063628a81390d1e180c1388613249a37847058cf1031a2a8a269c13903fa045c46384e50356014c45d91391c1633c420ecaaf13ce2aa49b58aa4809f009c18583b70d5212d4259848307620dec1c784d30682107470791af04ee42dc5378a85009d107613888cb0c261adc29d8375083a223c3168550883b1724551841d175634543178d0a8a773bac447862d1a21134e18590510d1e17241a084d31c1e46bc13b83df216e102c5428cf1166d134e27285c90c06232c35b858d083a2e1c6ea8cdb07d634fc6328f631ef1107655189f115ee2bc4985833519150dee1868026831b158c5628b7b00662cac10b404f911e2eac5514027804e09dc027857f06f61bbc00e84d3061e063420e83ad0a76157445586850c5618a411685ff169914ee0c6857f0ec252042b387890a3e102c345853a883b1074013837b009e1bd493b8277003a0ea461944d386f6013c2bf86ef083a196426983ad00c62144040878900860932269c04f06f60074013827705921bd493b8b40883b013c1bd86ef0dea009c1db857f003a0ec413b9277083a0c3c6058669097615741169336883b1bbc428857f0cb20c242b3876118e50dee01392c9009f)) (q (ReplayFast.packedGroup 6 0x1f403f8275001a0c2418588b90d6e09cc70791af22f20c540b6933703160f7c2e3927712e6334a0c5c0f712f2313c079827504e6383c078800d04de46bc8bc830900fe01f400e823b11721adc18a816d266e29bc185818b0e4e0fbc0ea930d097613fc1b1cceb1a290c5638d87170b6e180465d8c15079a0ea41b983ef14de3c54abd4273801a25e462780f301ee03c4184826f04e609320c5c979001a0c2c1848c4f003a09bc07b80f100fa01fc13a8a810afe1dcc95a91f50cd23bd47a1836308d2100c60a400d81e601fc03e80f101ee09bc0c58c4f047625e400e8275062a0c3ca7f84b3118e0eb43568379001a1dca18ac97901e6019c35b8315049920a60678bf687a304341e844698c4a195465d830e86c708ec07983ee867f0074162810b249225d43b94315989e03cc13791a90b8e08ec07b924d11b211a48c585bd003a0fbc18a85df1c550c5628984af2af5062e0c5824c82db18bc0b6423b92f20eac29c80f318de09bc07b80f100fa01fc19f889510520c541b188a3181a08ec187896b10f630a2462cab304ae09546b248a38a7203cc13780f701e209d45a2818b061221e436b8c2884770cfc03f807d01e203dc4bc826f07562254414831506c631bc00e8c0d061e08a44518b4905a2159c085823b12d1228e03389788317007460f88c503162454a7d4315803a0c3418583151c2a1ab40b694ff183e062c1914829875603cc4148c2a912b03cc2ae826f00fe01f413a8c6f067e0eac00e854f17822bb49ff93d1112a08fc29c862d1146334a44ac01d03162252576c0f304de0f6c633433f867e313a559cee304a635b219fc58301e625e463783ab04de03dc078827507b64ffc4e5833f10533d9407983db075614e4637801d00fe20a219fd3750dae0b1419f4a81929645e477987de93d73b1c6bf49e99cd23b3a4bcc0f7068525d60c590ea920f08bc2ab864c91f723ec9bc8a3a91f704749f148f581e60932470c717193a4362462c97911b11a2633e8689061d22ce38a87df1a21049e30d8126910709843dd888318aa0ef49de88a923e9228e673847890a70adc7cb42378042004411b88f4909f160c5db484588a22382414cc0110f520662bd803325bd1e4601882bd16f91dce2bf914d278625fc5d347658b024a7a304c295175618247fc47578eae000a393c29511662eaa376cb5116551b8e83793368547147c1a891f503810a6e14d82a31e6637da35bc1fb00fe01f441a46838d0641aa358ce5312e9163e3f584bc8a5b00745fc4501803a20a473a44d78d56302a218c34103d50ebe23f847b0e2a1384462433f9c6209ce43c8fda8407007c35841d183c2060c5a6416d9a1e2a120b3c6f5193504de09b8447173104de74684311b8d041684e927b2465032e079887c817f17d49e140a78e4e213c62c81cf03960744920407990321aba033c07900ce029c0778e5b0271029e17a807980f2019c93b8917014e01e400e826f05920b0c1868067003e08044b9938d026e1b9c2a1810516823cbc43786ff1fb60932053c0670a660c3443d8201003e01e409b8543271a09bc0778d7480f300741868309052a019c065801f022e080417c80e1026201e46bb80af0352214c02988a300d21b9c54089730a66135c1f483af04e501e6186807924ee1dcc2604079840206f40c0826f0a6621ec6ba4067803e045c10082f904ea13941018309061a0b0c137801d00ce04c40da8771167a05049d883f910f6029c6148f650b9246a47ed8fa70d6e4a6c038833f00f2059c320816d108a1b8a053c067003e080c0988b3d061a06d400e8771276212ec37384c1028206ac08b8511061a21ec137830909ca080417c80bf0b92357c1ef8071014e01e40b391a9067e19040b68fa7108a1adc5bb416d8ebe20cc0b693b50cee27a219fc275161a14b44fe40bf9abe0eac1f880a51855019e00f94210406019c13782c30612032c00f811704020be49c6813729f6150c18f80bf01a614e4241850113da2a3c5688a4115662b0c0f7833f0a3a4a62280c0670402007c09b854301e2034c48b8ba3271a30ac29c84af04de09d41f283b10b1e0e321fcc3f90e5a4bd21fccb090e522c2a033c06704060b0c186830909ca007c08b82f904ea04dc08283f90a0227e45878b09149a2bcc9e58abc8a0321ec280872915d914062808fa10dda1e443b2933f15e11e464ea832d13d51d960a18765267e292a3b2d39f065a2b22376ca3d065a2ac2280cb0d13fa2bdc52893c915810fe610180670daa144c78e8eb482cf27c457890df156d01e613a8b0f13f62afc585814302cd019e00f80cb04060a54184830d059209bc1fc801d05860804070890725f62e6c9c681370dce03ec2a180ef01e2019c5a08cc11cfa354471f8e49069a00bc02a807880cf080407780f1168233e4280857b00cd1406070944f0f210fe65a284bb040203847d68e7f0af604dc5d1854304523b84a2780f119f9080e10183f90a7209bc2808515025635d2280c1b50c110fe600f836da54641ec18795070275080e00f92a302722eec1378203061e35549d884ba8407007c09c81b504de1454483830b0d520fe412640cb8196007c5dd890704060db424cc1b5122d0db6137838f040203e4a138b4126764ecc61540cba4ee032a17ac01f0207080445c40cb81960e3c26080cb0d520c34101826f071e) (ReplayFast.packedGroup 6 0x1ece1ce95088f3b3f547ad4793a596037c45c46d784ca1b5a3c7c1ef1f711dc609c876b866604746fd4769827237ea39bc6590cc2159a366c6392635062e92985c703151b2e2258e208d7700341d38026834b069435d8e8704ae3ed235dc25304b23b2a0d2cd61264e36fa0b4c5830f2e28cc1f940e583e206943b4876b0ebe1d34072816884d709ac1e3468d8c3610f407f93128d1702ac52643c98d760f24998468993e219e64ea812313cd049e3c0881d024d18362b792168bdb03f409245638afe24b4382835089c31194972447f80c24dec006911688f311e412a82471bbd11e66e8824f1b8111be25983b4887f1b2c36394de86c70e8c42a433f84ea27e2175c48f1ae508ae01f8451045509ee9dd861484d7130c21341b783fa06da12ec8cd04f6113c21b902684670034040422b8cf206720e3c3412182008a087c34121820332068c05507423bb2066c067004609bc100822b0b8e034429c92770466033408794cf095e312c0778699077a4acc2aa855d14de462c0e393bd0a3d071e34694a705d606cc1b1410f8456080400e81c7091a09bc63e851f01a214e44b682410a9a019c119802318ee12f4a7f868b08de0b440878929189508ce8cd80d0838f0044010911f01361b32066c295019a4bf45d540cd84ea071c066826b18fa25b428f82e5061d071e43c85ec81a30cfc21f822b00ce008c00e826f040209d406881c7061a0c2468e8c4b01de4ef434c83bd013602dc2aa854d0a3e1a3463b86e70ac5071e5548233038d0346137820104ea0a543b882a1139653740688879150908ce2e88aae838f019c0118e1f1f3a09bc548823304021cb43068827103e200c8588479038e431c27288b718d206ea0e3c1c703ee09744f2447995221cb43068827100633ac727830d218e1ecc0cc9500887f08ac1378275087e0cfc588443f84ea2b9c1198a9517a21e4c4018b0913f208c4579437b8672473219fc26f00460cfc37e94cb06f50cfe21f86f1045609d413789cb0046038462580f3277a1a641f3888312fe47d474a887b052a0c2419f84c117cd10fe13780230df24c6c1bdcc310457008c09fc7af187d043670f879d1b91042e5408dc90062331a011c0f9049a02e40778201021a080c1f5915907d203cc2e4826f0216008c74288b30f1e120c1d881df08fe1252086c0f301de09bc070829502163a1411589588217019c1f180f30b9209bc10083eb016202e41f480b70216008c0868909087e04fc51f410d8906456400e827513961dcc26a857f0bae13842b383b7021a1a2442884790929042e1f5915907d202e403380f301f21724137820104ea0c341848d1d021613542bf896b26760cfc50e8736867f147c47383d50761042e14a915901f20b440858d39267621bc6d9422b84ea09bc4598c1909aa1c5c74280f304020fac05c83e9107e0ec419f830904550cfe10080e10ee2080c54e8c330332295a011c0f9049a008c137827507d602e419f91591166306459e84d50ee10cfe07c824d01e6008c00e826f040209d41f580b9016e456459e8771054226844e584d50afe0cfc17282e306f601ba011c26f040209d454d802301f209341f580b922b22cf2011cc4b1d563e7463280229537007448482a10c5605b43ba857f1d563e7415b8e1e93433b9c4d08a9b1df624223b8ccf112120bd600e8107003e1dc417a47b3952250b23a9cadf15862b443d98a40845708ac3a991ae928732544a18cce980b20ec5474c03968a2f22600c0af0352053e0a7892897f316241cb85a897d7159c37588c70df91eb601e8911255a1eb43c14bd584aa3e6a182c2d506092f4e36e845e883f157420f4ba981f22ea2341c0dd0d05239e00683b6846313cc118406580ca53520c3c1871b3d043e08788e6979f16f489c48dd835e23725d3c29517d505260a482de973f07f45cf422d841e08b200ac0151dad2e6e14a8ec48acb160c5e9441f8aca107a5ccc01d200d078e38b81e296f315fc7a1423183ee12741184b4f91b2090258fc4c11a912b5e59289af14ae2d3c58f44299be20c3a086c629021a159c015842910a205449fe44e18d8a4cac27086fb13c618a40ef8c2d27f9219e0f8888d0e4a2b44621886715b228bc56b4b779d52350c74c4a5994b22ddc71084371b692dde21a844f1a8d2d367f08b4d1ba610dc75b4b4d886a113c6e540f981f216f40068b4984de454207cc5bd22722d2410080f8969309bc9274b41a8a23c6239bcad915b62a3c39b8a40967b2a3451d89e715562aa42f581ef28592cae67387e3097d2bb63778bfc95672ff44994601855641322dbc5b70c01028689c932918aa02841738430950300cc01e8cb290a738644298ea48f2310f43c8497592ea3aa42b78e8a92eb15c42be8fc492bb4a4c92149158afe1782466c27b1d25228e0798088912b327c5ea8dac8e4f4014232900c8d6f094c97746698b1625720dcc1e103b606e223bc6e70fd511a62ed8dcf1101102638b8c0317c9101e1d08d22875f00ac02986e7179e0eba1b0c9fd15820bfc58942a38e2a1c6c15141b187d2009a0d5c01d035606c4466800d050e447c39f431581fa0664226803f025a435c1b042738986503209bc1372a1508ee0c18e0b063d062e203826b081103de23b851e80ff16041db407d9eae3e6c34a8f9e801b313c11d8979003a03cc13780f701e2))) (q (q (ReplayFast.packedGroup 6 0xb1431582e504260332172c2e5068209bc4bd82e105c60b142b4854d169e0bd44498c2b01e61eaa109c2130eea034c0b642e5868209bc4bd82e50c56084c2bf86ef00461dd428f497b858a18ac6688d79061e38dc5a747ab81c230d499d8b6f01a21eac96e805518711eae3d58dc481a330f40688c5a8f571eac6fd843b1f491eae23c824708763c9a382cc3d1871157e09784cd8fbe429a11ec263047911de23b8661099a157a2dbc4831a61157e315829102fe4db40fe85110375133641784cd2092473c23b854d06820b8c89c889e899b1b1c8e784770cc215340fd882f061e1bf446982e3227206ca176c2ed0b2a08bc00d88b4894b4164a1b447783f61332214c6f5085206fc23b91bf26d911de37784b10a3e15fc46586d7049a10a637784b10a3e232c2bf80b907d211dc2528429004e20ba252c62b0ec209da23bc6ef0962147c1f18ed10dea18a494a893b03fa28d2214c6ef0962147c465857f017602cc1f483e3003a1bd40fd850f0daa064c21486590abe1d8423b44298dde12c428f88cb017602cc05c801d03f609dc0fe834304d210a223bc51f118e16dc4288477094a12fc4bd44b18a1e07ec258857f003a175c67384bb0e0a289a258c4b107d21eac94a83e30e0a00742bf86f503f6143c36a81930bae2e946739049097625ee801900d1ff63f045b38f44923f2c5459089af296a2c8a258c6f512761eac2ee86250e3600742bf85d7174a077405c80bb19ce12c40fe92230c9a286448f8276896307f425847ab8c4a007437a8ed1184e520434391d307c606fa382c1fb003a15fc2eb8ce70a1e2d120fdc65b12f61bbc00e81fb0ba61f8c46541fb92f61bbc0fd897f105d07ee4bd801d0dea195432d865d0ec21eac13b81fb017234ec9418f091396061402693d6852f0074382411982320a5a3b0c25b0ab61d824e5c011177d272613293e692f725ec28894ca92f720bc35586a7003a195432d897b1392272c3b08ab505e5272e4e4897b0d564acc17949c992f61aac614497b92f6143c095497b803a195432d897b0f561d8438280cd04ed25ee3558655214a1a9c975865b003a143c28f87010fe20dfc0668089189641145db839e8a77532c55a41c9839214ea408c1c923a1070e0e481c2901b0724a68477783921dda39cc1c90e711c4e0e487128c1307244084563839220322afc6590cc21dd2114c05f24550636034822e81bf00942604079803a01e40c680df0caa174c377856281bf063400e80df044f175449640df831a007403c86a5118e18242b180df00864e6c4408275003a11a4470917c81bf09d40c6860904e222041f183e907d604bc4bd80df045220bc06440df8b2e2e7476c9277044e037c48b8d410297157c6d940df803a02ec05981fd0056037c0a5460980f21a942ccc6271195063603c818d0d4e231c355857f003a19543828d7e831b063403c43839a1a34d42268cb680f30fa413a801d0c260fac2ee85d500f2176c01387e3119602241c18b6528a223541869277267621ca1c1c55704ea184c03c80270baa00742ed80890fc6232c2ee83e307d60e0c1a0830d04e2493c2cc80bb175e552c0dd86d3254613722ccc6090b31242e00e890b05a1166699d8a9e8707184c03c830d04ea184c03c83830e160c2c482438384ea00742ea85db0fc6232c5e0861300f2009c31788810bba0f8c1f580bb22d602cc5d789c905c2166425c84650706345c015828921a927264b8952a934305b45d548dd8562057c07f8437255920561d291a68f7f15fc2eb8c2c8e231354383d3c306a24b2228ec6f506a233721afc39d0ade0d7a28cc05f00ba23720e4c1c919022fd412a8c4883a718b46f0910908ce134428f41c983922f1c5fa8253189106762bc819d21721efc2a0881483932fd40e48c1d048e31220e4d24f01f202a42e487110a3a14640e481d30e0e272c1f1840b134227243a88b74939709c492749a1a8a20fac8b4496b9b5a3c841248ea891073f8c625481f8d2a46e4321416f80ea07d43ff88010ebe1d340b781cf103d21f644183b28c8f003432346358b8a0d4226cc3331bf511ce2e88e788813471c2cc8bea84bb102412e8d671c41102612e8e931c4210d471141059f1200cc96c40a3820a028c184840901120eac013932306824e6c43e90c903c206140c181ad27c2353c873827718f22f941364409820a25aa051c0a3020b003407980cd223e09bc06992030499028e04483a90756009c0519253215e09da051c34112d6010c43e808103be07844d0896b014649dc1a0887d03c202241d481050616085425d4105868221f404483ab004e0c3c4b684d927c1028e1a0896b10fa010c04080890756009c991801d0e36272c93b8105223a0c3c259840901464f82204c0430102022499193e108120322082c71b00860eac013863508e612ec185810517ca4f824e5c34112d621f40f081df008602044d0c1b3019125ae04483ab004e312a4acc2691ab1239e4e280ab14d923365b4822c916f2ca4447922b1daa2dec1d08d5d1b3522be0d48d6f035e014a441c3b5176d21561d283ec8a632b6456f8adb15ba14c44cc81f910aa431c400882319de28943868c750a5d14c656c89ed03ee287456d8adf115e14c4400882304de301242ac4f315a51b2e22686ca87eb28641fa432b865637ea41fc3430d561bfa40fc1f52345) (ReplayFast.packedGroup 6 0x27b4520811f15a5080e5b780e1186a3a5499d92dd13da047c52040b787c6043a05ace851dba103200fc0cd01a60c2447a80b5021e0fa499d801f002e0ba200fc309003a080400f8c01040502d600e8309185602dc93b849907ce02d499d82e9953e1ea48c68dfa816f03341378c2b01de0c2c100830905d2287417984bf02a653fc3e688ad016e1ee2174c30b05ce0ba47428dc3111122f65d986fc91133a4417946bb8d760eb243ac01d2216026c0d481af111200ac4a982630a851e5e6bf85e081031e5c43a83a7001a011c040805f1ede0eac29c8f6690eb1e5c1d5853910f621d2458c061046521d63cb83ab1f2d0f2e1e589488f2f022402387970a9a4ecc0798b4918551f7e36d844f1661049e09389108f37017411947958f2a417416b879b0012087a3cec16312691c6e02688748d930acc34a92aa8d631fcc95581050b230bfc98442338466021a183cf5b0f3a0c1a28dc34303b6433400e84dd04ee17fc2c880250afe1bbc455851b16f22d4453292528a3716f42dd8ed90a35164613b90cd09ba16442de85bb18e231022c8c277003a16442cac57f15d9164600e85df126513762ef855909ba16446a444dd83220d0c0ec8559003a09dc2eb8d8509ba0e3c2ca86ef17fa1ac438d87610c5218ac32c89891eda12ec24083a513d11ac61a181db04ee175c2ca86ef003a2ff40ec8d85174a075c417826d16a228cc99190c926fe3e8482484bb1eda23243644595803a2df22c8c191068607642ac801d04ee175c6c28ba50b922cac05f851f1af6256c363836912720abc5b083f913262a842088aaa817f02fc26044dd8ab20d0c0ec848304ee352426e857f0d6a009226ec483003a175c4f580250dde13745a88b4489bb120c3b08b450c523afa08ac139022a1ac20c8c55909ba175c0c844dd89ba09da0c8c27704d2098410785df0b22159c375862f16fe006400d859506821bec890819100d1165613b82690b222e9437d4591915607722acc02325c513762c885951af61f7c3638223044a099c130855709ba39441a089071216093226ec5910b2a35ec3ef86c70aae2e6c1378261117a49dc2e48aa113262aac55494c504990dd658d8b211406365459141918a0a14440c8435f873a4ce490a835e8587231c89c88d926fe09945fd409785862efc1ba80970c2622c41da894122d6156438a84dc91632efc1618375012e17540138b85178e160400e87650a722f044584097804e160470791af278617848a68b150ab20ed404b93848ab325b425d44dd977e009c5c282c3178e01342c083db003a156409c92a321ba145426e8bb90baa45ac5c4861326521c741214b899e5e33c44954559977e009c16185810ab22ee44a0c027009a0f6ca9f8ba304e20d044a0455986ea2efc0138b8505862f1c2c085590a722ee435683b511632d1499182711ae9156601383ab22d60c343394375977e009c1618bc7009a160400e83750baa184c20f87eb1162442423ec08525f5107e0ec81e51cea32121bac027170a01342c083db003a4dd46a58f6f00490b0e5df8027178e0e945c282c306f254b40138b85009a160400e83750baa00921bac5e119ce159c309862d083e11f473a938c85872efc0138b85074a14e435d8bc7009a160400e838f17a2180c2ea837529062f0489c8b85168a2e241618559173e21ba5c4c34111712e1616488d08ab315646db8eb9206a34d477b802f0cd10dd65e88613177e009c2ea83a50a722f1c026858106e90df65c28b8886eb0074138834117ca0dd41be8b9912812f962b388ab1782334a5e8cbbf004e0e942c083db26ea383c8d785e121ee3c3c7918276812f0c3404b4bc783622efe64881c6974b4b8c37a8ba513ca35225d2c5dd0bbe175c971801d0dea2df6499802490c7098463c46b98cce4dcc710413590c604d231dc6710d7218ec391856319052dee0208f0094fb00fc01e90f08ed329f43b44b759da6403a2b9c57312212da66938f8b20292d9e6788bbb055d2d9689c88b889e313c4819844f1c512cf659e901693430a544d08936967b47b47cc4b2989aa22ac3df4b15804e2b0e1f29276838f00340e34a9d819a4b8a54dcf9d0fb31b6c7cc427d8fb209f254aca9109aa147a548c5dd11a12a1e14a88d0950b07f49114a81852a199c9c781391c4129be14a8139175500ee1f28026806b00ec01a804119290aa630e82a92889244e5378913195529be65f8bf1195128fe12680f9189528d680b86dd203120864108b44946712ec50f4a258a6e12e2258c01d0d5e33a4ab941ad803a24ca0a7d1c709620c4a05ac1ad016a02bc0a7486b8de2147a06dd06901b621aa433c7e3117917f65268a4313163b3452540bf8bf202fa2adcadb15be26645208b5910cd02fe2fe825b0ab6215c543857f017d27968668b4a93971a4c01e82bd122246ec3c08541103a4afa4bec435271125ee34f827680bb017402f8efc90fb35349a8468991f61a221d9c3b30b0621f2381c1af0e05134e82c84d292bb1cac4ae48e982de14aa1ccc97d1b460e646524893994e325412a8c988453420411488e92455218606483888f5700cca1f441b807a106a278c435086e388220dc9110f061d643be87d3057a2df420d84f120f91dd604d923e86431b1c19082650a3d0bd6a06886085cb0b1443c8ee684270b14315834104de25ec18591c90682)) (q (ReplayFast.packedGroup 6 0x944c482710c2620bc9268905219205c20cfc00d264623540128271105e493418d417f84ce09da0b8c2cf1be60a6c63584511545059e0068ac682670034563813282b317542ed84ff0da62e42099c02d07560e3c49b8ead209a3f2202ec05d0f8d00b601692a101e24332016c57f02661c44950802d01e302fc0068026817f007c044402d826600b43298159011203e407880bf04d90566006851a826709d400e802d0afe17742ea80890c260ea4455846911021f8c62340e18c4a166205cca1504ed00b6016813301c202e2099c02d273615fc95083ef0b76178413a80e1011100b6030823300224ca4016939b12b2083c37a88d1052a04cc13a85d50112059c32f838f0d1e161c0ac8ea925424e6c0308233005a004499486f5041e234414a89590266180c13a808902ce17541c7868f0cbe161c0ac85a31d1505668dd896a82671bd470784d50a3903869cd8959254215fc1f780e10b761c8454a40e1a73611fc950800d004e0b2c3158061046600b49919329071e083c2bf81dd07de16eca4085e10b0e180c0708d63125e25aa070d2a112d624bc68040b98dde0184266826f0111029e2688467119500ee32682d0802b0054585803b22d6293a01dc0151616064c01d80e1161d00ee00a8b0b23ce2c4c39285d1067249dc57a84e509fe2c140bc9237108e1db416d89fa802b0054293803b1e822c4c52780a7161e09d44d380b7879e30bc0e681a30ff9029e01d8b13002a1c34527403b802a293c1de803b161e005452781f3014e269c05590d10ffa20043b3874d01d227ec0e680b6814f029c01d8b0f002a293c05c8807034d02e64fd876f04024b8c00f80cd04de003406990c118ca02a48758173016f479457a40a78a4e00ec1fc8015149e07cc566817715ea13d419689fb10f6047c892403b84ea269c00a8a4f015607cc29391ff15d2031493887490e9a1d9c40081c3160a2b14a7481790a561c243bb8159033d005600a8b0f007620ba00ac0b7162620bc00a80b900ce34ea00ac0b7162614440a7882f0e5a180c0fe827729862c1400a8181030604cc0b580a71e5d05ae13282430d86147a099d4c3160a09dc288814f11da02ec0d4880f0a7609a413082250a3e1bac2ef80a71969005647681bd037602ec059813304ce1f7400a830e8267045c17c88ed03d61b9c4fd888b15f902de0b88a9704de269c0fc872d03fa23b44fd80b7015202ec4468c6115d22b742ff80dd032a102c2a1817f07c206ea05bc171152e09bc4d381f90ba2180c0fe852711da05ac239914b22c6531c2f185e9065e2ab45748acd1bb204c40998195016e2b720b8c5d1189a20ec56688270306200c0b889a7250627ec27281f7218d05c62f581712abe02a427291be82d713cc57a40a789ce2bd201dc235014e09c4142803b09ca46fc1ff924f117900ee1428275134e23a41ff803b02d50ffe1388a85237e025c77f428584ea4cf492a91cf160a1c5c58984e90c2a009c1f483e51e5d08d61388a9704ea269c57a8acd046a13bc3fd90b10f621f449d483ff15d223a49638b13065e45ec7858507160905ae29388e904e224cc5898af505f227ec43d84ef014e1ffc400875f0e9a05ac5569373066a04847108fb1093206920b5c1f911da132455f814302d6045c54288d305a202a405d80b307c20a14938802b11be2ba2499cb1315ea18e433389fb058a0b249e98acd0306114c46948e98a221774a6582710dfa30c465a43ff89e6139c5898b0523423b4457483b922b60ffc5878271152d13be293887b15ea27ec0fb8231286e2c4c587852b09ce2c142ee90a4893f1ffc3fe875f0ece05ac0e5819e877b13d457a40a793f609d45ee808915ba0be44d381f5093e45ac5858a1d02de029c2958b1309ca09c42ee86fd106a0ef45b7449f95ba09d44d389fb03ea293c57a849f01c22c2c27a88e882b305644fd41c38bba1414a5540e1949e2bd407084f909de2c4c0e18b0481c3293c0708179160a13fc93b41c38bba46d2070c0e123ce2c4a070caf5149e27ec08f8275134e08141388539152e120c0558339038603940a28bdd26862bf205bc3f91616242c07080b705f22c7a485c9f913f616844f6490793f2269403a8ada91eb51a454f470d867207cc27b85d108e61c3489348dba63647bc37c48c980ae4a02449c9c70499222604d93f4906b224c99089428f7315ec2bb901e8f5f160c26b453b8a7610a4189913b1d8624ec161826c8a77471ca1d81bf127614ec13647a985620aac6fd451980861dd428c887486bf15bc1af470187ca025a33ec4e507dd17d62fa80410072364a31dc67d11b517d667a8e8a8a43101400e88ab0e0219aa01ac0351876330c0178d5289bb21fc28f44a7803a38221acc62917290b6600880190a2a20d2101d0cd09b907fe3528bb8821f17d42f9934681a318ec40440b7894e05bc90e40b583fe14340dd401f803e09bc06685c701a6319420c911f021d007e47a87a9021e09bc06680d3003e02d4033820303aa02dc23c801707ba0342101c067002e1ea4033810f0f7211e42f1826f019a034c00f80b504ea03441f38cb522b250ec0cc8d411cda2a646758a4d13aa1ebc186852105b103465b780e1186a3a5499d820301a227b4520918d00aa047c1ac8e468f730fa499d801714820ba419c80cf15bd1ea608780671bf625941f4933b002e) (q (ReplayFast.packedGroup 6 0x530c58184e70a5605bc56d88010e9a14440a7827701ca2b9c93880a9037a43a40c0816b1e5d03965818af3002e25ec443900508262bea05bc4f7016d033e57991e713f22c440728015019e4f94a538abc81cb479c5798b110672005c4d284f9299e2b6c4fc811f09420392067caab023a064c5404017a5c60bc458480cf1622005c5268339067e0be48e68af285e3033c5888017149a0ce419f90cd00ce37ec08f8af281df49dc5844017a5c6007c0068067002d033e19f80cf15562bcc09082f1105e09bc51f8067003e2a740778c651bf6008c23c42f1949a05c61998768819f033c00e92e305e209bc51f80cd06f2007c18480ef2916008ca72882902e231948c18bff05e61b0c37583a50e6e16121bcc06725c50cc61c7833101122e721b6d34118550cc61c78b9d003e25e2061c0c312b9009e0118026851b1714480425d985228641794213a206287a0eac25d0d6a00520e3c045046603d647588a2816339441464023a5c6071c1f18023042615649ee81d4804700340588a17004502c613a821306f20fa405883e30732025c323836d0aa603e407780f5019a0cc40ea88df0dd10de61bc839987d6071a198cf99140a0cc41688309081d0de61b680f91e5d0db61b6827509ca025c32385531c1e03e410081c707c6008c077916711be0f441e4436d89ca49dc524435b864a381c4a6435591f619e2109c00d04260edc1f481c684270d5400e86f522b2084c377857f0d560db42eb81dd06b618a418784bb04de35521b6c3550dea456400686ab003a084c377857f0bae0d6c1878c7b17b50d6e0678e2e86ab15fc13a801d06aa46bc7078c870cc50d5613a8772856b00747064107820e49420e7c2ff0f1d052691084c7020205220e2c3ad005a0ec20ddce0f229d06d653689c516be239c5ab8ca116c50396055807501c9068e3a98a8e830b275c549417f860200520a6c1fd030a021402981ba8277209436388a10be2318a098c6f10a2504ae0fd85110d5a21fc37b410f8fd21d3c23081cf038904262aa835482072a6c7cf40afa0263a9415c8f9680a7014ca8881a9035e01245dd80af2896221495188b902764b2c0659507020607eca6486a702120edc1cf88728213253c2c183b30a420e32081c1af009202bca258053254604eca8381a901962eeca8881b50256243408140af8166012405792a30212014ca88801d035206bc457873f076a28747f383091a15040e7528f971a4a40348098da1200600cc36f40af821e06bc0d480cb0206014ca88801d0092045c17c80af143a02cc457890f1fce2b5456c89ed07f2222a057c10f015e06bc0d480cb00a600740d883b5115e026c09f40af835e06a40658053003a02bc00f88af0769043e0d78049117204c407780532a220c3c2db81af009222e428a8103177600740da810f029e05fc6f8413180a6544418785b7035e06a40658049117214540818bbb003a06d461392350cce37c448682671d0a0ed45ba410f8cce2434495900c8207014c024810306da043c13a80491776014ca88801d035206bc138944b12a6226409883b5016622ba098ca1d05e5043e09881030092014c00e81b5035206bc1f180b3075d040e0d781a900922eec0818515117207940a6813b021e18520a6c275003a01e42ea85db07c60c3c5ed8ed904e22f32081c2c9052a06a40248bbb00a654440da82712896254c5a282f307d20dda029c10300a606d44b94103820606d40d492828207040c35480491776014c00e81b5035e02cc0a6854d0aba170c19b84b910aa0f2c18687930bf21b3c55a813e829b040c02481af28962d9409f410380a606d40d481af029a040c0d88a2482070124077830d0205053625e92830361014e02481b500a6068c00e86e7013605341ad8337056a0e62029c3370092014c95183790733512c2604379835224a40248053035e07ac08480d51776254c15ac1b1027d014e02481a9125206bc45681eb066e00740298919090213040d882b50fba4cbc13b42b580a653fc2404053835224a40d788ad066e00740da846b115e014c26083a5004e21541b983790b7e0f5c15a94c325fa1612029c049035224a45dd81af00a621d4aa588ad003a22bc09d81eb036a12cc3558399077a28545f684151736152c5518a9f291222da1dec01d115e06bc024879304ee101403c86148733099c7424337836a49da175c48f24be32b4175431b82d609b218bc62b0c990bde34b801484bb3dfc19b8f6c81d703ac5f1825c85b702ec06a429d8d2a3ab214dc29d0f29071e0e3801e850b10d420d415182a22542050c5bd0141068e0ec81a2847b03cc86441718a9605c204fc09f047908d6214847683c301043d540f183c203c2087c275021d0196164813925fa10a4355850f097653fc23b830f02a60bdc852929524d2520c0f480650e0630aa112d255030618cc18f420fa276256a0f9c681174d072600e841c8387181c0e441a7976a25a20d1c1e50a01067e1cc8b2e82e3155c54140f183ae0c5a053c6130c5a109c0538ba0805b00b40788167875602fa016c02d0267022407c88a3049900b601683ab001a4c8c6fc813302ce0b4c0cf81a30e2e24e44178905004a26248648271249a05c20d1c02d02ce067c169800d1bf24c8c0d1882f10ae0d0c864890503ae0c8c44141a3805a0eac0998167033e0b4c0068df92646) (ReplayFast.packedGroup 6 0x33e50e8d0b1d4a3e5c1cf80af87d2395a03dc6130746035c04480ef019e287469288f500f602ba077c0ef019f01e430180cf02760932077c4c101af184c1d180d701de0c3c1a08027074a06c425d8215179e0932077c613004e160411d80d7074a030c4b6846f0b72090436080ee848301e400e8567076618ea11dc02707464c8c13883e9249a093206bc5dd004e160400e85d511a22f0443d8a2b2025030e30980c307ca009c1f58603049a09c4926938d019e130450e8a268187090430183a301860f2404480d70b020c3406782e90d0a515206bc3a30792030c03c8603003a08ec2ea83e507be1f8c46580d7019e0ef21e7d4550d6e49f2067c30d019d0ef6044824d22720a341a08931073e0c3417440d7a91e035c449423b879208ec06182410c0600742ea83e50fc60cc438e8271061a033c3db423b8142030c03c824c81870f241d18089077a090400a8a1d04e20c242b08909018623d411d43bd861e0ef41f28027079e0e7c68543cf87ca009c26043c987ca009a1dec3a30791090630183a3003a174c2ec86f30dea242430988cb04822e445a8830f04e22fdc4598bff077a0f26016808907ca1aea1dec10b168a12ec8078ea51fce19a477743b3814209321d7c05302710e8e011801e8733108c99d431b8bbe2ca446683132a660c6a1c9c6d50d710dee971851b10910de65c0898113210b6613b82d90b7a231c2dd867f0d06080a16cc01d04ee16544f286b483a320bc16c834f04ee0c2c0e888630321074616c834f03f609dc1a0801d02561aa44638511227614ec0e8805303790d3e0fd94be867f2d3412b8a5885f7331c1298c9e85b3180ca2580ce848317642e98866847f34ac12c8cf8847733e41298cc682830504231417795a6267403a89f082d733e47cd83a31f2d04f6246861481872aa44c980c3151901ee2ee8560807f21049f040038eb6000c01f85ed02d6111c03d8785181e398a03dc07b0eb6000c228803f0bda05ac7a4812501f610ec09e8785047605dc01692e509c2116401f8c0f06ae3a547338e3d1cba0e4c1a79098847703ec1ab8177047639946088f50847700b4267939b07e105de7a58c111cc101ee3ad8003007e17b40b5843b0f0a01ec6718f4b1f12398203dc75b000600fc09280fb08a217b40b58f490f0a111c3a1843b001201ec6728e631f123d3a0b5c7430f0a1d6c001843b007e049400480fb047605ac11f817700f713841ab8c0f1d1201ea0bbc23f02d608ec01f875b024a03ec004800308761e143a18c0f02ee01ea11fc75b000610ec2238785047e303c757423f82d608ec01f875b024a03ec00580030f0a4f7c2618447022e08fc2678c0f1d4209041628a1e8483332c315835726063af42ba92db0e621ef48ae87f8847f0d5c607897682d708ec01f875b024a03ec0018447027a045c1ab823f27be05ac120897705b23ea412a8247206e3ca4a2883e322d10b666db82531f5109069ef92e50c56134412082d9185219fc96942d998523d942bf86f511964dd2120c62b01e62f7c864416b8f0a303c11d8357005a3a5401f875b024a03ec11f84e125ca1164004813d04823a6c7608589072605aa120c75b007e049407d823b047e18ac5ef89d4847f1d6c001843b088e1e14751823f048200b4608902e84833044811423f84aa30447d1423b8eb6000c3c28c0f08a23ab2118c0f30ee905de66483a11d6501ee01f807b199a33242b792e509c21164662858902d70dc400287bd29e104f6226800281df1aa425c8bb9012e180c07780cf0d1103be06780ee827704ec2aa855d0bde154209dc271027605ac3428241027a05c63448dfa82d7121c0b5865b0d4e38dc14b8271114208fa0b5c48706161ab41a082711c6255ca09dc6a902d620940b8813b0c2622820b8c271047d05ae09c868901df1a146fd40cf802e09c406780791dfe005c03c813e819f005ca54882f03fa09c416c80cf1bb20b6444140cf819e220a072c1fd150a014c87440cf84764fbc4b88c8a802f03944fc8af3002e2af40a1817115560bec9b48b09019e293428680e513f22bcc00b8abd028605c455582fb26d203ba00bc177019e2934a54801702e227e45798aab0242039432486d50cce38849c289a503ea005439193ad15f6128c11881771f5a05ac682423181ca05c419a8aaa82ef2c244fc80e502e22aac57982310ffa1d9c2798017134a0cd4281814f002a52a4526417181ca27e4579817102ee0054320833f16124f4c1408aca867f529c0b8417782e205dca538b0882ef05c407289f915e6005c4d282310ffa1d9ca258281149a3ad40a7417181ca27e45798017134a05c400a817705f24334a258b09149a08c419c90ad029d05de0b8817700290bc6029910a82ef03944fc8af328965534526837b161105c655e80e513f22bcc9f287b5149a45ac584416b895e241a0a7c4f901564d7a072c9f915e62c440728a4d023e005c4d281f5019e2c248b784f5029e075c0b58171002a20f43ff87fd0ebe1d9c0e78abd25aa2b2c0bb868b23c905c60728a4d019e005c186895502df0c3432e851b169652ea0b5cb1101ca29340b589f8829f2c440728a4d13f20d0c0a78015292605ae0b88aaa829f0be458880e5149a2bcc0678b0909ea45bc4fc811f002e26940fa883d0d16127a072c9f90a1e45bc00b89a5124607d45798b0903fa))))) (q (q (q (ReplayFast.packedGroup 6 0x3f147458033000234241c78c8f066106ee0dd83eb0be906ee0078f5d1d160acc7e281a31e260984772858b04b62f3c4ba86431ef2207c3be838f0662180c82e91af004e0f7c20c8c8e836b068c789821109b9068e0d18f8283632f0c00a41a3848e3a2a0c8c023004906360318232823713542bf8706815b493c2fb40918b024a7c696819107ca0244659844f1a4d02460c8800f1226331c0c683e507b602440568cb31a4e046c1298cfa815b348465882851a3d02461f48191001e244c663857b031a0f941ed8483012234846588197175a337c124940d19ae45a42de880511c902460078d271966024469f89130af6085c3c187f70e8a1d643be8731032e02b45d68ce1281a130c1e184fd09f61b648ca419f874a2b4a0c8ccc7001e33b40c6858129120e941c783e507b634b401c857b0566085c3be87810e6220740c88d1b1a32344c34a8091237614fc2a083c718be13b4325419180721b24694418d87d2327a0c0c4c3078104161cd810482f71ad434b8e59155905de2de892c82df474c21282cc82b309947eb407b827201ea09dc13f0d32312a008c019002208ca08ed3eb023e048453041159a5e32e2088c1f523bd035e53e8dc6819f1ea4826403b861200ea061c0c315e2033c52280ef061a035c00b8c430156044482d817715ee146c4aa411181de033c06184e510de19740b786fe81df033c52280cf02721a2426c8aa281af033c4c780c3139a035c4e7870d002d035e06180d70d8e03bc0b7893c81df033c4c78139124a13644d940d7819e263c4e080d71382033c4c7865d061a0cb41bd808902ee33e206bc139124a0cac4d940cf933a033c00b89f103ea512c417800f15460d3c57b85d1066a458c62e84e5029a2bba067caf1018745acaa68a4513e2030c08e8aa2818704e48f38dfb018629fc1998b30818737ec19a9020817312d4abd9408815f19dc17f86a0814f003c50f40a1819236e204bca6114b6139c52f4085838235ea041c207041a397a02fcdb1054e355a013cfc51dca4e04684400f801e479c02f801d010a46bc0138c870ee5009e007927700be003c04280970d522ee42c08083235e0e8c01381bb07d60f7c286830d027209dc2058385066229e40da89f0812f14e4007408580be46bc013800f074617241028539097a49dc8b583e507d6156c13b8331049a454c23582c280f728ac3448e2080bf003c29c802d04e2081403d83e522d617542ee802700be0cc4a2a8685061a12f42368b4f0731017e0138ad3001e17742ed807b0a720814309805f04e213fc1f583e522d6175401383a3010a493489c938d12be29e2042c00f0bba176c03d85390c26017c27f83eb07ca45ac01383a3010a37b453c8139061a0c240bd4085801e09c4042807b07be45ac2ed85dd004e54fc04b81df06b6068a04bc00f0bba176c03d85390c26017c042916b0baa009c1d1801d012e04e40e9830d0b1d025e309853909fe0fac1f2916b0bba007453c862d0c6250340538b7102b20b440888114810b01ec1f583b280f749dc007405f8d5631da013c00f1586009a007c05f001e009c0508422801f0e8c044805f01420c64007805f00f60e8c13b826706820284042933b012e0c2417382e1115a212c1508a9e812f01ec02f80a10746025c007933b010a25d413b826904ce0d0463c8191235e383c87d822f031a22b442580c9175e039417682a119fe02bc7458ea71cbe0c546e440af848e33646ee8f131e3e113447840979d523c841238f9a810b0ecc02f400f80f6017c2c083e907b63b640c88bb907ca252c00793c680bf0214016805f07460224042c097018602bc03d83a3003a0d0404283eb07d20f8c13b833108160e642de82652272026c50c831b1262060c8d78860810b025c061808507ca0f3a042c341012e030c057807b019e06fc0728085037a06045f183a3168202e49eb40cf80f60e8c1e78483002e17242c083db291200a42fe898b1496102c0fc90571471025e057848300f60e8c00e85c9004e0d941d2858107ca0fa413b834124a614b42fe802900ca083c04b40c3815e120c03d801715b21cb42e483a3133250dc4008823251e2a3c0fc801d2a9250b456885e324a6102c06e8a1507c616ec1ef83cd173e47ac18d8d40815f017c05780c307ca0fa403d8017074609dc92980cf12c62ddc129819e819f172456c899915a209348ed8b9f16b1030e03d8017074617241cf8ad9133209dc9298ad10bd2476c448955f01520ee433e40af80be01ec1d1801d04ee02bc2ff840b01ba28541e683db07c616ec1ef8b9f06360e7c6a091ea815f01ec00b836907461724061839f15b226640578ad0818701ec1d18277068200742c083e507d209342de937504ca44e45cf8d7f16520c6c00a8f592a66006446c8a05070e054c067405f80f60e8c00e802706ca16041f283e904ee017c12685bd26ea09943cb8b29004902be396841080bf0e8c03d802707b609dc2058581076a09dc00e85c90466017c12685bd04ca2e7c308879722062d1401485fc80f702bc016807b052a030c06b8d271d4e40547c487830f86306c7e183e923d5035e05780d70982177406180270e020fa40df886e81af0c3403d40af80f60c3403d80c301ae21ec00a8f59052a3a94057837681af0e8c13880d701121aec5d4842281af01ec184857f0c26033c1da8caf18ed) (ReplayFast.packedGroup 6 0x214167829f04ea23d404842e184ea003c6a442c787d240fa153cc2323750216042800f05962a42042c00f059600741f485810c1e175c04286d704990a7e0078299054e0a5414f860f085204e2153c01d052a003c309829f11560a9c6749300854f184c15342c3801e33a464442a7852a159214fc00f1cb1068647c81a0824f15b430d834d040e0af4a3a8791024e1df42e593a484fb114421c8e1684a73b542288f6884a30004219844b0d96402c9538ab884773c0c29741778ba22c32041d03500fb168400a406780fa019c417407d82de20bc8b5800f00ca020c03e800f04e205dca258515215e3d820bbc00f003a12ec2608465074a42bc2c2861527e62eec31b4083810605be029882e810707f42a18083289620bc18585151a7a227c4414083905e45ac00780831d6213041d283f6810711b425d407d84ee098c61540258002074c01186ff0932312a011c07d010605bc2ee83e50626008c00786af004905be03e8083001e05bc1d581b482df01f41f29277001e287c080c00f074a0fa42c0808300460f9400e804d020200942ea841f09761fac6738b6d08fa52ba080c3e90b02003c14f40838b02003c1c7871b07d208dc0bb83ab074a0384468868f0d4a233c32b816f177222045b886030b0e003c7348083049a4ca40468f3b069a0bec11d8d571d523a6472f802f0b56015c08087328477094c3328dac846f1774011800f0a3501f611b800f004601f411d85dd0a3508ee124817680fb08dc007807d002a0f9400786b512721bec1244237846e3d5c491804d027e14f4625423798960836648820c845f20bc48b4215893a2bda108c1d3071e000436a8211045e0eac1d2823719f23e6c7c882491f3a08ec2c182510d1e3e6c2b58f9119f24c5c40d87850b120d2436a8e7b040e00cca1e85cf052a0852128c58914424af43338f391f2a0a541648f571cf600cca1e86650b220412124cf9b074a3e442c483ab19f20e3c12483ab19f20fa46c3802f001e3d5c1d28f911f360e3c73d86c901c23e7a124c00f1f361a3c73d8665052a041c73442378002074c11782110daa08dc124827d0b020fa4128829f8fde40ea128c04d07d2107c2c08249074a1b5400e871b0d4a51dc5dc88c711a2356c32f8251105e09c46c5427d842208bc11b824903a61a3c00083a507560e3c322829511fa095480d8d2b1b2e3fb2124c00f0d56081211bc2110daa08dc00782050592199a11bc001045e074c10883a507561b541c7804d046e0384124882f1979092636a8241905e01ea070c5810cc6038496442378daa081447f88fd0b06288495e82ab04aa406c6958fed1e8e402401986b0845f084400081d3046e08bc120825511f9090611b822f0476090416483af189509060408a1e847708143ec8f9e846f003c36a81b502ef0fa40bb86270c4a232c7074177803a3374126800f02ed08be36a8f9d202208142c18eab045e0b2447f82370cc6502480b882f10dd08de10282c71e8e0a5480b90110daa18a432b9009085608dc93a94a5104227c41be845905fe09f211bc53910dd08be10285830daa19ac117862b053e3d1a117c583202e1b542d686670cd64024a04842b165a24ac27b94a514b508461088000842b160c333866b0d1e185c962421187ca07020e9c001009a253c9d9821503a6070410241d3800201349d981c1009a4ecc625804d2766074c09f804d2766406c832894f16ce52242a6821102761eec695825b15f23bc20e9c1d3009a4ecc4a786ff042a52242a6854b04aa04fc108913901363244425915316ee2b7a10ac94f009a2d9ca44854d2766020467c8f9b1cf63e747c4877d20ba092c78382151b0e04ec3dd825b27023b7a10ac2571f39074e4a781d3036908460798518841b003c09f82f11895074e007894f0a72074c00a8a1d041e3d62102c6e11469074e007894f0a72074c102820d041f3a9412a9010841b253ca3e8494840b02047cb8f9f02d63e642208ad283a7003c0e0c3e7189506ee6968fef1d5a041480e41b58d6a0bda0d8c56b1d55068e1d38a1e81f3124450740a58136124c44e4079801e04fa006c00d04ed009e02388b080033e0c745800104aa3f1a000cfc5001e3d74000869d1f8200b403c800f1eba068c78980a503621df482e80f904b6098401340f981f2003c92682770032157a000c001002906c67e28e8b001e3d740d18f1301f225d42ce82171f12380c2fa85191a11029674582ab1f0501e6000800f03621c5c38a80011af6326a000cfc51d16003c0d18f1312ea1a3c052800112721bbc26a86270afe180c03c87890bea161c2d2881b0f0a2a1c10b40a5801e1234309849310ae02942bf83ef0dea4f0a000cfc51d16003c7ae81a31e262f3c2de82110002493c92685c70a3e17d400c90690fc653dc2bf8fb706621b247e4400183463c4c007821100023f241a881768003068c78982611dca096c347800f1eba03e47e28e8b05660004a28937f0bea190c7bc877d071e417484080268003003c31c86b51eba3a2c1598fc503463c4c1308ee50b16096c3478975046e06d40dd8fc3000217d43218f79103e1df43c083310c06417440e91af004e25f49608fbe8003003c7ae8e8b0566068c78982611dca096c3478fc5179e01e48d783e3083200043218f790efa0e3c198905d191e009a000c1a31e260984772825b12ea)) (q (ReplayFast.packedGroup 6 0xcc46ce8d570afa00a464f8057077500a6014801f06ae355c2fa857d0182360418082170f061f0c0208c24809f01143cd4041803e0d5c977801f009e00a46ab857d06ae17d40608d810602085c3c187c3008236a41988c1300a9013e00f80291aae03046c0830102f9010625584a31be900a60148da9009e028c6c0801f005236a4020804f1aae018438c8d45008a017c11940619b5a355c00f805f0466004c0228d45056210ec62b8da709c2367202fc01f06ae17d46ab8dad003601840318331054e0a5415891fb1a89015600f8d45089a10ec6d58da7258211942c68850808303046d6804f005236a46c08d57006f007c6d8857900820acc3218c570efa1e046ce881d075200dc22a84651ad20a6c2128d7c809f030400f835725de355c026cd810c02361a01bcdb1003e0d5c6d38871271100a60768165193e058c6a2801f06ae17d46ab804508fe36b46b4839d06be3de421682952546369a011c2b91b0d007e6ab8dad0ae2007c6a28037000e36a4625800f1b021a740b182b105dd001e003801f8046364a004c583009a0b2435581390546199c5b68864800f364c6a2804f0b064a846d68c9f1aae15c40038d9d112a015c6288d8109ae35f415280fd00ed001e6ab8d931a8a013c9508c9f1b5a160c40a83a5002613846d380ff000e360426b8d7d054a01dc00f8055086e35a46d583d910bd001e6a2804f1b26205400984e11b4e03fc1d280091b5e36b46ab85712542327c158854511ba01dc3be8dab000e015439883d91ad23694a3085b3078900266a2804f1b5a355c2b88d932542327c0078d810562057c00492f707ca00a2027cd571b2636b402f8127052a041c027405f9b6203ec6c9805f0121049e6d88dad01f6364c048c0911a8a008e0e98023189503ee1c781d31a8a24443be87d31b260af42bd8781103a1a346d380fb024e119444a8c450eca36ba093c9110f02207415e857b084a35f4988929681f70e3c0e98d451b26113c6d583e5188a36ba048cdb11b26272c6d48091087a113c6d38dab01f60f946d740919b62272c6d48d93006e1fcc3bf87350efa00142b881611b3a024495592e7001e36bc0b38c9f024e15c43d68e4b255e4c7c0ae926d018a461c3f341619b62272c6d4819f1b2503ee6c980370fe61df42b88207089e36ac1ec8da5069616cc0b08d9d11ee35a42c580fb0a4905863f9877d0ae2081c2c492ab01f718f4404407780ee03b66c080c1801e312a03bcd93003e00dc3f9877d0ae201c4103815f18a22e4c03b838f112a469c00984e11b4e0d3421b872f1b5603040ba83e51b5e095441640099b2600dc2c1800901fe03f407d8da71afa03b464f81611b52119426b8dad112a4fe46c04161993e36b43f9909506c503b66c992a101da0d9c6d482dd1b3a0e3c6d682c525561a746c0401f9b2600dc0cb8161193e4a846d481631b02003c00f8daf1b5a24846ce943d072e4aac3be8497000a066a0b0c197036a05846d44197832e4ab20dacd93006e045c2c18dad0ae21fcc95885490efa36043e986ab09ae35f40da84c3260e369c95e8505005106d66c985831b5a4ac46c084d71afa003c6d786ab006e1fcc3be87d30ae24ab40ab854903de1e1410381b51b4a0d2c2d9822700264f7c6d392a50c4611643bd84bd0b120e946ce4227869636b41038bc5102a367402b8e4b00b241e43bb41b5836a03fc07e8da7281a35f20dacd93032e045c2a483d90051066e6d68d93008e4a846d4879d1b02007c6ce8589072e0dc40288232803f51e41d3801e832f15c46d640fb81f603fc9728da6825f08dc09785d7003a1bbc37a8085001e4b8c13b8ab3097a13045a885370ec2076431487ea825f08dc37a85330bae00742148085001e17244f5812f032e29cc0808a7114ea29b4535849b0bd2132ca164197801e0cc41b38a1e825f007400785d713d61bd42148533001e4b8c50e900d1f2e066c0cc8da9133e3862080c00f010a4b8c5ad4085810a04042f9840d01c3076c0078342810b00740078085044e1774070861319350386042800f036902160168084812336046ce8dad1aae1b246d8408581c20e3c0808603001e287c309812f0b0217741f483e52912021469f862f1102161c5b48a0d112a2ddc1168be10af6207c0488e1d02be0ac40cb844f0eae2442116c10119360d4414f863a825f040419840e181c2003c50f848304ea17744cc812f105e2d62097cadf219a09c456c8cf303f2134a080c12f001e04041d48248825f184c007822d28c20904097858129120fa45f785dd05ce18bc44085931fae0932033c067027108b6080802d16ba003c09783db045909261d28b5d025d09060168100845b523c0ed834282030b84070c5d50bb6007407082c30c2617742b0800f0481038607081c50c2609d40078101025e0ea4116862f115637bc167422d84ea17540708101001e04bc00e81c5075224b42ee8cdd1bde0b4a080c0e1038a184c2ea85db003a003c2cb822d20a2159c38f862705990386070800f0baa007449683a50fde176c3f194cf07d2177430988cb11562dc414f810104910a7e042824d04c2340a070c5dd01c20d94007882f197a01ea0ddc00f105d02160078085059e0b9c0dd83ab02f506ee16382e7001e0214167829f143e0e9400787ef001e2abc0488aa314560e4c7ba815f03750b9e16382e1001e) (q (ReplayFast.packedGroup 6 0x41e2418001066205f42258439098212f42868726816f05ec00780b7032e24dc72c8107026a3b520cbc00f126e3964083813506ea0acc93e40b782f6003c55690cd0266021410d8b3f032e2d0c05b8a62843702144ff8011090617242d0860b104e200c10d926f1ea6059210dcd2904c201d4505417b816202142e4801703fe2c9410d8a5702f61c345178b20843707fc1388085002e004424185c922d62c84a1b880110463b4c30541ff801e0aba0bdc3051559036e42b80da81df15fc0ff86668163003c0bd82e7002202140588e0f04461604000821b0322215c49c84b3084a22a4861803901dd086e05882230b0200040428e0f235e003c0bd82af05ce086c84e90c3051e00e400d838906622c7210dc2230b02086a111c0851c1e05ec17385e1229a4dd47f9828b0846088a145c08518e20642111c0851c1e0b9c8a693751fe6086e007817b055e2fbc19890cd051502c6007817b05ce02145d285df0626086c36082a50d8e02c4148801300421f6c111827684371bec0bdc2e70022021431584d504360c640bd4375801e0cc4909946486cb021400782d885cf0b9c00790cc85cf003c7348011010a120c2e48b368517004424180850b920dd20bdc57f025e046a008c1dd001e00440bd41dd801e0e4411b88d0802300440ee828f28020a2c042800f1c1e2e94a9941dd801e0ba450f4011810a0e4c13b800f143e00440ee8e9d072a155c2ae854f0c5e0b9c2ff836526190e5611b8395297248f21cac0850d0206420eec00f143e0ba40428959297218bc14881dd0c9e06420eec00f174a0774a994393801e0e460998a1e870f3dac13b4385810a09da128d46524fa3b546c882b304a205f208dc08502350df642181cd23c10dee04285e127862fa207dc0fb15bd0de65c683ee86ef021432a86ef06320c9a18dc03900010bc60c98300853b3aa414e8e6e8343098c46c81b30341083ea1d831a83c3083c7cb40d796f6078406b40cd819a0bc2024c0cd009101de0668076803b03345634009803a0022014c0cd00510d8e06688f486bf03341bc435b819a25ea01fc01d007d0d3e066891e8187033406140ef819a03ba16cc0cd05b1074606681d0869b007439b412b803a04aa09ac0cd0269084e0668212869300741e5432b819a2222193c0cd16b508a60668228863700742044319803a1efa06fc0cd01bd0c5600e8d6e860b033456b4301819a4fd217dc01d0dd9065600e819485ef007478a4189803a0622177c0cd0e150bb606685228193033406442e9819a37e2173c01d1c090b860668b8085bb033449242d7803a5202166c01d101d0b1e00e87f0858700743f142b9803a1f72153c0cd26150a9600e86ea8117033404542a3803a1b9a13bc0cd04ed0a7e066885a853703344d9427d819a26b213ac0cd137909c606689ae84df03344da4261819a26e2124c0cd130900ae00e802a848303344c94233819a2652116c0cd1315089e06689c2843f03344cb4219819a26aa102c0cd137d0806066899a83cf03344cc41b5819a263a0d8c0cd1339067e06689ce833703344d84197819a26ea0c6c0cd134505d6066898282cf03344e64165819a26320b1c0cd1351058606689d282bb03344db413d9432170455a40a18972287a044c0a1011104a6091832a80b70b5c02d821e824f2a149594103847a287a07dc0cd1332290405b8ad8813b0fb404e83f68083122c8884035a49608d437f402f810a033413b824d179e0994017906907b6096c14a800f079e00044ba803501f6225a017c00f019a0934042827704b60a54101804126ea00bc2b485810002225c1e780fb86ba413417d87bd1d52323472140f392360b4a069c46b09bd0336971820104de034c06640f1909e0f9c37f40d381424b8c00790c101a6319409f40ed8c3e18842b140d184aa37ea060cf731cde09547ab40bd8b960342056cc531a5502960fd8138814303cc51f409181e60282021c043031901260248874810f098445980a480ef002c04690870179018607882d080bf010c06383d2807309f4a90402f807200bc6634055840a040a026c3af121100a600e89e322ee032200fc01f010a00a201bc6dd1cf500a609f809b0279008e2b881b0801b003400fc085189500360268db10082007c6ab83570052003464f80ed00be20646ce87831d0a1d046b492ef043100360268db11aae008c0268db1001a00dc02a400d8082003202acda91aae007c6038dac806f02fc6c08d571b5a258401b404d8082007c1ab804d1856171c1f8404d8082007c1ab857f049a4dd437a80ac808303b40208d45009a36a400f80551b3a0e44a848d5680830154020804d00aa367412d847f1b5235a400f83911aae48443e4878d08b2116c3e18da71bea474c2228db080ab01340608a1f018236040268da91aae007c0318dad0f6635140228232809b030402680551b021a3c0308c9f1aae007c1ab92ef00ee0aac6c340779aae007c2be83570bea00a40f382171ad21e04182905080c3355c014801f0752018c60980871a8a02fc0098d810562018427081291b4d01866ab80371b590156026868f00a9017e1ca88c880ab367412d801f06ae36b4198805504c2007c6ab857d06ae17d4014884d193e00b461540559b5a355c6b492110f0e0c9a026c04d1b5a00a4485404d9aae007c1c78c4b001e0132020c01f06ae) (ReplayFast.packedGroup 6 0x441b286f91c2a0224008836503a22354047801306ae03c45378363047e001a009c01106ca235404781d1002604e4044868f01862eac1b1800119c232cc69682530551004e008836504f50046008805f143e004c08d865d00be0774a6594b9257214cc052810703f61a9ca1d86fd1ae20b1c04b811906aa2a9c5548a3b09d638b204bcbc9021204a408e401380be046c32e81dd2956195409191a70026109c32d8bb70236017c29980a50022041c32e81fb025e0d8c08a8c93012d04be08d865d00be0774a6594b92572029415041238236197402f81dd299652e495c80a50542017c08d8533014a0044083865d06c62e3c1c1405f8236195432d86a50d56048c6bd8e3b107e43340ed805f0cf6129a02fc12306a21a946b88d7b0236017c097809c80bf048c32d86a5023635ec1a8805f0d86195442a820f027e1eec1f9412fa6820f74126405f82460d44361811b0d4a35ec6b8865b013a2edc0b440118cb6004435281231c7635ec1a892a10d56046c02f88e127360fda02fc01102460d4436286a51af64a8408d809d0022048c3528d7b2542046c02f83f6807f0fdc17780c9007d004632e8011023650ec32e80110236195432d812f18de009c107412f83f61974097813912fe022432e80110236041c1638de310da082c12a8136825f046c32e86b30022471a08dc11b0cba07ec09c81708237046c091c6550cb61d8414b8276823b284c242849d1421046e37881070cba07ec28f897f06a219fc866813902363db46f981190246042208dc5050de225fc1a181ed0cba07ec09c801f219a196c28f82c30cfe0d4445486f509ca041c933811b023204bc0998b39023a50645994133826605740bc8413140e09bc59a811f2af10576504815d1676047c09ac0ab0e5a0df2099c32d02724094711824f04b20b744f0811f1e4a28a45008239030904be52a8a5d14be29841a2852a82370ab415583331b9a04264ef8485093a276a052c65d0149041e00f80c282031cac17540ef8376539a075c0a112a9038600f82768073153401c40dfa19a006a06dc1bb297d02de0dd86fc814f06ec9b14035837600d2042c085235d0286a67801a80ff06ec852406787aa147a022c2bd0ae500e62ae8348805f14e400dc01b0142011200dc04500ce00bc007811b00361604a4482d280370114033811b0266120c0dd801b010a172403f8b9d06d2119405380171e9a00e453d81b5296a10445498a7722da144c058ca491b2100e60428133008a019c08d807f00362e7423280a7002e00e40cf870d02cd029e0008ed51c4e10e420340398002011400d813300fe2e742328067023602148d781bb0b9202ac0f8800d07c6032448b83890072102c00b8f4d23662a4a03fc1bb00ce03ea022c3930376003c0818067010a006c053815303ca00bc00780b1054601149ba85e1070e287a022c00f0afe01fc02282d28163019c04280a7005e003c058857f2a460642058c1e503be02149ba8bbd0bc1029e0dd800f0426006c0338085005e003c05394f525920b4a053c01b014e11c41c98067010a003c05886b5032102c6042857f1771029e03380850726006c0dd802f001e3dbc23d92c9014e51cc16940a180ce021400d84b30236037a033c02f00ce1bbc0834067801e0d0c0ed85df174a006c15a85fb014100be00d802f0bae177c05880b706fe0a941c08067010a03bc17d40b7820202c2033c0b1010a0d6a017c0b1010a0d6c05b401b81b6006c058802f01c20dea017c01b01b615fc0334021894a490a00dc0db010a383c06d81090976512c01089170035008608d80208037003c07580db0212046c25d80851272006ca25851310ae2e8c9c6802f0eca0ea419393d6805f2e0c0174109821203ac00786b5010a0642084c0db010a03ac8d7801b001e15fc48a866305ae4dd4a2585131492029c09781a302120de2097c3ad07d23cba075c01b0842003c09980eb143e036c08d40eb897204cc00780eb17c60f945ec830713e103ae0758a2d0266003c14a82d3025e10bc1cf904d03a504be14a894681d7036c00d80852896030c28980ea81df17fc13b40db846e028406d84bb0725036e2ef85d7001e0ddc0d640a1810a003c101401b810a003c13b801b22da080a00dc08504ee036c007801b0266028200dc08504ee006c8b680ef025e03bc042827722da46bc00783ef038a0e3441780c8825f02148d783e3261a07140169133005d041e2ef8659063204ba077c0851c1e0f6c2c0914d09b5036e8b680b0803703bc28280851c1e036c00d90f7084a003c083811b143d041e00782cf00cd03be17480db8a0a02148d783e501b603bc099827722da4c32077c0a701b714140428e0f21e60f7c00784bb023624e4aac84e28043003c169401b87be462c2828085235e003c00980210036062417b857f0e2a019c1418b6080cf02dc00880b1010a0c9c1b984bb002202dc0588085064e0e9403383731c1e09dc8b6840b08420f7c44780c280cf0044058808500ce0c9a05bc011010a03bc04291af0162003c05b810701b60f7c93b4107801e021400880b710ae383c0588133070a0374a928107142a4dd42c0882f0002094407d4107801e02dc058838524a64e548b940b7802205ec05b8135020e00b476a4107802205ec05b813503fe2ab40078107053904d6058858107d20f94a4481b906f5)))) (q (q (ReplayFast.packedGroup 6 0x504137402d9552092424e829a804f1b5401382408053009c1c785d100522aa40fc801b1f3a0cbc0168031105e00cc27284e9029a039458c40338d1e174455484730476179c2f2856d020e18fc2d488bf1186202a018c01b0ba2199c80f9373154500b62e8901a804f1744014801b105e02fc013402994762aa46218aae804f0d8c6954025a19a49dc8f384ff0a1a02e4044830d027214e497e89090d120d8c659402382323dda002c02d0146008c00280c0804700b405183ab071e4f8401f83f7038e008c54290e6800b0eac000802d071e013c62580cf0009008e000836b000a4134158810c803b036c03f882f03fa06ec00880b728761b0400e83dd0176014c04e84570329007600380ef1a760b248e4400b801e037a002c0a900e2002c31c8089071e00942418009075200044ba8ea91d320d1c2c4801d005a372478b8eab00460d743de8005005200c42268ea7002e00cc471818d07c2039c74f874b0b6620cc0134033804a002400080890752002c00e8dc9015201c4241802d1d52008c00280290062113429487ff10663a9c4ba8f17071e0d743de8eab1d3216241a38639002e21f414f83e11d3e16cc013c8090ce2417c013939b1c8500c60d8887d15e100a625782e925c900160058025001225d400080890752007478b838f06ba1ef43e980051d523724011802d1d3201c40548ea31f663aac754858917e6005c39486050362235c07387470e9a03b42d7932d0b62117438940279d521624306835d0f7a001482e909900b6508c22c8e5f05aa0bf417f90491b923354751811325c900960218ea5038e3724044802f1d560eb41f38ea7088639ec47e8199049e2bdc5228e4d238e00d409e401d803a0eb2011c0230002045c78b83311d321624306402380160fa400483e71d56008c7528ea708860f741b38ea71d3e3a941c783a71d322fe44098005082e3a8c314802508b2499c1ac891d13b2249c18690d8804b42640138e428017071c7548ead005200040128ea50d26372422483e91d5615b404483a71d322fe440b881d001500a6754835700520e3c0638bb0805300a40e38dc91d5a21143e0881d0f7a00142288357068e3aa42b6801717e602a4349829d0e52166c34a86911d4a003c9cd8eab0b0a390c3028209017a02fc484822b128a4e641d4861900a2072474c860906e2043c0b14029838e372475688450f8220742288ea900523aac484803708bd00a678b800f126e0672005c08112122f4a004c04b004a4a8440a800b021600240148e6f006633b2014c0252542002c0858923122d002e01292a107d2002c056800b007a0094427838f00962054950863907ba0fa424180a900520be43d782a1006215dca1e877d0f061dfc00287410e6a2f5402282551f2101169688e4b03ea4aac98f92af25ce031433a905f26b603a2018c2071c3e31fc7fe901b1fda3d1c4e8834b0fe6015c08280fd0efa1cbc0fa815700b20252014c0291c3e406c7f68f731f3a057c15b8104805300a46fd8f9112063d5a005c03d004a3aa483283dd1d3e16cc02588151d324a8466383e71d4e3724427838f1cf606640058e6f0d56093c726808b024e021c49d8ec304b6390c03787c9059a116405a86728017057c15688ef00621cf400580fd01fe1cc41e38e5f04e63a8a01ec02500962054004822e805302a412a8ffd203634ac7f68f730046162402b82ab23763cac10b81050d3607d43be877f000a1cd498f85a707fa0fec3a84025804a0fa480f8ead04aa3e7a012c3e906ae00a4012820d122e0abc0d781a9007a01a4024813e807b245c1ab81d304220f7402383e701c22abc93b944b057201740a884ba80530f9c1f48b3d07d200a46e480d11c3d00a61ee83e700960fa422780290f720af4488877d0f021cc440e806d007a3ff480d805500c500f62278017007a0af448887830eb201dc3fb877d0e62092c36d80450b9a185c03e819301160bbc1358f1a80fb152450d84fc80db0a1480482551f2900a622783dd20ca3a7c36d85b300523a8c11084c50faa1f3c3fa83c709fa02341784029a0ca0f741f3804b07d239ec15d813f0dfe1f7c04d8d9905a200a4a064063802e31fc22f865111361ca434885470c323d1c408940d0bd20602018c031024a1d54968401f802e2dcc5c58093033d006603e801680231bd437883e10022141400c8851003d006632c8661221a30aa008c01123ea07a41f085050a161bd40508123025221ac00c838b08d6255a00cc6f10a0a00448fa80a1024600641f0850b0dea018c03687cd096e28b4614401987ae00645114129880647045eb412381c214141ec812307c2142c37a8011076e21dc1b6412381420f84282850b0dea00441d480e1185230ac9a0869f168902861f085050dea007e0508c2a802f007c00b411d803e0d3a08dc01f0a61046600f8ed2822b007c0b04109803e2d4a07ac01f151103c600f8b9681d7007c5aa40c38b061c6c6f540a5803e28b425f8bc906c63b4c69b40a183164d0201dcbf70075025e371907a812b02543bb408f92fe4b3202ec91701660c5200ec0650039011e1d5804700ba1f1c07a93c680bf03148f04013867e13c471a902b087a4102003c011000e004c25880eb05b22552009c30d000f001c00880a10026070437f4013803e001c061801101421be41638de301b604e41aa8e80800f) (ReplayFast.packedGroup 6 0xfc01780111432011402183170aba07f41778292807f003c347800b18423ddc00c8986801f003c024803f0096002406383308097012401f8229002a02fc0228ec7003e52e414388b4807f012400a8007001e00fc0b58a1f003e0c341948000807f012400a803f001d01260058c4a807f0024005802f002200fc50c89c9013e18d401b40478022234a007c00f0077009400a400f802a003c0e8944b15be000419a801703ce2b6401cd22d020d003e00a800701f5000e01c90cd0006003c79a80e08073006c62580038006021c03c400380220efc01c802f008a18ac9cd803b219a006c74a8011186a0dac0868b6f007e057c3fc87c50e76011c14a800303260bbc14982d50605011e0089249105e0bba022c2cb0532000201fcb6f186a0e8462d8f9b1e62091c8cb403b807600249cd8a1e80770f9c1f48087196a0024179802f021a110c9cd88a716dd00e6070802f002209a4133803780860d044d0803b000100ce0bf800080230044017c16f122d004601b80330072007c008830d0d5601340004011802212ec00f4011807200dc0c1802f0022007c259803f00020c3c3338bab00960a2416d80e0807f007c0178039001e00dc54281fd0012038434f80bb01660a8c44f81a1030e035201cc82f006f0384064801f005e001400880090072009493b83e1081600dc6238c728073038406482ef003e00bc0028045007e010c1a08038808b00bc00f8011071e00245248513029500de021834101c2011406482ef003e242409f80010136013c1328d990502147c0308036805f03840178a85003e07f400480bb016600cc1f583e1081612e415181a1027d00be023916d003e00bc008800908160f8493b80b101f5011e0248369003e00bc0648011001202a44b38389010a216400b804714a208b452187250ba21042023c017008e01440b185d10672305a028c01703e2299c575821d15c5012600f8011001202a492983311482011e00b8ad115be34cc0f3403f80120ec42708858805f0014048401f803e060c04c8b8d143e075c0ef82ed031e012418e87cb005e0c34000848d12fe2eaa017c01f031e060c00881d703be0bb429c802f0a260142017c01f030602645c68301076d00460038010803f007c50f802f03fa032a017c103003f007c01f801100aa00bc1628666805f007c02780470a7200fc008933d005e27cc5248cb480ab114c131831e803f011c00f88c116d60c7a00fc0470a7200fc008801f068207ac02a828105c6054c601800080ab08f417784ad29460c8c18f832b076e04c4028ca49143a2f2c0418016803f00fc0258001276e0c2402380c905de03841a081eb02aa007c99e83250e2a1c5c136905125d5007e02382ef019200fc025800106120d040f5815501c20b4429c8011005e02a419581e30926056407b8475081a091442c8513149221ec336801e80970a545d5830f05c610c2023c04b008d013e13180e0809703940fe80cb061200fc01983e7073e0edc6854049805e04fa023c03f002200040298667121100fe012804706160c3400083af007e07f407280cb0092552c92a82251c2a10fc7e883b7092a214a024c0e101960ebc000809b0926098c0d381b31792536c05d82a3076e125201fc047061a0ebc000830b004a0bbc02480e10682124c1318007034e528c01f876b0d0a29245288a4b045a458c00b403f802e00fc4ea4049861a0004185831f095a07ca023c82f020501168f1801a807f277401f4043926e0b4c000403f82ea0ccc8af8a37043a28c201ec01b021a32d41b5893f16dd004636391e700361be40088235249500468f3801b0d8e1bf437c801101c2102c11e80c907ce00f426083b101a621ac132801b027d00f600d83b7143a078201cd33d0da2063c24982630a3e142401bc96f03d500ce0c18337016900c634f80e0805707f406d85110376029c4178661059200d48e39531037e4f6c15280e1027a02cc06c802a800300c48b5800080630004016d1e7004a199c03d40298cea12249da40278f4e19dc19e90d10ffa20ac3ff88330f4a1d7c3fd872d09520bfc850951d267e02bc351861d01fa01cc2cf93810f1a1e2c3ac881d0f3204b4328827f03863eba011c2d50d1e04e44c4830f0d1237ca000c0170482279c5548027000e000435f94370ffe1f940118aad00ea00a45508aa525860da49298027000e1afc01180710ce60472014c027000e2aa400086bf286e20043a6801b24e212ec79e4001804600045548029286e20043a689e700ea00b455092712a8647ca016c02d0d3e2a7a016c01b023a0dcc01c813a8053009c00388a48047009c00388a50482009c0038aad00022aa400d887d0152096479e8cf9000a008a013c027155d00065548027005209d40fc8001005a52d4aa48b17164e45b4495402d8052009c5078aa9093a2cc2014c00109ca006c37e94cb0d86312c50c813e8003009c0008007155d00060008aa9048204648a5400195520904aaf85e915422aa412081f90e5a43448de80292296006c80b901101c20014695925308160e941f080011856341c4798ef080532aa4120955f0bd207e439690d1237a009ca8a8aad000e2c5c593869f01f1009e2e88aa90e1a1b5400d80271f3a0cbc014816504fa07f4016803103ee0922018d0432a92415ca1687ff0336086438787e524a6037434f8369113e)) (q (ReplayFast.packedGroup 6 0x14a6385d10a6a46f4000823b0c7207541868309002a12a40108c2900222ac2009c00d003a009c153801b000e2c3452880190012004c5678011042a30a2009c0e10046058c00b90d110021d3440387fb0622004c938802480270c4419d80e102c6004c84d8025809e2baa009c00902c601c40718a1f101a1ce4560815b0992004a011c1730396073400b81630e5a478442e8009015201c40db8a1f022e0be410a87788033001c2728027161a0034528882f029a2c1c2738af6801b001c00c8027001a058a00cc0270032009c0064019802e1c340c6401381c207f4004800105e630a4131887900a62f22003c0130056001c009801d23ce0c34184887b002a0064011800d0319008e153830d002a0c2466d8049156d00665258cdb1479001e003800f003a00548f380190952001400d8103185100668f380188027479c00d8013004a20bc28880db014e00d400382350d86000c0078023061e4cdc0174025a3ce004c00cc18d001a292a009c01d23ce0a9c00d8025000e532c98d8013002a00cc27285050a2218e425481010d120bd400c830f0052130483d8ad48053005400e84a9003600440028c28804b479c00d801d0052144406d80a7000e1b0c3608015095247241fa802480531a2409c8a051bf500760ba802700520074013801b00060024016802b105e14440538035061e1b0c04b802f968a0972016c009003a005c013801b13fa174443d9010803b009c4fb8175002e00b4a258001003a04ac4fe8335007100b60ba8027005300344ea40278a4e003c0118538801b064c006800f0036001409f823106560eda006c0ab001900667b680191be5009600e82f280431ed4013401f84ba00446144019801204e2009c38f001d002e7cd801919f1001601080230a4e12ec00f8007020e008c29380210012002c00288d50026144c4f98025294652840148239084a0f6435481ad005a0c6a009c005003e041c0088021001200bc18681390002004c2128a6e8027002c009402f803e001400480e10686075c49c8325001608e40d68043005b04e40799512800b007c00380110046149c01080090016000c00286ab0d4a0d0c0ec825f0052144c524802d01c2096c0228139052a20d47bb8f85009500b62899049007a05640704029a67a528ca5081590b8d007e0118527004212ec00380230a4e008400484830976393c08380e1009e007c97684f30ffa20ac00b85d10a6a55241028c4314d1007e0148a51003e0cb4567402981ea045407584f501560cb43eb401f8e5a13d4651915f003e1ff4113811f0fd90096005851313e6171ca504023802e00b40118025002a0b840148007161900b63478023004a008425d402981c20634055821d111a2c048b68ae4804b0384004803b005207bc01280170ba200b401780ab043a22340188ae122da2bba018c3390a2e45fc0a7402f8e4606c49f2835304660a0410f4025802e00a40f7803b004a479c070825b00420024241872902c600b457b8aff01560a5408f8675028a529c1b08ac11bd231b402084350eba41dc3d187e1065a0522014d1e724ee13fc4fe801702ea08744fa4023804200241c78023004a50d400a8025148a479c070825b002e2754523802d14a22a2c01494a70c8217444188837147a16d43d1882305be49641b740238012292a010c009095e00845258483071e002425984af00422754018835f01c2005c521904310021d343fd87d10ffe1e7c12d84590006552400a822d148a49c4200954304ae1f2416087a7000252f451e4021895e120c01189f702ea02ac00b8021018a038434f89ee804712bc17084b30012120c0178037002a012455b8cdb0045012608f84f5107a1ffc3af81cf002e04d41194037800652f43b88000805f12bc259848315e2047c0178b0b01c2000c1998001297a0ce4196800b1fba2aec0a1878f0eba1d8c3d18839181209e401b810901e20c84367931b0d0e0d3201bc67720be2c343668ac8805f12bc259811f006e2c2c0248df3005e002c61040498012002c6fd802f271a01946c681a511b619045864037895e12cc00182f91d3a3f7a00fc4f5003d00260048048803b00240058c2b01c20994131800f000207f400e882f02da4bf45d592cb006e52a4259896d051a22ea01bc009001630ac070826303fa20bc0268cf6801f003c0704009806e00040708011005e07f400e882f0012098c132809b048626842e2808e80130384007800500162dbc0018705001230d401b8001005e035c1c7801104b6007474a835d06521ef46468f9a806f0144a2580e1002200bc00e826304ca026c12192f9006d0146005813e803b00748f381d109810076005801d0a220fb400483f2809f000ca20403f8ba20cd45a3401f802e457c0ba40198016000c64b400f803e003c00c804e803f079c007868f002e1ca4005813f1896098c01f80a9003e026c50c853921ce171408d8ad908321bf456884e500bd013e0058f9b2036095475440198d1e0062026c003170e0c3a01fc03f0091012e025938120ba1df47c48e7a8097002c00188c51c7d00fe004809b04c6022401f80cd01520994007868f00060d040088037027a090c172866f0e2a012c1849337259a479c052404b915618e417c8483001e1a3c001806710d20cc400b905f10721d3c4f68ad10222079a01fc00f0d1e000c86684bf1d3a) (q (ReplayFast.packedGroup 3 0x5c0038177001a292c009872500360074a25800129720cd432481211576051c0058ac914a60afc3d086e48017038412d81fd0306004402381bd1f6a06ac061800a8013009c57880038026003400184f3148a005c00980270036003c00e80092896005425480052afd00260008013000613cc013801b001e007400b80050ba20cd40048107002900262548faa8007004c006801d004e0a9c00d800f071e005c00c822d03fa002400185d101c2096c01080012896005425495490d7a3be4100836f043e03747fa80470502227c2a1837300d5008600b803f0361006600e800f004e006c1538013002e43443fe882b0e4a) (ReplayFast.packedGroup 1 0x980270036003c0038017000605dc00280090002005443d8641207a4be400f40018012003c0138003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32313 : (runProg 6 (evenMask 217) (s32313,get4 s32313 0) p32313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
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
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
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
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h40 h76 h82 h84 h86 h88 h94 h96 h102 h104 h106 h116 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s32313 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3761,Z7807,(R u1 Z3 1)⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z4967 u76 76),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z2002 u40 40),(R Z6232 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2855,(R Z7127 u94 94),Z2855,Z2855⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4074 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1262,Z5179,Z1262,Z1262⟩,⟨Z2241,(R (R Z6647 u40 40) u104 104),Z2241,Z2241⟩,⟨(R u127 Z3051 127),(R (R Z7244 u82 82) u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4360,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1410,(R (R Z5303 u20 20) u84 84),Z1410,Z1410⟩,⟨Z2377,(R (R Z6836 u94 94) u116 116),Z2377,Z2377⟩,⟨(R u63 Z3232 63),(R Z7431 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4733 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1809,(R Z5843 u106 106),Z1809,Z1809⟩,⟨(R u113 Z2573 113),(R (R Z6975 u40 40) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3493,(R Z7688 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3828,Z7833,(R u65 Z28 65)⟩,⟨Z943,(R (R Z5029 u76 76) u106 106),Z943,Z943⟩,⟨(R Z2130 u106 106),(R Z6408 u94 94),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2929 49),(R (R Z7157 u40 40) u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4140,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1294,(R (R Z5227 u20 20) u84 84),Z1294,Z1294⟩,⟨Z2257,Z6726,Z2257,Z2257⟩,⟨Z3094,(R Z7267 u82 82),Z3094,Z3094⟩⟩,⟨⟨Z475,Z4456,Z475,Z475⟩,⟨(R (R Z1495 u94 94) u95 95),Z5547,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6859,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R (R Z7471 u40 40) u104 104) u116 116),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨Z694,(R (R Z4779 u20 20) u84 84),Z694,Z694⟩,⟨Z1834,Z5960,Z1834,Z1834⟩,⟨Z2664,Z7005,Z2664,Z2664⟩,⟨Z3570,(R Z7718 u94 94),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,Z7851,(R u1 Z45 1)⟩,⟨(R Z1072 u86 86),(R (R Z5063 u20 20) u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2148,Z6476,Z2148,Z2148⟩,⟨Z2977,(R Z7179 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4198 u20 20) u84 84),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1314,(R (R Z5246 u20 20) u84 84),Z1314,Z1314⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z6753 u82 82) u94 94),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u127 Z3151 127),(R (R Z7287 u82 82) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z512,Z4574,Z512,Z512⟩,⟨(R u96 (R u88 Z1649 88) 96),Z5583,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u49 Z2515 49),(R Z6890 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3357,(R Z7587 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R Z723 u94 94),(R Z4842 u106 106),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1892 u38 38),Z6068,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2739 113),(R Z7038 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3637,(R (R Z7749 u40 40) u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3992,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1156 88),Z5111,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2212,Z6556,Z2212,Z2212⟩,⟨Z3009,(R Z7221 u82 82),Z3009,Z3009⟩⟩,⟨⟨Z353,(R (R Z4236 u20 20) u84 84),Z353,Z353⟩,⟨Z1369,(R (R (R Z5285 u20 20) u84 84) u106 106),Z1369,Z1369⟩,⟨Z2345,(R (R Z6811 u40 40) u104 104),Z2345,Z2345⟩,⟨Z3197,(R Z7348 u94 94),Z3197,Z3197⟩⟩,⟨⟨Z580,(R Z4672 u106 106),Z580,Z580⟩,⟨(R Z1737 u38 38),(R Z5772 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2536 113),(R Z6916 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3436,Z7647,Z3436,Z3436⟩⟩,⟨⟨(R u79 Z748 79),(R Z4918 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1959 102),(R (R Z6144 u40 40) u104 104),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2801 u86 86),Z7095,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3716,(R Z7766 u116 116),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3765,(R (R Z7821 u40 40) u104 104),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4974 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2025 u104 104),Z6256,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2880 u40 40),Z7133,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4096 u76 76) u106 106),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1273,Z5191,Z1273,Z1273⟩,⟨Z2245,Z6660,Z2245,Z2245⟩,⟨(R u127 Z3062 127),(R Z7248 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4396 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1421 96),(R (R Z5307 u20 20) u84 84),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2384,(R (R Z6841 u40 40) u104 104),Z2384,Z2384⟩,⟨(R u63 Z3236 63),(R Z7439 u94 94),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4744 u76 76) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1814,(R Z5848 u106 106),Z1814,Z1814⟩,⟨(R u49 Z2597 49),(R Z6987 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3500,(R Z7693 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3832,(R Z7837 u116 116),(R u65 Z32 65)⟩,⟨(R Z964 u84 84),(R (R Z5040 u76 76) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2135,(R (R Z6424 u40 40) u104 104),Z2135,Z2135⟩,⟨(R u113 Z2946 113),Z7161,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z247,Z4160,Z247,Z247⟩,⟨Z1298,(R (R Z5231 u20 20) u84 84),Z1298,Z1298⟩,⟨Z2261,(R Z6731 u82 82),Z2261,Z2261⟩,⟨Z3107,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),Z3107,Z3107⟩⟩,⟨⟨Z482,Z4474,Z482,Z482⟩,⟨(R u22 Z1505 22),(R Z5566 u106 106),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R Z2475 u40 40),(R (R (R Z6866 u40 40) u104 104) u116 116),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3269 63),Z7479,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z702,(R (R Z4783 u20 20) u84 84),Z702,Z702⟩,⟨Z1853,(R Z5988 u94 94),Z1853,Z1853⟩,⟨(R Z2671 u20 20),(R (R Z7017 u40 40) u104 104),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3579,(R Z7723 u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1082 22),(R (R Z5068 u20 20) u84 84),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2152,(R (R (R Z6507 u40 40) u94 94) u104 104),Z2152,Z2152⟩,⟨Z2984,(R (R Z7191 u82 82) u94 94),Z2984,Z2984⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4204 u20 20) u84 84),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1330,(R (R Z5254 u20 20) u84 84),Z1330,Z1330⟩,⟨Z2313,(R Z6758 u82 82),Z2313,Z2313⟩,⟨(R u127 Z3162 127),(R (R Z7291 u82 82) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4584,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5689 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),Z6896,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3393,(R (R Z7617 u40 40) u104 104),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z730 15),Z4878,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1899 102),(R (R Z6076 u40 40) u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2753,(R (R (R Z7046 u40 40) u82 82) u104 104),Z2753,Z2753⟩,⟨Z3649,(R (R Z7753 u40 40) u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4024 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1162 88),Z5130,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2219,Z6580,Z2219,Z2219⟩,⟨(R Z3015 u106 106),(R Z7226 u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4242 u20 20) u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1376,(R (R Z5290 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2351,Z6819,Z2351,Z2351⟩,⟨Z3201,Z7357,Z3201,Z3201⟩⟩,⟨⟨Z587,Z4688,Z587,Z587⟩,⟨Z1765,Z5777,Z1765,Z1765⟩,⟨Z2541,(R (R Z6925 u40 40) u104 104),Z2541,Z2541⟩,⟨Z3454,Z7655,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4924 u20 20) u76 76) u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1969 102),(R Z6188 u82 82),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2814 63),Z7101,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3722,(R (R Z7778 u40 40) u104 104),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3774,(R (R Z7825 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4996 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2083,Z6272,Z2083,Z2083⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7138 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4108 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1286,(R (R Z5214 u20 20) u84 84),Z1286,Z1286⟩,⟨Z2249,Z6688,Z2249,Z2249⟩,⟨Z3073,(R Z7253 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z450 65),Z4418,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1447,(R (R Z5311 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u102 Z2394 102),Z6847,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3244 63),(R Z7443 u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z669,Z4764,Z669,Z669⟩,⟨Z1820,Z5859,Z1820,Z1820⟩,⟨(R u113 Z2633 113),Z6992,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3540,(R (R (R Z7698 u40 40) u94 94) u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3858,(R Z7841 u116 116),(R u1 Z37 1)⟩,⟨Z969,(R Z5047 u76 76),Z969,Z969⟩,⟨Z2140,Z6444,Z2140,Z2140⟩,⟨(R u113 Z2955 113),Z7166,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u102 Z277 102),Z4174,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1302,(R (R Z5235 u20 20) u84 84),Z1302,Z1302⟩,⟨Z2274,Z6740,Z2274,Z2274⟩,⟨(R Z3120 u128 128),(R Z7279 u82 82),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z491,Z4496,Z491,Z491⟩,⟨Z1510,(R Z5571 u106 106),Z1510,Z1510⟩,⟨(R Z2479 u40 40),Z6870,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3318,(R Z7486 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z710,Z4818,Z710,Z710⟩,⟨(R (R Z1867 u104 104) u116 116),Z6008,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u49 Z2705 49),(R (R Z7021 u40 40) u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3589,(R Z7729 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,Z3884,Z88,Z88⟩,⟨(R u22 Z1086 22),(R (R Z5072 u20 20) u84 84),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2156,(R Z6520 u94 94),Z2156,Z2156⟩,⟨Z2990,(R Z7197 u82 82),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4216 u20 20) u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5269 u20 20) u84 84),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2327,(R Z6763 u82 82),Z2327,Z2327⟩,⟨(R u127 Z3166 127),Z7297,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4636,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5701,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2528 113),(R (R Z6906 u82 82) u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3399,(R Z7627 u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z736 15),Z4897,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u102 Z1906 102),(R Z6092 u116 116),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u22 Z2768 22),(R Z7051 u82 82),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3680,Z7757,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z141,Z4040,Z141,Z141⟩,⟨(R u96 (R u88 Z1217 88) 96),Z5153,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2229,(R (R Z6604 u40 40) u104 104),Z2229,Z2229⟩,⟨(R u63 Z3019 63),(R Z7233 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4250 u20 20) u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1389 u95 95),(R (R (R Z5294 u20 20) u84 84) u106 106),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2358,(R Z6826 u116 116),Z2358,Z2358⟩,⟨Z3209,(R (R Z7381 u40 40) u104 104),Z3209,Z3209⟩⟩,⟨⟨Z591,Z4708,Z591,Z591⟩,⟨Z1789,(R Z5818 u106 106),Z1789,Z1789⟩,⟨(R u49 Z2545 49),(R (R Z6939 u40 40) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3460,(R (R (R Z7670 u40 40) u104 104) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6204 u82 82),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z2837 127),Z7108,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3735,Z7786,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R (R Z7829 u40 40) u104 104),(R u65 Z24 65)⟩,⟨Z917,(R Z5015 u76 76),Z917,Z917⟩,⟨Z2107,Z6312,Z2107,Z2107⟩,⟨(R u49 Z2917 49),(R (R Z7153 u40 40) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4122 u20 20) u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1290,(R (R Z5221 u20 20) u84 84),Z1290,Z1290⟩,⟨Z2253,(R Z6720 u94 94),Z2253,Z2253⟩,⟨Z3088,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3088,Z3088⟩⟩,⟨⟨Z463,Z4440,Z463,Z463⟩,⟨Z1491,Z5527,Z1491,Z1491⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6852,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3255 127),(R Z7458 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z690,(R (R Z4774 u20 20) u84 84),Z690,Z690⟩,⟨Z1827,Z5872,Z1827,Z1827⟩,⟨(R Z2645 u116 116),(R Z6998 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3559,(R (R (R Z7714 u40 40) u94 94) u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,Z7845,(R u1 Z41 1)⟩,⟨Z1064,(R (R Z5058 u20 20) u84 84),Z1064,Z1064⟩,⟨Z2144,Z6460,Z2144,Z2144⟩,⟨Z2965,(R Z7171 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u102 Z288 102),Z4188,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1306,(R (R Z5241 u20 20) u84 84),Z1306,Z1306⟩,⟨(R (R Z2290 u76 76) u106 106),Z6744,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3125 63),(R Z7283 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4562 u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u22 Z1520 22),Z5577,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6876,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3325,(R (R (R Z7581 u40 40) u94 94) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z719,Z4822,Z719,Z719⟩,⟨Z1871,Z6052,Z1871,Z1871⟩,⟨(R u113 Z2731 113),(R Z7028 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3613,Z7736,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3980,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u22 Z1096 22),Z5107,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2189,Z6540,Z2189,Z2189⟩,⟨Z2998,(R Z7215 u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4226 u20 20) u84 84) u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1355,(R (R Z5273 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2341,(R (R Z6786 u40 40) u104 104),Z2341,Z2341⟩,⟨Z3189,Z7338,Z3189,Z3189⟩⟩,⟨⟨Z569,(R Z4656 u106 106),Z569,Z569⟩,⟨(R Z1733 u38 38),Z5766,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2532 113),(R Z6911 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3418,(R (R Z7640 u94 94) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z743 79),(R Z4911 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1955 102),Z6124,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2790,Z7067,Z2790,Z2790⟩,⟨Z3704,Z7761,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4056 u20 20) u76 76) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1235,(R Z5173 u106 106),Z1235,Z1235⟩,⟨Z2236,(R (R Z6636 u40 40) u104 104),Z2236,Z2236⟩,⟨(R u63 Z3037 63),(R (R Z7239 u82 82) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4344 u106 106),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1394,(R (R Z5299 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2367,(R (R (R Z6832 u40 40) u94 94) u104 104),Z2367,Z2367⟩,⟨(R (R Z3225 u94 94) u128 128),Z7390,(R (R Z3225 u94 94) u128 128),(R (R Z3225 u94 94) u128 128)⟩⟩,⟨⟨(R u15 Z622 15),Z4720,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1799,(R Z5838 u106 106),Z1799,Z1799⟩,⟨(R u49 Z2549 49),Z6945,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3465,Z7677,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z4934 u20 20) u76 76) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1977,(R Z6212 u82 82),Z1977,Z1977⟩,⟨(R u127 Z2847 127),(R Z7118 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3756,(R (R Z7797 u40 40) u104 104),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R (R Z7818 u40 40) u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z793 79),(R Z4969 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2015,Z6244,Z2015,Z2015⟩,⟨Z2859,(R (R Z7130 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R Z189 u76 76),(R Z4082 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1264,Z5183,Z1264,Z1264⟩,⟨Z2242,(R (R Z6648 u40 40) u104 104),Z2242,Z2242⟩,⟨(R u127 Z3056 127),(R (R (R Z7245 u82 82) u94 94) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4368,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1415 u20 20) u32 32),(R (R Z5304 u20 20) u84 84),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨Z2378,(R Z6837 u94 94),Z2378,Z2378⟩,⟨(R u63 Z3233 63),(R Z7434 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4734 u20 20) u76 76) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1811,(R Z5844 u106 106),Z1811,Z1811⟩,⟨(R u113 Z2575 113),(R Z6982 u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3495,(R (R (R Z7690 u40 40) u94 94) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3829,(R Z7834 u116 116),(R u65 Z29 65)⟩,⟨Z961,(R (R Z5036 u76 76) u106 106),Z961,Z961⟩,⟨(R Z2131 u106 106),Z6412,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2932 49),Z7158,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z238 65),Z4144,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1295,(R (R (R Z5228 u20 20) u84 84) u106 106),Z1295,Z1295⟩,⟨Z2258,Z6727,Z2258,Z2258⟩,⟨Z3096,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3096,Z3096⟩⟩,⟨⟨Z478,Z4460,Z478,Z478⟩,⟨(R (R Z1496 u94 94) u95 95),Z5548,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6863 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3265 63),(R (R Z7472 u40 40) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z695,(R (R Z4780 u20 20) u84 84),Z695,Z695⟩,⟨Z1838,(R Z5964 u82 82),Z1838,Z1838⟩,⟨Z2668,(R Z7006 u116 116),Z2668,Z2668⟩,⟨Z3572,(R (R Z7720 u94 94) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R Z7852 u116 116),(R u65 Z62 65)⟩,⟨(R Z1074 u86 86),(R (R Z5065 u20 20) u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2149,Z6480,Z2149,Z2149⟩,⟨Z2978,(R (R (R Z7181 u40 40) u82 82) u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4199 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1317,(R (R Z5248 u20 20) u84 84),Z1317,Z1317⟩,⟨Z2295,(R Z6754 u82 82),Z2295,Z2295⟩,⟨(R u127 Z3152 127),(R Z7288 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4576,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),Z5585,(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128)⟩,⟨(R u49 Z2516 49),Z6891,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3359,(R (R Z7612 u40 40) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z726 15),Z4848,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1893 u38 38),Z6072,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2743 113),(R Z7041 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3639,(R (R Z7750 u40 40) u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4000,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1158 88),Z5112,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2214,Z6568,Z2214,Z2214⟩,⟨(R Z3012 u106 106),(R Z7222 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z354,(R (R Z4237 u20 20) u84 84),Z354,Z354⟩,⟨Z1370,(R (R Z5287 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2347,Z6812,Z2347,Z2347⟩,⟨Z3198,(R Z7351 u94 94),Z3198,Z3198⟩⟩,⟨⟨Z581,Z4676,Z581,Z581⟩,⟨(R u102 Z1750 102),(R Z5773 u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2537 113),Z6917,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3437,Z7650,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z750 79),(R Z4920 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1960 102),Z6168,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2806,(R Z7096 u94 94),Z2806,Z2806⟩,⟨Z3718,(R Z7767 u116 116),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3767,(R (R Z7822 u40 40) u104 104),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4975 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2027 u104 104),Z6260,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7134 u116 116),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4098 u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1282,Z5192,Z1282,Z1282⟩,⟨Z2246,Z6672,Z2246,Z2246⟩,⟨(R u127 Z3063 127),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4400,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 Z1427 96),(R (R Z5308 u20 20) u84 84),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u102 Z2388 102),Z6842,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3237 63),(R Z7440 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4751 u20 20) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1815,(R Z5849 u106 106),Z1815,Z1815⟩,⟨(R u49 Z2598 49),(R (R Z6989 u94 94) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3503,(R (R Z7694 u94 94) u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3847,Z7838,(R u65 Z34 65)⟩,⟨(R Z965 u84 84),(R (R Z5041 u76 76) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2137,Z6428,Z2137,Z2137⟩,⟨(R u113 Z2947 113),Z7162,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4164 u106 106),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1299,(R (R Z5232 u20 20) u84 84),Z1299,Z1299⟩,⟨Z2262,Z6736,Z2262,Z2262⟩,⟨Z3113,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3113,Z3113⟩⟩,⟨⟨Z483,Z4484,Z483,Z483⟩,⟨Z1506,(R Z5567 u106 106),Z1506,Z1506⟩,⟨(R Z2476 u40 40),(R (R Z6867 u40 40) u104 104),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3270 63),Z7481,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z704,Z4799,Z704,Z704⟩,⟨Z1859,Z5992,Z1859,Z1859⟩,⟨(R Z2672 u20 20),(R (R Z7018 u40 40) u104 104),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3582,(R Z7725 u94 94),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1083 22),(R (R Z5069 u20 20) u84 84),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2153,(R (R (R Z6508 u40 40) u94 94) u104 104),Z2153,Z2153⟩,⟨Z2987,(R Z7192 u82 82),Z2987,Z2987⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4206 u20 20) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5255 u20 20) u84 84),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2318,(R Z6759 u82 82),Z2318,Z2318⟩,⟨(R u127 Z3163 127),(R Z7292 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4624 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5692 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2525 113),Z6897,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3394,(R Z7620 u116 116),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z731 15),(R Z4884 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1900 102),Z6080,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2755,(R Z7047 u82 82),Z2755,Z2755⟩,⟨Z3651,Z7754,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4028,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1171,Z5149,Z1171,Z1171⟩,⟨Z2223,Z6584,Z2223,Z2223⟩,⟨(R Z3016 u106 106),(R (R Z7227 u82 82) u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4244 u20 20) u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1377,(R (R Z5291 u20 20) u84 84),Z1377,Z1377⟩,⟨Z2352,Z6820,Z2352,Z2352⟩,⟨Z3202,Z7361,Z3202,Z3202⟩⟩,⟨⟨Z588,Z4692,Z588,Z588⟩,⟨Z1770,Z5779,Z1770,Z1770⟩,⟨(R u49 Z2542 49),Z6927,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3455,Z7658,Z3455,Z3455⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R (R Z4925 u20 20) u76 76) u84 84),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u102 Z1970 102),(R (R Z6192 u82 82) u94 94),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z2815 63),Z7102,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3724,(R (R (R Z7779 u40 40) u104 104) u116 116),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,(R (R Z7826 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4998 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2084,Z6276,Z2084,Z2084⟩,⟨(R u88 Z2889 88),Z7141,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4114 u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1287,(R (R (R Z5215 u20 20) u84 84) u106 106),Z1287,Z1287⟩,⟨Z2250,Z6713,Z2250,Z2250⟩,⟨Z3085,(R (R Z7254 u82 82) u116 116),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z452 65),Z4420,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1452,(R (R Z5312 u20 20) u84 84),Z1452,Z1452⟩,⟨(R Z2397 u106 106),Z6848,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3247 63),(R (R Z7446 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z671,(R (R Z4770 u20 20) u84 84),Z671,Z671⟩,⟨Z1821,Z5865,Z1821,Z1821⟩,⟨(R u113 Z2634 113),(R (R Z6994 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3542,(R (R Z7702 u94 94) u116 116),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,Z7842,(R u1 Z38 1)⟩,⟨Z1023,(R Z5050 u76 76),Z1023,Z1023⟩,⟨Z2141,Z6448,Z2141,Z2141⟩,⟨(R u113 Z2956 113),(R Z7167 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u102 Z282 102),Z4176,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1303,(R (R Z5237 u20 20) u84 84),Z1303,Z1303⟩,⟨Z2276,(R (R Z6741 u40 40) u104 104),Z2276,Z2276⟩,⟨(R (R Z3122 u116 116) u128 128),(R (R Z7280 u82 82) u116 116),(R (R Z3122 u116 116) u128 128),(R (R Z3122 u116 116) u128 128)⟩⟩,⟨⟨Z502,Z4500,Z502,Z502⟩,⟨(R u22 Z1517 22),Z5573,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6873,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3319,(R Z7567 u94 94),Z3319,Z3319⟩⟩,⟨⟨Z712,(R Z4819 u106 106),Z712,Z712⟩,⟨(R Z1868 u116 116),Z6032,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u49 Z2706 49),Z7023,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3594,(R (R Z7730 u94 94) u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3885,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u22 Z1093 22),Z5088,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2157,(R Z6527 u94 94),Z2157,Z2157⟩,⟨Z2991,(R Z7198 u82 82),Z2991,Z2991⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4222 u20 20) u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R (R Z5270 u20 20) u84 84) u106 106),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2331,(R Z6782 u94 94),Z2331,Z2331⟩,⟨Z3175,Z7305,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z557 79),Z4640,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5702,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2529 113),(R Z6907 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3412,Z7629,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z739 15),Z4902,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1911,Z6100,Z1911,Z1911⟩,⟨Z2781,(R Z7052 u82 82),Z2781,Z2781⟩,⟨Z3697,Z7758,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z152,Z4048,Z152,Z152⟩,⟨(R u88 Z1218 88),Z5154,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2230,Z6612,Z2230,Z2230⟩,⟨(R u63 Z3023 63),(R (R Z7235 u82 82) u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4252 u20 20) u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1390 u95 95),(R (R (R Z5295 u20 20) u84 84) u106 106),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2360,Z6828,Z2360,Z2360⟩,⟨Z3211,(R (R Z7382 u40 40) u104 104),Z3211,Z3211⟩⟩,⟨⟨Z618,Z4712,Z618,Z618⟩,⟨Z1796,(R Z5822 u106 106),Z1796,Z1796⟩,⟨(R u49 Z2546 49),Z6940,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3462,(R (R Z7671 u40 40) u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4931 u20 20) u76 76) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R (R Z6205 u40 40) u82 82) u104 104),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z2840 127),(R (R Z7111 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3739,(R Z7788 u116 116),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,(R (R (R Z7830 u40 40) u104 104) u116 116),(R u65 Z25 65)⟩,⟨(R Z939 u20 20),(R Z5017 u76 76),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2108,Z6320,Z2108,Z2108⟩,⟨(R u49 Z2920 49),(R (R Z7154 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4124 u20 20) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1291,(R (R Z5222 u20 20) u84 84),Z1291,Z1291⟩,⟨Z2254,Z6721,Z2254,Z2254⟩,⟨Z3089,(R Z7261 u82 82),Z3089,Z3089⟩⟩,⟨⟨Z469,(R Z4444 u106 106),Z469,Z469⟩,⟨Z1492,Z5543,Z1492,Z1492⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6853 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),(R (R Z7461 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z691,(R (R Z4776 u20 20) u84 84),Z691,Z691⟩,⟨Z1828,Z5890,Z1828,Z1828⟩,⟨Z2652,Z7000,Z2652,Z2652⟩,⟨Z3560,(R (R (R (R Z7715 u40 40) u94 94) u104 104) u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R Z7846 u116 116),(R u1 Z42 1)⟩,⟨Z1069,(R (R Z5059 u20 20) u84 84),Z1069,Z1069⟩,⟨Z2145,Z6464,Z2145,Z2145⟩,⟨Z2966,(R Z7173 u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4194 u20 20) u84 84),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1307,(R (R Z5243 u20 20) u84 84),Z1307,Z1307⟩,⟨(R (R Z2291 u76 76) u106 106),Z6746,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u63 Z3127 63),(R (R Z7284 u82 82) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4564 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5578,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2509 49),Z6880,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3328,(R Z7583 u94 94),Z3328,Z3328⟩⟩,⟨⟨(R Z720 u94 94),Z4823,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1885,Z6056,Z1885,Z1885⟩,⟨(R u113 Z2732 113),Z7033,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3620,Z7740,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3981 u20 20) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1129,(R Z5108 u106 106),Z1129,Z1129⟩,⟨Z2191,(R (R Z6544 u40 40) u104 104),Z2191,Z2191⟩,⟨Z3002,(R (R Z7216 u82 82) u94 94),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4228 u20 20) u84 84) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1356,(R (R Z5274 u20 20) u84 84),Z1356,Z1356⟩,⟨Z2342,Z6788,Z2342,Z2342⟩,⟨Z3194,Z7341,Z3194,Z3194⟩⟩,⟨⟨Z574,(R Z4660 u106 106),Z574,Z574⟩,⟨(R Z1734 u38 38),(R Z5768 u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2533 113),(R Z6912 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3420,(R Z7642 u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z744 79),(R Z4915 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1956 102),(R Z6128 u94 94),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2791 102),(R Z7071 u94 94),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3708,Z7762,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4064 u76 76),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1236,(R Z5174 u106 106),Z1236,Z1236⟩,⟨Z2237,(R (R Z6640 u40 40) u104 104),Z2237,Z2237⟩,⟨(R u127 Z3045 127),(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z406,Z4348,Z406,Z406⟩,⟨Z1397,(R (R Z5300 u20 20) u84 84),Z1397,Z1397⟩,⟨(R Z2370 u38 38),(R Z6833 u94 94),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R (R Z3226 u94 94) u128 128),(R Z7412 u94 94),(R (R Z3226 u94 94) u128 128),(R (R Z3226 u94 94) u128 128)⟩⟩,⟨⟨(R u15 Z631 15),Z4724,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1800,(R Z5839 u106 106),Z1800,Z1800⟩,⟨(R u49 Z2550 49),(R Z6960 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3467,(R Z7679 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z786 79),(R (R (R Z4935 u20 20) u76 76) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1989,(R Z6216 u82 82),Z1989,Z1989⟩,⟨(R u127 Z2849 127),(R (R (R Z7121 u40 40) u94 94) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3758,(R (R Z7798 u40 40) u104 104),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,(R (R Z7819 u40 40) u104 104),(R u1 Z6 1)⟩,⟨(R u96 (R u79 Z794 79) 96),(R (R Z4972 u76 76) u106 106),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2022,Z6248,Z2022,Z2022⟩,⟨Z2860,Z7131,Z2860,Z2860⟩⟩,⟨⟨(R Z190 u84 84),(R Z4084 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1267,Z5186,Z1267,Z1267⟩,⟨Z2243,(R (R Z6652 u40 40) u104 104),Z2243,Z2243⟩,⟨(R u127 Z3057 127),(R (R Z7246 u82 82) u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4372,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1418 u20 20),(R (R Z5305 u20 20) u84 84),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u102 Z2382 102),(R Z6838 u94 94),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3234 63),(R Z7435 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4737 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1812,(R Z5845 u106 106),Z1812,Z1812⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6983 u94 94),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3496,(R Z7691 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,Z7835,(R u65 Z30 65)⟩,⟨Z962,(R (R Z5037 u76 76) u106 106),Z962,Z962⟩,⟨(R Z2133 u106 106),Z6416,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2940 113),Z7159,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4150,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1296,(R (R Z5229 u20 20) u84 84),Z1296,Z1296⟩,⟨Z2259,(R Z6728 u116 116),Z2259,Z2259⟩,⟨Z3100,(R (R (R Z7273 u40 40) u82 82) u104 104),Z3100,Z3100⟩⟩,⟨⟨Z480,Z4466,Z480,Z480⟩,⟨(R (R Z1497 u94 94) u95 95),Z5550,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6864 u40 40) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3266 63),Z7474,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z696,(R (R Z4781 u20 20) u84 84),Z696,Z696⟩,⟨Z1846,Z5968,Z1846,Z1846⟩,⟨(R Z2669 u20 20),(R (R Z7009 u40 40) u104 104),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3575,(R Z7721 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1075,(R (R (R Z5066 u20 20) u84 84) u106 106),Z1075,Z1075⟩,⟨Z2150,(R Z6500 u94 94),Z2150,Z2150⟩,⟨Z2979,(R Z7183 u82 82),Z2979,Z2979⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4200 u20 20) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1318,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1318,Z1318⟩,⟨Z2300,(R Z6755 u82 82),Z2300,Z2300⟩,⟨(R u127 Z3153 127),(R Z7289 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4578,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1659,Z5640,Z1659,Z1659⟩,⟨(R u49 Z2517 49),(R (R Z6894 u40 40) u104 104),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3378,(R (R Z7613 u40 40) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z727 15),(R Z4861 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1894 u38 38),(R (R Z6073 u40 40) u104 104),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2744 113),(R (R Z7042 u82 82) u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3641,(R (R (R Z7751 u40 40) u104 104) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4002,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1159 88),Z5114,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2217,Z6572,Z2217,Z2217⟩,⟨Z3013,(R Z7223 u82 82),Z3013,Z3013⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4238 u20 20) u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1371,(R (R Z5288 u20 20) u84 84),Z1371,Z1371⟩,⟨Z2348,Z6813,Z2348,Z2348⟩,⟨Z3199,(R (R Z7355 u40 40) u104 104),Z3199,Z3199⟩⟩,⟨⟨Z585,Z4680,Z585,Z585⟩,⟨(R u102 Z1751 102),Z5774,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2538 113),(R Z6921 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3451,Z7651,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4922 u20 20) u76 76) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1967 102),(R Z6172 u82 82),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2808 63),Z7097,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3719,(R (R Z7776 u40 40) u104 104),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3771,(R (R Z7823 u40 40) u104 104),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4976 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2028 u104 104),Z6264,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7135,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z194,(R Z4100 u76 76),Z194,Z194⟩,⟨Z1283,(R (R Z5208 u20 20) u84 84),Z1283,Z1283⟩,⟨Z2247,Z6676,Z2247,Z2247⟩,⟨Z3068,(R Z7251 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z447 65),Z4404,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1433 96),(R (R Z5309 u20 20) u84 84),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u102 Z2389 102),Z6843,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3238 63),(R (R Z7441 u94 94) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4754,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1817,Z5856,Z1817,Z1817⟩,⟨(R u49 Z2610 49),(R Z6990 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3505,(R Z7695 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z3848,Z7839,Z35⟩,⟨(R Z966 u84 84),(R Z5043 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2138,Z6432,Z2138,Z2138⟩,⟨(R u113 Z2952 113),Z7163,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z269 u38 38),Z4168,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1300,(R (R Z5233 u20 20) u84 84),Z1300,Z1300⟩,⟨Z2266,(R Z6737 u94 94),Z2266,Z2266⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R (R Z7277 u40 40) u82 82) u104 104),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z484,(R Z4488 u106 106),Z484,Z484⟩,⟨(R u22 Z1508 22),(R Z5568 u106 106),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2477,(R (R Z6868 u40 40) u104 104),Z2477,Z2477⟩,⟨(R u63 Z3272 63),Z7484,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z706,Z4814,Z706,Z706⟩,⟨(R (R Z1865 u104 104) u116 116),Z5996,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z2673 u20 20),(R (R (R Z7019 u40 40) u104 104) u116 116),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3585,(R Z7726 u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1084 22),(R (R Z5070 u20 20) u84 84),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2154,(R Z6512 u94 94),Z2154,Z2154⟩,⟨Z2988,(R (R (R Z7195 u40 40) u82 82) u104 104),Z2988,Z2988⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4208 u20 20) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5256 u20 20) u84 84),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2319,(R (R Z6761 u82 82) u116 116),Z2319,Z2319⟩,⟨(R u127 Z3164 127),Z7295,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4628,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5694,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2526 113),Z6900,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3395,Z7622,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z732 15),(R Z4885 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1901 102),Z6084,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u22 Z2757 22),(R Z7048 u82 82),(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3661,Z7755,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4032,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1181 u95 95),(R Z5150 u106 106),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2224,Z6588,Z2224,Z2224⟩,⟨(R Z3017 u106 106),(R Z7228 u82 82),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4246 u20 20) u84 84),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1382,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1382,Z1382⟩,⟨Z2354,(R (R Z6822 u40 40) u104 104),Z2354,Z2354⟩,⟨Z3203,(R (R Z7363 u40 40) u104 104),Z3203,Z3203⟩⟩,⟨⟨Z589,Z4696,Z589,Z589⟩,⟨Z1782,Z5784,Z1782,Z1782⟩,⟨(R u49 Z2543 49),Z6930,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3456,(R (R Z7668 u40 40) u104 104),Z3456,Z3456⟩⟩,⟨⟨Z758,(R (R (R Z4927 u20 20) u76 76) u84 84),Z758,Z758⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6196 u82 82),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u63 Z2826 63),Z7106,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3729,(R (R Z7780 u40 40) u104 104),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R (R (R Z7827 u40 40) u104 104) u116 116),(R u65 Z22 65)⟩,⟨(R u22 Z882 22),(R Z5013 u76 76),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z2086,Z6280,Z2086,Z2086⟩,⟨(R (R (R Z2906 u104 104) u116 116) u128 128),Z7147,(R (R (R Z2906 u104 104) u116 116) u128 128),(R (R (R Z2906 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4116 u76 76),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1288,(R (R Z5219 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2251,(R Z6714 u82 82),Z2251,Z2251⟩,⟨Z3086,(R Z7255 u82 82),Z3086,Z3086⟩⟩,⟨⟨Z455,Z4422,Z455,Z455⟩,⟨Z1471,Z5421,Z1471,Z1471⟩,⟨Z2401,(R (R Z6849 u40 40) u104 104),Z2401,Z2401⟩,⟨(R u127 Z3253 127),(R (R Z7454 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z688,(R (R Z4771 u20 20) u84 84),Z688,Z688⟩,⟨Z1822,Z5868,Z1822,Z1822⟩,⟨(R u113 Z2635 113),Z6995,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3553,(R (R (R Z7712 u40 40) u94 94) u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R Z7843 u116 116),(R u1 Z39 1)⟩,⟨(R u22 Z1025 22),(R Z5052 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2142,(R Z6452 u94 94),Z2142,Z2142⟩,⟨(R u113 Z2958 113),Z7168,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z284,Z4178,Z284,Z284⟩,⟨Z1304,(R (R Z5239 u20 20) u84 84),Z1304,Z1304⟩,⟨Z2285,Z6742,Z2285,Z2285⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7281 u82 82),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R Z506 u76 76),Z4510,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u22 Z1518 22),Z5574,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R Z2502 u104 104),Z6874,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3320,(R (R Z7571 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z715,Z4820,Z715,Z715⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6036 u82 82),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u49 Z2719 49),Z7026,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3595,(R Z7732 u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3976 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1094 22),Z5102,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2159,(R Z6532 u94 94),Z2159,Z2159⟩,⟨Z2992,(R Z7200 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4224 u20 20) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1341,(R (R Z5271 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2339,Z6783,Z2339,Z2339⟩,⟨Z3177,(R Z7332 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R Z562 u76 76),Z4648,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5706,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2530 113),(R Z6908 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3413,(R Z7633 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1913,(R Z6104 u82 82),Z1913,Z1913⟩,⟨(R u102 Z2782 102),Z7058,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3701,Z7759,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z159,(R Z4052 u76 76),Z159,Z159⟩,⟨(R u96 (R u88 Z1228 88) 96),Z5155,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2231,Z6628,Z2231,Z2231⟩,⟨(R u63 Z3024 63),(R Z7237 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4320,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1392 u95 95),(R (R (R Z5296 u20 20) u84 84) u106 106),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2361,(R Z6829 u94 94),Z2361,Z2361⟩,⟨Z3220,Z7387,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z620 15),Z4714,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1797,Z5829,Z1797,Z1797⟩,⟨(R u49 Z2547 49),Z6941,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3463,(R (R Z7672 u40 40) u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4932 u20 20) u76 76) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1975 102),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2841 127),Z7112,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3745,Z7789,Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R (R (R Z7831 u40 40) u104 104) u116 116),(R u65 Z26 65)⟩,⟨(R Z940 u20 20),(R Z5019 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2121,(R (R Z6323 u40 40) u104 104),Z2121,Z2121⟩,⟨(R u49 Z2921 49),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4132,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1292,(R (R Z5223 u20 20) u84 84),Z1292,Z1292⟩,⟨Z2255,Z6722,Z2255,Z2255⟩,⟨Z3091,(R (R Z7262 u82 82) u116 116),Z3091,Z3091⟩⟩,⟨⟨Z471,Z4448,Z471,Z471⟩,⟨Z1493,(R Z5544 u106 106),Z1493,Z1493⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6855,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3258 127),(R (R Z7469 u40 40) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z692,(R (R (R Z4777 u20 20) u84 84) u106 106),Z692,Z692⟩,⟨Z1832,Z5918,Z1832,Z1832⟩,⟨Z2655,(R (R Z7002 u40 40) u104 104),Z2655,Z2655⟩,⟨Z3561,(R (R (R Z7716 u40 40) u94 94) u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,Z7848,(R u1 Z43 1)⟩,⟨(R Z1070 u86 86),(R (R Z5060 u20 20) u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2146,(R (R Z6468 u40 40) u104 104),Z2146,Z2146⟩,⟨Z2968,(R Z7175 u82 82),Z2968,Z2968⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4196 u20 20) u84 84),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1308,(R (R Z5244 u20 20) u84 84),Z1308,Z1308⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6749 u82 82),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3128 63),(R Z7285 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z510 u106 106),Z4568,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5580,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2511 49),(R Z6882 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3351,(R Z7584 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R Z721 u94 94),Z4825,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1886,(R Z6060 u94 94),Z1886,Z1886⟩,⟨(R u113 Z2733 113),(R Z7034 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3632,(R (R Z7741 u40 40) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3982 u20 20) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1153 u24 24),Z5109,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2203,Z6548,Z2203,Z2203⟩,⟨Z3004,(R Z7218 u82 82),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4232 u20 20) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1364,(R (R Z5275 u20 20) u84 84),Z1364,Z1364⟩,⟨Z2343,Z6791,Z2343,Z2343⟩,⟨Z3195,(R Z7343 u94 94),Z3195,Z3195⟩⟩,⟨⟨Z576,(R Z4664 u106 106),Z576,Z576⟩,⟨(R Z1735 u38 38),(R Z5770 u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2534 113),(R (R Z6914 u82 82) u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3432,(R (R Z7645 u40 40) u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z746 79),(R Z4916 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1957 102),Z6132,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2793 102),(R (R Z7075 u40 40) u104 104),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3710,(R Z7763 u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z174,(R Z4068 u76 76),Z174,Z174⟩,⟨Z1259,(R Z5175 u106 106),Z1259,Z1259⟩,⟨Z2238,(R (R (R Z6644 u40 40) u104 104) u116 116),Z2238,Z2238⟩,⟨(R u127 Z3049 127),(R (R Z7242 u82 82) u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4352,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1398,(R (R Z5301 u20 20) u84 84),Z1398,Z1398⟩,⟨(R Z2373 u38 38),(R Z6834 u94 94),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R (R Z3227 u94 94) u128 128),Z7424,(R (R Z3227 u94 94) u128 128),(R (R Z3227 u94 94) u128 128)⟩⟩,⟨⟨(R u15 Z634 15),Z4728,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1801,(R Z5841 u106 106),Z1801,Z1801⟩,⟨(R u49 Z2551 49),(R (R Z6964 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3488,(R Z7685 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R (R (R Z4936 u20 20) u76 76) u84 84),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1990,(R Z6220 u82 82),Z1990,Z1990⟩,⟨(R u127 Z2850 127),(R Z7122 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3759,(R (R Z7801 u40 40) u104 104),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3764,(R (R (R Z7820 u40 40) u104 104) u116 116),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4973 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2024 u104 104),(R Z6252 u94 94),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2870,Z7132,Z2870,Z2870⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4092 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1268,Z5189,Z1268,Z1268⟩,⟨Z2244,Z6656,Z2244,Z2244⟩,⟨(R u127 Z3061 127),(R (R Z7247 u82 82) u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4374,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1420 u20 20) u32 32),(R (R Z5306 u20 20) u84 84),(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨(R u102 Z2383 102),Z6839,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3235 63),(R (R (R Z7437 u40 40) u94 94) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4741 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1813,(R Z5846 u106 106),Z1813,Z1813⟩,⟨Z2594,(R (R (R Z6985 u40 40) u94 94) u104 104),Z2594,Z2594⟩,⟨Z3498,(R Z7692 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3831,Z7836,(R u65 Z31 65)⟩,⟨Z963,(R (R Z5038 u76 76) u106 106),Z963,Z963⟩,⟨(R Z2134 u106 106),Z6420,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2943 113),(R Z7160 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z244,Z4152,Z244,Z244⟩,⟨Z1297,(R (R Z5230 u20 20) u84 84),Z1297,Z1297⟩,⟨Z2260,Z6729,Z2260,Z2260⟩,⟨Z3101,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3101,Z3101⟩⟩,⟨⟨Z481,Z4468,Z481,Z481⟩,⟨(R Z1499 u95 95),Z5565,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2454,(R (R Z6865 u40 40) u104 104),Z2454,Z2454⟩,⟨(R u63 Z3267 63),Z7477,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z697,(R (R Z4782 u20 20) u84 84),Z697,Z697⟩,⟨Z1848,Z5980,Z1848,Z1848⟩,⟨(R Z2670 u20 20),(R (R Z7016 u40 40) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3578,(R Z7722 u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1081 22),(R (R Z5067 u20 20) u84 84),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2151,(R Z6504 u94 94),Z2151,Z2151⟩,⟨Z2981,(R Z7186 u82 82),Z2981,Z2981⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4202 u20 20) u84 84),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1324,(R (R Z5253 u20 20) u84 84),Z1324,Z1324⟩,⟨Z2312,(R (R (R Z6757 u40 40) u82 82) u104 104),Z2312,Z2312⟩,⟨(R u127 Z3154 127),(R (R Z7290 u82 82) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4582,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5688 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2518 49),Z6895,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3392,(R (R Z7616 u40 40) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z728 15),Z4866,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1896 u38 38),(R (R Z6075 u40 40) u104 104),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2745 113),(R Z7043 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3642,(R (R Z7752 u40 40) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4020,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1161 88),(R Z5120 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2218,(R (R Z6576 u40 40) u104 104),Z2218,Z2218⟩,⟨(R Z3014 u106 106),(R (R Z7224 u82 82) u116 116),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4240 u20 20) u84 84),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1375,(R (R Z5289 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2349,(R Z6818 u94 94),Z2349,Z2349⟩,⟨Z3200,Z7356,Z3200,Z3200⟩⟩,⟨⟨Z586,Z4684,Z586,Z586⟩,⟨(R Z1762 u106 106),Z5775,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2540 113),Z6923,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3452,(R (R Z7653 u40 40) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4923 u20 20) u76 76) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1968 102),(R Z6184 u82 82),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2811 63),(R (R Z7100 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3721,(R (R Z7777 u40 40) u104 104),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R (R (R Z7824 u40 40) u104 104) u116 116),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4978 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2029,(R (R Z6268 u40 40) u104 104),Z2029,Z2029⟩,⟨(R (R Z2884 u24 24) u40 40),Z7136,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4106 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1285,(R (R Z5212 u20 20) u84 84),Z1285,Z1285⟩,⟨Z2248,Z6684,Z2248,Z2248⟩,⟨Z3071,(R Z7252 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z449 65),Z4408,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5310 u20 20) u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2390,Z6844,Z2390,Z2390⟩,⟨(R u63 Z3241 63),(R Z7442 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4761 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1818,Z5858,Z1818,Z1818⟩,⟨(R u113 Z2632 113),(R Z6991 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3536,(R Z7696 u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R Z7840 u116 116),(R u1 Z36 1)⟩,⟨(R Z967 u84 84),(R Z5045 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2139,Z6436,Z2139,Z2139⟩,⟨(R u113 Z2953 113),Z7165,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z275,Z4172,Z275,Z275⟩,⟨Z1301,(R (R Z5234 u20 20) u84 84),Z1301,Z1301⟩,⟨Z2273,Z6738,Z2273,Z2273⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7278 u82 82),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z485,Z4492,Z485,Z485⟩,⟨(R u22 Z1509 22),(R Z5569 u106 106),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R Z2478 u40 40),Z6869,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3317,Z7485,Z3317,Z3317⟩⟩,⟨⟨Z708,Z4816,Z708,Z708⟩,⟨(R Z1866 u104 104),(R (R Z6004 u40 40) u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2700,(R (R Z7020 u40 40) u104 104),Z2700,Z2700⟩,⟨Z3587,(R Z7728 u94 94),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3883,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u22 Z1085 22),(R (R Z5071 u20 20) u84 84),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2155,(R Z6516 u94 94),Z2155,Z2155⟩,⟨Z2989,(R Z7196 u82 82),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4214 u20 20) u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1338 u82 82),(R (R Z5257 u20 20) u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2326,(R Z6762 u82 82),Z2326,Z2326⟩,⟨(R u127 Z3165 127),(R Z7296 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4632,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5698,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2527 113),(R Z6901 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3397,(R Z7624 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z735 15),(R Z4888 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1905 102),Z6088,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u22 Z2762 22),(R Z7049 u82 82),(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3665,(R Z7756 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z139,Z4036,Z139,Z139⟩,⟨(R u96 (R u88 Z1216 88) 96),Z5151,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2225,Z6600,Z2225,Z2225⟩,⟨Z3018,(R (R (R Z7231 u40 40) u82 82) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4248 u20 20) u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1388 u95 95),(R (R (R Z5293 u20 20) u84 84) u106 106),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2355,Z6824,Z2355,Z2355⟩,⟨Z3208,(R (R Z7378 u40 40) u104 104),Z3208,Z3208⟩⟩,⟨⟨Z590,Z4700,Z590,Z590⟩,⟨Z1788,Z5788,Z1788,Z1788⟩,⟨(R u49 Z2544 49),Z6936,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3458,(R (R Z7669 u40 40) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4929 u20 20) u76 76) u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6200 u82 82),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z2834 127),(R Z7107 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3733,(R (R Z7781 u40 40) u104 104),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3797,(R (R Z7828 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R Z888 u20 20),(R (R Z5014 u76 76) u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2105,Z6292,Z2105,Z2105⟩,⟨Z2912,(R (R Z7152 u40 40) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z221 65),(R Z4120 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1289,(R (R Z5220 u20 20) u84 84),Z1289,Z1289⟩,⟨Z2252,Z6716,Z2252,Z2252⟩,⟨Z3087,(R Z7256 u82 82),Z3087,Z3087⟩⟩,⟨⟨Z459,Z4424,Z459,Z459⟩,⟨Z1490,Z5430,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6851,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3254 127),Z7457,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z689,(R (R Z4772 u20 20) u84 84),Z689,Z689⟩,⟨Z1826,Z5870,Z1826,Z1826⟩,⟨(R u113 Z2636 113),Z6996,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3555,(R (R (R Z7713 u40 40) u94 94) u104 104),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,Z7844,(R u1 Z40 1)⟩,⟨Z1063,(R Z5053 u76 76),Z1063,Z1063⟩,⟨Z2143,Z6456,Z2143,Z2143⟩,⟨Z2961,Z7169,Z2961,Z2961⟩⟩,⟨⟨(R u102 Z286 102),Z4180,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1305,(R (R (R Z5240 u20 20) u84 84) u106 106),Z1305,Z1305⟩,⟨(R Z2289 u106 106),Z6743,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3124,(R Z7282 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4512,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1519,Z5576,Z1519,Z1519⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6875 u116 116),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3324,Z7577,Z3324,Z3324⟩⟩,⟨⟨(R Z718 u94 94),Z4821,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6040,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u113 Z2727 113),Z7027,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3596,(R (R Z7734 u40 40) u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3978,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1095 22),Z5105,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2162,Z6536,Z2162,Z2162⟩,⟨Z2995,(R Z7201 u82 82),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4225 u20 20) u84 84) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1343,(R (R Z5272 u20 20) u84 84),Z1343,Z1343⟩,⟨Z2340,Z6785,Z2340,Z2340⟩,⟨Z3182,(R (R Z7336 u40 40) u104 104),Z3182,Z3182⟩⟩,⟨⟨Z567,(R Z4652 u106 106),Z567,Z567⟩,⟨Z1712,(R Z5761 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2531 113),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3417,(R (R (R Z7636 u40 40) u94 94) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z742 79),(R Z4906 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1923,Z6108,Z1923,Z1923⟩,⟨(R u102 Z2787 102),Z7062,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3703,(R Z7760 u116 116),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4054 u20 20) u76 76) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5165 u106 106),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2235,(R (R Z6632 u40 40) u104 104),Z2235,Z2235⟩,⟨(R u63 Z3025 63),(R (R Z7238 u82 82) u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u88 Z396 88),Z4340,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1393 u95 95),(R (R (R Z5297 u20 20) u84 84) u106 106),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2364,(R Z6830 u94 94),Z2364,Z2364⟩,⟨(R Z3224 u128 128),Z7388,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R u15 Z621 15),Z4716,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1798,Z5831,Z1798,Z1798⟩,⟨(R u49 Z2548 49),Z6944,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3464,Z7676,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z4933 u20 20) u76 76) u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R (R Z6208 u40 40) u82 82) u104 104),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 Z2846 127),Z7117,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3747,(R Z7795 u116 116),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3826,(R (R Z7832 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R Z941 u20 20),(R Z5020 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2125,Z6404,Z2125,Z2125⟩,⟨(R u49 Z2926 49),(R (R Z7156 u40 40) u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4136,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1293,(R (R Z5225 u20 20) u84 84),Z1293,Z1293⟩,⟨Z2256,(R (R Z6724 u40 40) u104 104),Z2256,Z2256⟩,⟨Z3092,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3092,Z3092⟩⟩,⟨⟨Z472,Z4452,Z472,Z472⟩,⟨(R (R Z1494 u94 94) u95 95),Z5546,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6857,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3260 127),(R (R Z7470 u40 40) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z693,(R (R Z4778 u20 20) u84 84),Z693,Z693⟩,⟨Z1833,Z5956,Z1833,Z1833⟩,⟨Z2658,Z7004,Z2658,Z2658⟩,⟨Z3566,(R (R (R Z7717 u40 40) u94 94) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R Z7850 u116 116),(R u1 Z44 1)⟩,⟨(R Z1071 u86 86),(R (R Z5061 u20 20) u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2147,Z6472,Z2147,Z2147⟩,⟨Z2971,(R (R Z7177 u82 82) u94 94),Z2971,Z2971⟩⟩,⟨⟨Z300,(R (R Z4197 u20 20) u84 84),Z300,Z300⟩,⟨Z1311,(R (R Z5245 u20 20) u84 84),Z1311,Z1311⟩,⟨(R Z2293 u76 76),(R Z6752 u82 82),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u63 Z3140 63),(R Z7286 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4572,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5581,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2514 49),(R Z6884 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3352,(R Z7586 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R Z722 u94 94),Z4841,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1887,Z6064,Z1887,Z1887⟩,⟨(R u113 Z2738 113),Z7036,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3633,(R (R Z7748 u40 40) u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3984 u20 20) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1154 u24 24),Z5110,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2210,Z6552,Z2210,Z2210⟩,⟨Z3006,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3006,Z3006⟩⟩,⟨⟨Z349,(R (R Z4234 u20 20) u84 84),Z349,Z349⟩,⟨Z1366,(R (R Z5276 u20 20) u84 84),Z1366,Z1366⟩,⟨Z2344,Z6810,Z2344,Z2344⟩,⟨Z3196,(R (R (R Z7346 u40 40) u94 94) u104 104),Z3196,Z3196⟩⟩,⟨⟨Z579,(R Z4668 u106 106),Z579,Z579⟩,⟨Z1736,(R Z5771 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2535 113),(R Z6915 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3434,Z7646,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z747 79),(R Z4917 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1958 102),Z6136,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2796 102),Z7080,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3713,Z7765,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z180,(R Z4072 u76 76),Z180,Z180⟩,⟨Z1260,(R Z5177 u106 106),Z1260,Z1260⟩,⟨Z2240,(R (R Z6645 u40 40) u104 104),Z2240,Z2240⟩,⟨(R u127 Z3050 127),(R (R Z7243 u82 82) u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4356,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1404,(R (R Z5302 u20 20) u84 84),Z1404,Z1404⟩,⟨(R u102 Z2376 102),(R Z6835 u94 94),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R (R Z3229 u94 94) u128 128),(R (R Z7427 u40 40) u104 104),(R (R Z3229 u94 94) u128 128),(R (R Z3229 u94 94) u128 128)⟩⟩,⟨⟨(R u79 Z645 79),Z4732,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1808,(R Z5842 u106 106),Z1808,Z1808⟩,⟨(R u113 Z2572 113),Z6972,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3489,Z7687,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z788 79),(R Z4952 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2001 u40 40),(R Z6228 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2852 127),(R Z7123 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3760,(R (R Z7802 u40 40) u104 104),Z3760,Z3760⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32313 ok32313)
