import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s30179 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408215) (lf 15839494252) (lf 57349)) (node (lf 8191210140627507527822) (lf 95663954690094) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023109831) (lf 860288695843356722) (lf 127008023109831) (lf 127008023109831)) (node (lf 1657386792662171752) (lf 1062926485121990668) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 900799099506311300) (lf 10469531676) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 33538124898317) (lf 14630469716) (lf 33538124898317) (lf 33538124898317)) (node (lf 1728595) (lf 120959835824202) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 97863514603556) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187857) (lf 119856431841296) (lf 1187857) (lf 1187857)) (node (lf 64324987412501) (lf 882810539452432392) (lf 64324987412501) (lf 64324987412501)) (node (lf 778319) (lf 891787497707962376) (lf 778319) (lf 778319)) (node (lf 2105595) (lf 7748515307749944885286) (lf 2105595) (lf 2105595))) (node (node (lf 10330320810210796666888) (lf 138548935098396) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 102816351084699) (lf 122606955348004) (lf 102816351084699) (lf 102816351084699)) (node (lf 8121032777) (lf 6124985642184786214924) (lf 8121032777) (lf 8121032777)) (node (lf 3260709) (lf 14765457464) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335435) (lf 3195235) (lf 1335435) (lf 1335435)) (node (lf 88255274414894044026257412) (lf 1080962874132234292) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13490512009) (lf 1004410481391730744) (lf 13490512009) (lf 13490512009)) (node (lf 7718199347) (lf 7231925398996240449556) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624254603) (lf 12483584058) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567594819598) (lf 138555109113976) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089988771729391762) (lf 1802335) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905708437688) (lf 134148203708452) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1187977) (lf 900814488306286616) (lf 1187977) (lf 1187977)) (node (lf 134152768102578) (lf 1062924286098661384) (lf 134152768102578) (lf 134152768102578)) (node (lf 1892581) (lf 7231889363602151653384) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 8707664936990316838954) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111123) (lf 8855247897879028072492) (lf 14698111123) (lf 14698111123)) (node (lf 68723570810925) (lf 115455096930340) (lf 68723570810925) (lf 68723570810925)) (node (lf 1941613) (lf 76972793561100) (lf 1941613) (lf 1941613)) (node (lf 3277107) (lf 1802300) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9463472261) (lf 3506545) (lf 9463472261) (lf 9463472261)) (node (lf 3825524745) (lf 100062001201206) (lf 3825524745) (lf 3825524745)) (node (lf 1053962173398212802) (lf 1826876) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 66528306045013) (lf 115458653700116) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 81000834017446539126980612) (lf 1335392) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131953073684624) (lf 117654187327564) (lf 131953073684624) (lf 131953073684624)) (node (lf 1108007568553951430) (lf 134153237332072) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846119099) (lf 14093533220) (lf 16846119099) (lf 16846119099))) (node (node (lf 7748434236364146507923) (lf 688152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 9396019212) (lf 135801968320663) (lf 135801968320663)) (node (lf 7315726437) (lf 9127297032) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 129753781469226) (lf 3293443) (lf 3293443))) (node (node (lf 88521223348365) (lf 900814488574951468) (lf 88521223348365) (lf 88521223348365)) (node (lf 614467) (lf 1004403883113906214) (lf 614467) (lf 614467)) (node (lf 139104127639725) (lf 765688909446594572) (lf 139104127639725) (lf 139104127639725)) (node (lf 3227973) (lf 14765555780) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355786375) (lf 3506557) (lf 13355786375) (lf 13355786375)) (node (lf 96218878664843) (lf 138551887888456) (lf 96218878664843) (lf 96218878664843)) (node (lf 12322920488879339913230) (lf 1062957277017636932) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1117027414004498612) (lf 120957419438116) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1140973579) (lf 9663873040) (lf 1140973579) (lf 1140973579)) (node (lf 133603213598867) (lf 105014501302310) (lf 133603213598867) (lf 133603213598867)) (node (lf 120410684874907) (lf 666607514057605128) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872513900345131228) (lf 7748398214159633039398) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 98966046916740) (lf 774704904257503260) (lf 98966046916740) (lf 98966046916740)) (node (lf 8120639513) (lf 909832138022010900) (lf 8120639513) (lf 8120639513)) (node (lf 7986815079) (lf 909801898499457032) (lf 7986815079) (lf 7986815079)) (node (lf 3326229) (lf 101162049568824) (lf 3326229) (lf 3326229))) (node (node (lf 778267) (lf 1135001672419639340) (lf 778267) (lf 778267)) (node (lf 1026930679425286276) (lf 122606955495466) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449731119) (lf 7748515293456293724172) (lf 7449731119) (lf 7449731119)) (node (lf 3391821) (lf 1098987168515031110) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 155659) (lf 3440987) (lf 134156257230956) (lf 155659)) (node (lf 2214797329) (lf 837768492375031860) (lf 2214797329) (lf 2214797329)) (node (lf 7896134315035445444742) (lf 1004410480989077554) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194349) (lf 945837291111481364) (lf 16175194349) (lf 16175194349))) (node (node (lf 109960827576452) (lf 13087637548) (lf 109960827576452) (lf 109960827576452)) (node (lf 59927477723173) (lf 16912449620) (lf 59927477723173) (lf 59927477723173)) (node (lf 63228026216531) (lf 1062972121162809418) (lf 63228026216531) (lf 63228026216531)) (node (lf 2039929) (lf 891813885987192868) (lf 2039929) (lf 2039929))) (node (node (lf 1224996691971784716) (lf 138548129792016) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 31339638464533) (lf 891787499385962504) (lf 31339638464533) (lf 31339638464533)) (node (lf 193522637217886) (lf 74773770305544) (lf 193522637217886) (lf 193522637217886)) (node (lf 2105535) (lf 9002893904764476096550) (lf 2105535) (lf 2105535))) (node (node (lf 10330428900450345582600) (lf 85768350105628) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 855786745484361882) (lf 12818284580) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7315742763) (lf 81373255860236) (lf 7315742763) (lf 7315742763)) (node (lf 3162411) (lf 120958627938360) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7158066364012550996100) (lf 3342691) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 1080962874132299828) (lf 100617059360903) (lf 100617059360903)) (node (lf 50033081294923) (lf 1004418177973239864) (lf 50033081294923) (lf 50033081294923)) (node (lf 16443662515) (lf 828743699323617300) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624369291) (lf 1335372) (lf 13624369291) (lf 13624369291)) (node (lf 11745419407) (lf 1117002666804346952) (lf 11745419407) (lf 11745419407)) (node (lf 46734814781461) (lf 1826920) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615731) (lf 13153894436) (lf 8389615731) (lf 8389615731))) (node (node (lf 5570207763) (lf 1135001672419213336) (lf 5570207763) (lf 5570207763)) (node (lf 93694038668630720082395158) (lf 76972189581324) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1876131) (lf 8707628889501600137224) (lf 1876131) (lf 1876131)) (node (lf 8658034785) (lf 8707691958588081111082) (lf 8658034785) (lf 8658034785))) (node (node (lf 8043618171440365453450) (lf 102266124582956) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11658900734477227950124) (lf 1826852) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 68727060930661) (lf 6567788564747913576460) (lf 68727060930661) (lf 68727060930661)) (node (lf 3424567) (lf 14764802108) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221601413) (lf 3277173) (lf 13221601413) (lf 13221601413)) (node (lf 7046897701) (lf 12483035194) (lf 7046897701) (lf 7046897701)) (node (lf 8634058124478159274122) (lf 129757338239036) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 112434528969722038816768052) (lf 9932963860) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 86321394720907) (lf 16107724912) (lf 86321394720907) (lf 86321394720907)) (node (lf 63225610018867) (lf 138546787385420) (lf 63225610018867) (lf 63225610018867)) (node (lf 9076798001593970114710) (lf 6124949611188743929864) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366077) (lf 852004) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 29139004497941) (lf 16107044888) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651826838) (lf 1062926485121916940) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852630117) (lf 1098953083654209544) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 101167015591986) (lf 3244301) (lf 3244301))) (node (node (lf 720662262378037388) (lf 94563637755948) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1663171) (lf 1004410480183771174) (lf 1663171) (lf 1663171)) (node (lf 139104127590573) (lf 7453313345080875483148) (lf 139104127590573) (lf 139104127590573)) (node (lf 3162439) (lf 120959433244740) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355901063) (lf 3408255) (lf 13355901063) (lf 13355901063)) (node (lf 129204227498123) (lf 14630469708) (lf 129204227498123) (lf 129204227498123)) (node (lf 16040714439) (lf 909835982755938374) (lf 16040714439) (lf 16040714439)) (node (lf 8121147507) (lf 828755793682972708) (lf 8121147507) (lf 8121147507))) (node (node (lf 3154239499) (lf 94567664025616) (lf 3154239499) (lf 3154239499)) (node (lf 8929061900174174208146) (lf 1004384089891045384) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9224371956933029675162) (lf 7231790284410349322248) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1139548161054703836) (lf 7231925408891845099558) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3691192343) (lf 810733701276532764) (lf 3691192343) (lf 3691192343)) (node (lf 136351858475188) (lf 9932890132) (lf 136351858475188) (lf 136351858475188)) (node (lf 16040911047) (lf 9002956938666584981512) (lf 16040911047) (lf 16040911047)) (node (lf 3473689) (lf 7453367412465659838520) (lf 3473689) (lf 3473689))) (node (node (lf 86441664369572614215221262) (lf 100067235512366) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 47834057990151) (lf 891817740988891178) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175194287) (lf 9002893890470824935436) (lf 16175194287) (lf 16175194287)) (node (lf 3440975) (lf 129755928952906) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 1204357) (lf 1204357)) (node (lf 10805805200) (lf 12080283700) (lf 10805805200) (lf 10805805200)) (node (lf 1646665) (lf 14966734898) (lf 1646665) (lf 1646665)) (node (lf 17248952557) (lf 7231871355800711905300) (lf 17248952557) (lf 17248952557))) (node (node (lf 2885787659) (lf 981891932693938220) (lf 2885787659) (lf 2885787659)) (node (lf 11611234445) (lf 131956025983066) (lf 11611234445) (lf 11611234445)) (node (lf 102157552558725185994768402) (lf 120960373481554) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13872496543863466164280) (lf 101162049536036) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1187983) (lf 927820694518611984) (lf 1187983) (lf 1187983)) (node (lf 64325524299813) (lf 12818907144) (lf 64325524299813) (lf 64325524299813)) (node (lf 1585337444088922144) (lf 6789149491433807593480) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056383) (lf 945847188192903206) (lf 2056383) (lf 2056383))) (node (node (lf 6107144219) (lf 6641611587432091074604) (lf 6107144219) (lf 6107144219)) (node (lf 9224227823600260169882) (lf 122608700391460) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906726091) (lf 765688905285795852) (lf 15906726091) (lf 15906726091)) (node (lf 3326251) (lf 909834881834975292) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483101701) (lf 3309933) (lf 2483101701) (lf 2483101701)) (node (lf 819750800901554310) (lf 109963377180726) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50032947060747) (lf 105015709335608) (lf 50032947060747) (lf 50032947060747)) (node (lf 16846315699) (lf 1098959680723976212) (lf 16846315699) (lf 16846315699))) (node (node (lf 42332338626571) (lf 13826023502) (lf 42332338626571) (lf 42332338626571)) (node (lf 8781505959233624260750) (lf 963880277863219272) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1531287650685304852) (lf 16375513183) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16980599027) (lf 1098986069003108388) (lf 16980599027) (lf 16980599027))) (node (node (lf 10403094675) (lf 98962489376792) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957911) (lf 801717705861644300) (lf 101717107957911) (lf 101717107957911)) (node (lf 1892515) (lf 7231952413996934955016) (lf 1892515) (lf 1892515)) (node (lf 17249018097) (lf 1062942977796046890) (lf 17249018097) (lf 17249018097))) (node (node (lf 10477894764999764770828) (lf 113261241024556) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 516155) (lf 6980100132) (lf 516155) (lf 516155)) (node (lf 68726792233005) (lf 91268860657676) (lf 68726792233005) (lf 68726792233005)) (node (lf 3522875) (lf 108864805060676) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617319431) (lf 3424633) (lf 2617319431) (lf 2617319431)) (node (lf 1333122668064702472) (lf 102261024456762) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 59928551661581) (lf 945863680263340100) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104664576181) (lf 1098959680724336660) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 95118293049477) (lf 16644595832) (lf 95118293049477) (lf 95118293049477)) (node (lf 63225878437907) (lf 981897974907617358) (lf 63225878437907) (lf 63225878437907)) (node (lf 12765696389844703002650) (lf 7231754255613330292744) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14020102025498824900668) (lf 129757136912420) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 46732801187861) (lf 5637767192) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772813337) (lf 860280997248581652) (lf 31339772813337) (lf 31339772813337)) (node (lf 7852564517) (lf 990899679288393736) (lf 7852564517) (lf 7852564517)) (node (lf 3408145) (lf 107764085456946) (lf 3408145) (lf 3408145))) (node (node (lf 990878240020267148) (lf 1080958476085723180) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926090784102505085681668) (lf 1004418176765280294) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1135039063399415980) (lf 8707691942095406694412) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3293511) (lf 1098986069003403332) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1140924423) (lf 9664225296) (lf 1140924423) (lf 1140924423)) (node (lf 8633913991695816810658) (lf 16912449612) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 13893181585) (lf 120959567388742) (lf 13893181585) (lf 13893181585)) (node (lf 7986896983) (lf 93465468026916) (lf 7986896983) (lf 7986896983))) (node (node (lf 11745239183) (lf 98965710602256) (lf 11745239183) (lf 11745239183)) (node (lf 31339638579237) (lf 860278797419986952) (lf 31339638579237) (lf 31339638579237)) (node (lf 16913244378) (lf 8707529810309797806088) (lf 16913244378) (lf 16913244378)) (node (lf 1056879) (lf 7231952430489609371686) (lf 1056879) (lf 1056879))) (node (node (lf 14429642899) (lf 109961632350236) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 1062954525352886292) (lf 1531963) (lf 1531963)) (node (lf 15503777959) (lf 134149546344456) (lf 15503777959) (lf 15503777959)) (node (lf 3473693) (lf 8707746009480191049784) (lf 3473693) (lf 3473693))) (node (node (lf 1564833) (lf 113261375242286) (lf 1564833) (lf 1564833)) (node (lf 98531217785703672605851654) (lf 11409285162) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911023) (lf 8707773006888699510796) (lf 16040911023) (lf 16040911023)) (node (lf 3195219) (lf 14765670482) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (node (lf 417827) (lf 131953475846196) (lf 417827) (lf 417827)) (node (lf 57729259970569) (lf 1099000916571226162) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852679251) (lf 8707610881700160389140) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033517067) (lf 12080144436) (lf 5033517067) (lf 5033517067)) (node (lf 129753983303820) (lf 16643981408) (lf 129753983303820) (lf 129753983303820)) (node (lf 133605361377491) (lf 1062964968028889170) (lf 133605361377491) (lf 133605361377491)) (node (lf 141303956283577) (lf 491556) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10805715085) (lf 10469212184) (lf 10805715085) (lf 10805715085)) (node (lf 134702591025331) (lf 120955406639112) (lf 134702591025331) (lf 134702591025331)) (node (lf 942187) (lf 747672311913824264) (lf 942187) (lf 942187)) (node (lf 1958111) (lf 134151559610406) (lf 1958111) (lf 1958111))) (node (node (lf 10537361547) (lf 98967589650476) (lf 10537361547) (lf 10537361547)) (node (lf 33539064438813) (lf 111063492804644) (lf 33539064438813) (lf 33539064438813)) (node (lf 16846250187) (lf 882782497342259212) (lf 16846250187) (lf 16846250187)) (node (lf 3506479) (lf 1062957271447273532) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630618117) (lf 3408241) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 131953610063926) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233316286277107722) (lf 107758515421244) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66528306159701) (lf 882786897804951572) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 42333143965709) (lf 14362894422) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174653585) (lf 113256140750924) (lf 16174653585) (lf 16174653585)) (node (lf 12618104422856248573974) (lf 134155184103540) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315739) (lf 13556596772) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161207443) (lf 12482723864) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 891789698409218060) (lf 135802102669463) (lf 135802102669463)) (node (lf 1990851) (lf 828737105206640648) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 891806191687614506) (lf 3219847) (lf 3219847))) (node (node (lf 10478020867438799912972) (lf 11543511084) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1564855) (lf 134155384815652) (lf 1564855) (lf 1564855)) (node (lf 110016824868412175078228012) (lf 765688906493804556) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3350935) (lf 990902981849858116) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3187075) (lf 4765048839) (lf 4765048839)) (node (lf 90068884532267570048622626) (lf 13422461000) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1695823) (lf 120959433957444) (lf 1695823) (lf 1695823)) (node (lf 139104664461493) (lf 91263491948580) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 774704907479523466) (lf 1117002671837872200) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 102816619602099) (lf 138546787385428) (lf 102816619602099) (lf 102816619602099)) (node (lf 121510733439131) (lf 990868892962357256) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224719085) (lf 1099008059235991588) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 99516339626117) (lf 113256140750872) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524279136281) (lf 882786897200971796) (lf 66524279136281) (lf 66524279136281)) (node (lf 16443547845) (lf 891787499989942280) (lf 16443547845) (lf 16443547845)) (node (lf 3522833) (lf 129754318340146) (lf 3522833) (lf 3522833))) (node (node (lf 270351) (lf 94564443127852) (lf 270351) (lf 270351)) (node (lf 125907571875973) (lf 1062972118746890278) (lf 125907571875973) (lf 125907571875973)) (node (lf 7584211051) (lf 120955674787852) (lf 7584211051) (lf 7584211051)) (node (lf 3244363) (lf 129755660517446) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4899086345) (lf 548888) (lf 4899086345) (lf 4899086345)) (node (lf 1417261) (lf 131955220676686) (lf 1417261) (lf 1417261)) (node (lf 13826064528) (lf 1062972120894373958) (lf 13826064528) (lf 13826064528)) (node (lf 16712130775) (lf 891810587452260388) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745222791) (lf 9664299024) (lf 11745222791) (lf 11745222791)) (node (lf 33538661834773) (lf 860288693024784392) (lf 33538661834773) (lf 33538661834773)) (node (lf 16913244316) (lf 801715503818375176) (lf 16913244316) (lf 16913244316)) (node (lf 1007711) (lf 8707691956389057855526) (lf 1007711) (lf 1007711))) (node (node (lf 963870385950048390) (lf 119857237147676) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 33539064422427) (lf 1099000914557960212) (lf 33539064422427) (lf 33539064422427)) (node (lf 7584161893) (lf 1062924286098735112) (lf 7584161893) (lf 7584161893)) (node (lf 3490079) (lf 111063023042616) (lf 3490079) (lf 3490079))) (node (node (lf 1564827) (lf 11677728814) (lf 1564827) (lf 1564827)) (node (lf 113812943986823) (lf 1062942977796333610) (lf 113812943986823) (lf 113812943986823)) (node (lf 62129856946281) (lf 9396092940) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342675) (lf 120960372768850) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 90117) (lf 3424599) (lf 16376365172) (lf 90117)) (node (lf 2214830105) (lf 6863008549512073887796) (lf 2214830105) (lf 2214830105)) (node (lf 118211393151111) (lf 122607492366386) (lf 118211393151111) (lf 118211393151111)) (node (lf 1657395039200723052) (lf 1098955282677825548) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 900799099506311300) (lf 13087506460) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 59927477723179) (lf 786516) (lf 59927477723179) (lf 59927477723179)) (node (lf 50033618231379) (lf 111063493050442) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577781943) (lf 1098976173398310948) (lf 16577781943) (lf 16577781943))) (node (node (lf 9346855575561) (lf 9664462864) (lf 9346855575561) (lf 9346855575561)) (node (lf 33538930286629) (lf 882780300131205128) (lf 33538930286629) (lf 33538930286629)) (node (lf 1827035) (lf 909801896485879816) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 107763280150566) (lf 2105591) (lf 2105591))) (node (node (lf 10330428900450345598996) (lf 900805693824106524) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138001260109995) (lf 105015306240036) (lf 138001260109995) (lf 138001260109995)) (node (lf 108807751488355205487820872) (lf 7231790286609372577804) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3309861) (lf 12348883000) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597579) (lf 3228003) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 1135006070465986612) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 1004411580903374904) (lf 13490495625) (lf 13490495625)) (node (lf 16577896691) (lf 7453286327881157722132) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476787339) (lf 13087752250) (lf 11476787339) (lf 11476787339)) (node (lf 11745452199) (lf 109956800544840) (lf 11745452199) (lf 11745452199)) (node (lf 1089990970752647314) (lf 1827036) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 140754200477880) (lf 891820483057057828) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1319057) (lf 94563100622872) (lf 1319057) (lf 1319057)) (node (lf 134152566751380) (lf 1062972116733624328) (lf 134152566751380) (lf 134152566751380)) (node (lf 1925349) (lf 7305676339897124077576) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 828755793951522858) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550627467) (lf 9297969755648862617644) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810909) (lf 122609640030244) (lf 68723570810909) (lf 68723570810909)) (node (lf 68727060930667) (lf 1062926485121433612) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309875) (lf 852028) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10000343173) (lf 3539313) (lf 10000343173) (lf 10000343173)) (node (lf 7046897703) (lf 109963645616186) (lf 7046897703) (lf 7046897703)) (node (lf 981897982089117834) (lf 14764728380) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66528305913909) (lf 990907376675209236) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 81000834017453136398098442) (lf 786499) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16107552912) (lf 119853210615884) (lf 16107552912) (lf 16107552912)) (node (lf 999917328870719638) (lf 1099008066416705644) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9298289549712696230074) (lf 120960372588580) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1220629) (lf 14362001432) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 14966423564) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852597349) (lf 120955406352392) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 1062942977796407338) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682645) (lf 8855337969871575646252) (lf 121506840682645) (lf 121506840682645)) (node (lf 680003) (lf 105014501015590) (lf 680003) (lf 680003)) (node (lf 139104396091621) (lf 8707664920497642422284) (lf 139104396091621) (lf 139104396091621)) (node (lf 3260741) (lf 13154189380) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (node (lf 129204361732267) (lf 13825065036) (lf 129204361732267) (lf 129204361732267)) (node (lf 13893198023) (lf 1062957271447494724) (lf 13893198023) (lf 13893198023)) (node (lf 1135041812513980596) (lf 91266444738596) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1140973575) (lf 79169937670160) (lf 1140973575) (lf 1140973575)) (node (lf 6863008549520194945170) (lf 1826879) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 138003407855771) (lf 6124985639985762959368) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060609606975724) (lf 765703203097755686) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 810733704834072708) (lf 9150359765465805717532) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136901614297269) (lf 909808494965243924) (lf 136901614297269) (lf 136901614297269)) (node (lf 7047274567) (lf 8707773004689676255240) (lf 7047274567) (lf 7047274567)) (node (lf 3375385) (lf 1062950674377441336) (lf 3375385) (lf 3375385))) (node (node (lf 188431) (lf 9298276000423524368428) (lf 188431) (lf 188431)) (node (lf 125357547602052) (lf 882810541734133802) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175194347) (lf 107761535320076) (lf 16175194347) (lf 16175194347)) (node (lf 3457357) (lf 115462277578826) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 129757136912488) (lf 77978150488493595035746308)) (node (lf 6509830169) (lf 109963242962996) (lf 6509830169) (lf 6509830169)) (node (lf 8486430125394151096454) (lf 909824987639660594) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194349) (lf 9932406804) (lf 16175194349) (lf 16175194349))) (node (node (lf 1138699) (lf 94568939356204) (lf 1138699) (lf 1138699)) (node (lf 59926403915789) (lf 14362083414) (lf 59926403915789) (lf 59926403915789)) (node (lf 50033618214931) (lf 1099000918181838922) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528306077753) (lf 909828284765110308) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1224996691971784712) (lf 900799095412162576) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 64325255864357) (lf 909832137216704520) (lf 64325255864357) (lf 64325255864357)) (node (lf 193520556818464) (lf 1062924286098178056) (lf 193520556818464) (lf 193520556818464)) (node (lf 2056439) (lf 111061815083046) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 1080949679992766492) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078634) (lf 14965768228) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7181262891) (lf 8707529812508821061644) (lf 7181262891) (lf 7181262891)) (node (lf 3244331) (lf 1062970470687408184) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1089541) (lf 3211625) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 9298239976024551850036) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829174317131) (lf 12348547128) (lf 58829174317131) (lf 58829174317131)) (node (lf 16577880275) (lf 101165002326036) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624500363) (lf 622659) (lf 13624500363) (lf 13624500363)) (node (lf 16040452263) (lf 1135017065582264392) (lf 16040452263) (lf 16040452263)) (node (lf 64327135158293) (lf 15839256684) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615707) (lf 120959432949796) (lf 8389615707) (lf 8389615707))) (node (node (lf 3422740499) (lf 11677319192) (lf 3422740499) (lf 3422740499)) (node (lf 93696104730989123407855638) (lf 122604942032908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925351) (lf 97865662087176) (lf 1925351) (lf 1925351)) (node (lf 8657969249) (lf 11408998442) (lf 8657969249) (lf 8657969249))) (node (node (lf 1286173) (lf 837764093791649836) (lf 1286173) (lf 1286173)) (node (lf 95509714816837451367415836) (lf 14765514788) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 68727060930637) (lf 6789149493632830849036) (lf 68727060930637) (lf 68727060930637)) (node (lf 3506487) (lf 129757136912444) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221666949) (lf 3309941) (lf 13221666949) (lf 13221666949)) (node (lf 7046733833) (lf 131953878499386) (lf 7046733833) (lf 7046733833)) (node (lf 59928551710789) (lf 909834889686761540) (lf 59928551710789) (lf 59928551710789)) (node (lf 112434676543674628493180980) (lf 129752305074196) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 95118293049483) (lf 16643981347) (lf 95118293049483) (lf 95118293049483)) (node (lf 63225878454323) (lf 1117024657037197388) (lf 63225878454323) (lf 63225878454323)) (node (lf 1794139) (lf 6272523563778688778248) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227619436) (lf 15838576676) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 46731190542357) (lf 16643981336) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 105013292859412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315693637) (lf 7453367386077380771848) (lf 7315693637) (lf 7315693637)) (node (lf 3293453) (lf 9002839868166017318962) (lf 3293453) (lf 3293453))) (node (node (lf 8117288054694580748428) (lf 963864884029259820) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1728707) (lf 909832139229970470) (lf 1728707) (lf 1728707)) (node (lf 1135039063399416036) (lf 101164465455116) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3211591) (lf 1062970471492714564) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13356032135) (lf 3539327) (lf 13356032135) (lf 13356032135)) (node (lf 129205167055019) (lf 786508) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893165199) (lf 945864779774967878) (lf 13893165199) (lf 13893165199)) (node (lf 8121147495) (lf 93462515236900) (lf 8121147495) (lf 8121147495))) (node (node (lf 5301985295) (lf 7379472327789397770256) (lf 5301985295) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 105012487553032) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029609626) (lf 7748299118475156291592) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609204256988) (lf 7453286337776762372134) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 5838675991) (lf 8855247889082935050268) (lf 5838675991) (lf 5838675991)) (node (lf 136351858475188) (lf 14966489108) (lf 136351858475188) (lf 136351858475188)) (node (lf 16040911015) (lf 14765064200) (lf 16040911015) (lf 16040911015)) (node (lf 3490073) (lf 107764488110136) (lf 3490073) (lf 3490073))) (node (node (lf 1319067) (lf 102266258800686) (lf 1319067) (lf 1319067)) (node (lf 56630687883271) (lf 909820589593149482) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040943823) (lf 891789699013197836) (lf 16040943823) (lf 16040943823)) (node (lf 3457359) (lf 120959835897930) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 1335429) (lf 1335429)) (node (lf 303139) (lf 117659824472116) (lf 303139) (lf 303139)) (node (lf 57729259987013) (lf 105015306682418) (lf 57729259987013) (lf 57729259987013)) (node (lf 1974509) (lf 7748380189865518874644) (lf 1974509) (lf 1974509))) (node (node (lf 5033271307) (lf 11678277678) (lf 5033271307) (lf 5033271307)) (node (lf 15906218155) (lf 136354072559706) (lf 15906218155) (lf 15906218155)) (node (lf 102158438002440724053245970) (lf 122610312167506) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872528070710259417144) (lf 1062950674377408548) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 9731940489) (lf 79171280338960) (lf 9731940489) (lf 9731940489)) (node (lf 64325524299797) (lf 9127583752) (lf 64325524299797) (lf 64325524299797)) (node (lf 876645) (lf 747672308961034248) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 9002956955159259398182) (lf 2023663) (lf 2023663))) (node (node (lf 3959644179) (lf 6862972516317008347180) (lf 3959644179) (lf 3959644179)) (node (lf 33539064504365) (lf 108864469516324) (lf 33539064504365) (lf 33539064504365)) (node (lf 15906726059) (lf 801717702841630732) (lf 15906726059) (lf 15906726059)) (node (lf 3391789) (lf 13153894460) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630585349) (lf 3342701) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981531652258) (lf 12214435894) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99740291233317385855918146) (lf 101162049855544) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16309182643) (lf 7453367392674450538516) (lf 16309182643) (lf 16309182643))) (node (node (lf 42333143932939) (lf 688163) (lf 42333143932939) (lf 42333143932939)) (node (lf 11745468561) (lf 981894676372734024) (lf 11745468561) (lf 11745468561)) (node (lf 1531287650685190164) (lf 16376389748) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16980599019) (lf 13288128548) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013707411) (lf 1080962874132037656) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669491) (lf 860288693293219852) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990891) (lf 7305739390291907379208) (lf 1990891) (lf 1990891)) (node (lf 141304157634800) (lf 7305793452179133595690) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 10478020867438799962132) (lf 11543412780) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 516151) (lf 129755190755364) (lf 516151) (lf 516151)) (node (lf 110016824881924623630630956) (lf 747674510937079820) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3178813) (lf 8707755023276515573828) (lf 3178813) (lf 3178813)))) (node (node (node (lf 4764803079) (lf 3449251) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 927843784262795322) (lf 1400875) (lf 1400875)) (node (lf 1495254455082893380) (lf 1004418178778546244) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 139104933028069) (lf 765703198936973348) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 6346382602072256233604) (lf 16912769148) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 92484965266054652776169490) (lf 117654187327572) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12765696389844702937114) (lf 7305541231908302716936) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 139105067245805) (lf 134155183489060) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 83418980840614172431630340) (lf 6443073560) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279136309) (lf 1004396185324437524) (lf 66524279136309) (lf 66524279136309)) (node (lf 6778560549) (lf 8707745983091911983112) (lf 6778560549) (lf 6778560549)) (node (lf 3440913) (lf 108863597101106) (lf 3440913) (lf 3440913))) (node (node (lf 990879889489035404) (lf 1116987273641558060) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 97926681079912863791333380) (lf 14966636582) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1135037413930598572) (lf 882782497342455820) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3342663) (lf 9003074065242245660740) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1140924421) (lf 13087408144) (lf 1140924421) (lf 1140924421)) (node (lf 8633859947400709554314) (lf 13825114190) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16174932113) (lf 108864469794886) (lf 16174932113) (lf 16174932113)) (node (lf 7986667575) (lf 1062942977795899428) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892722831) (lf 100065222246416) (lf 13892722831) (lf 13892722831)) (node (lf 31339638579221) (lf 1004393985495842824) (lf 31339638579221) (lf 31339638579221)) (node (lf 14832844956) (lf 9002677715489687502856) (lf 14832844956) (lf 14832844956)) (node (lf 1056863) (lf 101166210285606) (lf 1056863) (lf 1056863))) (node (node (lf 12282159239) (lf 10469605404) (lf 12282159239) (lf 12282159239)) (node (lf 33539064487979) (lf 1062930883168428052) (lf 33539064487979) (lf 33539064487979)) (node (lf 1108016365720617126) (lf 120955406712840) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3522845) (lf 108863999754296) (lf 3522845) (lf 3522845))) (node (node (lf 1826977) (lf 11677630510) (lf 1826977) (lf 1826977)) (node (lf 98531217821732469624815622) (lf 120959098241066) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040714415) (lf 115458116829196) (lf 16040714415) (lf 16040714415)) (node (lf 3227987) (lf 14093713490) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 1368227) (lf 136351522422836) (lf 1368227) (lf 1368227)) (node (lf 1477237857281687560) (lf 105015708975160) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7852679219) (lf 9002758786880050085908) (lf 7852679219) (lf 7852679219))) (node (node (lf 9597722763) (lf 13087703092) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 16912449632) (lf 1433647) (lf 1433647)) (node (lf 120410953375891) (lf 1062972121699680338) (lf 120410953375891) (lf 120410953375891)) (node (lf 140754200477940) (lf 14764441636) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1187981) (lf 85767007469592) (lf 1187981) (lf 1187981)) (node (lf 134702322573461) (lf 105012488110088) (lf 134702322573461) (lf 134702322573461)) (node (lf 942147) (lf 8707610875103090622472) (lf 942147) (lf 942147)) (node (lf 1958079) (lf 120957419978790) (lf 1958079) (lf 1958079))) (node (node (lf 12550643867) (lf 810742496027377708) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860077) (lf 111057050353700) (lf 68723570860077) (lf 68723570860077)) (node (lf 16846250155) (lf 909804095509135372) (lf 16846250155) (lf 16846250155)) (node (lf 3522863) (lf 108858631045180) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2483200005) (lf 3441009) (lf 2483200005) (lf 2483200005)) (node (lf 3825524773) (lf 136351656640566) (lf 3825524773) (lf 3825524773)) (node (lf 99740291233317385788735498) (lf 111057050353724) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727329415253) (lf 8707745989688981749780) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 42334217707533) (lf 14631067738) (lf 42334217707533) (lf 42334217707533)) (node (lf 11678351504) (lf 6443139148) (lf 11678351504) (lf 11678351504)) (node (lf 135804116164807) (lf 134155385667700) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315707) (lf 120959835652132) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013756563) (lf 13422362648) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 909804096918732812) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990819) (lf 8707691939896383438856) (lf 1990819) (lf 1990819)) (node (lf 3227907) (lf 8707773023381373927466) (lf 3227907) (lf 3227907))) (node (node (lf 86322065875085) (lf 131952938975276) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564847) (lf 860280998456541222) (lf 1564847) (lf 1564847)) (node (lf 110016824881924623227781164) (lf 7231889365801174908940) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3547567) (lf 115461874925636) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3375485) (lf 9597689991) (lf 9597689991)) (node (lf 90068884478223274941366282) (lf 13422559304) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 61028197556295) (lf 120959433171012) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135043461982863588) (lf 882796790993436708) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 774704907278172292) (lf 10939531340) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 100617462112403) (lf 981902372954128470) (lf 100617462112403) (lf 100617462112403)) (node (lf 138003542139083) (lf 630578721601978376) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224719069) (lf 6567806593440074252326) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 810733704834072708) (lf 6443139096) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3825639449) (lf 1004410478975811604) (lf 3825639449) (lf 3825639449)) (node (lf 134156258156740) (lf 8707754990291166740488) (lf 134156258156740) (lf 134156258156740)) (node (lf 3178773) (lf 134152364916786) (lf 3178773) (lf 3178773))) (node (node (lf 778273) (lf 1116987273641623596) (lf 778273) (lf 778273)) (node (lf 125357748953282) (lf 1098983323579875366) (lf 125357748953282) (lf 125357748953282)) (node (lf 7584211047) (lf 76972793757708) (lf 7584211047) (lf 7584211047)) (node (lf 3293515) (lf 134153707094086) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4899151881) (lf 1597464) (lf 4899151881) (lf 4899151881)) (node (lf 33538124898341) (lf 136353267253326) (lf 33538124898341) (lf 33538124898341)) (node (lf 131955221397648) (lf 945866978798223434) (lf 131955221397648) (lf 131955221397648)) (node (lf 16712130743) (lf 909824986230177828) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892706439) (lf 113259361976336) (lf 13892706439) (lf 13892706439)) (node (lf 64325524299827) (lf 828737104602660872) (lf 64325524299827) (lf 64325524299827)) (node (lf 794719) (lf 828737101985251336) (lf 794719) (lf 794719)) (node (lf 974959) (lf 11140562982) (lf 974959) (lf 974959))) (node (node (lf 31337759301653) (lf 10469769244) (lf 31337759301653) (lf 31337759301653)) (node (lf 94905178124558541550665754) (lf 105014500835364) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66528037642313) (lf 1098953083654569992) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522847) (lf 990902981044551736) (lf 3522847) (lf 3522847))) (node (node (lf 1826971) (lf 131953073193006) (lf 1826971) (lf 1826971)) (node (lf 127008023060679) (lf 1062972119015325738) (lf 127008023060679) (lf 127008023060679)) (node (lf 70926084186217) (lf 129751768203276) (lf 70926084186217) (lf 70926084186217)) (node (lf 3391829) (lf 1098999269451268178) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 15838576744) (lf 155653)) (node (lf 2214830097) (lf 100067638165556) (lf 2214830097) (lf 2214830097)) (node (lf 127008023044231) (lf 882810542271004722) (lf 127008023044231) (lf 127008023044231)) (node (lf 1657395039200723048) (lf 81367887282196) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 109960357789828) (lf 837764093187670060) (lf 109960357789828) (lf 109960357789828)) (node (lf 59926403964941) (lf 16107044948) (lf 59926403964941) (lf 59926403964941)) (node (lf 63228026200147) (lf 111057654505546) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577650871) (lf 101159096746020) (lf 16577650871) (lf 16577650871))) (node (node (lf 10035172900632860393480) (lf 131951059927056) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 33538930286613) (lf 1004410478170505224) (lf 33538930286613) (lf 33538930286613)) (node (lf 1827031) (lf 9127100424) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 882796793409601574) (lf 2105583) (lf 2105583))) (node (node (lf 10330428896601853558792) (lf 85768350040092) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001260109979) (lf 105015708942372) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925227) (lf 7453151215494289850380) (lf 1925227) (lf 1925227)) (node (lf 3326245) (lf 129754720993336) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335443) (lf 3260771) (lf 1335443) (lf 1335443)) (node (lf 3691372583) (lf 8043708256622689763380) (lf 3691372583) (lf 3691372583)) (node (lf 110514207752328) (lf 1004413779926663224) (lf 110514207752328) (lf 110514207752328)) (node (lf 16846332147) (lf 97866467393556) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624270987) (lf 13423370312) (lf 13624270987) (lf 13624270987)) (node (lf 11745452175) (lf 109957605851208) (lf 11745452175) (lf 11745452175)) (node (lf 8929206034056095482002) (lf 1564776) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140754200461496) (lf 909834881834975268) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1204243) (lf 1080958476085461016) (lf 1204243) (lf 1204243)) (node (lf 134152768102548) (lf 1099000913752653832) (lf 134152768102548) (lf 134152768102548)) (node (lf 1990885) (lf 93467615510536) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 7453313361573549899818) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698111115) (lf 6863008545114027376684) (lf 14698111115) (lf 14698111115)) (node (lf 68723570745373) (lf 1564708) (lf 68723570745373) (lf 68723570745373)) (node (lf 68726792478797) (lf 1098955282677268492) (lf 68726792478797) (lf 68726792478797)) (node (lf 3326259) (lf 15838576700) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13221568645) (lf 3178869) (lf 13221568645) (lf 13221568645)) (node (lf 7046750217) (lf 12482871354) (lf 7046750217) (lf 7046750217)) (node (lf 1053955576127045770) (lf 12818645052) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727329169461) (lf 945837292588253204) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 81000834017453136196747268) (lf 1597536) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16107536528) (lf 131948912312396) (lf 16107536528) (lf 16107536528)) (node (lf 1108007568553951382) (lf 5460866824533992112136) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2072701) (lf 1098993765584617508) (lf 2072701) (lf 2072701))) (node (node (lf 46730922074131) (lf 14630469656) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653869361651925158) (lf 105012756545548) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7047258181) (lf 74773770502152) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 1098971775352242218) (lf 3326211) (lf 3326211))) (node (node (lf 121506840682637) (lf 9298059827641410191404) (lf 121506840682637) (lf 121506840682637)) (node (lf 1614019) (lf 122606687060006) (lf 1614019) (lf 1614019)) (node (lf 132507057823917) (lf 828739301277106188) (lf 132507057823917) (lf 132507057823917)) (node (lf 3293509) (lf 129755526299716) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355835527) (lf 3359103) (lf 13355835527) (lf 13355835527)) (node (lf 102815948431499) (lf 688204) (lf 102815948431499) (lf 102815948431499)) (node (lf 16040714443) (lf 1098986074036666436) (lf 16040714443) (lf 16040714443)) (node (lf 1135043461982748852) (lf 1062940778772611108) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 3154255887) (lf 85771570872336) (lf 3154255887) (lf 3154255887)) (node (lf 8929061901273753084066) (lf 12818645087) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9224371956933029675210) (lf 6272559592575707807752) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606975708) (lf 8707628905994274553894) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 98966516703364) (lf 95667980976156) (lf 98966516703364) (lf 98966516703364)) (node (lf 12416630964) (lf 945837291984273428) (lf 12416630964) (lf 12416630964)) (node (lf 7047274535) (lf 115457848393736) (lf 7047274535) (lf 7047274535)) (node (lf 3408153) (lf 1098979471933276216) (lf 3408153) (lf 3408153))) (node (node (lf 516111) (lf 6862999539014284247086) (lf 516111) (lf 516111)) (node (lf 1630279) (lf 882798991828877354) (lf 1630279) (lf 1630279)) (node (lf 16175194343) (lf 990899679556829196) (lf 16175194343) (lf 16175194343)) (node (lf 3359055) (lf 14765604938) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1106053) (lf 3539291) (lf 134155183489128) (lf 1106053)) (node (lf 6509830161) (lf 12080218164) (lf 6509830161) (lf 6509830161)) (node (lf 8486466154191170060422) (lf 12819251250) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1974511) (lf 81370840072212) (lf 1974511) (lf 1974511))) (node (node (lf 1006739467) (lf 927848737165393964) (lf 1006739467) (lf 1006739467)) (node (lf 59927477723149) (lf 131955757547606) (lf 59927477723149) (lf 59927477723149)) (node (lf 63228026183699) (lf 14093639762) (lf 63228026183699) (lf 63228026183699)) (node (lf 13872528070710259515496) (lf 12348489764) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1224996691971768328) (lf 900799096754339856) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 64325255864341) (lf 945860934235734024) (lf 64325255864341) (lf 64325255864341)) (node (lf 1585337444088922144) (lf 1098953083654012936) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056431) (lf 8707773021182350671910) (lf 2056431) (lf 2056431))) (node (node (lf 1946378251) (lf 963856088607408156) (lf 1946378251) (lf 1946378251)) (node (lf 1126004372998078618) (lf 107764957872164) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16040960235) (lf 9002677717688710758412) (lf 16040960235) (lf 16040960235)) (node (lf 3260715) (lf 1062950674377801784) (lf 3260715) (lf 3260715)))) (node (node (node (lf 872488965) (lf 3178861) (lf 872488965) (lf 872488965)) (node (lf 127005338427527) (lf 102266795671606) (lf 127005338427527) (lf 127005338427527)) (node (lf 43435877294091) (lf 12819300408) (lf 43435877294091) (lf 43435877294091)) (node (lf 16577880243) (lf 9002839851673342902292) (lf 16577880243) (lf 16577880243))) (node (node (lf 7453250302387237781643) (lf 1597516) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 109957605916744) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135043605) (lf 15838576735) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615675) (lf 107759119400996) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570453523) (lf 12080021528) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 860278797688422412) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990887) (lf 9002812823478508863496) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 120957688053802) (lf 17249050873) (lf 17249050873))) (node (node (lf 33537051025421) (lf 109962706092076) (lf 33537051025421) (lf 33537051025421)) (node (lf 11658900734476825231388) (lf 14764728356) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 68727060930605) (lf 7231871351402665394188) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359035) (lf 129749620686908) (lf 3359035) (lf 3359035)))) (node (node (node (lf 882786900221427845) (lf 3342709) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 7046897673) (lf 136351925076026) (lf 7046897673) (lf 7046897673)) (node (lf 42336231399437) (lf 909834883244310596) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104933028083) (lf 134150351650836) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 86321394720901) (lf 16644333688) (lf 86321394720901) (lf 86321394720901)) (node (lf 63225878470707) (lf 113256140800078) (lf 63225878470707) (lf 63225878470707)) (node (lf 12765696389844703002698) (lf 6789032397843495747592) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 14020102025499227619388) (lf 16375513124) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 46730922074117) (lf 16912449560) (lf 46730922074117) (lf 46730922074117)) (node (lf 1515577) (lf 860278798225293332) (lf 1515577) (lf 1515577)) (node (lf 7315693605) (lf 7748515291257270468616) (lf 7315693605) (lf 7315693605)) (node (lf 3326221) (lf 11945869362) (lf 3326221) (lf 3326221))) (node (node (lf 990879889489084564) (lf 981879282807177260) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1613893) (lf 1004413778718703654) (lf 1613893) (lf 1613893)) (node (lf 9298240007368016167084) (lf 990893082486964236) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3227975) (lf 1098999268511744068) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7305658333200028598407) (lf 9663963152) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129204361715851) (lf 16107044940) (lf 129204361715851) (lf 129204361715851)) (node (lf 8781650092016033906830) (lf 13288333382) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147479) (lf 11408850980) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956875) (lf 774698305845559312) (lf 9731956875) (lf 9731956875)) (node (lf 1482805) (lf 74773166325768) (lf 1482805) (lf 1482805)) (node (lf 9224371956382669815962) (lf 81372987424776) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056891) (lf 8707664934791293583398) (lf 1056891) (lf 1056891))) (node (node (lf 5838921751) (lf 100066027552796) (lf 5838921751) (lf 5838921751)) (node (lf 16644513974) (lf 120956211945492) (lf 16644513974) (lf 16644513974)) (node (lf 16577781959) (lf 9127657480) (lf 16577781959) (lf 16577781959)) (node (lf 3522841) (lf 990899682509619256) (lf 3522841) (lf 3522841))) (node (node (lf 1319063) (lf 109962840309806) (lf 1319063) (lf 1319063)) (node (lf 98531217821735768226848834) (lf 945860936517435434) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040943791) (lf 111060070252556) (lf 16040943791) (lf 16040943791)) (node (lf 3490127) (lf 1062970471895367754) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 1597573) (lf 1597573)) (node (lf 319523) (lf 119858847760436) (lf 319523) (lf 319523)) (node (lf 40136939708425) (lf 1062947375842844722) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105585) (lf 91269397528596) (lf 2105585) (lf 2105585))) (node (node (lf 2885804043) (lf 13087653934) (lf 2885804043) (lf 2885804043)) (node (lf 130303739125901) (lf 138553095848026) (lf 130303739125901) (lf 130303739125901)) (node (lf 102158438020455122562727954) (lf 115461539561554) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710125199416) (lf 1098979471933243428) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 9731940489) (lf 963849491537641488) (lf 9731940489) (lf 9731940489)) (node (lf 64324987297813) (lf 14966390792) (lf 64324987297813) (lf 64324987297813)) (node (lf 942181) (lf 91268592222216) (lf 942181) (lf 942181)) (node (lf 2023647) (lf 11140923430) (lf 2023647) (lf 2023647))) (node (node (lf 6107389979) (lf 95669054717996) (lf 6107389979) (lf 6107389979)) (node (lf 33539064504349) (lf 108858027065380) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040943819) (lf 828739301008506892) (lf 16040943819) (lf 16040943819)) (node (lf 3359023) (lf 120959432949820) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (node (lf 1035923583015338118) (lf 12214501430) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99739700883462732043010058) (lf 1098983324787834936) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9224480056519836713138) (lf 107762072190996) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 42332338626565) (lf 1597524) (lf 42332338626565) (lf 42332338626565)) (node (lf 16174669997) (lf 9298239987019668127816) (lf 16174669997) (lf 16174669997)) (node (lf 1761367) (lf 14764802143) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 120959567183908) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161191059) (lf 1135006070465789976) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 76972189777932) (lf 101717107859607) (lf 101717107859607)) (node (lf 1925315) (lf 101164197019656) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 107763548586026) (lf 3162371) (lf 3162371))) (node (node (lf 10478020867438799962124) (lf 117659287601196) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 516143) (lf 129757338239012) (lf 516143) (lf 516143)) (node (lf 110016382146554406048989228) (lf 8707610877302113878028) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3277117) (lf 9002902928456405270596) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2617368583) (lf 3506553) (lf 2617368583) (lf 2617368583)) (node (lf 32438747504683) (lf 981886979791339578) (lf 32438747504683) (lf 32438747504683)) (node (lf 1495254455082893324) (lf 13154115652) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 139104933028021) (lf 801731996492808228) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 702640716170477700) (lf 16913031292) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 92487031301390908245950482) (lf 119853210615892) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510733439179) (lf 7453115184498247565320) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245789) (lf 129749620686884) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 83418980840616371454885892) (lf 131948912148504) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3825655833) (lf 860285395295158292) (lf 3825655833) (lf 3825655833)) (node (lf 16443613413) (lf 9002893888271801679880) (lf 16443613413) (lf 16443613413)) (node (lf 3457297) (lf 14765408306) (lf 3457297) (lf 3457297))) (node (node (lf 270363) (lf 1135001672419475500) (lf 270363) (lf 270363)) (node (lf 97926681115941660810297348) (lf 105014501376038) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1135039063399366828) (lf 909804095509331980) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3424585) (lf 14765572166) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1677860873) (lf 286744) (lf 1677860873) (lf 1677860873)) (node (lf 8633913990596238000266) (lf 119860592590926) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16174882961) (lf 1062958376529264710) (lf 16174882961) (lf 16174882961)) (node (lf 16712130803) (lf 828760191729549348) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745222795) (lf 102264245534736) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864371) (lf 860280996443275272) (lf 64325255864371) (lf 64325255864371)) (node (lf 138553297944732) (lf 747672307484622856) (lf 138553297944732) (lf 138553297944732)) (node (lf 1007735) (lf 990893084231794726) (lf 1007735) (lf 1007735))) (node (node (lf 14429642887) (lf 113260167282716) (lf 14429642887) (lf 14429642887)) (node (lf 33539064487963) (lf 1062972117538930708) (lf 33539064487963) (lf 33539064487963)) (node (lf 7584161895) (lf 1062970467466182664) (lf 7584161895) (lf 7584161895)) (node (lf 3359007) (lf 891813888269008952) (lf 3359007) (lf 3359007))) (node (node (lf 1269911) (lf 117659421818926) (lf 1269911) (lf 1269911)) (node (lf 118211393167559) (lf 122610311839786) (lf 118211393167559) (lf 118211393167559)) (node (lf 8855513644349823500462) (lf 9002956940865608237068) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3277139) (lf 129756465823826) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1597575) (lf 3539297) (lf 1597575) (lf 1597575)) (node (lf 1400995) (lf 138550545711156) (lf 1400995) (lf 1400995)) (node (lf 1477237857281671176) (lf 122607895019576) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7986896947) (lf 6789203541226405904404) (lf 7986896947) (lf 7986896947))) (node (node (lf 10403029131) (lf 12215148598) (lf 10403029131) (lf 10403029131)) (node (lf 11142328850567594852390) (lf 136355548954736) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1089990970954113218) (lf 1098993770618060882) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1153058410315284664) (lf 6979813412) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10805715081) (lf 85768349646872) (lf 10805715081) (lf 10805715081)) (node (lf 134702591025301) (lf 74773770788872) (lf 134702591025301) (lf 134702591025301)) (node (lf 942115) (lf 6567806576947399835656) (lf 942115) (lf 942115)) (node (lf 9445859000902036996286) (lf 1062940778773151782) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698127515) (lf 7600869300864496861228) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860061) (lf 122609103093796) (lf 68723570860061) (lf 68723570860061)) (node (lf 15772246187) (lf 9395535884) (lf 15772246187) (lf 15772246187)) (node (lf 3162419) (lf 120959835652156) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630683653) (lf 3457393) (lf 4630683653) (lf 4630683653)) (node (lf 2617548809) (lf 138550679928886) (lf 2617548809) (lf 2617548809)) (node (lf 129207314800843) (lf 1564732) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727597867093) (lf 111060607123476) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 42334217805837) (lf 14631329882) (lf 42334217805837) (lf 42334217805837)) (node (lf 16107552940) (lf 131948912214092) (lf 16107552940) (lf 16107552940)) (node (lf 118211661586583) (lf 129755190755432) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250203) (lf 111057654333476) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161240211) (lf 622616) (lf 14161240211) (lf 14161240211)) (node (lf 135801968418983) (lf 945832893937762316) (lf 135801968418983) (lf 135801968418983)) (node (lf 8929278100447367282850) (lf 882780298319200264) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3252619) (lf 14765342762) (lf 3252619) (lf 3252619))) (node (node (lf 121506572230805) (lf 136350985551916) (lf 121506572230805) (lf 121506572230805)) (node (lf 565315) (lf 860285396503117862) (lf 565315) (lf 565315)) (node (lf 139104396091627) (lf 93467883945996) (lf 139104396091627) (lf 139104396091627)) (node (lf 3178821) (lf 990907379896434756) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10134560903) (lf 3391869) (lf 10134560903) (lf 10134560903)) (node (lf 90068884532266470469812234) (lf 131954818023496) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 43435743043599) (lf 107764958167108) (lf 43435743043599) (lf 43435743043599)) (node (lf 9298276040563618513076) (lf 909818389160312868) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 774704907479523460) (lf 117658683703382) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 133602945179827) (lf 1135039055815114848) (lf 133602945179827) (lf 133602945179827)) (node (lf 121510733373595) (lf 8707493781512778776584) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224653533) (lf 765703200144965670) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85771907383428) (lf 1135039055815114776) (lf 85771907383428) (lf 85771907383428)) (node (lf 8120639541) (lf 891794096455729172) (lf 8120639541) (lf 8120639541)) (node (lf 1892455) (lf 9002902895471056437256) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 1098976173398753330) (lf 3277077) (lf 3277077))) (node (node (lf 221207) (lf 981879283209945132) (lf 221207) (lf 221207)) (node (lf 109964384813188) (lf 1099000915765919782) (lf 109964384813188) (lf 109964384813188)) (node (lf 7584211023) (lf 1062926485121630220) (lf 7584211023) (lf 7584211023)) (node (lf 3342667) (lf 1062970471626932294) (lf 3342667) (lf 3342667)))) (node (node (node (lf 110510650499207) (lf 10469269532) (lf 110510650499207) (lf 110510650499207)) (node (lf 24741897609229) (lf 138552290541646) (lf 24741897609229) (lf 24741897609229)) (node (lf 16107815056) (lf 13556768842) (lf 16107815056) (lf 16107815056)) (node (lf 16577880279) (lf 11945787428) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892968591) (lf 9664364560) (lf 13892968591) (lf 13892968591)) (node (lf 29140480991253) (lf 1004403881100640264) (lf 29140480991253) (lf 29140480991253)) (node (lf 778331) (lf 74770817515528) (lf 778331) (lf 778331)) (node (lf 909407) (lf 120957419618342) (lf 909407) (lf 909407))) (node (node (lf 31337759285257) (lf 131951865233436) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550600218) (lf 122606686879780) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8121098345) (lf 9003074032256896827400) (lf 8121098345) (lf 8121098345)) (node (lf 3178789) (lf 8707773031077955321912) (lf 3178789) (lf 3178789))) (node (node (lf 1237135) (lf 136351119769646) (lf 1237135) (lf 1237135)) (node (lf 118210990497927) (lf 1098983323848310826) (lf 118210990497927) (lf 118210990497927)) (node (lf 13577380161132323242088) (lf 120955675148300) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3424597) (lf 1098993765584797778) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 90119) (lf 3391835) (lf 16375513192) (lf 90119)) (node (lf 6509830173) (lf 102266661453876) (lf 6509830173) (lf 6509830173)) (node (lf 8486466157489772093634) (lf 882803389875388466) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1657395039200706664) (lf 882786895388770324) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 109960827576454) (lf 11544059948) (lf 109960827576454) (lf 109960827576454)) (node (lf 33538124849165) (lf 16643981396) (lf 33538124849165) (lf 33538124849165)) (node (lf 50033483997203) (lf 1062960569982378058) (lf 50033483997203) (lf 50033483997203)) (node (lf 9150697582724241866934) (lf 882806686598234148) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1224988445433233416) (lf 136349106503696) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64325524332597) (lf 891817738707189768) (lf 64325524332597) (lf 64325524332597)) (node (lf 1827023) (lf 120955406155784) (lf 1827023) (lf 1827023)) (node (lf 2105567) (lf 8707745999584586399782) (lf 2105567) (lf 2105567))) (node (node (lf 10330428900450345598984) (lf 927827291588378652) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138001260044443) (lf 101161445556260) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315742795) (lf 7748299120674179547148) (lf 7315742795) (lf 7315742795)) (node (lf 3424553) (lf 134152767569976) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1597587) (lf 3309923) (lf 1597587) (lf 1597587)) (node (lf 30239724199943) (lf 98962489638964) (lf 30239724199943) (lf 30239724199943)) (node (lf 1663051) (lf 945860937456959544) (lf 1663051) (lf 1663051)) (node (lf 16443662547) (lf 9002812830075578630164) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476885643) (lf 622627) (lf 11476885643) (lf 11476885643)) (node (lf 16040452267) (lf 1080973869248512072) (lf 16040452267) (lf 16040452267)) (node (lf 64327135158341) (lf 852063) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056315) (lf 945863679390810148) (lf 2056315) (lf 2056315))) (node (node (lf 3422724115) (lf 1116987273641295896) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 105012755988492) (lf 1499191) (lf 1499191)) (node (lf 1876163) (lf 765686710423339016) (lf 1876163) (lf 1876163)) (node (lf 8658034801) (lf 101166478721066) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698373275) (lf 100067101294636) (lf 14698373275) (lf 14698373275)) (node (lf 11658617006051033448476) (lf 778276) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 68726792478765) (lf 6272640659568023879692) (lf 68726792478765) (lf 68726792478765)) (node (lf 3359031) (lf 16375513148) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000375941) (lf 3228021) (lf 10000375941) (lf 10000375941)) (node (lf 3825508361) (lf 12482936890) (lf 3825508361) (lf 3825508361)) (node (lf 1053962173196812426) (lf 129749620613180) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 112434676557187077582389300) (lf 14765162516) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 81000834017453136398098436) (lf 16107462768) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1466419) (lf 136347495694412) (lf 1466419) (lf 1466419)) (node (lf 1108007568553853078) (lf 630578717038575624) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926889492541) (lf 1802276) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 46731190509587) (lf 786456) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653869361651925142) (lf 76972794044428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7047258149) (lf 1062924286098374664) (lf 7047258149) (lf 7047258149)) (node (lf 3178765) (lf 828760191998033970) (lf 3178765) (lf 3178765))) (node (node (lf 121506572181645) (lf 927836086473424940) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630403) (lf 882796792805621798) (lf 1630403) (lf 1630403)) (node (lf 139104396091565) (lf 7231952416195958210572) (lf 139104396091565) (lf 139104396091565)) (node (lf 3342661) (lf 134153572876356) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (node (lf 129205167038635) (lf 14362001484) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893197967) (lf 1099000917779185732) (lf 13893197967) (lf 13893197967)) (node (lf 2023543) (lf 1098969576328445988) (lf 2023543) (lf 2023543))) (node (node (lf 5301739535) (lf 702640713149677584) (lf 5301739535) (lf 5301739535)) (node (lf 8929043885775664726162) (lf 630578720997998600) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8191345281055680184474) (lf 666607515668217864) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606910172) (lf 9002776811174164250662) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1237015) (lf 98966515908636) (lf 1237015) (lf 1237015)) (node (lf 136351858475188) (lf 1004418175557320724) (lf 136351858475188) (lf 136351858475188)) (node (lf 6912794663) (lf 990907375869902856) (lf 6912794663) (lf 6912794663)) (node (lf 3424537) (lf 7305793459875714990136) (lf 3424537) (lf 3424537))) (node (node (lf 778255) (lf 98967723868206) (lf 778255) (lf 778255)) (node (lf 47834058006599) (lf 1004410480452206634) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175194319) (lf 882782499758440460) (lf 16175194319) (lf 16175194319)) (node (lf 3408207) (lf 13556842570) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1099008059235991656) (lf 1138821)) (node (lf 10805813393) (lf 113261777895476) (lf 10805813393) (lf 10805813393)) (node (lf 8486466157489704943750) (lf 11946156082) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 17248952557) (lf 1098959680723779604) (lf 17248952557) (lf 17248952557))) (node (node (lf 1812045835) (lf 963877534184423468) (lf 1812045835) (lf 1812045835)) (node (lf 11068532865973856059404) (lf 14630518874) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 102158438020456222141603906) (lf 14966997074) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13872528070710259515448) (lf 120958627545124) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9731956877) (lf 1080943082922934288) (lf 9731956877) (lf 9731956877)) (node (lf 33538661720085) (lf 945830694914506760) (lf 33538661720085) (lf 33538661720085)) (node (lf 1585337444088922144) (lf 6272640657369000624136) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056415) (lf 115459861659686) (lf 2056415) (lf 2056415))) (node (node (lf 3959660571) (lf 981870487116922908) (lf 3959660571) (lf 3959660571)) (node (lf 1126004372998013082) (lf 107758515421220) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16846266603) (lf 747674506507878412) (lf 16846266603) (lf 16846266603)) (node (lf 3309867) (lf 891820483057057852) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409359877) (lf 3244397) (lf 1409359877) (lf 1409359877)) (node (lf 127005875298439) (lf 837769591349788726) (lf 127005875298439) (lf 127005875298439)) (node (lf 58829979623499) (lf 14966784056) (lf 58829979623499) (lf 58829979623499)) (node (lf 16846315731) (lf 9932603412) (lf 16846315731) (lf 16846315731))) (node (node (lf 1155085) (lf 13825761358) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 8043744296414825070664) (lf 131403384938639) (lf 131403384938639)) (node (lf 1531270608053633044) (lf 15839518828) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8255135803) (lf 1062957271447273508) (lf 8255135803) (lf 8255135803))) (node (node (lf 10134659219) (lf 98961147199512) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 765688908842614796) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892547) (lf 828737102253850632) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 93465468174378) (lf 17249050865) (lf 17249050865))) (node (node (lf 33537050976269) (lf 11543347244) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564735) (lf 12818645028) (lf 1564735) (lf 1564735)) (node (lf 62129722466349) (lf 7453232280287582666764) (lf 62129722466349) (lf 62129722466349)) (node (lf 3506491) (lf 134148204068924) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 1333096278577676296) (lf 138550948364346) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 59928551710733) (lf 1004413780731969604) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905641320629) (lf 1098999265290518548) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 95118293082253) (lf 16643981379) (lf 95118293082253) (lf 95118293082253)) (node (lf 63225610002451) (lf 963883576398102606) (lf 63225610002451) (lf 63225610002451)) (node (lf 12765570287405265141786) (lf 630578718649188360) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 14020102025499227553852) (lf 14764802084) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 46732801155093) (lf 109956263641112) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825655861) (lf 1004393986301149204) (lf 3825655861) (lf 3825655861)) (node (lf 7852564549) (lf 107761266884616) (lf 7852564549) (lf 7852564549)) (node (lf 3375377) (lf 1098976173398392882) (lf 3375377) (lf 3375377))) (node (node (lf 990879889489084556) (lf 94564443062316) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 46734412161093) (lf 945860936248999974) (lf 46734412161093) (lf 46734412161093)) (node (lf 1080994218402152620) (lf 828739304229896204) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3260743) (lf 1062957271447568452) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122313) (lf 10939924496) (lf 1122313) (lf 1122313)) (node (lf 6862972516324592599178) (lf 16643981388) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16174932169) (lf 14966898758) (lf 16174932169) (lf 16174932169)) (node (lf 8121147447) (lf 120957687906340) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956871) (lf 774698307187736592) (lf 9731956871) (lf 9731956871)) (node (lf 33538930286643) (lf 122604673597448) (lf 33538930286643) (lf 33538930286643)) (node (lf 139103053766813) (lf 666607518621007880) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056887) (lf 9002812839971183280166) (lf 1056887) (lf 1056887))) (node (node (lf 12282159251) (lf 102265050841116) (lf 12282159251) (lf 12282159251)) (node (lf 16644513972) (lf 105013293416468) (lf 16644513972) (lf 16644513972)) (node (lf 16577781927) (lf 129751499767816) (lf 16577781927) (lf 16577781927)) (node (lf 3391773) (lf 882806689014251576) (lf 3391773) (lf 3391773))) (node (node (lf 1319055) (lf 11677564974) (lf 1319055) (lf 1319055)) (node (lf 98530627489893313900199942) (lf 12819185706) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911055) (lf 990902978091761676) (lf 16040911055) (lf 16040911055)) (node (lf 3162451) (lf 1062960569982451786) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1138823) (lf 3473761) (lf 1138823) (lf 1138823)) (node (lf 352291) (lf 12080382004) (lf 352291) (lf 352291)) (node (lf 57729259986953) (lf 1062972119552196658) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990771) (lf 747678908983590932) (lf 1990771) (lf 1990771))) (node (node (lf 5033287691) (lf 12080021539) (lf 5033287691) (lf 5033287691)) (node (lf 15906218125) (lf 16107044960) (lf 15906218125) (lf 15906218125)) (node (lf 102158438020456222074355730) (lf 115455701016658) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136905775554745) (lf 107756703416356) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10805715085) (lf 981863890047156240) (lf 10805715085) (lf 10805715085)) (node (lf 101716973740181) (lf 120959097962504) (lf 101716973740181) (lf 101716973740181)) (node (lf 942183) (lf 990883186613731336) (lf 942183) (lf 942183)) (node (lf 2023615) (lf 129753513033766) (lf 2023615) (lf 2023615))) (node (node (lf 10537361555) (lf 6862999537914772619308) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860085) (lf 122608834625572) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040943787) (lf 76969840771084) (lf 16040943787) (lf 16040943787)) (node (lf 3440943) (lf 107759119401020) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2483134469) (lf 3375473) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981061849222) (lf 12214599734) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291179273090748661770) (lf 1099000916973879352) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007157) (lf 990899680093700116) (lf 2007157) (lf 2007157))) (node (node (lf 24740957921293) (lf 14362632278) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174669969) (lf 981897974504865868) (lf 16174669969) (lf 16174669969)) (node (lf 12618104422856248672278) (lf 129757136912479) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980598971) (lf 108858631045156) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013723795) (lf 12214255640) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 882782499154460684) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925283) (lf 990893082218528776) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 882798992432857130) (lf 3187075) (lf 3187075))) (node (node (lf 10478020865789331144716) (lf 119858310889516) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564859) (lf 134153237332004) (lf 1564859) (lf 1564859)) (node (lf 110016824881924623630434348) (lf 6789167508031340363788) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3326269) (lf 111063828348996) (lf 3326269) (lf 3326269)))) (node (node (node (lf 4764852231) (lf 3539321) (lf 4764852231) (lf 4764852231)) (node (lf 90067113590792198824411146) (lf 13422395464) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495254455082844172) (lf 14966882372) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 136905641205941) (lf 828753594659684388) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 774698310208405636) (lf 1080973874818842696) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 92487031319405306755432466) (lf 131948912312404) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003542139091) (lf 76974940848136) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067180253) (lf 134148204068900) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 99516339626131) (lf 138546787221528) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120639543) (lf 882810540257738772) (lf 8120639543) (lf 8120639543)) (node (lf 15906676933) (lf 108860778528776) (lf 15906676933) (lf 15906676933)) (node (lf 3490065) (lf 11946229810) (lf 3490065) (lf 3490065))) (node (node (lf 270359) (lf 927836087681400876) (lf 270359) (lf 270359)) (node (lf 97926681115943859833552900) (lf 1062954526560845862) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1957999) (lf 9395732492) (lf 1957999) (lf 1957999)) (node (lf 3162443) (lf 13288407110) (lf 3162443) (lf 3162443)))) (node (node (node (lf 40133852274697) (lf 1335320) (lf 40133852274697) (lf 40133852274697)) (node (lf 8633913991695749628042) (lf 13825212494) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16107815112) (lf 1062958370959122502) (lf 16107815112) (lf 16107815112)) (node (lf 16712130791) (lf 97860561813540) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892706443) (lf 109960827043856) (lf 13892706443) (lf 13892706443)) (node (lf 33538661834789) (lf 860285394489851912) (lf 33538661834789) (lf 33538661834789)) (node (lf 138553297944732) (lf 765686706262540296) (lf 138553297944732) (lf 138553297944732)) (node (lf 1007727) (lf 828753597881057318) (lf 1007727) (lf 1007727))) (node (node (lf 14429905047) (lf 10469670940) (lf 14429905047) (lf 14429905047)) (node (lf 67624059232307) (lf 1098983322371915796) (lf 67624059232307) (lf 67624059232307)) (node (lf 8121032807) (lf 1098999264485212168) (lf 8121032807) (lf 8121032807)) (node (lf 3440927) (lf 8707755016679445807160) (lf 3440927) (lf 3440927))) (node (node (lf 1269903) (lf 119858445107246) (lf 1269903) (lf 1269903)) (node (lf 127007486189767) (lf 105014769811498) (lf 127007486189767) (lf 127007486189767)) (node (lf 1974385) (lf 14765096972) (lf 1974385) (lf 1974385)) (node (lf 3293523) (lf 134154512400466) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1204363) (lf 3162467) (lf 1204363) (lf 1204363)) (node (lf 1466531) (lf 98961684267060) (lf 1466531) (lf 1466531)) (node (lf 13490512069) (lf 882810542673657912) (lf 13490512069) (lf 13490512069)) (node (lf 8255332403) (lf 801722101559345172) (lf 8255332403) (lf 8255332403))) (node (node (lf 11476770955) (lf 13087719478) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567594852366) (lf 138554572243056) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 981902380672499858) (lf 1099000918718709842) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1153058410315284664) (lf 129749620326436) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10805715081) (lf 11543085080) (lf 10805715081) (lf 10805715081)) (node (lf 101167217918100) (lf 1062954524547579912) (lf 101167217918100) (lf 101167217918100)) (node (lf 106994141370981130044981282) (lf 765686707470549000) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105473) (lf 1098969576328986662) (lf 2105473) (lf 2105473))) (node (node (lf 12550627475) (lf 8043591158634331406380) (lf 12550627475) (lf 12550627475)) (node (lf 33538661785629) (lf 115461539381284) (lf 33538661785629) (lf 33538661785629)) (node (lf 9224444023324234301610) (lf 120955674591244) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227955) (lf 1062960569982206012) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (node (lf 7046750245) (lf 100061195894838) (lf 7046750245) (lf 7046750245)) (node (lf 120410416439435) (lf 778300) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727597867061) (lf 8707773011286746021908) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 80999653353768227677749252) (lf 786467) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131953073684624) (lf 981902372551442508) (lf 131953073684624) (lf 131953073684624)) (node (lf 135804116066455) (lf 129749620686943) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250171) (lf 1062960569982205988) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161436819) (lf 13825064984) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418967) (lf 12818939916) (lf 135801968418967) (lf 135801968418967)) (node (lf 1876069) (lf 891787497708158984) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 11409358890) (lf 3285391) (lf 3285391))) (node (node (lf 121506572230797) (lf 138550008840236) (lf 121506572230797) (lf 121506572230797)) (node (lf 581699) (lf 860288695038050342) (lf 581699) (lf 581699)) (node (lf 132507057873069) (lf 990885385905455116) (lf 132507057873069) (lf 132507057873069)) (node (lf 3195205) (lf 945863680867319876) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (node (lf 102816082665643) (lf 136352864600136) (lf 102816082665643) (lf 102816082665643)) (node (lf 12322920488879339945998) (lf 107759119622212) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1135043461982863540) (lf 11140382756) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1171471) (lf 774698303697911824) (lf 1171471) (lf 1171471)) (node (lf 102816619585683) (lf 9298276037806919712880) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003407855819) (lf 9002641686692668473352) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104664527069) (lf 7231889380094826070054) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 98966516703378) (lf 94568469331996) (lf 98966516703378) (lf 98966516703378)) (node (lf 66524279119897) (lf 1004411578487455764) (lf 66524279119897) (lf 66524279119897)) (node (lf 7449944167) (lf 111059801817096) (lf 7449944167) (lf 7449944167)) (node (lf 3293461) (lf 12348522552) (lf 3293461) (lf 3293461))) (node (node (lf 221199) (lf 1080958476085887020) (lf 221199) (lf 221199)) (node (lf 1026930679425286276) (lf 1004400584847409194) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584210991) (lf 7305793435686459179020) (lf 7584210991) (lf 7584210991)) (node (lf 3375437) (lf 1062958370959196230) (lf 3375437) (lf 3375437)))) (node (node (node (lf 79174032212100) (lf 10940022812) (lf 79174032212100) (lf 79174032212100)) (node (lf 59926403964965) (lf 14362001492) (lf 59926403964965) (lf 59926403964965)) (node (lf 16107765904) (lf 14966931530) (lf 16107765904) (lf 16107765904)) (node (lf 16577880247) (lf 120958224842788) (lf 16577880247) (lf 16577880247))) (node (node (lf 7600842263877932630150) (lf 117657408552976) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64324987412517) (lf 74773166522376) (lf 64324987412517) (lf 64324987412517)) (node (lf 778327) (lf 882780298319003656) (lf 778327) (lf 778327)) (node (lf 115457138689183988937637950) (lf 91266444918822) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 84626873552489231146975240) (lf 136349911810076) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94905178124557991190806554) (lf 105014769303588) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7584161865) (lf 666609713080860684) (lf 7584161865) (lf 7584161865)) (node (lf 3227941) (lf 115461069619256) (lf 3227941) (lf 3227941))) (node (node (lf 1826959) (lf 138550143057966) (lf 1826959) (lf 1826959)) (node (lf 127007083520135) (lf 1099000916034355242) (lf 127007083520135) (lf 127007083520135)) (node (lf 13577380161132323242088) (lf 1062970467734618124) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3359063) (lf 1802344) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p30179 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf723fac82d10b2207a39fc29b04690476848811f1f0e423429485271d1a42ac8328f6b023a38ac01d85571f0a084c29f85230a42420c11a8f270536162413f82210efa1e0439b873f0f12096c04c8f790fea111a08ece8d211a14a42908c2d185e08fc779823505520472858c213006e0a2c11050ad8b0e16d2855c5290a4e0c5417f8e2b1e92010c0998028a0cb42b408f8f870a4e148c858877d0e6e1fbc85580410086372c715844d095a3de47c09065088d42ae85887830e861f148568e8d007e0ef4846811f1f0e14fc29485270a4200a48558e2b095a0f5420884131ee60204205811508c642ce6e5844d1ef142ae09287830e861f143be87370fde0ef408f8f870a7e04cc09a8f491efe186c253849307aa12d485550b19d1a00fc109908d0a7e088484182791e4e09f46e5909f8082427a856ce8d007e0ef4109908d023e3e1c85680410086372c71590710f8a1d0c3c1906b04fa425a856ce8d007e423408f8f870a7e14a42938029215a1f143a18783212e00fc7af90af84260c4413d8220a15b0ef483883d71c56129c09a8f7ea157149c2908411082610347b950a9824201fa853c11500fd42962ab8e8d007e3daa848d0911de5428e06981bb03820802846d08d1d1942861468f5ea13f045406b509d87a616e484dc7c1105f213c4175091847e3a32846c05f047e3bca821c3110f931b24325411f8a4e148c2aa85591f0a3a347b583bd20864234848877d023e1cdc2c385890f923de47938445213608fc8418d3500be3bca848d0431d1a15647b5803f042614fc2948521185a30bc8488221047e092c7798d3500be08d4154811d1c560c3c7af5085a10a1e2208ec5290a4e010c0149057023a01fa848ce8d0aaa42447c2508d9d1a15647b583bd0aaa3e1429f85270a42104420984191ee634d4030840b08b2118c7bc844b211a425e8418f26a1230a247af50838a52148411f9082a11b161c04c827f2119410e74685591ed600fc1de85551f0a14fc84b904307a641fe2089090a0873a342aa8f8520fe022c00b82130a5214843de87370f1208fc779823505460a6c8218f26a12f112c2288f790142372a08fc7830e861f143be87370f923a342ac8f6b007e0ef47c1853f0a4e148c84b8e2b023e0f4c22584511ef23e046e581c7008e035408a8d35088a426e22c84631ee6158c02983f0823f15647b58f830a52149c2908c2d185e104420984191ee634d4030840b008611ac0149057023e020284bc7830e861f143be87370fae3a342ac8f6b007e0ef47c1853f0a4e148484b8f7908960f4c208841308323dcc69a80610816116421b80931b9642660209076a12f15647b585270a46426484b8446a1333a342ac8f6b007e0ef47c1853f0a4e14841ea8411082610647b98d3508c6018420550978952425a3fac7f50956425e7c084d51efd1fd63fa90651f0142561888f5ea1271a140bb8346a1233e0c00b800f083234d4847c1210105423621b87d70e6e20b4845c57f0b6942267bf84d50945421e3eb908590b21ef2841cef3054608d2840c2e91e9141fe13f828b1e4e027c6e543dd8046003c1ee507d802e003c041507b8fae21643be5079802e003c83bc115010141d61de90711c56007c00783d300723e046e59073838e0572838c54f007a12b41eb43e38a7214941f1506f8c621b04174506d895604a40aa506b8aa20c5411050698d0a05dc262506783d214343ba88671021419626584d51efe0f0c30c81290929418e0aa87810ebb20d43ae50618fae21643a3505d80920f7a2ddc16b0cda061c34981658ed6206c42a415f8d6a13a2044c1650022057a043c089001a021a2dbc3c920b9144e2dd85130b6d417e82b815aa0bb16740558444a0b714f42fa86250e39416604f82a304e5415e098812f0401405e28385f308d91bae0dd81c10196080409790168dd31ba438086eaa02f086c06a80290376070480b501f843e0c6c80f47d1901e1f42818d0310f1141564338836a0a721643eb50518e6e1f22827c13302c11f8e41f87e2a09b0a5c765504b90b21e22824c2ed02c5411e00f8162a08b155c1f150438b12096a820c73f0fe920ae2b183f08e731ce4415503f826a057281ec01f02b91e8639f87a08f971ce43e5503b878a0f7281cc3c507c140de1e283e2a06b10dc3cf878ea06716e43eb903190b220b23edc3c50ab20f8a3cfc7430fb51e2e3cf884f0f1540be10584fb00ea143c816c10d2057205c3aac83f0ea917560b88175005117462ea85230ba140a60b9816f0051409e35a819d09d14096072810aa04716c405d8454a04301ac11b41e583ca077c356837d0d9e1eb4433885a8ccb028c15282768cbf1994292865e86a740841af8353126d408651d83511295407e099862905cd40760f681f5039d3e467b6844d1ef53df60cc819d088d3da67c88f7d08a23da27c8c44f089a3dc274ac4511f213a0e38487071cef06f40e182009ceb07bc0fb81ce9aaf3eac2288dd885e3104c20c8d5685df0bbc74a8e771d420bc47a742ef9cea0c1c17783031d05406e384870103360e3273bc2f5061639da74ad01b1ceb3a5417d83111ce93a5674a82f71e95406e7428f4705fe3d9280cc063202f019c100501580920f8a809c04702c535fe8099015005a00c46bf5015a026338401b8cc4a02700bc01a803b198d404680084511bed) (ReplayFast.packedGroup 6 0xf1c207440b878e102a203c3c7080d10261e38408888b0f2422244478792111a251c3cb0945130628284c08987141426144ed8a0613b2274c50309d1139e28184e689d7140c2754f7d87923df2897c3c7225d44061e59100a1e3087487850698a0a41a23ebc21f0fad424e1dc9092a293012c3ed5147808644140ad51458306450e40a876790a61d9a8a0d021084908d62b8823489b31364100513f807a0f526bbc1551aee0f523c3c8530f0d1ea642987a8a27b097c1c4513b8336072287dc64907aa1f144254e13824e43ea64fce13193d44e63af884aa26f018c8959094a26b15bc34e45c38b7a170c29e5133834a057a898c05f00d61092157c71d055e0802897c06b0ae2103a896c21f0d6e1ac4175512b81f203d401443d5877a0f52894c52f003a4252720ce410956129c71a4e419c8212b47dd4f018d6a13bc3724a3192760d5451844a187961282709d1291c2612b478051298956129c7085127831e06ca7dec4ab1f793efe25684ab1f7d449639484ff223e120c402880710ce217c40888010a1a075c25b51238e52448688a8207103a06cc3b9c7bb0ee5447e0ca86af0906134288ec6b70715446e135838a8a2313ec28843e1808a0f8288cc5e50bc614f288bc81510a3214c428511589f6081c286511386c20d5c49b511186c221ea887c0cf03a13fee02f804300fd3f367278fcd09523fea87dc3bd007a054c6bb83d4894318cc2504a3b9476252a789d0fb12fd3c260cc80cb0391386e39785c70dc5327e70d8f1309523c225bccb79193e12a463344a1827e1282886c42508c6103a87dd0fb13790e361db838ca217017c03f47918f721e4251dc3551475442609a84a2a20f010c0ae9105803201fa881c05f046d44062818505093943fe2b7856b0e390b5610c82d4a1fb12a46a750fb8732293287cc3cb026a128282ac6b7071930b63978c2c9cef0f2c25047158e2e1c5473b4795a0aa1e5287bc0e505410e3e1db838ea1eb0edc35b838ea1e7066c0e750f18b3a02ac13a50e9a1d243b2877c5f10bda14f21e8c3bd07a143b610b809104b943ae2128469081d37be6f78fc3082e3ec26f7c419082a3f5a6f2cdef1bca112c6ff50e9a0961d1a873c70b0e021a8a872c7230d9940d61e0858b206a437a871c44d1f95438601c90dca1bf085c04c825ca1bb152c1eb47c5901e1f123afc80f0ebd436e1b086489aef1f1c3b0c7b90ec1359e6b38d77094e3542361c5230a4a1b0a810c571204143660a881b2a1af1c44386870b04560d2c0fe82b0a1ab1c44386822d0561434e30190d190ba217c41c50cf89f61cac28746eb819e032c3758063005143362a486c90b71432e2a68589042e0244858825b2193412c3be50c781ba1cb438e50c58562029407e8444a187026412d479d90b21e72860d0c10b5a16bc56450c1939e16ac4f04fd3a18215442a68fd2a1833abc2a48eb0a17f04fc252432b87660caa85ec03307a542ee1e3806501fa103a11ac21b00d60aac11a50b9865e408285bc0a1088542d60ce8199088542ce4338794a15713ec28781b1214b204c850c85f0edd425e30290550fc9037635986b10a79036606c800f01b9425610d8234a11b0284222502184364082844c6b509de1b9a841c19109a542062ef8604a0ff177c11282a0a0eb0284223506589de1ba240cc81b10314126357819506f530b62f1871c8feb140c1db86c10e390f7e02583de8faf18cc09f82e683a7188c29e86770cc107460e881eb03a51e2628f87f50b711d0e18084ad024e055239fc3551465047608e8f828e7b0c441448220823f3a3484a8f86823b047408f8d348d4b42846e546a18d6e1c7228ec6a50e061a8228dc82f0efd145e0d5815a87bb1ffc4338762823f092c746411d823a047c1ee8f6a823f3e0408f8f870e7e18647bf811d003e149c292851d1ef2028482484d51b96129401c84b5023e3e1c30c8f7f09aa146c28b853f0a4e148c220845908c63dcc20983d507da1cde82887bc8a3b047c7c3873f0c363d2430c8f7f0a3a146408e808b003e14fc29485250e7a372c04f8f270e86112c7c290a51d1a1f5c7af90af0efa1cdc3c4825d06e20bac00f85270a4a30bc25081770d0a41e421084c68faf09ec7af4743823a047c7c3873f0c323dfc28d85190116007c29f85270a4a41fc83a87bd0e6e1f5c21c84cb09451cf61e6811f089a1cf42ad473f823a30b47c285571ed61cfc3a18f27013e02ac8594743985a3e147468213214a0474045801f001e047c7c3853f0a5214947af827b215e1df43c187370e861e243e290651b96028408982971ef203742c58f8104ba071c1b88373064a4202832c73f185a3e142ab8f6b077a429408e801f023e3e1c29f844d1ef23e04309812120920f54208841308f6118c7b950498a4e149425390888e7f30b47c285571ed60ef47468213023a022c00f8017023e3e1c29f85270a4230bc83f90750f7a1cdc3eb881f0e7a372c050809f1ef23c9c2c5851f087210dc2b284cb08b23bcc2b18f73081e14a429385250a4208dc25190688e7b14fc08f8f87023a155c7b5907f20ea1f143a187830f821cf43a48e8d214a005c8248f79212e1ef439b87891d1a084c04580170a52148413e858b047e096c39f8ef2a093084c045801f001e02ac793827d018a41ac11081ab209238aa616c5a1023a047c2ad83dd8846)) (q (ReplayFast.packedGroup 6 0x81c0a591cd222947ce29185330cc1478613291e0a3e3200c40a51ef829606c28f6c807102547ae10491e980ea042a8f3c0e7021147968cc83d4a21b16ac88651e38ffe204428851e185be00a28efc25f21e90df60c7837ca3bb177c83f87950c05476e0cb819900510df61ce837ca3b3189c87c51d784460d228eac8070fcd474e2bf807921f547460cd90f4a39f14448e6d1430311472e381870b0dcd47262dc91c78e9a20ca8e2c6b304ee0a628e1d1a921bd470635b86e6a37f04d40b051bd8cfa1c728ddc4292373178422f51b78d760e34316c62d0e390a7e2f0829e8f3f1e7c3bb51b5807203128d9c59b04ed46c635f838ea21b03942ef910ca35f039408451ad84520d248d5c713056146a640b88350eaa204485980e50bbe420442c82450215469e0c7837d8d5a0df28d2c59304e1468e03b810aa3434574301519f841a01dc8cec5112286061a8cdc049207546663c287c6a32f40ac2885195a1661d3a8c9c6af0852134a8c8c2630b3d463e8148348a31b03ac230518b8d8213b28b7c207016e437c8b7881703be1d54084518982da12e28b6c5dd22d9461e02380d490c71dcc43151859b7a0a2c7a04771836a1dc40845183832a134a8c0c05f212945fe2ab83daa2fb05ac0c3517b833a13aa8bcc5dd08bd45de2b8840ca2e31aac269516f840e45ba42dc72322e2437a0f2c6ad0d9e079442d9175a1660a7a8b9c1a70d8213aa303c14b0365180630386f10c0145c64098817105220d436786f70c0545be86f90a5036945b6073845ea2d71d540855169831e06d28b3c1b5214a144220dc3e70835459688d8082a2c706443559161890613428afc5dd0c094576288915b903221028acc7e50e9d455e0908086a2ab15fc84051538bc20a8287dc10b21f618123b8c7550ee1454682087c2a29f1aac268514d8a2244f636791379052204a892c8190a21447e3e28776a05b083405d902d0a21446e02d805d0401444e3a08776a22340b486f510d8212180c87dc759108543de00b807ea1c7153c87d50e187ea131a86ec0e70215432e3928510a18b20d430150c38f62207285ec13f0c660ba2857c00d0032058a375c0470dd50abe1dd82aea147011c85150ab8792443284ec3bd2139420e3369124a0d7081c855505987924312821c21b226d1436394850ca06b15448214c2d876e44f251dc4fd223d21ae1dd911a90d3113c871486788a24382432c6b31859217e04c903490bb44444684859876a43da429d1131475213e1de90dc90930a2c865483f877a42f241ec58b218520ae27e908290370efc415480f807641aa405c551215d1d0e01e87428f77087482c42d384320b4a14fc3b5053d096610b825884bb085c12e425b842e096a21dc3c108750fb61df83ec87e70efc1f9432d87660cb2150c3b5054110de1e0843686530ecc194429d876a0a7212bc21704ad0886109822085af086416b43d3877a0f4a1ebc3bd07ad124e1e1849287df0efc1f743f1877e0fc2247c3c3091d125e1e1849689230f0c24844cf89fa133a269c4fd09a5117e280845e899b13f426647758f761dd23d8c7bb0f611e6e3dd879a8edb1eec3b647598f761d620f4c81b03d11fb640d87ec8f73206c405475790361d5a3b5c81b0ed5002e3dc800a8f6f1ee43db47858f721e123a6c7b90e991e963dc87a48e83203c3a0474b901e1d2a3fbc80f0fed20d641f883c8fd720fc3f547fd90a61ff2401c85310051f5642987d49053217c42e480790be201a3fdc85f0ff51f8642f87e08f27217c3c9482390ce208a3a2c8670e89201643388048fff219c3ff47e590ce1f923d6c8670f591e9e43387a6904f20d442447b5906a1ed23ecc84f0fb11d2642787488ef721643bd473590b21cd23f7c8590fdd1bfe43586fe904b21a437f482390ca1bfa28fc8250a3d2086411851e903f208428f477b903e147a3bcc8290a3d1dde413851e83d31de40f447758ef607a23b7c77703d11d163ba81e880171d1400547418e82002a39dc73b00151cd639a800a8a1f081c27d850f1026217c3b7818f0366217435686cd1022219c3d6830106f51cf610985490e79452e025903686ff0ec41bf437b87620dea1bec3b106f9134627e84d0896f13fc25b44b989fe12e2230c50108c110d61e0843488730f0421c4433878210ca24ac3c30929142627d85088a1713ec2855045878a4112899c503226544761db911c87c30f141f0415f8a06057a881c21b220540561e29014a0ab0edc82a51098796442285cc5712171437e10690cea1ab162c86f40f981f2435285ac3c9216942de1e490b6a17f18cc85f5075879241d2838c3bd20e142c62a690b0a0df087c837504987624122846c3c921190f8e02483e287bf0f141ef505d878a4172813c4ef204d0ac61dd82b088db141c236426f843a09ba139c21d04e509c610e827089cb140c27243db878a0f6a224c3c90891110e1e4844288830f24220434587720d121a4c3b906910d2e1dc834a893b0f2c24e4391876e0e421c5c3b707150e261db8388846f086c11b4233843608ca11cc21b047109d610e82748ccb087433242e3843e0b8a173c21f05cd12961e584a4893f0f2c24f4231843608c2206c3c70819132628284c8898f141426344c58a0a13121a1c3b906850d1e1dc834685d7087c17542e5843e0b92174c21f05d109de10e8276881f) (ReplayFast.packedGroup 6 0xbdc6224b0d8a5615748468b0b88b20fc2410c09101810b461688bab104249e4580482190422c1e93c8b1e90430b2c5178bcb104216245ea4821859628bc40f8621104128be93c8b0a90430ee41dd8231046649e400b852b161a111c26a8b16903f0b2c1de8bd70432207c3e58b2d07720eec118823324f2013c00b852b160e2c2c222841308b2206a165c03f077a2f5c10c84270896161c51782cb05921ddc41087c5105e422c1e94bd7965a0ee41dd855d0ac608e402f8b06945f1c441db871b07720eec13c8bd70a56167c11c801704dd0b2e225803f165a08843c187c507a6104c93c8b0685930edc1dc82cb059228ba5ebc3b7077609e413f827117ab49e457a4bab85a249e457542d184322cb41db83b90776092c1188233171a2e4c5d9804f002e14ac296855d077a00cc20c827716fe16241678b99088a116440d90510f961ef440f883f0c422eac5cf42cf8b120ef410c83b70772112c04c83d30f7a1dec39a82d1059e28ba5e7c11b05852eae1dc83bb08a22eac59384d50142128c22380190a5608e25e5c3b707762f0e2ce80ab04ed2dee16683b907762dec2908232977f14ac2224b7b96f60b325ded0410f9d2eee28080eb03d12dee1dc83bb206e00341184b2d87720eec2b8806b04712bc6295801704712b862c89074910302043d3c01701a91e6e13c82ba85830eec309829702360b0237fc29701b51b1e2b183ec8c8f135483a4561812603122afc55907c3108c1f042cd859a2f0a1bbc06120ed0b363cd864702860edc0f881f90f4e2ef45788b2d039206bc4af896f06e62eec14987a7177a191c0a181f103f22bc40e483b7165a06bc4b7837306ee0ee44b682cd16f62f542a3927b05da1e6c01d82210f021ed41d68881077625943be821315c20ebc5eb8bcb0d8e1dec2af85610dfd2d36007827695e31e9c5de879b250a2d341b98af0969b191c93d8b7b17aa151c176879b007608843c087b5076e0e9c523814b12712bc61488bba945b156480a47a78f4e2f6c5bd8bd524f60c645df47a796f62f542a3927b05da1e6c323803b04421e0441387830ebe050c1db8637253e0c8c9528bcf20da12ac0d7864b206a2cb41ce8bd7052e26a2323d27b169a4aac18e83b917aa4a9c5ed929f062e2ef45e1834d0f362dec2a382ed076e092c578864717760dcc516929d12720a5c0b48b2d030a00dc3b182210f4e1e0419688270f6a1bbc32483a7239a2922578cbd516f6092c9418af08c8f4a7c5bd927b05da0a441498b2d17ae42c43648781104e191a953c3b9254d4aae5bd8bd5177f09245df479b8f362f0a954c6270cb54a7e30d929f17794a9e344836ca54b0edc1dc92a3827e18cc17552a18b22172a94fc3b70772185c30c82eb027e2f3a5e5c58917962eea94ecbd717861c441db870917b61b8c3648a4ea5374a3406051a58006001412e878b05ad1e6e5bd8279051209ec8d246ff853a1e6c37f5285876e26a49439284a533044c15d5287876e0eec94351a597ae2eec1db83bb2349436e30d812725320b543d1879d0ebe211486d8152a5330d541ab81532272192294bca3d06aa253294ac62905c94a4e04880c497970edc1dd85850b0e09dc0558bcaa5231b14331528f86e61624876528d8e921dfa945c1c720254a2631386df0cc54a1e04f826e87e7105c2b1805307e549ee5bd83b917aa092493d528586e62eea93ed27d06cd4a0e1dd812105754a063139108a4ff0ee41b2527d8e120ee438b83650d3949ee1b28bbea4f30ee41dd927780be08c293ac5df0c0549ce1d886ad104549c65058397148518b6318862ca4df1ab4367526d8ab241728dcc0eb237149ae2288e34a4d3083c0e75267841649960c18767102a1442931c1a70d8213a2076c0ed01de00a2930c18f24bf1ab41bd525d8d060d2a92dc20d23cd49661068510a4af19cc0b6832ca4ab05ac33684b6a4a71e143bc5251858e18dc191524f902a205c42888350d261bec2fe5249a05200a416d8346a183177430149dfa49243044ef524d840e06448b34fb986b23ee2925c35902d219bc1965249a1822b742d88ac4a2bf15f48af52478b5a1b42922c1770991490e355914ca483082c0c34fed8cda1a3a7dcc169247537960cb81c890d337944348fb908a23fb291fc13d027208027f4cfe91bf611347e24929884601140424925925216ac492495d8b5e2572808d0111f8148f621191f4a4771ca491cc20b233948de1db819b040148d60cd838ea41305b4904523385da483c17752318b2609ca8c1c6af230548be0cd9054a45b18a4330479f8b561c8c10390cb0f3e4532886c2050e4602e48865229817248a2915c2050e56470a914c205244f432c912d02b0211488e0cd91dea443097c1c7521f841a48768cb810aa4370104069506789f605ac83352198aaa197290bc077030d485610390caa4271c2c33f868521f213a2908c04301011fae3f58816a41f04cc171520d82ee131a0f2c25503c94536392914ca4170f2c1e484e6a41319cc195476f8ede061a8acc1a1040143168ac810a8edf1d9c3b7485b8b5a216a3cfc8170dee431221cc46108be158c3cf8438a40f0304902c74d0f8d480e3a0878ea4031c4437351ff809241128dbc3b7236d47f6021911b005147ee7d38e2f095a3e4a8fcd11b00fd44de89b8510a3ef350c77e823d1d3547d6022903aa39b))) (q (q (ReplayFast.packedGroup 6 0x1eca04ac2250591015610a809500aa002a028c3b707724a940288097171a2c9c5cf83af05da11ec5db831b0c520b445a582eb163612a4008801f00320b045a58b85171230f45bf803d17661624141884708962e640be875d0f860f54208811b109a020c575484d882210545c9846308f105f60aa8153035605f406a811515d5211e01e83b707ae1f1c3e08761105e05542dc86ff873a291a23dc051254a025c59383af05da2e3423d8b0716960edc1dc82eb0022049400f8019173e129c30c86ff15ee192237fc03d094e18641de88451096209c3f7875f0f8a124c0aa83d5096a06ac20880db0dfe213414b8bb28dff0b2410a85850a56147c2068567172511ee9528b9f094e186417683bd0a662c5c5bf847b17661bfc570864b108a1fbc24a84cb20ea2e642c588468dff11ec5d992a516222d2c2998b9f094e186417683bd0dfe192c570c6c519211bfe4228047162e2dfc38881f9108e162c5cc80a115c213a40e386fe908f0b2410a8ae50ef51e6e14b85ce88f714cc58b8b7f254a2e7c253861905da0ef416482150b121e6c0028b890d920a0c3258af9108a211c3e2877b105e0f5c1ea85670b66112c2088b930bee2e6408d846308f51e6e2998b1716fe16249528b9f094e18641768b890d920a0c3258af9108e1fdc41784950f364332426c61910990ebe95283b707720b8c90782e50022007c31483ae95f30ef416482150eee2b962b28bae909b12a43fb87c5092a41c43cdc4cb089641d45cc43af976e2e7c5c68b4b095200f430b8b8906261e6c1d78c9117651e6e38887090d8a1b8c32582971096036c3af81ab20d90ebe18986c91439025e0288b8d0a8a2eba028c2c7059201442a9855115f1014604b884d18ea0ebc01f92a5059208541dd8b6f15ca325460d8315047601443cd4c1b859233041688bab847630c23cdc79b101d2dee2c485b4968b005c06b488180822202599c011003e035258dc12516350ebe63a81e916890b461db83b90c520c6417241e9859208f4168409798ea3172028c619095604a41e182c9042a0ebc3be87830f021fbc3af88270926125483681530c92192c336816b0d56064410187210d2616ec42a80510f7207a439a809709a52be65d58c6506322be23e4c4ab0c321f22426cc7505920edc1dc920f062e213457cc23b183d21361dc83b7241e0c5c17682c9077600fc5bd884d0f0a088411d8af904f24a645994b7b87720edc907831705922dec11d8b3296f70ee41db920f062e2c1c099901f254a0b1c6418c2716f61a241dc8c9d10a6306a64ec61705da192c3629035197a3246292853319392dee164823b16f52c5e1db83bb162d309e164823b184d320e0238c83008e129c8398c90993b0a5c2e94c83a0e632e2613c3b9076e483c18b82ed160e185c1638b7b184e192257cc2c9047608f457c4c2787720edc9078317254a0b1c5bd84a7184d31d611f82c886ef01041bb4c7380c2020261ec291250d30d6008801f1827046c06a4c01876e0eec2c98b1697d30eec161451b8a3616d25ebc37323492bde3448af69707189c73b4b7b877230d480f8c00963f14cc13b4b1b82520edc1dc92a505d618a464e4b11824e04a45c192a5173d1f463e8877695e342141e942cf86b2269a166c27115e209ba164cb7b05920b342a3854517190b3662e8553175d0b265bd82cd05920b3c5d28b1124f22cb46398c5d16361054029803f07720eec1188233163e005c295855d18262f5c5edc61305792f5e1db83bb04ee2fdc13c8221188a1df41b9904b20a243541f88c8308b21112588cb1117492f5629585ca96230b3493c824b16212c361928b0706412c2e2aa865b0a66172a583c3b707722c0609982ea82cb05940c14af78772214c1b68b8495eb06ac27c4a2f895a384a32ec5330cb90b3e5d282ed059e0bdc61e481f801a00640b042cf97aa304c125927915ed0b2e1dc927c85930b2416582ed17aa0b3c5d782ff18250b3e1768bd50c6e0ee41678b8305ea49f45c242cf85da2f541dc83bb05fe2f5a165c2cb18ba2e3493c824b16010b2e1648b2d17b6186c58682cf1726092c5968c750596207c517858917962fa2167cb0d059e2ecc1258b06859f2c3420985630c3608641de83b707720eec57a927915d6014c01982310466005c295827716fe1624167877717321f44585844495eb186c1db83b90776092c118823324f2207c00b852b0b1209dc57a4b0d965a31cc5d78cbd24f22c6c20a8b0d168a11448589199107d2f6e5ed8b1f18252f6e5ed8b1f876e0ee41dd908b04610b261db83b907760b2458f8bdb20ee422e00c82eb0a5a08ca83bc3b9077608c25edc3b907762e0c5ebc23100be092c57b4bd5876e0ee41dd82e505c614b400c823897570edc1dc8c65252a301258fc3b7077231745d78cc1197a304c1de803f254a18a417282eb0636325417683190022049400f8b6f18623114254828904421e0c3af87c502aa054c43381ab02fa2d1406a82d1822a2c6a164cb2d076e0ee41dd821905a231746398baf197a0ef493c8b1b082a2c345a28451107e1ef43e3878521620b241188233002e14ac2ae82770ef616245fb4b0d965a31cc20a8053007e0ee41dd8b0d190608cc1db83bb0a5615741678bf7162f027c13b4b0d965a31cc20a8053007e2f2c5fb827f165a31cc1dc83bb04662c343e987850442) (ReplayFast.packedGroup 6 0x187e3948511222e1a4a02ac61b0ec2153c1de83010e86049c32586490406064430f82d705aa13441ce8169101220343d487b10eea492c02a91a68b770d842dd47078e1e1c1c28186e309e12ef636f8b92976f155c8a543d7889a0f5a5d9c5050a06141c2218441003e14cc2524b9f8a06141c055859d08912e6631482e881a7005c0694b938a0613c25c6c6f10a212c9e2828503164d2e2689c864a853f03ac14f4b7f8e9214425bbc1290c32444a5b8c72b21be1d268ad86048e771d2439d4b6f801a148481c4b6180be010c8544b57865e0d925aac6df09e12d46282850302692d2e3139100967f07242794135826a127a593c3cb217d2c6e2818507162f16442204b1180c21022583c7250da12be636081a7071d2bd61ce89388c3f187c35682d695d701ac8bb4ae1a22e1a3a551c7310d451a8639786a094130a2c4074a0384fa34a23a0c2870e81212e19782e28fef0c4414382208fe71ad4272475f8b26173a3aec2a324611d6e30985ce8e830c3c0d79063044110de2c8844487b314ac84a40b38b3a111a015c049008a012c00685590aae0f6401580b3095635c400680b309563b3400680b30956092c290900f1dae380c6bd8a09086d169e049844f018110de006823d1e3e425414d82a310923d12059ce490a4210dc6788ce119e63314059823f19c6425414d82a3109233922d2c4f1033a13e229fc4f109f205560ce84ec82a71b1457a402b82a600ac0aa84378496382a10cc0930b0e280a0aaccf119c233cc6628619016642c43c08827206a339a059c31119cd00ae291853f0a4200ac007800d02aa02cc10c8d0b198e1f2467e42198c3204a41e18213062a086466e84370926125425a84cb081a111c6698cd50ac6161c28f8cd9104e1d74325906d0aef1b140d584f6886f0c5410987f920821fbc3c28845101e192c32485770b4e147a10ccd6f062a186409490b10efa1e0c3c087ef0ebe209c24a906d0c96132c0d586c509ee35aa059c53f0a422b84575824b0c3204a4291853f0a420f0c765843704320c042d2875f0fee41b40d58b17082e014c55180b30e8110de29185210eb61fc43f987cb0fb210dc2278e7b088a118c22c8e790ac6105c02983f0886f148455184171cf2102c42684591cf6024c2c384368eb7124c24a84b5099610342238e7915f239ea2d2c5a50eb61fbc58845a5909618643248ecb0c961b1409483c320da06ac58390410b4a13e473f45a584321692583c495162e132c1f28b068b4b15dc2c0851f0b4a2a8a575c521049609341228b1b1d262bac7324b1b848a093430c81290a4614fc29087c9164e2c6c72c832f212a3a2414d82a3081a213473484b51d16085c142883d09261fdc3c74b278a4208dc72c47c986261f240d7884b0ebe41b258dc41700a62a8c2278b1b088e11142658459092a2ef440d4b1b9d160cbc72e4b178926125425a84cb081a13cc75a4b118c3204a42498495096a132c2068b07888e3b2c75c8eb315f3113c20b8aa295ef105c7ec4ae195c2092c12682451b2a363c575c32f046d2b9635b86e295c32b8418083151b252b8630c8129078609141258d8f1b26368c11b909504320c9c15182d51b221e743d28589108a1de42bb864882ab05546d2824b19bd05560aa8ed9049635f20aac02b15c2343457281291a1a42c43c1875f02aa06bc6a44ae5861e3522570c24b1d99280e227843682a739240a9900f1dae380c5018a09861e3eba501c129005642c43c1875f02aa06bc7d74153825214fc0158619200a3b246fc8d6d04260a2c18a8153101e12543c1878109961d7c413906d0c9606ac36284f71ffd054e18a82130ff21fbc3b08785108a054c407864b0b6201ec55149e588a20f4a4d2c70b0e06264e32c86e2910b1a14922484d8a461484231840b0f1b005c2224519807e088223dc0930b0e113c8198436875f00dc0188cd0842b04b417b82d7042a08821d4c03b06e6049c12e878d20961e843be82d70a2a0882169c31b24590b4600f80da84af189c26a9108844f007c06b42158f3a1df20f4c11b01b101465d28051059208fc622417d8dbe1554331405180a22cfa04ac44b0b0e16e2028cba500a202540f48051180a0bdc16483b707720eec61e817d17c507a65ab803b180a0bdc1918257042a31842a6828903d21df4825879d05a2049c16483730b1211ec1694215824e00ec1648215076e0ee41dd8c0117c609ec1b98297109a22144d289931896089c04c920321a9095e5ab86c504ae318436f8c5884af00ec17b854d051207a43c087b504ae0b4661e8be284af0dcc1d4409585a2303401f855305da07a43be879d20960ebc04a827904f64a1c5a84095812a30f45a8409586e6025412c82570a320b0600482d6812b0dcc1608b710b12025412e800905a5213614b85550b22174a1d7c03f0aa60bb40f4877d0f3a412c1648127075e09ec1b982d305ae146423dc22504b10ebe61e82c9047e2fda0f4c2c90776088411f827903d20aea168c3b705a211ec5aa82f714120dcc1d7447b861e2842168cc0d05ee0b441d784a9095a2134655828908f62662426cc0117fa2fb45f988478aaa4a2223dc29117dd0ebe2a9803f16a22f2c9438c01162e2d8413c8b710b0a148c299844b04421dfc41790cd0b724a445bb42d185ee0b241db83b9077605f61b989e5044a280a04bc2d70f3a)) (q (ReplayFast.packedGroup 6 0x12ac2b24bb98122162412d4bb589aa111a5d9c04302c12eae342920c974718a418c8660865719bc1954b9f84be2be2230c5110fd611825cec01f002204640e280d4972f06742744b9380f60d549204b9180d210225c5c56908152e06032820096fb2df471282f71c152df618782f91cf92de610780ef04012dd61b1823296cf0b2411f8baa96bf18b41744b5b8a0e03cc1004b5584360f1c2b880dc96a73e542258f9c969f2d3c5a98a11029225025a9c151029624b25a7c91912ce053c4bb4b258b3a02ac27784468bd717ac29e4b2381ca489486f4b1b8b5a1c8c3014b0581ce17742304af38152137422347b1813e09d23d1c72d0d351e8628191588e8328ec8f6850a8e7b081c0d94707840e06d2324c7291fd9159601d83150c910b5630d82d4894b1ca410591e324a910be209913e864f0c9c3d88ca2852b0a5406b432798020efc2b285030a0e122462b8545064e07cc5b5842f16a212945a18ba9195e323c6088213007e1884383877b0f7a0f4c22590b718fd1c1e2c285870e7a31fa252c32716d62f4c80f832f17520924617432797a62c8c2828503064e189c252801115e50c9e5918c57064e151401e8bd3191e04a45d48aef16861d04620451f8e524932215c213101e432441e4327864e2d2c21584a9191d10ae3838c56864f2c6c2a382130e0e30041df85650a0a140c283842b1792319c18a84ab18a60f2c85f849f22023024092801f003214b430b85330892313c1258b0522060c9c84a82d50f42147c151858b17cd10ae58d803b0a8e084c383814318020efc2b285050a06141c256841316f22f741e590bf093e440460c8125003e006429686170a660bf42248c8b08560b54193823688571e8c3d087c50a3e0f4c191842a96371c1c58d8b91095a2ee258dcb1b16962e8a58dc70709522e42383cb250a4a44042ac8b1b0aae1c1a592c3e11647300c58a4b1b997612ac6494aef80be2ba602090a68acb158c2b28c00944b071c0444891862e413a447c133111b011c0b0442f83e610bc5a1470f865e0b92217c5070c261c3a215c5030a0e10bc2158a248e7b140c28380a108911c3e08d847c8a2f071c61344898826315a1f4c20d222107ce5d481f31952223c38783e916ea145c2448b511935145e28285070aca158c44644898a2e2e7c57785470426140c28384890b0a110228bc091173e2bbc01b85030a0e1d1c3be8b89049608fc1768b2317b2010c7fd8101017e06ac823844289130f0c825877b21da188430c8371182e202466143e98e1e07cc5cf888f15de32a428b84890e7a141c2828c1f16ce08fc5a7912f16be162404880370a8e084c1258ae902420fa423c845108462d6a39ecb9f091702bc14c4489976607ca1f4c3c30a0a140c28389cd138e272c24583e90912444a28bc70f0b1207cc5cf888f15de00dc65485470a06141c2218441001e007c291873d163642c4125823f05da145c8a588910b6a17dc2bf847d07a604043e3874d10412c6e2c485070f061dfc3a5882f10422fcc2da473d88a2452c125823f1121145e418874b0a2e4a4a387c1f3173e223c5778b5317f61c3c5cf850309e62fd2387c1ab006e2e7c38781fb071e2f8458d878321621cf417b8bff10122f7a58dc74b173e140c28384430882022c29180c5229611445f34af380be42a2577c28b04fa2fea447cb1b03e507fe829821883e7328c28181f303fe32bc63f844f111e024c2c38ca90a822bbc36285b910621d2c06281ab09e52bbe5c98ca291232c145b08bc8907f106441f488f806e00b401c8b91247a2bba446cc79225e2f620ffc1f303fe31241438bb483ff0a341458b8a83e707cc5d48287188107ce65181f303fe32a45de8bb716a22244149888c9097164c13a41ff96a2140c5aa80371952151c5db81ff1916319c049844d111e1f1c3a680c1020208fc1258bdd1ff62c920ffc0371952151c0ff8bb7111e1f1c3c28b8906222fda0ffcbb719521c3c0fd8b27026605f40ff8293071e22442a3803710961e0c3e2888e90972e245798249047e0bb461b884b17b92bf6090847895e72e24124823f05da0c441718c1d065e2f12448c5050a0e2e445dc8ba3173a2e041de85450072186425383d7042e162c3de877b0aca158c5be912f172d07fe0be8b27176e07fc446cb9117722e8c5ce84a7089a27220bec629063605f20ffc0371952151c0998b27176e07fc4468317112208fc1258bc917ba2f445e68af3089a129c049804307ae056c3e381ab0e9a0312448c62902f9223e62b8c7f1966323c25383d6911b32a4124823f178107fe01b8547042604cc593821f176e02bc0ff850503f6140c283912f17b602b4124824b188a30846148c2518462bf41de844d0826024c021805f07a600a43de8891111a306c4474c45862e1c3c0fd832f071e483a5edc2a317b530f690283d2891b1cd4246877a83e707cc6514c31841a45320f9c1f303f602bc0e48c278a0613ca60fc5050a0e15942b18b4f225e2d7a60dc48b07d21cd2606c0e7243d301611f8ba89807092c5d44c018a0a141c5e9912f18dd2ff609982e897ef0bfc6014bf3820217dc23e4bef8bba2fb639591a097c7456c3014bcb854608e25c4c547006e0882404c62902660c6c17445198aa614623d8ca2d03e607ec2819149167d159e3ba881d0a15016602c856707e1192630c8b8920d9) (q (ReplayFast.packedGroup 6 0x1d26867857b0e91390e2bd86049c6f390c2538e36a51f064439e528b99824a268ad86009bd710546f551ef840647ba942c6550d39068e88e81a320a94a0e1e383c5084949fe12f9234a4fb1aac0c884d0995f32bc175527b85d60c8a861c7e11025308638687050dc6075c32890ee86fb4854861837c8c7f1ca431f46498e5230843245261a4c2242293cc59508ca1102932c20d24c949ae1cb8a44a4cb02e48b3526191ca0e7447a52578ad217d2926c6510645492e1ca839713011abe357893ca48f010406a52458b1a172a918c397149548b62c6920f8b9214f2906c8290d95322e6458510a40704fc251507385b241cc1c64081808202028f1c90711c20d64479505b8b2e416a8eac40300d9473e009802101a91e9e00687a6a377055c0e44d7d8e1a1c4c6be51a78e422a6a8d2cf731f06104c7b55193872a29328bbc3951485308e0cd8c23071945a632882dd064132be38d8719026e32ba8accf8d1b9e11447b74e35807e00ec71a432982d20ca271dc44d1c7545162d5914ca2732864525839512f9250e3948a968d5f24ac4a1893f127225141da86aea26f16ac5375123840e082c48c4fd59f8235ac20a8fd4a223075476451019f463e4c20c8d40a1db165c13b50eb803e0ba263ccc791431436e54b820b129142fe2b4840681df03bc0b9806c9ecb148485f4f4b85f23d2a7a3ca9f12fa0e745254e299eca38a41808f469b933a246e446af8cda1aba86cc947040625ea864d0eb0ad2109285fc5230be942a65459257146d42760a88e369f6714bc7d9508b8b2a111204ec09d01360802842c59704e524c60538200923b24740a88930a0ff1fac288507785b24154839c1f5068d41c6006801701b539ee0bb8e7b0695419e20c8cd6a0b3011c81e80da8307052c39281828da316c436850478b2e09c281ac05d02f1288e2d685af144540ce70181dd0296448a813c3e70a221fac8c6463582664a2a24cc4990c69403e57c84f2904b14b429985f48d5f14040ca86af104905960b4866f02c93fbe0c78bba87bb0f7492a4fed868e0d140b9909497eb2fd41c641a3834609ca7efc1691c053ece29a85f49f5f16ac3654f9f831e0e5486c4f9d8b1a17327ccc19b1e8b0b641c64c838436087c1a241838406144440a88130ece428464181829e3f1c3438286e2904b201c4124eb78b1a173a2f5c5ef0bd53ad60a5850b2286060260bcf9f182e3e62752c3a312bd3a8e7c28f6b08a2372a745c04702b93a261e583c709810b3e16789bc9cf7087c1e586330a7939e61898ecc9c270c0473e4e038416052c8a291149bdf0d8c34e44a582d612947f684ab24c9190e75b84151d5906260a7857d0e4e190c0c44dc98baa131a6c4c6270cc11a56725926b1b111a4634a86ef0d21371e0ce84a29b4b1c942844da381fe0802673c4c719ce13026cdc0a304e5364e0ca91d517a135f627681f509912e4e0b48b9290c7082c0b48d5c83671b3443181b29af744dc9374d61923e0d7c4cc46d18e4218f4368473b879e115a0dbc0bd073e06da347c4ef22f5031639d80c482cb05943474d5da28a142a6a4c2d921252c1e0bb834a945344dc583498b82da12da4b5ca29131625aa514c149029628a24c5c14f131533963958ce49a1b120c25b4cf1841e2d6a20ec3cf0839339e0b884a299cb05a491c4ce383ba41aa66fc2d920aa33160fa834a9987081c1cc916889cb13ac27281a11ced3306395850885e337bc1784cbd873e25f265dc419082e3a8a0dbc149036d32e682b8178983f1cac60f8510995f04ec1004cab9ed237446e3844b1b9132766bc8d61089e336a64dc44b109d32560d3819f0945324e0bb8348992335e47e784151fbd322e815810493273fbc700844d1f9d075672482fd1ead06e691f84a2836f06dc0ea81b883af1c34382899283131a5442a876b030b06240eb8184990707740d9450f8e4a143a63fc00107a531e64a4835f153931d61b0894898cf019c11b4c65a17a0d2a630ceaf1b46113475f4c5d8b5a29c2555c5ad0b5e2aaa62cc1a70721031e0638ed0988b01ac84a4ae180ce311231fc63f15c21442178cd6d05e2353a629cd5d1af6104c6aa432b841619bc0b487290a2220543b387a910a20cac0c183010d1d313e02f805d0695312e3948c4984161442069c00d01a5311619a8236986f11a4035840a985f00bc67f49a3934616ac4cd4c29829e060a613c13305cd309620b84191f65031e755844b1d75030e06380030185308e18b81c89843445c2884c1f902e20d42fe42ad855a17d260ec9a9072e26fa60dcdd50896374a60ccc191d4a113c6cc4c1988a2112c6cd4c17889a3772604c09f01ad300e10781c8980311948464bff82d648e25fdc06108152fde09382d497eb029c13946eb84361baa10ac62104290ea617c83a897e70c3486d4be78416473a5f0c20b20cd2f7e2a5909c8f9315243e44bdd8e46491a287c3970a1d2f6e1dd90589647083459143d780720f5a217c545085d1a861db86a09413084c5044bd9863a49fa04ac54b01292eee1da8bba97a70a0c9474bd181d646ea0cac1952325143627d850c979b0ed483f4bc18aa62f025dcc28517710ebe01f83ae97930e74930486b8d7e21aa433c3bd10cd20f610b883c901f084c40747bb85221eea5e2c503204d2f0601f83d2977b2284469839d10fd20fe2a2883e8acb) (ReplayFast.packedGroup 6 0x179c15e435794de0d5c5194b8ba1223e0a234c46917153bd636f83249d8b3b1412482431cbd3b16764823b1e2939ee5378361127939861458e689ca33f046fb844d1fc9382612182491cc1380677a8f89047e3a3a6eecd911bb936e687682989b2336446dc4de18b2a11026e0ced51e8638026c8c28d05060a246c84db99b82365c13f8db89b830a2c9594d799cf641a26b4c3f5175534667d18efb047e3a6261bc0452089068e09081a297c712ac6f048d9850e09ec8f2823f1b81235e7fe84a91ca1217642e8ec51c1d217625384ad1c11068e30681a28e3344cc6bc45f59ad2346a2b5c72b17c633020d1c1a302361c3438285f51a32075c37186551dfe0f6c675856b186e0bc438c885d11b2235c2be8f828e331c3438286e30ca2075c1598cf31d22019c38c4eff8bea1c3438281a31a321b8c32a811b0e260db414c821d0b2e0acc23b929d004644a466f82769a33068c2fa85c90b42175c1ed8eff05e224ec52e8a5b04162fb2610c8c5169b082c43d45f5834617d408d8471169a30841598f249843075c38687050dc64a0c32887131906308438c817319e633aa5a6c1a303ae1c3438286e30caa046c389836d0532165c15982ad1a32337c5a690369e4b3a446754bcd81d62f32748c56b04651c6638d87190e0a1c4c64183490bd615ac82d829897c328dc1aa89468d5f28e41aa89488beb17d438992b08beb068c1598fb30bea33ac10d856b245a45a411945f588e2068c2e4858d0566346481b800d19e6003c5db836d052638342d0871b0e32175c2fa84370ad22eac09181111a2e1b7c19183310402062c5f084ef0d5e29ac5478a9914ee2a5c214857d1fcd1abe74890db04161cac357894a97c343645f08a83128e2a644bd8a97029615f47244be197da27ec54e8a7912922a344a183b501d62f8268bcec71a2e092c7ff4e9197da41fc54e4e0d85b24472156c56b055935fe2c385891e4935a67068cca83470af42f981a308ed336e03d89489993336c1218cc88347068c9578cea88573a4c6e8827d1e51068e21581a31ad24abc68acd6d1a2a08fc6824d69882210ac7f0847102361b14080870d0e0a075c37192af063a3b8c6bf92ad230a35a47e99037089e003c8458f0b047a3ae20d1c2a7034535a67718e0d0b1249e474892a71dc6162493c8d6917be3ab293cc23d04963c1493c8db283471c3438281a29abb081c0a58d5ca5670a141468e6aa54f114475682451cb538367718e0d050a3a4293cc45117bd068e2cb9047254e068a7f0c42b255e346a665cfe11995495e4248d24a30b36c411e8d9ca267461473682851b393f86142828b19ed35e67a08dfb04fa3b2a6b4c5411dc6092c1228fd31b1d346e68d8f1d1daa08f46bc4d1b9ad2342c11f8d1a9ad3092c6b44eff88d211da669c20b1ab932be78a823d1d9110ae21582bd0be611da64fccd30826336a26cc419082a3f82215c70d0e0a11c475b85250a4e19647b2855701e2048c95782a70dca10ac1908caf084a1c4c1a48c9324ad10ae75b8659255e1c4c3d185570a4e10ac18b84250e260db4959806902ee4322215c70d0e0a3adc32c86e508e23d9415392af0246155c38987a301e20a6c292811b06da44cc78084d924f210ac6898c9f1dfe26ca899ceb70cb20c8c38687050dca1c4c3d1858d0b421c6c38c85d721b20db4198820115e610ac6898eff2265495e03490c88857341466b8d2504fa10aa8f2c28704f6369a8cccdd71d3209f47955133a33226ea807d133086d32be65791d1201d345e68b8d07047e35ca8cccbed13713bde77b8cc7050233da7e7c5571d6d3bfe7718e0d05023a4277bcebd04fa343a75eccc9047e336a748cda1048a363a706cee3047a092c13e8db2993f327c11e8e0c9cc714642a9803f23c933d667a836c885734146928d711abe10ac6764e579d7a091472e4d699cca091476a4d558a3246645e04d19884a11c492b4cfb864a33d6197832299d735546758d0919ea090c67d4ceb99d6092411d8d1899d733ac69c4d559aaa093412082471cc535566aa8e57048a3a426aac24b047a3bda6a6c54b0a8a3b52688c5470a9a154c7e74cf38ad64252675c23f1a21136638d8719247e128c26c8e7699d335346748ceb094e33ca6a6cd4d095a12a46b44d4d9aaa12ac6a64ec589523b12758c047207d0b4600882d09d4f3ab472d824519fd343e693823f1a1d396630c864a9a2739646a28cfd047e344a72ccea71d3a091472c4ea7847a092c77f4e0d993e091476b8fbf1c19381e7538e0709563ac282ac1a720a94ace190834b06d92dfe3958b7ea56319543d152af85560af2565c5810afe2b2a771cee3048a092c7294ee39ce208f47714ccb999609fc6634f4384fa3d0a501ccdd1406342a8c2c27f23094ab62a685411d914aae13d8fa4a01340242538ff4a1c700f425690e2a54f0c6437152038c66480a8e4c03b19d13f4e2c48285012247240604fad8a963f4a74fcd471f5a092c74f5299a53225ea952c971135a0e64521529d8e1a1c1437181d725390b3e167891ea53f1c3438286e6a53b19442f54fb388e23eca3f5c7eb23714a665248399137105961ac8164a3431cac8d0507f93f629b453c8a91152e436c4a1907f17a1436689190d89e63376c1458e9c9bbb3774798827d1d3d136638d871920d205dc26c5291873229128d0c5af2341))))) (q (q (q (ReplayFast.packedGroup 6 0x14e4013832506460d8c1754fd590e601d443d4085882200741e28015078e02147ea5371879e22b29b7c3c70792179c236536d9fe23f042539002a41706749055195a4b6465414f501781fa405a9b5c2d9260d4da61888e7ca6cf065c0ab81cca6cb18bc24e4c618b562fb260ccc1918c14d8e1b18d48a6c315542e7535f8d6a128a9aec71d09be4cd29adc6dd0dae1c729acc463086d459e0c78399017a459a9abc207229916362c6858f0e394d5607585e108c1368e04e8da2a6a70fec6bcc6851af128a63228a289c4b393470582ff1c494d4618583031f4d4d3e18e836ea69b1cb4351534b8cae156a32ec5230cb94d2651c894906a228629a3cea91d8212a4705534582e24cf2757c6270945353638987050d4534466888d4d1d5e150475653438c9a194c29e53418746293a99fc59b0719481e2b68679081d219e4338039240d4cf633c84c4a677024c060533982ee103a160c3730582097295cc6df254140ee36f92f68ddf1cb4371870b0f4500ae81d802b07b5133e24186ef099e47b428449218afe1cac95c48eb841a14322ffc6cb21a217fa46fc8eb00f201ec46f48eb91d601d44904b078d0a2c1a99bc4d524051afe13386bf07214c26984912e89b7166426d8446a66b18ac2515333814a119c221533189b6436a997c4dd037a13ca205c84d08c640e4006800f177e102a996c46308154cae313932989aa128a818c2ff06220c5470f4e279c4e0bf41878f4e9c4f38c417b8e268b730a0c2dc903121a906d60c7839d03694c9e29185330cc54c964b3924b12dd2f4e5e982f720961df485851bd8a0a46f2991c62d05d51fde29285ca897f0aa484a43d9897e103a0ecc5510fed043615183d90f75041e08381d902194ab6956869287670ecc0b48774a18b07d41c647fb8a2212cc3fd8812960b039c8628b04a64319fc1a4834b05ba0dba269c51123da134a98fc755102e142a98ec5210a5a198a944d28921bd44963959124837303f431581b8926309bc0518930a6370d6c1b08a1aa6330c5c1b75317915a22a40144f659eca491298ac591088d4c4e49e8a3306a2283265cccb904014c4629b85290ba54a3601b8221251a02fa987cf6b1efe12a4715530d8a6e14a42e5530b8a6a149c2e55103a2060ac28f2c21d23c94c268349020a60f19ec1a35305a3b60722981c39d14894c061db83b9062e0b8a7fad05717653f167258fc509523fd297fc5890b7128a63928a28892b04a4255861909294bf62ab92a0911f48bc0cd90f3111e073297dc67909811bbe37786ed090612dc2688801900e20022f8c3bb0be21c72976c20f019e073a8b3c20722cd06960d292eca597010496544eba5ca4b7427552f9a0a20fb2513c149144d4bde2aa85caa5eb4b9429e843d09d54bce0d386c107194bc664c84a918c5438633c90e0a5df15641ed52dd8792155496e52ed834200a2975cc55094e323426a8ca0a54f4a9c29e52e983fa1322973c6b509d9462e0d3918aa5cb1ae435e853ca2a3153c8a8503d801e40f2971c50109f62b32970c2a318894b7e1598c448007140427e8002a5bb164429e52db80724b1c84383d2a5b3182c38e52d78a0213f404c858b08754b5629585cea5a7480c60752d18e6219e434d52cfa0a21b1c63650cd8032057221ac2892199000e3e690510fb21ef421a800307a54b1e28084fd258d454625383d522a24b3627e84ff0c32123a965c0a10051213e27e84ff094e18644279151091d4b2682883ee8867140427e858708651b1e28084ff0d8d4b1e049843487a300f425483d122a247c627e84ff02521242822c05307dd12e686791f10971406607590449e6f193432985ea9e670ee433d871c8b77082403a85ba816702ac0594ec380d63b0a690c6790d39089e00882269a03004c01080d68473406411c4cbb9e663cdc20b8d208c87340465d86429d8715c42054d019a1233fc2098d008c5718bc315871c929f129c761490b929e01d448552c58c4a188c38e52c3840a0e9405b81b4a58341d435f859d071d4afe0ab81592255454e0759152a57b1bec34952bb8cee19d429e520f8b82483a2e1c7310b8619d4326869ca573457484052178412485a95bc6b50d621c2c3d1865319ce0fec06e52b5887e11b2959c72d0dc14abe2108c728d1b1c9c92c8815102e214441a868d255b1bec30252a78042111a94ec64d0f4532961dc836d10a62d9c5c24ba585922e9411f8ca4a50719e426350bf880e42fc93cc56d0e391e560758794a4e349c4530522d8aae40e28f2c21b056146ae8d5834a8f2b177c30187950541390e3938e42a08b17848dc904505414776313849c91af235c7e851a78a4214ac2e6518d83ee0732899c1ef03ee033c60191bb02b203b2894c04b2075436e2cc8440a193163c2e650918d22215440c8c4a8e931c9c3a44c6582ee2eac8348c4518c941fe1b79092a0b70a7c8dc90458fda1e62193c32719511d7e149875e8f7310a42ee87230b561aac2fe88410f721fb426981df08bd3f6e80384171fb53ff62d28c0309f13f863958725153d3f4e2568e629f9f15fc30045658aa215923e4c0350f910ab62cb82ac9f6718247e74d4d8aa63532758c1c71d613d0e39491a692871c9c4a14f298bc24632347c6b50d1d324e3428c92988b15c46224c018b2a3002246c3c309193c961da91dc9dff4a0c8644efb8be6) (ReplayFast.packedGroup 6 0x81c013801d0046005428588110fca149a2b3c8c50a1a220c103810502da225423988c9115a177c8d0450d918a04140b688950a1a22c423988c9115a177c2b388890b5e15aa2b3c08511aa0414067816d0a1a22c407983c7079211b40d1856711461a3c45e88c508e623243958509102220143898027002a0f2c45a8a3b117213240fa81611805159e1078027004614d400a91d104e6033c0b0913a8a1b0f2404288d50d1e22f4082820f095e10440b68895004614d422c86ed11461adc8e8819b0ace22b423b82730a1a2f440678e1b116a1fa43fe889e8ddb05b444a83c9010a235434788bd004e007401180151b264c5a2b3c0230a6a47440cd92ed04e514362579371116912be0828027003a008c00a88a508e24c5c46284fb010a23540b68895076a0f2c45880eb095e22f45e288d11106062c103850b10221d142b388b902d621ea257c8b1118a021446a816d112a10a45e88d930fce1f944518807102212bc44191d104a6416a257c82b0dda4452082c16d0586009c00e8023002a4c5c04288d510e60414644850d11624dbc23781f703de07f445288d1095e22d2468c3c907964b9a257c08511aa2314106850b102a1ff41e7889f10261f841e383cb117a13cc0e488d102861c2c25784c9090622e2468c08511aa1cbc3718e1b0b42222405d873a913f0f241e586370daa12cc2768143167d143643988c5041a05b444a8dd50a1a227c45e450d810a235410683c90796462c5e286b5110622d405c925b1146021446a87510eaa428440b8f9f0a1a226c46886551c353756439820d02da22541e483cb111202ec8d791950e9e09543f288a317a24dda644c1050c263752082c8730046005406a83c9010a235434788bd015e05b444a88c5041a227c458810508de2292082c16d112a0394462820d0a16205c3aa80790209227e5c68bd08a730834084452797a24c5a042c8c50e4a0214439820d0a22205c3aa816d112a03947ea810a810b0214013801d0046005429388c90b564c5a293c085115a16c415c8888810b22b444f88c90a4e220c0b688950a72482c45e8c8910221f945e888b108de021229cc6c50a72132c2784c899b4a2312610c0e5183f083491285108a73231444f88c90e4a149c441853907920f2c45e918b114622d46108511229a204c1cd83971052222444d86cb0c6e18f44688c1f038e4dca60fc16d004614d413b8b4d8c260a620f2c39b03c9227e4628b4d118a05b444a87e38bbe2fb22b3c3c70796221444f816910f514e61e483cb0d5a4de2297c2070e4a458c8f685108a4f1b1429386132615149e29785390a4e11cc4644539918a081c39288ad02da22541e483cb1162144440888130fca42844148bd1237222f48c588a3036a113c9bf452f918a081c39288ad03561b1401183c5002a0f241e5887301aa21a428884f51026462c85087e31145149e46282070e4a22b40d586c502da22541e283c707920f2c2ef910d0b56433c4398c1f102611c441488a526fe228c8c584f51fba104c7e5416d8a4e220c9ba88b102da2314103852f111222b429c8475119217748d04539a6ea05b415b84768a5f0acc0b6452782da0acc0b682b702da22246f888d511924dd445885270a6a173410783c90796159c8c5819b117a22b46f785ad0a5e0f2421487b919123afc12482a30a72046c21545679112235446487230bba228c1cd8b1b107220a42b34df182da0f2434788bd11124dd445882b711923a2471388ad054616bc2148ebf1e76046c13e8df09d13149c29a85ce9c4f0f2434788bd024222b42d784291e1a3afc11e8d629bdf232444485270a6a23542e685ad0242346a6eac3c5079221a445647dfa062389a22fc45f039119be39380e70bba15f487d45bb866e08da2b3c5ad24dd14e61dd82a915c2080222fc19b05d5116e393857d0b7505b60b685e926f905b6462887326ea22c445685390a4e0f141e383c9079608343ef88bd2316228c22f816d11aa1c943568511102620a42b3845b0cde234445a865b0c7a1b2c2258fb48fc702e40da466fa6fa117c9ba88b10ace116c37d8873115a08340b688d50e4a14444098829102a200c1e583c90fbe22f48c588a30cde227c8c488b90cf23a22337c67b0fc5159e4399375116222b4106816d11aa1c942888813105220441e583c90fbe22f48c588a326fa140493986670ace234433788b90ce6227c3f1c7310fc616c49c147e38d5a1b3c36583970c6e37bc44d466f8cce3a222b3c3c7079619bc336889f110a22e20b6c3cb07921f7c45e918b11460ec42818873041a4dd445888ad26fa039c28083bb0e5e2f1435a88830e3a063c0b688d10e52459c9c1416d9e6619e444f88b902da159a22fc873041a4dd445880e70fc61bc422f8b8d8fca204428547e390e64dd4458820d0fc64e0428847e390e622b49be80bb27051f7e9c28873041a4dd445888ad26fa039c26584291baa16843ef8455017622242e384f08fbf1f7c3f187e5102e2e3422f4dd5a6ea22c4456842926fa21cc01183c5002a0f2415a888901ae02ec60c8df1051237529c2c8ad26fa008c00a9385056a035a9c2c3c50792184c4345383856a22229c0c8170eaa496a042c08511494dfe1ce926ea6fb4dd423e537b81720fa29bac5f326e94de645186ab26ef462c45e5375878e0f2407e846c839b07d40f681cca6e7)) (q (ReplayFast.packedGroup 6 0x22ba12ac2151d12095210ac375023608541ba839102423bdc4454391802a14ec29885290a6e00940c58375041e08547b3839109de4a9c00990371832086c10e88d9110d0e460e881cf1efa21a48a486e8842b0dd415c8215118e062c067821d0532168444985df17da23021bcc4ef25d90dd6437802504aa062c449829b043a0dd444e82250576171c14c88c1015e224c072820d02120e443a786f1216621621bac21f04362c1c45b84ff0916224c43780e507520ed400d801310ee01fc104807502d61dbc10f821d06f20dd468e448b90ee0d3410f821b06aa0d8444e856711990ea610f821d004a4474450425591260a6c161418b84aa2304012818b0b42171c1d4418b84aa08740c582988753224c43f88c7040e1f8a12ac8870752087c10e8025223a224c12a88a08753224c010821d00260ea443f88c1040e122c46385df17da168460982988917087479d80248753221c10f821d004a4474450887f07320874735821b1db9009601283a904f208749888ddd023634021d4c8d3004a09e410f821d074a3e5c29a887e842b230410588768363046c14c4025910e00940d88bbd0a5214dc10e88d311821c941c88299042a224c14d8613058506c60d8802510fe228446088d30e4a1ab410e839105321684469930d057230c44374391912602bc0678c2110dd085615c85ca836300940d8818f114106c601281ab177a234c44381b110c2230410a90a11026485210ac21d1142230435687250e0e122c36741b19032234c90a88c0804b0094469418b8042004c6094025843e08741c4819b004a21fa074c03925250096449821d09ee331444e822507220dc410d83a3110e00940748299031606c410a8d8e83630e8c10f821b043a13446d48da71b5e06c42c5809920960ea43be8d810a322edc6d644d1910e085629485371152172c05c82b910dd06c610d821d1b4e43546d740e9910e0a5c1c88371043e14a410d821d1cca3bb4772818b1e1a162c04c90d50752412c70c877d229614647834025910e0e8c662821d113a16843648299004a03a469982b9118e16ac454402587220dc429d821f004a086c10e8e531db63b9c2a68a2d1dbe00fc10a84a31dc103a6443821d0b420a641c8821b01d2399c5168e5b0316397422588a88317005429d85290a6e14c495340e9802a1624443821d0b420a64057839106e214ec10f85290a6e086c298854d01d23bbc5168ee90a321df482590d5254e3baa074c391117613f410f821d0712062c1c586a706e2224c5eb84d1101a1dcc0d883a901d20ecc43b4bd78c422f5c10a44f791263bf411284f69dfb331444e44f784363bf41c8821f043a0e240cd84f6998b087c10d821d07160e243858cc4891716842454fab82d61c941b0919c9e5f409481590ca9127224c4604a3b856a11f2449c89314760acc44388931476048415982b7118e14a429b88a90b9e16bc7974a3b912628ec10f801b0436004c03f8ceb069a21bc4578877041a01d486e87530ece061c0b4816b113a2c1c45b4f918afa181277bc21b043a3e4477b82811dc53e7e0c792649f1b3be47c6823f1d253bce779823f1f053e5e44388d3073622827c8c21b1d7b461475e8cc69eeb07f41584f2f8436346a51dc0fd0be64792400c80114753b7676e823f1e5d3d9e29485370eb53cee2e382990572473a79cc1491d7f01d40c24e89843604846894391834e0e4272fc11d206e4c3a720cb3f0a3a19ec1b247af84062f243d78819219538f60a192509c4f0a8c15e4e1b838e02848c34df18e261c1434d4def8cee15ca6f6c1ef2319375602082989b770e7450e4d3d840e08144814391843e087436083909a6708144374c8b840e02e46454d1589da139c35a84f89997332c69e84171f2d332e20a84131a8932be7468f8504fe3c9a644c72b243d2f46395926696a7105c7b34b3f8e621a6a591cd33082634e2501c41508323dd2452c67311492356396928491a3332c50148c98e1a1b92462c4191e7122f633d834891731adc70d48b59f223732458c70b0dc922b65a98faa914b120c4c548a38e56227e10691c29137052494748958a8a10bc2b1911e91130b6418f48838bc2409a43dc39d224d21ce90688129057449442042d78c420b5a403c47708fe03cc23647e9832244823f3c0b9164507ee0fd871c8f170a2c74c46ed8c260b122b3c67b06890b5e096837305ae1e2c86a453583360e22293c70b1c35125e27f84fd092d143600587dd087512be109854d0b0e494c11043cb8c26172a1e4c311061e39320b6cfe902da3edc2278de2878f3f8c2548e3c82db112c0b643c5889a37e20b6c4511bd9058e16c834506861c2c86241059a2a32bc12582451cbd036e06d8e8d04963e0a06dc247049a3b22042cd4f1abe112c6b740279c823f1c72684a91fed008e38586e2803b02ec0834015804e00740118015262e23142868883040e12bc082808511aa05b444a8027078a00541e383c90a1620443f280db117a2f4445880f308da068c44d88b509e6058c1e7909c81b72314257850d1106081c28588132142036c2088105010a23541e383c90796462c46888a3116a07dc7cf889b034611b415c847681b7143444184af02da22540118535078a00541e483cb04e6222429388bd2316228c45a88ad01b609541e780bd1b75149e0b688950ace22c4462850d1106) (ReplayFast.packedGroup 6 0x1f5c33e4f33938a12b47e64e25828200a2709d1bd0d0214f23efce250fbe384c7664f0d8a6609d2783c3fb0ae528a61058a2886b328dc1ac8a989dfb11bc8974ef78416238271fc3bb114a42ea24cc8c1093137d625484ad1be938ee3158d8d8d1639da6c3cd831b1a129c6c34d8b9c7638fa6c2cd831b16112c6c2495d8b622572777c4ad1f813bb6341867f0a793bae2f880149dd316641934ee78ab614f2733c7db0a39376e34b8699064d356e6828ec908323aa269fc5930a79349e00f8178999f376c6678dd286b30d644a34d238b1a17340d18e66997725f41cc8a4a9923118c85a4c25992230946a984131ab5231665d8d27118a348a693c413082a349a180c7311a660c02665cccb1a7e3e3a6f1cdf920ce378a772c8f507362422771c58d1262174a770cedb0e16235276fc0a9086d3b762db816c8b7715bc2dd4e679cce173268acd1509e508e611182c904021d7411c4edb8caa3ad639686e29d431c2c380869c9b4f369c4b84e89838a06fc1004e6b8d421fd42784cf599ea0dba604c049181134fe7cd84191a7d333e20c8cce85c30b8429e4e6791421222727c46d08f938de02480d69b4f0e945304da3861a3a826bdc0a101ad32e6551851d0aaa228208bc1330051043e08b810f040120868748820996707dc0fe8140995302b40144ca3826e05e2647c037267531be1c0829898230c547d34bcd93f229dc5e68a368893166422444e389c607ea2dcc5890b7130161c382769657024c5954bf785122ef61438dfa970302a422346eb8dd641c23f5c7eb24292de657c920296d70e441584b5f85462ef228bc06700c6080203ec05d00fa016c28b4b518a9e44fa555c01f02c1271671b8e4e8d2315f41b0869093872aac4e189c10b56271255ac3151fa52aae5558aa70b622ad2274c445088616642744b4b8842131a02ac05517012d0e02a91f8964f01546bd48a580aa229258ac0551b4d2c4602a8da28b1b01542c64afd80aa4d72571c055266924c602a935a90cb015465c482780aa24c240cc055264517c602a85f08f8701547fa479d80aa2d7a04ec055013918ae02a862a8edf0154962476180aa42fa11cc05504711d0e02a91648e3b015479946eb80aa2de2350c0550d4118b602a862c8d3f015491b468b80aa48fa31ac0551031186e02a91b68aef015488d42af80aa0aba28bc0552145141e02a88648a0b015487f450380aa1baa244c0550edd0f7602a9056864f015438e420180aa0802180c8a10d3d07ce02a81bb20bd015602a841115fa0f342838505162a2c4463784891951015658a8e67084231bc6548055191e07cc1808c05064d0c061808cb283e7328c5b581f30a2e2d0a180cafd094e151421787c70f861d84413857680ab399c58a8ca9084231bc5718afd00de18d4282850309022d2c5a88b2719662dac608803d095a10bc180861b0f7a1f1c3e190e30f3a1d84413868b00aa2fdc3a18fb902d2080c56d83dd030d15de57e84ad007a18d4651850320da15dc72c430195fa2d2c5938cb30602304262bc22520312bf662b8b150a0e108c57e4e678a0e11e40908b1497530a1c9464b2ba16200dc94d4b15962a2cac5d44c4185460a62595c24b19510c062a78300944b14b43304635944a0bb46518ba9165607cc5b58c110c6a2d0a595c30f188128be00f8274944b0bb462082f905ee328c5b581f3144a2caa180c301145d397613f92fe97af0dcc5eb4e53801a433270cc5dd0e56180a1afca6f127a0d7c5064ddd8a6614942e74daf8aae173a5a2c00d168936b61488c089b53128c31386b10dc906e62f98507077606e264ec6450d992d9e12482471939181e5b3860695eb1c948cf498b95ea2462339c6731315369e30892d89b03003c87b4d7b808247e2699c6570c9e14f268ecc451755343e099831b02c10b0630d85490d921624325884520961e741604d0195f20baa33ec67d02e2130a05bc0b7244d1b8627786e0998b1c8c2d59274986342849614b8180d22e02610c1a70d823d12609c1a70d82498c250838c977b02ac2ce8272975f03ec01447d181a2032c2ea4295813e0a5233ec4c1175619f417343f18fa20fc25c2c6b50dc5248610391a091b31c4c382869c914b15a493c48019002229200ac0152685234e00a920e89d7005427548cd802a4b2a463c01525e9230600a92e4834b00540d248bb802a4c1245bc01523b522be00a91329153005495b45c3802a170a450c0152575227600a92be911700548c7487f802a3cda43bc01523c117ae00a85ea81db0054076486f802a492242cc01521dd206600a91fc901b00548214773802a4462375c0150dd51dbe00a90c683a700540e940dd802a03723aec0152051175600a85d480530054014453d802a14f2383c21f04360d8c2b346f19dc6343c67b46cf960e0db2303c2c9175e090c5c2456d8cf22a8a29dcdab047e373a0fdc1f903f50cae103832a8a6f082c4904531889a4b6a27bc20b0a1513461b1936a87b315b41ec41d9806e0762252c2930eb9122e33a929c8817107c20543a982664c021c8c0150536224c895405589fa01521bac20b09490cae3928d7a84ab080c75a42158406181a0c5c729206506261b081888107065c8dd402586be0caa00dc255004a11cc10a801b0436004c23780831a2500960c58025004214dc222868f117622a41d488931b26))) (q (q (ReplayFast.packedGroup 6 0x67c1704fbd80363ef239fc73f1279445688a8a9aa257251c1ad8a16a24f0d6c4a651259e861c9455050c3868e320c3ae5043a086086c1a1445388a6430c28851218f7a0f5288ec96706ba25fa88dc017212944664a383611531445650b83a312f5443687c84ec9117320c4454a1593ce281c50a8d93141d3dee2258f7a85c3006c170838ea1ff04ec10045a78b4e471c85650fb803603b287bcd3108a234ea877c97b142e0e545244b7d96fa38bc74c82fd1e9943a67d18e990496350286acd9d089e3ae2866c6e9170a13ca862d19314350b8613382e1071936ee6dd8a06a163492c9a050a38baa1312814cfff1d8e3f361258d6a9f7b1dcc8144b2b889e2caa6b1c20b127933566b18cd5089633726b1c451089a358a799c0a704ed27167e68f331f7a271281cc68b15c54066392913d1b4921ce39288730a213fde7fe910e9d4b19e49a64d619ac226f2709c2c71791351623a901c9a43384c1934c49983a26625c6cea5137d0cae1ce832a93b71cbc373499591423fd43698326924f21a4054c0a90885220e28b909489ef189c1914475819203340144473924e276a1f3c4d709e10ae66228cea856f1adc833427184e20ae400d82b709ee11cc23a86130236185448f8995135a26c44d789b91106082c5c687290e4a0f9c4de89bf136a170c6908ff713324bbc80c835b084e32aa441c20b110631244da88111a8a3fde11182251926269a2e1c5c31dc113de15b84f706da11cc23a81211fee0ae415b8271137a247c4ca89b1135a26e44da87290416220a7fbcbab1fa731140824fa986660c8a794c15702b200a227bc2b904e213dc4dc4d2f80be37ba27bc475057209c44d6891f1e5a26cc697914309ed2e365c68f289a8b42cc8a94d2f869a2e4c0c289a7029e0d8c4cc49639a5e258c74e82471a89258e124824d19f9249e493814b12c53e960a789b29ec33a347c188d9849634d246ac9bd06c2247a2e1c5c30cee23522f1c5e30bca34cc46c4f41844608cc282c2c90a0912be1e084ae9e5b01ec48f4d1d9a3a2c1a215c42b12753a6e77882451a61350e74d8d4304963ea2791cd9f050239ba6dfc28704f636fa783c1f5015a1d72747d05b12cd0e661cc89669d0b0c8c738c4a1004d375e34b8dd69a5f34bc742824b1ec139866e28e8504fa3c8a6eccf2d1bb209f474d4dbda33239846de827b1b39398614082871cd9396e2aa8d4688bf117c1914a3d86aa28f269bcd371f12092c7474e57a16636426ebc58d1a6537061ee815c9b2308948a94d478ede196a138c61304e1340e98d8d0306ba252a681cd03143534a634085729a4f1a047834d1f9de23a1c11f8f6e9a17090c1248e5a9a070d84496453b8a76365267bc3b70401306e00d80150dc51d8668587611a512fde5fb8cf7050633f25fbc27f0512347a5fac75d06d92ef672b8d0296cf36745fb8dd691a31484296865a8ec309ec6a346bba5563d022fac36112fd10ae1b08a5e870f166c19342cd9f4a2ef4765427182361c6408d8b67059a19ec1dc873104f20adc09081110c1a048c38e859b04e209cc35086bb070e005c100842b218a425419a85210cc644d2215c67b06c61a8a166c11b05990f7e7308c1a859b0b341ef812106ca23443b0842a87bf0b340908123056e2d9c398836521610b3623a847307be0b3415b812111a217d4119823116de14ac00b844514ae30641258d911b811d8612682471b8236841428e70859b048415b8475059a2dbc86242cd84f211d45b3873107be11cc2db82b70242048c1668761063a19547fe886914ad1d86398869b0cee08cc86243df8e322d9c23a8473056e048408881230e6209e43b08fd31fee4bbc1db869b25a21c2c1ef8323070208046518d27001a09cc291903887bf3fdc1ef83170a462fd27e9d0a31d8643123b0c6a30a3a439c38b867925de1d848514e95a16a300a730c44f1d292e462798b8509f12d9e09186150c1a048415b811b08ea11cc730871916ce09e47e985b706de0b645c8836f22524bbc1914b9182da433452b90a31d86101c5c8925ca19b2c1c7618baa9fa70ee413888270b363f4a5b3c5b70d4a39ec5b390c79d92093468250bf9ade40141258eca9cc342fc1b68e6096df08cc5b782309cc3046c429842b8856431c1428e60a18f365413f8db68d4b1a947c250bf86da42fa862cd131a360a241469185198d42fe15b81210c2a048c858c279059b33ac303909d059a0e1c7cb4ff784e209bc2918ff6a13b33ac303909ca147190c612828b193d42762828232a0db29141cd8a7080db01b445b50678e5e1b8a82fc76f0c5a0c8a82dc39f07422602318c6310641415e33c8178a0873bb41a35033809648b2818c4bb064d40a62cf853ca04f029c13a4add8e4e1a4a390c7290e422b72812c0a108d93fde00790389fd31c2c7f44f779ee234ec20a8f769feb228434d4fe98b3e3bb262cc6c118b13f8e2b9853c9fbb155432e85cc9fab1dbc90c4d27802e349a7e9c339064d3f2e02a840e9f8f424c5754fb98c5639da7cdc05508193e5e28b82309f1f043c04e81a88397083c0e54f6789d221a2272c4e5093937ae77683269bbf0d8c699869c993f377c64f84191bd538fe1dd83270d0a38fa7a2c67b06c6235279dc72d0e3918fe106863e9bcf141411b4ddf9bbe379c20b8cd09e6f0cdc19347d784220db419a82008cfb) (ReplayFast.packedGroup 6 0x108c6c08a651b62385423791e5018e22b4508830f1c8d38565329327024244145d9808708423604161847d1422405c23284471bb641bc7258a890b562a126d8c121010e10842118d811b6228fc23791e502d928fe6c08041226603523e4c121010e441430b8bb32206127c5c18423268e3f1434c82790822360470a8e471cd611bc30682b523ca1dbc331852123021f247ff9347147e4612735c121010e44145d9932706ca19ec2108d8100360b0c23e901708ca111c6ed906f189e233472381d1169d38568818617093e04848828b83010e2ecc21193470d320d9433d84211b0213e48998db108de183415a8e6b23ca496c5cc816d141a444411f8ea91c2a12a47874db1858611f480b846509b6376a3e4c30f1f41127e1b2867b024244145d98df11c82127c0908a11058644145d983650fbe0cbc2508121220a381c1488db11a323b2c7608e0b1d9a1f246ce449f82420b0c13c80870842108c2089105004e39c4627807f008211f480b849f0fbe3d4230bd10304f2048430b91071dd22d0c1768121010e108c2088f51a022461230bc121010e108c881934b06c60bb413c8421082244146c0801b0c2e0c645c192a7058649dc237860d1bde47946ed8d33118248b42788f5114ca031c7318ea89ea33f147a88f0ba68e3ffc51fc23f1e06112c785461786c60bb48818121010e108c1a683231d0a185c19184a10242021c8d78df108464d2c1b191051b02006c2378615167e1ae4905905f103219dc609826708863ef230bc4a11be21a240438411220a01bc1618e0705220a8c12f82eb0c2e28fc34a8db121c63aa67818ea9047e3f0a953c64f10b2376c703859b054637bc6994e079c0e0a62881c1210036184c1619103238717042e48994a207048430982c30526021c2108423220a440c1b28bb3254e03f480b8465249e0ac4950832f0a4a1f7c8e152ab824211f2881c1210c260b0c149808708420d8c95380fd202e11945ea9102872304848828043063a3fec1c88df105614a9e09091ab8c2611f248dc85912352aa62998aa89eb3297c2be8a5c8dff25dc37f8a8896cf417c22f478b94920e5c54d42cd859a1e2c5b34e4b9d96392c17e8f589e330db40208aef05222fd48d54f178aaa216432d85c12525381e0208aef16d5217642e8e069b6334646d8823f200e3fcc8028df90f9239226d8cf191e1e3c5c70a87c91b614a7657782c3058a44146c0801b00820a443ae839126422164158426385860b141b6801b1ff6416c8f082631dd93f8e42c82b104c63bb47f1529b8b92234c42c8572a3c344146c0801b00863fec18b875d23570e448d546b9a20a360427c84f108de1ae42db91e08d7305548c586b905d52d0e02181c3037a2d0a67bc67903461cb445483268f170a343c5491b99ee12220a8c151029e246a7ddcfbb1419470e8e18a109f7729c41d189729ea3346494d8f359ea23eec7db82d71e694a6e6aa93469b07360c110524d85ba4932949c6d90da637aa147c0bd051d39760fa8e5ca51f164457952858082360406b5279a45a09da28cc30f0a3143fe38b87090d353fa63898fe89e6714cc7994d77807a35da09bc13721fd32ee65d89baa073463c2e84d279a4e2b8c46083269dd301040dd81c1168505861ee81609c671c5c38486a29b1719ec34d4d859b0a362c22784511c6517362aa858d0da6173267bc22b1bdd33967748a0c957b16542204a3f947e2af44a88ce515752ed65da85332651138e27190388f4315fc94544f587721d743d08201032e13d2565c13b026e33dc1724aa795962a9a93ac595088d197681d86df0cb949ce1ad891e926f0d6c1a78936a4df1cb434e525ba302148429685050daa198a774c35b127916562ca8ee8893f135424f5253841e44ea928c4ad143d493e99392f6855f17c457082aea4973cec1b252498daa46ba91fc71d1bcd26562458859132948de1d28a1ca1c7438c766522d8b36165c6ed52258e3a0d9290cc3b90cf616325eac52117a9483e2e8872d231e1a6a906c975237225926c1c03f1b05482e9a58ff497f716042bf8a9c977f118c5df8bfa8dcb1cb43724deb877237aa8fec8b71951415616c9054a3f34bcc05951ed8e5a3fd28f2d08b088a110c35e8ddaa3c3111422185331a0137de6fb81af1c8d476e2e08eed239f068c49851c39cee009a58fc381163e0baa8decc75153946ee4d38355123d360e01b803b1b0546de0cd8f32a35f1c2c380869aa33f02cc9798bc282e3131c26081712655467651a835512814666250831e9a5f006c03f8d2f0a79465600d92dd202e11f27c9cf931aaa3a624cac72d132907c60f881c89baf1a646eb4aa98a4a1732553caa90afa2a9a8c9c70b0e1a15ca8c7c5550db216342e7518d8a424b523fbc5330fed44160089104a31329bc2be8a6ca30b3b1c6aa8fc0878b3f9c1e28fc2a2cf05b44d7505b9b02010c03f888b2632313a72ec1ed039101f600b807c85830bec1604c9d87463272614c20b1851288e358935e9177006c45d49a39446268a5c6d05b17191c862a68e5c87b31c9c390406980d20f628b2c4d50a46111c00f85250945458e00d853c8a0b088c282450d878214328afc7230bfd450e393924ea27f048408243758e520dd289ec72722bd320e9a98baa98cb1a146324877843e21da437cc8310dd44ce0e281bf164d0b861b08906833f)) (q (ReplayFast.packedGroup 6 0xbec9b44e459eb60bdc7664e399f4e3d3417f8e989c3f1c2c38987171a412e062c88b8095972b2c1734df59c96408480b4b7996f24a8a6f4ce710fbd13de90184f7094502ae055838304ed369e11182c9038a06fc28b8b11838a06fc58845b59f1616d2629c247049a3b3a46bc8d71f7e39142538e3889b3314c26c8fb5082e3f42517c59b070628bc40c451b8b0e146a6c3c8c109d92f8e6c38df517c637a26c1d29112e5258600b884a8c3723bc05c8960816f083405b430d8576183415842f5887a3bb2179c2f3061a0bd470f42f39c620bcc7a744098c363c5c2044b53a5461b04901464b8b62192a3c6c0dd0dc5028e02a8201014600a2204c61b1b05101e20384090a561e32591cda71359280e5a98a031645426e2338200a10b3a848334d31a5e613c25fbc81104a645d23b0cbf70ec105d60ba8d308c6318c458050258b12146a7b7c4511aa1026e04d90249a6303ec8ea42bd857a282a1c3d287070e1ec2666d0f719992d4e7b78b531a613e2e84d83d29edb00a407b843f0159029605282009b9b3db46e684511f15416e91a8af921b53e5687a8af90151355e6ab8f94a0271ca46064e1d85f60c4c70e4fe5a0da26ba7bdcf8b1ef63db27f1c70b0ae53ede1d08a709f57005c26d4fa9856a31127b0cb3320253d4606880cb1115035604e80d49e57159c49b451b8a9a146c1104f1992820d8454342e185c22382787cf0f01a93c5e133853c96030c8458083248a07055c2814f0f814209a42cf4c4f9756313a4c5c98b129936c600c8db09e1716ac6124f038dbe174277ec4d7064d3ba628288828eff071c06c411f8efe047a773c5dd18c13ace11482ba84db09b41584ea9939e271c625915b227939ae7468d551ed539a66ea87189c9717cc6f94e4188963f9270ac27101b12ece7b08927a18e09245d946bb924e1aec144827f1e55249e4938eca95ef401457b8d6e9c0f341420b8eb29be703f41584d83a36214f2664cd83199209341208db29bab0a8c15d4dcf9dfa1092343c327114a1a1a51fca3f084936c600b81a90a2d255e37285d092ab25542d689569b07373c66682451b55317662e8a6c9a5f0a047344d27826e0baa633c2c518ce0aea68ccaf9246a13ca337c075041219ba633c1110561313e63384c69827046c38c4bb3848e35b253fc5551bba198251fc471081d281613582ba936b0a9c842482b9056180249bc937125a0d5450249279cda0a0c74c491ba042319c94148c78b3a0ac2260d06920421304261856f18cd21ae1dd82ba8f9304ec1c7477fa6a23a641838ecc8d7304dc1744695a4e6266233acaf920e9192630982cc8c2f044c94244739e8e15f41c843a3a4d629c21c8c97f149a0e7455042bd94c20e8c4b842bb857609c415e4263974a04846c080870846108413182c5057611bc30686130c2a427c1c8836d1756185c1b78319269e18dc1b6834d0a4e0b342228443135e148c2cc859510d61a546a383370dce13bc68c90d908e64a6432489b48c2f048413182c50c26021c211839106de0db46c0909f0c2a11bc15d85271b0216dc22291e11f5216521c8c121010e098c162842308de184c6c0909f07224794293c2cd22cd0e46090808704c60b147208613235e3b6c59f86750846006c30a920b0c1a1c749688d81213e11bc15d91051cee149c191886b220e0e448788b4310d20b344d74527a20a021c18b8e7110321ae45328c1304d6249c1c7449f8c262f548ca82c2878f3c5c3288b0a84c7127c090808706da0dbc2118263269e0c641e38a650a4e11bc30986170efe010451f807f2396313a3bfc16d0b6e0a6230bc121010e10845d588c68a4f048404384211756231c92686590c2d0f1e09080870842127c1b68bab220a098c5c1934f06de0bb413c84231b024d1c71a85270d8a493432c86170bee11bc3098d111f8a08843bf882f0b6616142c38445078e3eda30bc121010e108400d82c308fa4a7478b80fd0c2e0a62293c121010e108c24f842106da2eac131934f220a2e0c9a3836f05da09e42088d8111a21f24237860d0c26185415a8fc51a8e46042918527088a05b451f8f0a8f930484043934f08420db45d591051706108c9a3836f06320bb413c84111b02006c161847d16163c6422c901708ca34447038fc51b060a8c3be90510a4e1a543e484a908a237ca3e4cfb100b23c0a293cd551d51098e24f8121010e10841b68bab0f92246c7fd905b04c6149c463491b8242021c211849f06de10841b68bab0f92006c67d832306660b74463891b0c1a184c28385731dcd246e00d82c308fa4a6c07e855b1fc5231e03789411506082c5438a7f1f562a223e4c49f0242021c210836d17560dbc21191051d0a3fec82d91070cfe2d0c73b936c84c70dbc1b68121010e108c161826323c20a4c2ad461785463f8a24fc121010e127c33c842117560d9400d8d811b92010c26381f50982185c0908087093e19e42108bab06ca4ac400d8d811b92010402184c703da07d426091050d32195c32781c919ce13e43e4860d056a49dc69347c98c9e195c09080870842441400d82c308fa4a9c5ea88c68c2f4b448d782c324424a8c191449f8242021c2108d810036440c24f848b0c2e0d9433d87a30ca61f24161860d0d42141c93c8dd51a5d1f2633d891a8c2f19548d78eda893f1f248818617093e04848828bb3010e) (q (ReplayFast.packedGroup 6 0x11ce4ca832105b22b7c27c84729c532edc8839141052639f2185c5f308f90c261848303061638c211ac01b046a1092179c2f31c51067e173819f05c9382e39385fc86273e1c7af83131c552b7e4ca85c90b82006c776829322d2234c161885904563dd41a442e3826e0b8a1e4cadf079239e47054efd88be0d92769d17f02e93aae85d912f05613a66008804b24f5265623f8175132a4bf420f847d202e0b0a748c199015930461dc83330b1926564ca82c295bf38bc6088e98932b0eec2e08293003605d42ab8995176e2b7a727ce4f08fd2ffe810901717fd3a16723900309563fc25bcc01b083e2de423e4e819fb635c2727c41f1c9d39568c9853c9bd327fc8dc8a7c8f871f0c0e448cd80362ccc4664dbb82b2175438f4d978dee2fb21fdc62b07f520fe902883e85af0b5c74c4d798fc628626b3cd551b2d34b672891849a531fdc5ea855525ba49142364cfb97aa375c5854cf981960344014449b8da61b64328849a8a07088c1648502942b28545064a479422291c1ca8976995307dc0f781c8990711ac212438586620ccc1c281fb0401290e5308a43073a25c25d7cbaf21624c925ffcc4504623a44031846c975f36ec9924b79919211b222fc08308bd2b7e1b7836d19f639f21ecc3d90e4a1cac56f48c981ee2eba382c70511912d9e09b881891631c0c45844d99f260b5c6aa8f3482eb2d9c0ba84d90d32098c927801b0b821b7c36980150a0a345a5b3c4d902ea195434b869925ee2d6e5d2858c965b403c58b44d989b20dba579c6df1615218e282810489b305d458585550036170426c81a325260db2317c4011a51136600d82930da6194436c8e7d09371414469445d95e6426a0bac17508ba0d92245ce811caa091467c445d90c6122c131910108ba0ee40ba862f05260a5c13c82c3093604040888123165a06ac1b7867b235e1e8c91a85a517aa1fdc7cd86b909b12cb61dc801b0526168427c84f30b92170436b86dd15f23bb419390ef2272175c2b5448b88ba05d431782c3165a083c14b811114162d6c92981c91bca3ff43ef82e903ea0cbc245932096b70ee438f83311c712cb6149817508ba18bc131849b0772006c23b84f9141617242e086d70dba296477683271bd217bc8578aaba12a041244ec3b905520cd438f48638566117423f471f838606f4100445d88ba0acc0ba862f05260ee41a6847d1cfa03f42f98d69065e0cdc19a893109f2169429a820103860dbc3ef869b14221c7c8fd878b11e224b4509807517fd11761dc81750c5e098c149845d0cf60b0c24d8471024610943d18bd50b4a3f2a3d0cb071a5a41a224dcc65071241a224cc00f155511760ba836e87f7442426b90311acd05d63d0862f04c60a4c0ba83fb17aa109416183bb003639f45709021093633ea1fdc1750c5e098c00d82930b92170436b86dd084a126473e417588ba05d4317826300360a4c14b889d10c62f5418b8471041e0acc2128c4507f60ee487f836c87f706f402a840f160e0fec21389f3146a315c5394863913a050c00d834d0d9e218a22ec62f09f218bc0ba845d05860eec36e86d70b821724131801b084a265424c88a511a6006c1b6924d1af23aaa22ec01b0b420acc23886cf15062a144bb89f3146a29cc39582071e4a315c22e93548f4305d42d08a5915061e84542489d852e083c041801b1ffa300c36e81a30d9e07e45b346cf877217248ed41758c5e006c149817506c622ec596815702b2227416183bb16b61b3c5ea8df115c22daa44ec17506c6006c13182b3113a2f54119810496b70eec8e14b2d82ea18bc00d84f9113b17242e091ec87f706f40ac889d0d9e02b42ea417584c604140ba83fb0c5d22ee1918b79004d1b3e0e186ce893713e42d281c309350fee11182c906da0cdc19a83fa8d9f06f424dc89d04010fee23f847702462d6c8e785a4846b11f41fc846b08c632a20bacc8307f618bc131801b05260a5c2128bd502ea3a140e181bd02b222741b683b900aa08048558f0682eb2f543fb842500360ff411a86cf009a0c8c01388bb116e480c24d820f02e91b3e18b86ce846b42e42608b2d188a0aa457083231d0608d48844c8387f618bc13185c90b821b5c36e801b084a12646418e85038606f41b683b91bd6015477f43fb84c60a4c1fd8323004e3d6c5bc43fb8c5e0fec27c4235a0420cdc26082351df90fee18b862f04c617242e083fb0dba1b5c00d8eab86da394c77f8dea8933408411a8dea87f7006c2e0862f0dba172470f8263084a0fec469849909e5320e641836c82eb13c423e81751ed939f673e82c2913b22bc44e82c2870b08041c286b899971d741a545518d6a4d9226ccccb193e190c26c88c5012215449464d678c5643e2239cfa108e63ffa4a7cd67129e092c7df494f9da6253c7554fbfa01a3f242538ff89f6b262c03d807511ed3e9e8378b969f170ac4161478b8f16285a7aed02102090e2657c920307113d6e67d81048c5f098c814438987160e243178c949e9f15f43004f4d9f9237f42268fea8f2b27e43ca8a769e2f15f484044e7833a139a5abc31716ad3b362be9142887f10fc23e4863950628d443189409d830b0c6fa847c9cfb392c23e4e71882211fa696d20315f242f2665cccb0c860bdc1888f5d049634b2736c0b9020d0b5e7608e6d1d720b5c73e4e45904a417a71cce391c8a) (ReplayFast.packedGroup 6 0x166c60c83df047a0a1c1448db4924709c44e989d11d52248a12ec58904b939167958d02987b00e461e91b49c630d6c9204d639ac629aa714c271152d3896815810688f3021c5d9447788ee09c423c40ff80b603fa70fc8d11c2f184c23f414183ee0502707c6130dda086c7694e07866e08ca6c9cd93220131763098174980b31742d88c049c0b145c2dd4dfda0423e5c0fa92829bef17744904c8b866e322a6eccbfb12b9368e7ad836c9b37166c1258c189af309c46bc896f92de285a6c9cab519763c4c2bd8f4c9397083c0e7815702b2272a6a8c5ab200134ce6fb8fa09a631bec30f4d078aae05d2602c5af153d25be105892c92bb40146028df892ab0cc46838200918b09c44ae827112a90e664b788c507310bd617a8fe8939b48bc69849cba1f61c7a4e4ce4508bd26ae4e589ab13a627344e79083139134be14d88931bde03d469948279b364cfc413430387be0c0c6554cd58a3a4d343314c05980a3b2260bc8a5081930163e48fe6946b305c505499b826a43e40d38f328b3733544cd44178a9a105a1a7d11715b907ee508834f1469029e05381fb0b363012696c3cf1aa134ae70b8f1109523c12308c6111a6d28962908a2485570aac79b4d07814e0e0478686b899f715645d14cb995be1322645c2ad064d305e8bb8970971b1c2490045b9889616e2336cb8d0cda266226ec23b1e0902a626e80a8918b26a41ca895e9093212446243df87be305a62ccdfd201611447e445cd8e161c042e6496f92de0e622a0cc591c01105e20b8ed50a923b5a20bc5470a86150476c42ff9d020bfc6458ec885ff381c17f8d2b082e3d4a659cf3d1f423d548008ec71fe216245eb4c8b85fe3d5a5fdcbfb1eb1315e53b8a3718ae27e2371c28d1b410a3e2d8828e88bb1c4437140f381e6117423646bf80360e3435f8e5498b33b3c11d8f1a97ab2f541048902828307f40a088c898a70ccc35040a3876e069c0518c5897ab265c4a34b0b87722af42218441066e03d2567c52b0456497413a8f74832b26a44d88195136d267e3718fe30f1926762258bbc9337354c6a5844f19a119f65d5867c8cdb48dc747463f8cda18fa4cbc20d1ded26464ce899b1322267c6c98996932b086c2e8498b939e271c476901313a5234610d86ec916f316419987f48d3313ec27f8501159d17c600a88a10be11976117886e8c9f22dc71245bf91a24aa46c344d99916077c835449f841a114a1e3c3270ae6230211ac98b00ea498210dc21b046a127c309801b05860dbc1e3836c893f08d410d86130d2e1a6400d82c31bb20eec9588cfa846b086c30989948437184c24f82350b7e0a4c585821b1cf9127e30984d9046a16fc32a864f083e127a26cc2970b7e136413c82350cba19542aa92a105da1044696465d8caa4bdc32785550b1e4a845ea801b09f234bc72e90e108f913662df82350caa4bdc149831b2292163c2aa92a117aa193c176829704f2104400d8ec12126197487c84d88cbb424c697461198a635cc1248d06846b147430982348c170ac46598b6a8b7f368c2df865d0c22171c3058ba51fa919762df8da30cba340c7c045bf803638142df8cb89c0b368c2aa801b1c0a170436c88a11bb138169278da29be721fc23e4ddf8c0e1dba6ecc01b249e0b0c2e086d31dd5368e309851d1c3d057e81e903f02be4c5226cce5109b134be27884f90b4a05546d19198983b074473a815723f91c1e3838d2e8dd71bac5a241f383f207ca5ebc27b17ad2336919830889371e9c466421b8436126a5dfc5b71f292c7e0538b1e86f306741bc4b2b88422efa3e4c28b16550b0614182c08c5f1cac8aa45ef8f923072136c5ef0c5d02ae2ce80aa81eb03d41364d3f819e494a08bc21f022d087610e8d3e9a4709c46914dbf819e3fda6d1c8c12219046608c8f8e8ee308143b843f1877e0fc2697c67b1bbd08e610d823883e707ac0f94bd785ee2f5a44ac3bf112913ae2aa84ea98371cb460d45c38036170a3bdc5d90bb61dea42ec9b510b933a61b08ebe85bb0b747918dd8997b22dc0e7496f873e0e4c4b747c987260e8452742e585ce1f241724b8192f60e7c4dc4b0d997a26ea55acd83135d28be73082871a5d235e11380d923a20baa42eca2f064d1b0e83f83688a5b235c42e824b19d111ce901849d09462c1c154868a887f0b9c172813b21e90e665038399133102965c080a5262908d611a82c485bb36fc6ec4235932a08d2036ce75203a01b40e7423588e608d455a8e1f02b2006c14991d106420b0c16e8b01254614b45e28ec1162e4c542f98da2846b1fdc55a8e1f08e6055c0ac8293052e08d416186c3087e4a82361d01d1cea006c74880290d8646b458046c386420b64760443f8a4640743fb8b0d06421ccc5ea81591efa381458086c324260d24114843f10dd1b0e58b86c30be637cc19e83269c0b0b6491a8af920b61c3498a8da39b4637ca11ac29705261fdc70f8b0d156a11cc5db815702b206f45a182349b47005c11b4d7993ce35e450b430986260c247078da31c09383e18383051c1d387e4ca8e1f052639f47fd8bb29c3f047c6818a111c562ecc7c38423095a3daa56fc7031c3d0ae615c842485bb0b6c16e8ade88e726542398ab5864a09e47148d03082238ac7468f87156a108c7b54e29932a2eca239c08908e638a256fc5c911a62164115829316d5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32c01482910f1a0b0c8e8822905d508e608f801b02ae08e45c682610196140c0e081bb0c6a33aa130c11f04721ba418d91cb203a0d1c77088531f0108e60ab8159023e071c0de81c305de14ac1308271056a0de414c8ceb04d2203411c426183e2047c77081c704c20bbc17682990b3a0992177c1c7023e3b840f882ef04e20de46758fa905e210942158ea314ad0bbe17783c982420de65d28b4285df07c408f8ee1038e098417682ef08fa1094231826485df071c277811f1dc20bb40f8847108820996208827902da39ec735426188ee11fc0908261085639ec178846302d909865fd8f82823f047c1179156823f171c117847f0b8e07c40ba85c100360a4c8e8811f0346098481d86dd0d9e0c845d2862d16010986117801b041e033c1598261023e056423b85c703e205d40d188af0b824bb465e8f7d08da01ac675411f845e033c15985c703e205d42e085c90036047c9768f7d04ca22849a642659a0622d45538f88823f171c0f881750b82168481d811e84c3171c0f881750b821684887903b1dea047a117c5c703e205d42e085a1043608bc887903b05660c241928d78845f086c090821b019e083c2e381f102ea17042e482b3045e1b7c36c86d3203a43cc4049043213908be2e381f102ea08bc36e8610845f006c2e485c10b8e07c40ba821b06f2033c107826102ae056445781a308e20a4c58b832123a23a44014822f1bd62e945b3422f8036037431883ff045e03ba130c21b08e217242e085c703e205d415985a10526474413086d71af2006c17788cd17fa20946f542618b8e07c40ba861083e309845db81f0823f047c6bc41f184c245fc10d80cf041e17042e385a10036443c0f8903b0dba0acc23883c91af21b3c4e4426184c209942ac871084cb098413281d10532156481b800f003632a49778b250cca0114006841f03e2074436d829911062c9400d8abf081228ec13b852b155510260e886d50db6006c0cd886308112afe3b9885908fa34fc87648838c521dbc91782a721d919962ac841f08da405c2f590ed0c5248ba132d14904c33c7c374888305322c9455f914b2252012c2908523247a107c332845d04ca098413b8a3b856628ea130c01704c22aaa132c0230f46006c1328bf50eba22e6429811c8ccb012c3328111117248bc0998b7888bb1ba438f8e8308b92afe91e8023157e1e8c1b78bb2833f0dbc0cf4abf864a48f401187a31b45220e83287110a4641d48cd86e9038a06fc067841f247a28ec5d285211106041251dd01714750c0e1818c188a73042429c8bd48f1b0a447c540238e06008a0f8c1f903e11c46068903680a3183402846a384e207140df8883164e33aa24ec08719d5014600d80510ab614842918015033f340c08e40518e5e01440cf8ddf0cc1067e397827100361ba43c682b720ce14ac3858711033e07140df8b271765067e15a8271053209dc00b801f0f3a36046758231068e126472e4051a10a1cbc15a908904e2193435186d51e763d04675805105322c947198327093a19dc0cf449d864e19e424e8b431c8a32ac9878a6480a302bc0e381c5037e0144593484d83a20a6424c82768d471cbc8e586a28e37286c543814f12951c16711844b1c411bb627f84fd157d165e02081150e8501b600d806c8a8304bc087426f84ea09bc295859707761222294c7130e361c148c7929e81d303a48e392fe804f009c70f45259b7a34ca079ce011c121502013c1211766048437686130aae155429285230a4217440d1811b0222048c43582bb01e611c421280270f460db42948a3f225e3aac02a8cdf204d14a61b681a3126205dc2628201192a3b7c81383c59b7a3944491402781e6184c2e8886b0dda14a40138cf701471a141b640278c261744091811110d603cc23881210aae1094034820105761bb40d180270aaa14a42918521147e3aac0068019204e0e0445880a309e503ce30985d10dda0f14958836310d6048c0d185550a46148423b913f15c2408407988b0878b184c2e8886b02361bb40d18121004e155c1b6913f1c4e0cdc7068931078a2bac87482f125490f162908c4f109a364c52b8bfb078932964dc8a6b017a25ea60ec36f12c3362c1b246ed92c2184c613836f06ca19ec90740278c261744425802703a2212c01386ed0c2615542948523194a066c81381211efa22c438287a317660aec1b7836d18ce05641148c1c994b212c01392690dd9309e0908bb292c3155487f8ca49097046c37640278dda046c37681110c26174437680271806258424c85550a4a2e9436b820f0402212c49889b51a322ff44e5484b8a4a2e9424c86dd184e27344254c27867e309a425c7130aaa3b3c42589cb9c7236f44cc49618c261bb40138c0302ae14a40ac80ed0aaa2e9409085d10346300c0ab86d70dba083c8e789cb12c2308c5d949619d9e0c8419c8e0506da319c4b08e8e9d9f0cfc5b340278c26174427786ed041e155c2aa852503ee07e40de819b032e128c0138ecf239e3bd4191833308bd3b3e35c87df14213b06468847e959705640264385870a2b2a699c1d11a66257a72dc6df1cb53afe210847e9d5306448b04e8f8e3a415a73cc271010d10a6214916c95eb1c9473c8af49d03205c0f1916a9cfb48ec73cc1e3243d398639185ab21813956395915d2279278e394872513c536d62c8936093a3) (ReplayFast.packedGroup 6 0x4c609885411665099e18a85490c3212ac24a87f90fde1e14422864b101d07e64628271124903d60fc84e28043008407a409584ce025238bc7171c090a3e1d2828e83e704540f944bf80c612fa0f6c34d03d91dbe07b92b48ebf265c5ea470982762c7a2e2c5c51a0d1676138859c89eb004427a44739e1e03621dcc3b908e51afe9868d288b6b152c2da44e383d6138a33ec01b19790d6e1ad8f38899b1aac26643a3874628321dac811216620741da87750542059c8eb464783be4992303c20b2195169e740923a8b3b0a4c2afc0270ebd14e62238d1283cb1c8c0f24533841a465c29c44dd89ba3ab21e3d0e71a9a167a1ddc64709aa14cc99984a3173a1a2a1dbc46308ed0a5e14b884a8753113c2d3438d80824aba164c04118e509b60208d7a82ab09b423b40819afa0554236870b25d10176040888100b60174744406784460b243d3806300ce3a22165cd4915d60d12135c173068509962f6826484cf099c135838d0596181a1c6c7090e2e1a6c1dc836d064109ae1d4860684cf2f64303407d80860484043807f04ce21ac03e826a84cf099c043821b053207040dd830d974a2c9a133c043052219f4090901d1ff6099c687834284cf407c148855f0cfa04840438ffb1b021084133830d058609dc3068615076e066c1c6876f21ce22e435f430d8522157c33e81211ff6099c15a825f0242360413b82a7077619f480e8ffb10120d0c04384211cea006c955846d01660c348ec8b4b21c222e456f430d972e1c2c38090e711720f1a133c291203a0a4c2ce826710d220241a1873f1f0109ae02181211b023fec043867d203a39d42af830d057621342c9826b10120d0c431484d9cea0c34162846f203a09d40cd8d0f06864bcc94086131ece2132186c30d0589218e8788869109b1cfc35289ae8cfb19f40908be9168519f613880871b022d0c1dd83b710d6086c028829904ee148c2998e330cb517be33e84a0873717bc50e86c518920e6c503482581fa0b0a406c23b049234aa400d31d22691f466858d1e8f8716ec633474198ce068c1b7462d8346417a1c2c62d070906960d284a28e2316446d746b184020e3c767832683cb177c2d681e48407080c7f7466992720d8452640f58a7a216407a46658e161c0c2828e068c630acc10d45c78caa146639690cc898b39545314447888e1314537444792e629141ca8a0d088e29c455a801b14d6146476d85c90b8222849584519888e29c435a8a690a32299c4b98207148a1d045324519888e29c428c8a5712e6081c358872d148a0e545068655156a006c86685c722fe234c5368175226a433c6498815127a28cc3b38b928a33111c53886b514d225cc5228395141a006c4548a651e8a299c4008a32898b1314535872904e223e42238a71156a171c4b98207056a27bc072851914c611bc52b8079243914660728729040e178428c80af05322fdc288451981ca04243aa8817189624f2262ca6d14d61ca434488a712e622ac2238d832312131428c893d1cf6312c76688151022152442887e515ba19ac33487890b0e299470191cd03c601ec8bc8a5708e2298a28cc4c50d1246245368a6b114e22ac2238d8311f22dc494485d90bb615243c4863914c91316344918914d61a2449e8e7b2121111e98189728887439c6a6923e88832d1458880d8862712b45a842958aaa43247ce8ddb1fb908e620f919a83e7010414a41d38cf649ba074c4d501650256857805b001a07cc0e0857680a307b408f81f104f23e147b5854b00a23a8c6e580951f01014608f823903da03a40e98f8303e23dac7c28ba501a2032c028844b1f023de427786db037e07140e391dd164a4ccc6008443088e118c3b792c10d7238ac7bf8e5f1e4e16147b98f490c42085c44a4051819e07c40f68f6b023e3e1411c82790d8a0a440288e8d1e4e00fc2c48e7117bd074e08e801b1d4a074c75281f11ed63e142a5811d04f23a8c6e58095239640746c484c483a7034406591f30cc2074c31390a281d3047c37481ed047207c47c28f6b1f0e3eb40748ea3038e0c4c71584ad142103a67c381f11ed609e404a8dcb038e0c4c9288e2a812b1b140d580951ef22c940748f26812b024c04a91c72369102670e8f4b1c590ffe24c8f0883db07b411c893686f3118c21242658d6646420f6c2391a0608e408f801b0e5a19ec34e86530c9a07b435b86b30daa03741bc822b04ca12645fe90c301a221321bcc67b1ea2407445e426583e2443c02882c283db1cb433d869d0c9a194c08f83b90472006c193877310b217ac0f682ad23a209949838b99003233ca19dc0cf1621099619d829901a2032c86141ed8cf60ee47a888bd03ea07b40fe87c319d509867209000847308e418f82610472099408f81f109de480c77082ed04f206ac1bc8e7b1e323f141ff84511d8a249c1248aef1bf10ffe0f882491f850de69878e2b1ebe3dac7bf8e350a3204a4831426584ca3a32177c01b0fa23972132c26109de08e408f8ee103e23c64901934684c308e40e880cb01a2047c37486590ca22e348e58ee100360984283853d1f02214c32e8f5084c308e40e880cb01a2047c8e58ee104c2214c7a8886f00be1842130c239063e443c23e847f03a2047c37486511bda4a7c0f882651ef6118c13091050849099611c910f08fe104417681f104f239aa130c0d10036)) (q (ReplayFast.packedGroup 6 0x24421ebccb100a631542a78093082214c463e40538aae024c12380530a4631f2029c41f082231b42ab83e10a0213fc1eb86c707de014c58e43d78f9a1f6496b8bf10c26157a0eccc5f1606092c5c74093994232c414b917f03b2024c62a8c6d1682153c2988413194d024e8bf8c55048e32c414b809303b20f5c5a0443b8c1e1b742e843fb8c123ada1ebc54f004e0f5c2538c8d16d2184c2e88eb70dba0fea0ecc84d18f9024e8bf884d048e0a5c6588b41012631342568c3f03b20a1c5cd41d989f62762049ccb1052e21348bf8b470a862d0458c80930a0213f461c8b8708761f743c281d8970f32c48bf8297109a2d1c2a18b411632162c5c38be483b307645c74b878b3a385a5a3cb47174a2e1c6424ba5895a317a5c3cc5f0a9e0f5a58cc4ad07ad2bee96687f90f0a076461c484d848e21321ebc44d258e421c1eb44e38826106463884e316311cde39b86c6848f091c10d8e1690172f946268c39174a202a124c27106de0db419187331821091e1238bcf22fd091e1388175048e2e1c0908aed049a2ec2123c121048e30cc1258afa848f09241238b1c979f140427d847114ed2ed620986c6974b41ec96b4b9d8a0213ec138846f0436275a5c6c03913cb152c4f24b838a0213fc029841507dd10ce225843296cf0c8c192836316cd0d06238821a86730d0419c8cea94571c4c3858703084a481c71f836d17650cee0e281bf0aee0cea130c2611f81288627d8a6a901b24dc9838d0281e728ac510834d05762af4406885304763d44341834d0d4603ca406c34d13464414551851d0ada19ec03e919d170620349a34abd869a39ec39f867b154528ae4d182c29443108c04389a38242249a4d0c9a3134228842d88a2a8d5f09c435747439d0e114474945738c1a15ca26ec041037e1d0a11dc23b09b90e56472839511e129ce03b8209102a205c3b38755030e078c45c4a27a02a10924adc95b144e2622503c3270d6a2af228bc517140d1f463e88b8d14e625041388a851506082c2ee91a114c92e364a08a83041609c45428a650b5e433c40b883508e23f3c52c47d18fa227ca5bcc5ad17d920f654489411506082c6308a648fa30acc4d9457390320c7a29dd1cb0ae60f8a13ec27d10790dee0c7837a89bb347c3e884dc847714ec11d8b7908a23b541218e6496f336841218d8e8a773e34228853a847708ec1248db308a23c7204bc621012d12be5d284ae87c72e941f143bb974a0eea098cba502612d9e5d28d268d632e943584b51974a33c20b0cba502c12d2e5d28dc08c5b2e94316405d974a017219dcba506751a8e5d286a288832e942204597974a165a5a1cba51cb5110e5d2844296572e9460b4955974a25521c2cba507092c9e5d28dfc963f2e9464542ab974a0aaa171cba505c521765d2885c814b2e940524b17974a36ea1fdcba507f51c7e5d2871e962b2e947444b11974a3ba2343cba50d0d2c065d28fb88d732e9435c4afd974a36c2578cba524e904de5d281368b9b2e942e64aeb974a48b2571cba51b192b7e5d2920e8b2b2e942ca4abf974a473a55ecba515792ad65d2923e95572e9481c4aa7974a348251dcba51a8d287e5d28dd682332e9408c47d7974a1f5a503cba51bcd27265d28dda8a2f2e9428b4951974a3b8a375cba50dd524c65d28d22821f2e940874055974a0152452cba5114924be5d28b14924b2e9457e490b974a2b8a471cba5126121965d2886490332e9440c479d974a1e7204ecba5013918ae5d2862a8e872e943a1468b974a1a2a31acba50c6915de5d285768a0f2e942834489974a12221eecba507b90c9e5d2832684032e9410048d38242451a466cba51c7523162118bb2917b2e940dd8f29038201520dac207242a42940da48b98412468a457c22b057519762b7865c85f70be417d8e4c8ba701d449e45938b26167410d85d2912b09c410d4127974a049a413cd81248d0a965d281f7054a209a3a4c7490af634c2441c5c50b95054632886590a7905260d5814912a2054449741498292052c50f4881804a28ca203c463080d0a565d28175052921be2a5844b15e220f2435c27f16f507fe0ff877c90c7119423b484d804e148a06acba500920352422cbcf053119d633a8298861717a41854395872a23d23adc90b00f201ec4714735a3f243c22dcc46321190a0e2a585b884bb0a0c1b9809904b9163601a858c8c3335046b886c91add1636017803d19a10e9e3958c1e812f025c1d3455d9dde400a291c5910eb5138e83e8b2a896b104404344af866a3e5a249c25315f10a862ef82a0885b1c9c7c843eb86c622f21f1c53d01ba16343734011a2ca40dc0078011176901662a687f90fde1e1442280590441013e7f3844f009e37e218ac29101b1099e3d390a6809f3f9c225804f1f8504a63c087b50759049e0988e8a80b316c472c404f9ffe01245d2804f09c63922027cec9025228b4803804904263f9c1e0803b101e1df4828804f1fe640dc8cd923d07c6148c208841f1ada3f5c02981270e6a02642168f3f00b21eec78a41279ada04940938e77094608f47ab8bab1e2a1eec680404f9d923f9c13384ab0862013a094c2891f45013e30c8129062a00ec10983c1101e12bc3be855d0fde1cd4249804f096a0fac7eb841f0819212e27792028eeb4d1483482e68c971b6c27c45418c1a11fa271c1c702ba) (ReplayFast.packedGroup 6 0x6ce0d9898487130d0427e84fb0a022b44029847108de057c561434189fa13ec56a801106272acc1e78ac282e3079c5d3416580222d042268c8082bf00445a08001089a1144643815b190104c627d8ac7000218dc0ed86f302ca254a029c053077600042c882c10aaa014c098862721f24a0426f84e100362a9c232877321163adc922800f023e057a098c0010b220b040298171026211bc1a08db48583155436c860f0b9504c6008800100a605c423282570b22155409886d300362a9a12bc4ff09f60b0455841718b22155459683ca80a70c4c0008011168213f427f84fb00a62b0456d82c108a210f4558846f02a5014e189846308ca014c0008257028600445a0863703b61bcc27d817125f61c0c5a18cad08a2254c5208165158d0c4e00080111682140427d84771572114465686df05bb164430492f683670e740d940538002095c02990690d31014e00082570022118c4428053058313fc27d8ac1079e2b4a029c00104ae118c44284ff09f6014c5584153a07632b2029c00104ae118c442846708ca014c0088b4109fa13fc27d846f08e22374560932f15b624540ad84510ede02e463b8c99182a263409684ef03861fc427a86350f96054a029c0111682000427f84fb203e0c6c404805304ae05f4827800f0582118c4428ac108a232b2160c0a9088a16dc8d840538002407c404805309fa13fc160831324c60e2416e8aae86270c4c00042c18002407c4048d0f001e0c6c16083f30bde4d64188850109f62ae21f9c001203e18a440482c11ad243e21ddca21062300445a08451196d0b0627e84ff09f6498c1c484630775014e160800100220f34404831b0c52407c687800d001e010c188867b00a6198c35b872d1e761654232844480a700042aa80528623104418d82d3144a15549968c24858310440008011079a0b045a0845106210eee4428ada8713140427e84fb15a10c460008809203e0c44189c629203e43e4342817708ee118c26343118a0213f493186ed156e0b7623188848583104418d901f04ae413c02182f120d2101a145c00725910a1e5a080110072104c16e41e798fa079c656424798ee079c63442198172245a008cc550022000420892ee83cf140410c9053105a1f743a686fd03b6079c379854d0516323c8e990ac82b71b7c4ca401198aa056c00841ffa58e41842b0401183fe2da420f8b41050e2e9c6368b4100221f4c3c28ca7048e30fa143c41f000215641f08b1d15da2c2436387d30f0a2bfc123c287061e2e220ffd2ef000107662aa8b9d2571056e0ad81d918be2e3c11f8b61178d07660ec815ba29200020a9c6c700222c72096c621025a125a098c0010aaa184c95040938e6e10ba000c001005748f44eb40118a0213fc8224001994200040158c631962024c61c86c9002204c41448b8e802332c4000802b18c600440498c390d9206ac02e8b5905222e3c01d856510160eec628413189fa13ec4ee84ef13c1024e015801100ba2d6465884fd171e024c3be90530fde125462883bb189a4b5c5f280e9852207a2049c0111962203c13c81e880bb071c09340539642106465f402b802232c40158b13006601745b48053012645441898c8d0f7a135482890b71706118c6364093882210541db8c6c80bb2c4c019805d0832329a02eccb122a23ac4646402b80220454015841100b9014e0008cb1195a2da463e803d095a014a015c011196200ac25384ad191a3ac45b4402b800232b40088cb100562da401e915100a6323402cc3bb18f900ae08a8041038e1dfc098815b174e09e41768e62802300440158b3680a710cc8438c9a805700440008b491652016459e80531676161c225843320a620b40154059807e00440008b491962129c42792cd00b20c4459a405380222cd427e84fb09aa03a499b8b2f07122cc41b98a54805700440008b49196210d459a401182a600444ec84510125004665889d900a600ac0088ca08057091c0ff815313b2014c658802b18f64b343fc878522522d8c5048b9a8057091c0ff815313b2014c658840b058213fc8fa802b192e0fcc58742c18fa61f3c3c29041259a2134504912916c9091e0ff8c4d02a627646588b8f048e316c23d8c5109aa0b049018c06858332c45c789d902a607fc626824708f6314462d80e917ca0b0461c447b806e4b3402c83111871091e1238afb18a1091e1238c5a83ff054c4ec844f0125054e65089d900a632c458181530023140462a912900222e9c5b48c7d03fe28220a9cb1908a200e41e685490a0213f427d8ac325d631f410c87dd0e9a11ec0a9856096330a3461f4b039606315401c8c8d08a2213a581c02b19192b9e27f84fb15810fce1f98c6a80a700040298cac93b30004656405380a6108c4ebcca70a9e2c4a029cca70822315401c805313ca4b3c3de484d97362eb40088ba08a9f092c5d342dd8e6e2792123c4fd09f61354561409389f62aea029c053082232c42a785310002140427e8cad18fa11442318ca109aa2ada029c411196200e48a88c8c800332c414b8247012610440298c550a9e0b7400080390a6218248a88c7b0b220f5e01385ce8003104428084ff167a129c8a892cd000200cc3f88ae70f9610841f78b3885bb0a5c5a0824701260a5c28084fd09f60f5c468859d08e22b444eb84d505b9182628084fb04e22e742378ab90176))) (q (q (ReplayFast.packedGroup 6 0xaec07b82c30022074424c91c481ef195410780cf07fe4712000c0010769034e00083b2817b00043a240ad8002208a04acaeb1835024e155836c8103157472340599d422ad2029c72b19c63572008c2710ca6006c326877300221a5c244805300b219544e480810126289a040c27100361dcc39886130912014c350838720ba0204049c5710209020668886b5249214ec673870f0aa232ca02cc6530e62184c00d864d056a0a443b980110d2e272435092490caa0d94632855100b2417468880810a761c3c65940818022098c02ec2b51fa50166329801b0c9a1dcc00886550d2e1a8415a836518ca098c2378a27225e0412008d0e70021014e577838d1bdd00ae02380d68023184c398865304e2006c3268773064e1c7433b88a10056014c2cf8291013e034c90d801080a709c406c849b056a08cc675402b8e62006c3b983270cee1c74309802b1f7a0144138826d176500ae33b82710522027c5a2909f00232f2c6754003a4e214d415e400180062c4c008800118d900460088005822a0e32000c00113ad000e2a78ca6800300140008011191a329c2098bb50f9a1f64015800325ae32b40f98bf08057004402c8ca0800b00ac62a40038a0213fc2a5844b0866000c82983ef0f7a31fa000c011000228b462a8011000a12a45b4805d1941001600287bd20a2014a002c4fd09fe02048f8812d0922123c002851507aa104420a801100022da45898c0f008e41e418d8095022d02063f887cb00a72ed465340118126014c27e84fb00220204189409389fa13ec0298ad4810313f427d808100a6263c2808ad1168211c410c8ac280a72884049808100222d0427d80b900a609c4098846f121a0f3c48940539682024c05e801108a202b402980f708ee054c0ad8b73035e311a0adc1d90001054e5a08011089a014c5b181af187503de5a0801108a202b400080f7087a054a07bcb410022114422680810002321c36f84f881270204008850109f626144c3809311ce11c40d940939682004427d8081130a1144280898709fe26340568053079a000408080f708fe057c208815b07ea13545b98c7725e2024c65f40f78022020427d8501130e11bc0d940ad810200445a084fb01ee09c4098846f015a26144c1816509c632d2098c50109f6261c55c80b9122103de098827902fa13ec04080f682fb00040b28db5062104c6040801109f604c40be8471015a26140d9c983079e26220bec08100a6140427d898712b24b8c0a58b6c826304c40408b4109f611fc0be821b196d05f630d89ce826302045a0801109f6114407bc985015b310c0298b41035e2db2040c05303a2020400080f70dbe02b400080f70102014c008825702621b7c7fe847e82631b7c2aa82710c1e179c51d8e0f0ad903de04081ab1682004401c84fb01ee0d040988abb154a32b40be81b308c631f458c81fe8367014c5a0801116ba12a463584d5048e2e520beccad050e329a0b8c615064d04c60298011079a2d0427d844d08a2321c5b9846309aa31dc9788aad082632fa07bc08100a600441e68b4109fa13ec238846f01ee2b0c228815f16e602cc5fc84f123a22b5452a8c4725e20dcc96940f7810211bc2388411035600445a080010c6e1bf437c84ff09f613bc07b815f15822b1456483f50262321c8af85450a6104c65a080110072140427f854b13ca16b429887bd187a0a2c63440f789de020423784110356014c5a080110072140427f84fb08c6135407b854b08a227944ef87bd04f2414461e800707de2d741e88c6a81ef014c00883cd000218dc37e86f90de613ec5b98c7725e2024c56b85ff15b102060298011079a2d0428084fd09f62b440408ab908ee114407b84d509de2b3409892f116e504c65a082dd000103de23b850109f62ae427e8ad1033a014c5a083110396182423e408189f614040088b411572113463e405380222d04000850109f6014c098844d08a20594643817d0aaa1b7c60584f9139a30ec040847714a6164c1b98bea8103014c098816500022d04008844d08a2321c36f85a509f20e240408257015b11c423789948103006c2aa80ad1b0e100404040ad8dbe155400d85bf0cf2189c26b88470bd603dc18e8b17064e2a8c56f80ad04d20b02098c38900a604c48b981710d1e111c61f417189f60e24029813122e629440a180010c6e1be40f081db0de62b240d9800102e2189c09884fb11b6140455c90f90712014c8bd870d03ae03dc23641d7800205c431390f90a0213ec55c88db07120674098805300220f345a084bd0802100c1fa8b5109d62a9490881e71ab504c627d88db0a022ae400081710c4e43e402981d709f203dc38f8131097a155435f877308d904c600081710c4e43e428084fb1572236c1c481d709f22b2402981430e3e12f40bb901708da407c5208a010bd6179c9798131158a294432b81e5093236e44e740f783fa03ec07b846b1e524a0c32f41d782e20e2426b84fb11b6140455c80010c4e43e402981430dbe1b6c34781d7064e19e434281311481075e2f581d7011105c61c4805302862d040008ae707760f2c36f86d509da07d427d85011572130c1fa817115490f2e0a18053071213ec1dd88db0a022ae45738b41000214fc27c86250d7a020420083f50a7a2a942aa81708777462c27d8a51000218dc37c81e103b61bcc3f984e71592) (ReplayFast.packedGroup 6 0x18e138860d0c2a001415a801108ee01ac18d86570136006c44482db036611b40fb81ef00c6165c67c89631f6a13e42238a431a5a1bfa0d9c3270366136c32e80410c2101ae4009327097e08cc84a846d0cf63fb400c80670f4e41d44928fa680bb09c4210806b00ba0362035c06b08420172035c61500d609c45a2841f08de10842dc80a1216a070c2958069081e12ec274844114562c52035c6150c1a09c4113841f037a108400281d903c20db4834868503ca0e1c13888d106da05dc08282a9162a01aa0f2c62b0fea128a0f0cdcf0209076e4ce8ea683b331142108104837b10845d9406b8d7609844d7406190320c8a014cccb06c90016014800504e201741134029837a0764237806100d6481c59f8011263a103c3098239003633e45518731038600a4306832706ca41a41f38eaf22e60e6c45686bb135d06f600d806103b233e4035802904721cc423481bd064e070c34d8011263a103413883770022184c08284c107ce3abc8b9839b115a26bc3ad876083b309c406c81d91f520b2408241d984e20364030806b005211bc9038b3f1546004498e840f1f521e841b2402984e20c5400d809f00521cc406881d908de481c59f8aa300224c9c98e87b104e6103c2f482a306ca0c9c1c18b0683b3006c04f802901a21cc423481bd064e0e1c34d8aa30d6e1b0498e890b06ca41a4206406b80c21cc403581bd15460d8c8108377020901ae030842108de481c55183631eb90186030806b0209075e15e8d128397183419341c38b2a16e20dec70b0cf22caa0d9c32711822bc20d7cf430d25067e86a8eca82fb0ef41df8fb0806300c48e441658ca6193442c8f3a82bf1ca403a83611cf903be39680f71e01025618c836f063203bc31486530d2e057c04a827102ea06c2077c3190c52194c34b815f06ca0cbc15980f701121cb404a8263043e2bac148853d009a05945cc86b710ee22940774165803e0b7c13b415f8e5a087c0af832f05760454078871d05621adc875826e82bf0b9c21f801f10b9025618c8cfb0e5a02541b24133859a34ca04ad2ef063215641318629043e02540f581f70d720e141c08859057604cc80a829882671b7c814409599f60cbc198833306321564314821f021e057c193885905760254149838f0265025610f86290ab217ac07b8319253e0a6404a85690bde16dc68a415f8ab218a410f870d0daa1b4c20f853a82b704842128123022211c402a9339040104ce1748123022204da07fc5052129016e02d865901ee067a02dc0f70c5204cc397805b01fe2e8c330815b23a20b64592805110a61a944d78cab247a2eca0adc0f70c5204cc397805b01fe087c3b986d5064e2e8c169884b02b6014465480f705760ac4592815f0fb6149a0afc2cd176623544d98045261d056e19e856f046e006440c40ffa38220240e8405b82661cbc02d89db238203fc94a912d063244145d940ff80b604cc39791c110120734314821f23960f8c07b866106320d2402888ae80b718a410f81330ee61cbc07b86d5038a2e8c330832701fe0cfc16d833d162a0274675805b008200a207fc1c5037e1cbc28b8ceb008213746d688d70d620ad4065846f01fd04ce07b86290cc20c6402882c482631b643698555023e0c9c4978130823f047c30982c5052e1b7c10781d121e6047c2ce815b25024074309855501ee36d42e7813302be054c261415fa29236d436f8dbd1ca226aa049cc6701260aea0adc6130c46006c2aa86df0d1e2f1496e85910d0247643cd81d082a7100c1fe8476826739d474881d100363ca48f940f78ca603dc369801b026616f4450892e826703dc00d86d30dbe193432986550e5a04cc4e483270e3a3a9433b88a1043a4b742c282e50d1e47740a991ff176e07420a9cfa11f823b1c7ff8ff11eaa3cf42a28bd6826703dc3298131823e3ada096c01b0ee5045614d889310b103e6153904681ef03dc8e886b701f20a4404f909f136a27245d940f98e5a422407b922f2406195432687750d6e006c32980f9203e413c40f914b1e76010c43f8eff08ed03e607b864d03361adc00d8653180603e44e4887f0ee611f207cc0f723a2006c3298051269a281445040f781ee2ecc09680f70e5a195407c81151cba014484491051d5e2e64406923d261e1a944d9412d81ee309a08ac12d022a03e439690890036194c32a849904de1c64098865509321cb48a48af110d226ba098c0f90ca6006c09681150caa1264137871901ee1cb4844864d0daa452c578832710fe21644d78303132104b608a88090e5a422400d86530caa1c2c38986791142472c33d81bd0386207c43281fd054a4ccc2cf411581ee014207cc0f700a2046c00882c481ef1a5c396801b0c9a194c32a80f701f2004408a885909120e1c08bc3650456319a08ac0f7057503e607b82bb0d2e006c32686530caa1cb442c832709121b540e8880909322b3c1b240f78d2e006c32686530caa1cb407b80f910b20c9c24483650daa08ac08a40f981ee195407c849905322bac13b40f981ee07c434b801b0c9a194c32a81d11952397436a89c910fe1dcc23e820f02420d9423b8c651dfe44c435c834a81ef0044067801b01ee37cc4e440f78caa194c008801b0daa037407b870d0522032c06880cf003603e41b280290456435c0998ded0f1904560e8901d10120d2a07bc6d50caa)) (q (ReplayFast.packedGroup 6 0x1e3c3e283d3082211e201bc61304e2036c69a8b8b00be18542218043008200dc23c4045938216044e9403784e211bc01b40439716036c69a805f000e18542218f8504e217dc7b58e8d007e4abc84791a508de00dc0868d7b195e35fc7bc844b0b6900de06d80070d4a00f44c5400781b634d40038aef1715001e06d8d350242001c149803d1ebe036c69a8043096a00da01ec0db1a6a047401e40439d1a3bcc06d910b1a6900de746827901b634d402280431cd60c3c71540079f06036c69a81211e4e3a342a38057006e184c00340379b96036c69a811d1f0a00dc01ec3e11d4500de2c48e8d006e09e406d8d3516f620b4779904b00be2ee4494829b1ed6311401e40578bee001a01ed1a50b69001e00d80db1a6a04741f08ebf08fe11f47c18f6b234a00f42a28f85000e3a8c22580411ef23e0423380a10936386c0df81c5162a06ac7158f5f0aee17543ae8179194604e40928f49261e0be46bb400781b634d423f803d1f0a3e0c75f8f730ac604741f08f6b0a8a11f422c817d234a09e47468e6b17823bcc3de87bf0f82414439c882f10360fb4003805703b229ac5e087c1105e1f1c3a687c5007e084c7c1854504f2036c0568bdf0e42161479387bb1b96322406040ad9f0617e42fd8c2b0b461ddc3548671015a204486f88f883b3243c56285830c7e144a0ebc05d084900f610d8f831d1a048446c403b807a00ec61741d392d6022471741c982260c320d0c04f201504f609e8dc6826f0c94191813706620baa09fc27f204900a609f81a1005236bc2c785d11f6606f6925836e827f068470780290abe107c7d980270026319c15d829b0e222edc81b87d1001a04fc2dd8aaa834330dc5d94029843604848148013805213e400981a111a218c409085c90dba1b5c15c9037001a03fc67541b3914a1092009c1a1005223440ba8bb70b8a167427c84f3206e1b7436f8af900263074367862d1d31068601488d10b3a009c781843b1bba173c279859115f206cc60e81bd0646304417592a3034234520dec1b311a2009c1fd843b12a200a42ce8e530f8506ce61388d0805323440908bb311a211c40148175045e2edc44181b315e609220d9c22f1106163c3fb82b31eca05d45db820f019e44ec4e481b306c632a40e486b9033a1f7c50a41b3819e083c77e4029841e16740138f03087617448c68ddd0b9e0fec36b8b5b0126319c14b84bf183a19ec014871508bd04fe1918e85027e480c31984a122e62eac175411f95fa08da087c9330b5624d207dc59d1b021292029c14b00a500ce01c8033007e331a00bc34d002e03dc05d85c303a624da066c16b1a1902ee0f689a30589005e1a680170ebe07b473d88d505c2446405d850b102e1d5406d81068043472c08f88b0802f340c42981ed069a008409880cd002e2afc19e8320802f006c10793671162005c23a81d102b219f2066c27103da00840d1859d18cd008600d8853069a07b407d81b3019a06f41a2826b06861a0c33f89a51cba3ca401082ba819b06fc06680c90eba043a0dec1ed0379070e36a86db064d06f673488d4836707b4429801b069a03ec16d81b3059a23520d9c1bf019a032423a875d0dd503ee00d820f26ce1ba48e5907701f60d241a3880903a23acc23a40fb803605cc6a24017801a005c759888a8137485c03fc1e323d501ae97985ef2315019e58d83a121a22f7202cc25f0589012667690fd1ac900a62828ae0802302e448c40059c4a23aa001c73100b201ac4b0806b000a000c51682630849000e0088059263a49b403586970022012430682b500b200143988271003611dc04d80030052426417881d701a233e41b28d1319960b7c93840298136272434b801b001a006407d846d15e241bc0144003a4da0a448c0909504660bc4033832f0006350a035c0491546016433d8677056a08cc33c800504e201ac237807f0846041203fc425008201fc8829035126e1e9c19d8f8080d72a8c33b8049056a19ec1198271093901260d98271168a00140de909908ee026c06b804905e2070c309810d00d5070e5a29099020906f63988059000a06f45d9812712c106f61389284836700141388df10a82185c093c42500c715645134059824e09c40318b45000a1cc400d85e305760164221801b0bc633ac697909e80b309c45a2873100b24a146754063824e018c0248e6680c7049c0d98ceb000a184c9a58a2700c506ce309934b03660ad4148860d024e2a8c33b90e70ada0104309873104e2006c18083c708e642dc3518b97220a2c020d9c12704e211bc031849c824f06f409381b30a06098c09381c71a2d06f60d982b504c60d8c002873104e2006c30681bd0cae1a5c80a842505e20414118800d002e00640338dc9160229649a38fcd1ffd06f60d982b504c606f42908b75020906f680a81b30522098c1b18005084a0bc445d8a58836706cc1388227168a098c0028731084a0124604860d05762dac55a87db235d06ce398861304e22d14131800508ee150404d82bb01ae405c07e804905e24d2c00d81b30d363fd42dd88c683670c6439a806b8d7626b2031c615056a018c34e8ea10cf63d02031d19b00220ad400286150c1a09c423b809b00d6018c18f8503230d018e138860d0c2a001415a801108ee01ac18d81b30cf6018a0d9c2910c2a184c119823117fe14ac00c86750ae5) (q (ReplayFast.packedGroup 6 0x45240e8410fa5de309c15f91af1be204840fc81bd06ca03c4082832f05464b7c0878e391415043e090827105fe2bdc087807b1ada15fc50c42a3823609c471389ca83f3309c09082bf01e209c4176836302360b040828b6f05460a6c15990bf03f209fa160d1af01e23ad215fcc2702420ae6977836f2252368a15bc11b055709c416682ab04e2040414c82b317f6467c4ae411d823a26f2158cd9b04df013c4c941f9938601ec0fc424d80d23164126826e85570aac4dd42af84e226ec48f8bd1137108862a68220855726f44d68749137107e60fc893c854f3aec768844f1b3d0a962288866852f36ac77c84511de1021e2088f69076e3dda034cd37024237348d58dcd116a1644043806908de0f5a018c0310441043e087893c852b0d444b6428b8e863652143c91d0296053c4b44281823632aa13fcd051ade495c66b427d926e001a13dd00105ae153465942758f060882139c2cd124508de2ee909722f1086e6a5851b1aa507de073853283d7472c283406180c20d9a0d2c61d087105d627c85d11bfd05c698f81068277082c5bf413195c22c52078c6131d82004c1388ed301e204c4138859d0276319c15d81170ade2afc8d340f184e2167409d8c6715c204c4138859d002604ec63382bb01e2048c10085d108ee4a3c47183371be904c6138801302ea0db4131813102e206941a690d921d232ec94c92a50e923c4a0d2c59d04e238342e8417584e204ec0ba895704e204ec0ba859d18ce05c41b1813104e20aec14d87d1231a1c04385801b046e24c4729855706462d4c4e241758b9a27220b8c2710b3a04ec6338365066e2b7c1b7415d87321adc3364131841e09c42ce80130276319c15d80f10536098c2e88ddd231a04c457082010332067498a811b08ee2ffc19b88e303a240cc3e89109129d04ee0098efb08ed047e07b86ee82331cb4309811901ee1a6a08cc0f70045016602c8e4a81df07dc0f583dd02760c8a06dcf210502370a049c47f0a8205c2025c04b02b901a6009821a8053004c468402784021a2c0d240138026036c0908610802701a4009859d005209d40778027023e3d1408c8275005203bc03480130b3a009c08f8f45012611c481e8437176e41641e2409380d2004c2ce802904ea03bc013811f1e8a068c13886dd0125047e1b786e5011234641cc80c0804f01a413a801b04e2463401380dc802709c413a918d01de01a42ce836506da068c00986b70d6a048c08f8c66802701a4138802900261b9208cc27102e903be090802904ea01a415d829b0fa209c46ee859d02322edc13980ef2212004c4a7427380560aec107827106de0db40d1815918ce08a444e867c823301a401482750b3a09c408c817599ea1d0208cc121005209d403482bb05361f4407882711bba16748e8820f0e5a2d9c0778365077248646d7852c80d309d413885d0805309c40ba859d04e60254369838b0dbe04c4090827108e200a48c68aab1b6a1094034827b20e2046420784bb0fe509ee13986df0b3a09ec18e852484f709c413986d30dbe14a44e48a7e82330b4408c42738aaa09c400d827304ea469c5548a1f0cb509d61388175805205d2139c27100520a520ffc27112d625220e0c7551cd906ee8cb8e6c806f00dc17941618e4a191c914412f84aa078c64440d783c60952066cea90dea0332064c5070d6e1a842f28c1a813f1d5408340559c4e1c62023d231143100ae08d81c103760724023802b00aa0dba015c09f005501562818104808f09d40e081bb0392000c02a847d013e011c212914901ae37c441281ff0491015604f801b0376070402388bd00aa22444468161237e04bc2359345081e4c2492e8364813f027c0e0809d03760724064805d144e148457081048193032406582c4813f032c064809f038206ec0e481c71c1e09ca13ac00308fd09ce35d88df1ad509be66c8f6f1ae909b662e829884d70834483417d8e5a05f2117c717045d03ee07d8f3084d307d42574037806e102207ac1f701e9007e007801e84cb04c402d40bb84e202ea018c03f0061097e2e0826484af006c4cf42498f1a0b12123c121147d08ee747832684733784585423381721362117c2af1621087e16c82ca816f02dc90a81df1862204a10ec2a704ea1acc19342198e4a49620ffc0d10a0607040b041fd874a081c2d68b790dee4d5a0f9c4ab096d05260a4897283df1c9c78b41ed873e45ba0a4c0890291079e917827100b60ada0f2c04b1695007e00f809f16d5044e0898826814b02940f0c0b3053107767e3856682eb22540ba41d9866a08020bec6530be100ce01983af19fe00b46cc417b8c4e13920bcc5e90bca179c88d908a8293052471741398cf6439c83940ad945e02b208ec72713750436309823a81f70a2437140db84e2004a060cb4f1c5d02b66e28db704f63652050c089169e38aa02bd1231a7a25ea021c71d237500f60ee817b0e7900de18383051c99001e06d8d351716017c49480431f0a00dc7b580db1a6a001c5c58e8d007e017c09082bf05360a8c7938caf007a010484c8d7b082221bc7bc403d8086036c69a80071716048401b82bf05463c9c14d8f851f063dac7468553007e372c01e8bb90f1e412c3e2882d07a615fc43540439716036c69a811d006e3dac0038e8d0aa600fc090852301f60a5c15f8f791e4e372c14d844d04fa) (ReplayFast.packedGroup 6 0x14dc4b8403d807200cc1388fe1019e030c01e80a500f625f48e68a84807b00e4138808b1fc200cc86c80cf0a22204c850834d0d5e25244be804b01da00f412a8a8481db09c409c8f46819f043c0768471002600cc04590d9007209c407d86af0ace0b1c16c80ce81f700341388a6d01f6109c140410f88e200e4138808b1fc200cc86c83630a22204451c89fb1cae29e207dca9f13f625f43f58a7881db020c006812125be1092067cfe10a22204454f897d14961eb45e440c384e22972045c271018611c401c83d9024246f40528a9d17f6012c848808b17cd030e01c827107b200cc006812121b246f454f89fb12fa29e42f080eb0fd6118421383e50186280c52e801314da13e47bd40c38072020c13880a5153a312c40890b314f203c44fd829f04a62112052c271129100e601981211c52251c01c847114b615fc03d84f91ae500e67148a9b0e46251c019897b014a020c53b85dd00721684078801314b615fc03d85fd107620dc3ea90b30f5a106c54580c305662f32061d3632126384c52440399c522a6c3918947006625ec052808304f20034090810102360acc0618be1019e29dc4fc80eb0bba180c3ca8841106e088c120824321660fac6a98cdd046e0a7c0b380390b1611341018820818729dc4fc80eb02361c8c00681210186033c69d8f711ba21e541228237089a29aa067c5ab14d5030e53b89f901d6177439188c3128e22fc019897b21b200341b18d11146e2f3462b81691e4a08943cb87992166161c5dd85ab0f521fb441b818d03220ca419681a50c09029e122859a814b251c714803315361c8c041897b153215f4052847114ee29ac2ee87b90b562a3c7058837107242cc414937f149230845cf8bcc814b2a642be812114b601ec6b6408b9a7218dc0a18da28107020c01982710236277c65281748107029c052803304e2436406181fd074a4854045881314961e4c0418a6d24860a3c2498a9081874364138897d0b5a25cc63090cf0bba205c4ba883508e23f3c4b840a7814e09c454f40a78066436405282711fc2144440b8835014e29846028fce814f09c42388a7d180a2fba052c9bf006626bc4af9215102e20d41038271137631843cf85ab0bba3f3c4d884711645022e195921510264284661828506f9020e1388c0480db09c454287e30fa100ce61380330106048408d82bb05361f441078de51806067427b806d01e200349a38fc50092092c07d89ae810744fc01982bb05361f440ac801b02ae03b40a180f11346083c0068dd51826020c38f8167055d020e18e81590056073c33e936d033a08a4116813512360db2036c06d024200ac0788033062e0034158873518260aec14d82ed227e404413f889d2282029a036c11b01e200cc10782ed001a0484158913b21e200340908c031d2a304c64882bb08e226b4321829b184a212464f4033841e003409080cf00663974601819d00da020c07880a50561020e019810e80db01b449e80cf0066300c0ce8121041e020c0068a6514ae13dc03d804880db033c0198c03033a07441078f091a7e04840068083056609c400984711b7e043c532826d09ee46cc2968edb0db60db458f81048067048406782b3001a04040368c2704f206ac17680f1062e09b4688803301de3a7c09980c301161d2c13a8e9c8267374c6678d668117030c3a5878304423a5c0458cfc81df467c1ef408b907e030a036cc27062e0c74006812102660a4c688801b019e2b2c088820f056609e40d582ed0202054c68e836d235e2c9c611806d17862c5c04581bd05623af494680ee837b356c5d48de282a70c7400681210526044410782b302a61c7c134810482a7033c10792ed21e6266c5e1936d10d22992036c67d02a601b2099c00d019e09b4613411d880e21a2087c0511b7d03be61e8ea6814f247c03d89ac80d71f8c5f789f0809709c466d8a5c801b0034087847100260484080804b0d1242fc5d9913f02360db41b7832f05da43a403580a71bf23d5c4ae8bd30b6e3cfa053c2cd04e204042be824b1376335c14c87c90b6e357a035c2cd082e09c40808ec91a0a36742be802d13760ea414c85b71d71012e0878013024242fc087801302360b34035810f001a004c23889a3009626bc138913f1c4e0aec14d89bb235e37c4091811b000e048408085ab137e1cb40de92b3045e0bb4054827f12ba092c86a404b8242041403589a30222048c159810f001a001c13482010cca1a6c3d1811b08e2004c14c804b06ca0cbc71c80a72036067450a40a7824243a45d7902925e613ca025c36316ea03bc384852b064646dc025406b8246044408d810f001a004c23889a3000e0484138836d06de44fc19a83371b46080416689bd05660a6415680a70e6607c40f2400d83f201ac0f882b302421f6c00690290daa192c07f810480d701ac0918111023645240fc8e5d0402043c23890b5017603dc009827102020b3400389bd137602545be857d12b901ae0fc810f083e11c400982a3023a1954396815d07321b9c5df806b09e50476090810f0026452408d81f905460f341388133059a13cc08e892712be436431b8007123e26cc04a814b0ff64bcc94c42a38546452415f895f1c5e052c4d942bf8236043c00982cc8547043c2388271127a251c48f8949123237dc49f41f983f2048427c902883f3046c8a48ffd0236))))) (q (q (q (ReplayFast.packedGroup 6 0x5741c9839f00363ad479d89770c6e21fc0b28b4f096625d40358965241a0a0c14f4053800202240604037841609c401b8a9100a62c344be889b2142204c285405380660094396804b004e09c405d80f702222b945258393150a053c669816708ba38ba01bc033004a1cb401386b5006e03dc370403784e2000458681d2804b008c019800104e2009463c8a9d1896205440180371522014c586897d03162a12029c271041e2f140ce81110902080492a8177151900de1388025153a312c40a8851000231e4011804b006e2a341ba8a84806f09c454e8943006e0444107800118f2009c0bb869f14da0dbc0294037800209c4586897d03fe1fa2012c04b041600cc00090cf10264284012803700f6082c39580010e921c6c5f340378416433c40990a1009600cc000802500aa11c401b84c514dd00de000803680ab000452b803786de0152012c01706be06dc88e40238096082c000827100460da41a98025006e01568678817106a009c00681210b5e34ec300824502360a0414b8b5f0159009654e8025147100de4408a6e804700041b2804b041600cc00082710046005c14a9349219e204c85081b72625008e019872d004e0004050820f01ee2b9408d811105c602b401b80f70e5a2b9407c83dd08ba126440f8023047608748d9404b84e226ec395804b134e0d440b48fa524cd012e15d80010d2a09c44dd8055135a012c2eb857f0275012e02a89ad04e226ec10590cf10221eb440a878700961cac0198f3b1e5a1ad435b857f04a22f9c4db89a905fa0c3c824405584e226ec10590cf10222014025867b006611c44d780551e761ad435b819480ab221c38685ed02fa1e8a025c2711376082c0008d61137a1d244d684711caa26c2019c03304e2012c6b1805514d630145388a6d1b2e453202ac033135d012e02580331f6e26ba025c03300022832019c027000200340908271009600cc4d089a31332046c1408dd1015a021c2db8471141500ce02580270066015403385b107423d8a033c0550066012c013800d024209c4602811b0502374405680870b6e11c45304055a24e0004895805500660e842d8820b145201b202ac033074216c413889471292015437b901880ab019c32289408067000434a8271137600cc0258027001a048469d811b009b4564125828a809709c402589bb004e0034090811b00aa020c23b826f009a118c78589be81071044026c0550236009c006804d04dd0156025811b04e226ec013800d024215fc6cd804d8096046c013800d202200041b282710576003409089ad08e210942db80a902b615a408b404b80020d94025804d0236009c00681210cf6015419a87190e6a274202ac02704e201541a5404d82460444013800106ca2554609404b80020dba019c5ab137d009e0788c268003048400080f1176500060258c27004e06c40008655012a0034090811b0566467c041842525c20412013c04b184e000404a834d0caa00cc17690d9004e11c415b40278236309c000804b0caa0db461380a70242003402684770096006c00080950ca219540d1811102460aec013827315c6109476e93090c15009e583817720d208a401340a780960484052c31d1765014e006811b050243c4056404b984e0294029811b0096000461380f1004600cc090827108e214641b680a712461c647138cdf0a71029e00681210561014e0298c27014b03c408d80010096008c3d1808385da09c40808dd880a7309c078811b00020acc14c86e900660034090851909e60db482a8da3062e394c81e82770a56425458382468097046c0008c2701e200cc02585c70066309c86c80f1069a0bb40908da3062e0aaa025c001184e03c4374803308e214642db80a906da0a6400081a304e2044409181d918cd00f6006811b02d900e62d7882a8003020c1598000802744dc5504001807200cc01e800100261cac86c8511102a205c42888350096014c4fe85df18c229ba029c57d035e1bec216404b954207bc4ff4013806600e401e8001010643643958279001a04842888817106a004c2fa836113fa2a8402580a50cd1004e49581ef12950006009803321b200f401c800d0242014c2ef80a7000231845228973009624f2000c5df069a43643959297129a2604527867b0a6e063c530847114fa03ac0008510814f014c009834d007a00e40418279006604840539297184213cc30840a7a1b202962ef8c6106e21cac2888b7f1022090c85988050542454c14e81df04a6217c57c917114d1014e009834d0066436401e8039001a04844b289ff12560d544f4804b13d6352461089f513ee14bc3e8404ba42a204c41490a1073a0cac0da86ad031e1ebc43d90e50b5202bc10a858d17e5004e01c803d009611c401990d9002627fc4f88ee713dd004e01c803d0e5600cc86c8511102e20d440887e52166012c2388013010609e400681210202177c8408bed02360264029893c8133177c6308de914fa109c053915280a725cc5388a630fd636448a9829f1466088c122809906c63a6c66491cd0549012e01c803d0e5600cc86c8511102e20d402580c3127629844f68a59014a177c0298e0303060d8c33d81ad03c60002061c72b0c5e24ac3e8807b2399029639590d90a22205c41a88150ece02944f685df18c2295a052c62f12562e4c4f4408b8a6e27fa025c91912ca) (ReplayFast.packedGroup 6 0x1cbc01d8613211206fc0e381c503561b14138801b0bee007c13c80cb01a207c415a829100a234440018bf5162a017436a8265162218349998083038601846898d1b0de205042898477105a20c4419841120961f143c287b700c644440438bbd04ba122a043c30f047e2f047084083807607140df872f003e0ad402e86d5162209c413280d10196071c028801b00062fd458a861303e234441488279211206ac36285f72666344c68d86f10b1216cc41987850f6e018c0ed830f05ee1c12031c03107560dcc24540618146477202ec03b003e034406581c700a2006c0018bf5162a184c0f882b50e5e3c7c02e847708d633d4031405d8c2600ec78f872f04e211bc02e8da700c5007e15d85e9176600ec1388227038e071430981e70e5e000c0418e37145a007c04e833500c1020e00182bb0bd22ecc01d8613038e07140f381d708ee03f458a836f06da493419c81c3026d018e2ad8256807700ec031801d1765018e13887a715d2184c041805d0dd2018c0eb80838c2609c43d380d9056a00ec374926d213233ac7d4823101030bc402a406b80060db201dc6130dd201ac138803b1666276c35a872f1b520c6406c829104f207ac83a82ed0c2609ea035c00306dd00ee001836f04c6184c374827103d60bb494f806b03e2344413c802b1bda073413281ab00060d344ed86b520ea472c05786c506da0d2c1118fa908da11dc208803b018e22b40948030807709c449e88f90c2617dc03a81070ea61d9c3c38185049e00ec6aa821a80d7184c37489db0d6e07ac3d8827104ca000c00d82bb06de0db486b815080cf1b047cc405580d6015400088f714b6019c4d6893b002e01d4040406b80aa0d3400088f714b6019c49d875f00a201d415a8a611e5e27b202ac93b00ce020c00088f700aa296c03a806d14be0464530806b02161d5440b860680d7000447b80e500d5020e033800111ee296c4d68055127601d40368a5f023202065308725205a295a036c5a7189501ae15a89ec80cf00044b888f7127601d40338e6d14ad019e49d897114b6000447b87530eaa1d9c40b92151896298452f8f4506b6282a02fc613019228d202ac2091275014e000847e808f00043ad401d800e007401bc60d0c2a009e681893721ce1c7200ec01d008e26e400e804704e223a473c846f003a0154023806f000e005c4d889e31819007600380171cf20154029804704e201bc237802702c62af4138875f00de44648928511006e205c47e8755003900de8928511102640b44148ee5006e1b444844055808e000c551867b0c9246ec0034053808e37543098aef00961c64026c8d5000d011e02382710c262d8415a8aef1b020c7c8c09277053214ac16c82768097017c3988442808f0ad430980f3000d00de4838a99006e29ea01cc299057500de8928c0c806702e48f34027a3c60d5c1678359224a40b2011c001058500360268ccc8003048c0888039000206741008023184e0acc134913e8003000401c8123023600cc090800d09e243cc1d18d42801b008c159811b0066009c006812104e200dc54d8a9f129a27fc7f0820b0116177c2888a6116fe204423890b30fca026201bc039006e18dc01182b30246046c019800104e2012c5488949152e1aac7f0820b0a22204c41486cd008e13c4879404b8b561c8c029805513f2012c5474055841600f2029c723128a24ac025c6ab0bbe434c365403d9b2e21ca01cc0370046046c019802700020034090803903ea00f45d78c6f00964b7c21282f10579012e675836f06ca1a5c1a5403d8242344c00681212202008c159811b004e000496f84250362258c1b2832f009500e601182b3024604440198001001a0484100803925be09a421282f1057a258a01cc1230222080401380230362046c0198001001a04846758d1306ca0cc45d792f301660ac47dd4037a27e048c0888023056600e4134800125be048400682f1084a00dc5ab802706de37c408d803304e206c401e82bd009703bc52b403d8d3e2f0c40340398002001c1a6851d1a0500de00680370102046c0198ffc806f09c454287d10bbe20f4019c00100720dbc01182b3007200dc34b872d0046009c0068121003600cc2ca8015007a1b9c35b8bc3036100f636a81c30366218a019c03701ee00040448039012a00f45a780331c5e13cc9798446807b00dc07b80010e5a009c00686e70d6e046c4348447029100e600080391a06008c0288001014100e6000934d0cf609f201bc027006e005c28c80370002340a01bc037004e0004866872d06de001a01bc023004e0004028811f06dd00ce013800d02363612012c28712b5008e01980250236083c01189b9004e00040068a6b006e223c43490f1182500de0198023137200945358027006d009600080890046285c4a38a83029e2e0471740238046009449e403798262c9401e40258046247c13889490b5e15ac66085dd102e24fc41a84711f9e24ea011c001004626641058a0d04e2000450c85af00722fbc50784710afe282a011c20b0066009c000800d0096008c012872d0cf600dc029820f017603dc08d811115ca433c40a876700aa053c61481670402065c0cc8f1f0f3a03d422e8e2f05f619ec3968be30576087414680da80ab29942d7806c80a700dc01280230096082c01986c5004e0004867881510221ff485987e500a6)) (q (ReplayFast.packedGroup 6 0x3944f7805319d608ac03b901703ba087c1638a4524be0ad47f240778e6219ec2ca870680bf24f4043805f03c6039c531893d14d629b439580c924721cfc0bb90e100a5017e3ac91eb010d01265358087114629b200dc3e516090056496804900362864067866f14360054067801b1432012449680e723d61d5c42085dd0e46180c2d58a0c8093283c0248a0d002a25bc50b801b143216ac01e8637019e4a242a190cf102e1d5440a88030ece31842ed85d90df624b4395805f112e226403a902f23d602c405a81e301c601dc509851d1ad20d9203bc18116ee12da02fca0b003628642bf892d019e282c03b8a0d003628640078a1d0b56180441d87d5083a284201dc57d0075012650d892d142e057c067403b96e2433c37d834e806315ec39380311086215c95e8e4280631d643b6809a803700c4507846f003500c6067892d0412285c0188a1d2196205c3aa80e723d100c6007892d019e01d450b892d1436312c40b8755019e082486e401b8036282a013c5ab08a9006e50b801b019e24b492c88170eaa283445c801b019e24b403b802724b220543b381e301ca485c4f38017056a28740788998804f033c4b38b4f0465006e39487251436005650e800f800a00a43774005801e0014045400f8052009c39686e70052001407680270c9a194c39686b7002a003c00d905d00ba032c329905d0052310407681048037037435b83f70036049c02e8c410195003e00787da802b439c32980dd0d6a022400280ed0142195407b872d01d6008c1b281b900620122002c653002a0f6c3ed846f001e001430980ed004e03dc39686e70d6e1ad42248d6b0076068412582a68077111c6a140158c9a194c09680050c2603b401380f70e5a1b9c8e586b7002a03bc01d8dcf10d2111c8fb401581ee009c30991cb000a195402f80270c261cb437386b7000a03b407b910105e2111c00a811c80bf017c6ab8a5681db098c32a8029004e193432991cb19a9016e02d8060804f19343298027025a03b404540278caa1b5439689c9004e001a044c65501ee0222050c0f50e5a03ec32a89c90e3a03dc0fd80a081f703dc4bb864d0ca604540968a8513e602b49158a8281eb1adc32a80f7011204d2019c205006503c6392902c81d300a437440d180524192065c6d3238903262e98086813b01dc57a40998c2a072a032c207040a032202dc483013100c611580228053184c0148052804341ac0ef8c1e80374a7c08f401984c6006451686510cb20c7400280f100a6022c1bc8425190603b41fb80dd22c6167c00d8a65004205ec7638d6b25c204a2010c6550ca21b6c0e18687066e041200dc0f10caa194400282610db6070c343833702310066002805d013a016c18c86510cb20c7407882ef01a2032c1488031178a006c00c802100ca100c2028b15216e03748b1929f0b3d00865e2811709921acc38980210b3e2c5407d90b6806302741488279000a098c02d8319035603c45168d110caa194432c831d05da1b140748ded253e008c1b68119053608ac8b185851a8603d41d587b30f6a412c3c08259006239ba07acd43075a1ed43c080311cfe0dcc73740e980b6194404e83190daa04f436d81c5045e2c1c09b409d80b607a40748c35063219543288659000a008c09c8b0702ee03ac154822b013a03d48b181a90246097a09cc05b026f19541b64123887a022a074c05b063203a202dc05b01d2048c61a862905ce07a41488af91d5e41a2074c6b7071648bc074405b800a016c0114135969e291c717404980924d1c094c24b047a34aa02dc36500b630d45cc81770d864cf4511812880b703c407b805b0d85013e02790048037006c3274001800207da02cc00100b104ce000826a8253006c0b241238002099202dc00100b5048600d8cf8823f006c29d411b80020c2a06ac00101a904660008248822f006c65c411180021d7a087c001132d0406000823481ff000472740fb8036232207cc00124c103d600087d681e7000469e40ef803622a2076c01b0bd5037600d80dc81d7000410840db800221c206cc00110d9033e00088f08193000447740c7800223a2061c00111e9030600088fa8177000447b40ad800223f2055c001120902a600088f2814f000447240a38002238204cc00111fd0256000890281270004483408b800211f2043c00111f1020e00088ec80c7000448440618002240202ec0010589015e1de911f1719010614c80ab233d005600d86b30ca600544548b5502a900ee397846f140d007e03a806c800b184c397803b003e00145168b90800b0014020801f04e2099a002c1d7003e09c43d3801f007613cc002805d04e21cbc3098291000611dc84c82b500361ad45c2809301fe196467582f506d90016397800304e24264030805d056a001435a919b012603fc675836b0d0a2cac178400584e2000c030801f015e0014041805706ba2a640318906800b09c4030801f015e0014041c057142e018c478400584e2000c2a08061003e02bc02b80050106240448189070b02147c30f83950cce1a82041c271015e007c030800300ba0ad400280570a82018c4fc8a8f1532039403c81910b021dc469c8d0921de0dac7b08c5303a9018e03c8170800b25fc4bd88e500f20012030c01f04e21e9c84c805d056a0154001823106da33aa02ece15003f00ec0df81c50392) (q (ReplayFast.packedGroup 6 0x4e00e872b002e082c8678815102e214441a80130afa0d849564013803a005c10590cf102e1d5440a8767000601ac46588cf012626f4543802b00ea47ac009810703c6038409780510301005e00e872b00d604444a580a310ea21e44a090df007615f440b8b710d1a1d5441a85d90bb618e431e864100563d3c3bc8789129a005c48c802f26f602e407080730042051c005405f812a251c3378a768027004c5498a990e56024c86f937b102246a41f48c8912fe20144fe80af01be077c0738a7b0092109c8b891831542488c52640498be600a480b80650842166a018c6010b56018c9bd8980803f08340dd401d8092011c027820d00be007c02140038062013c02380030092017c00e80428063455c03380310126297c03c8d6c8063022404a911914b600c44a3408980aa04448ab80670a222dfc40a86fb10a22b7421580391ad9021e5cf8022810b01d449d4051829a0142041c16b0296060201dc10f0075020605680a71fbe02a201dc03b129501ee620802280ef0c24192801480df346c6fd8131200101460a280c4805701c4015402f8172307a00cc48d0f7a0f5424384852225004e0248a9902661cac00c8aa1002625fc90a881110261eb48508829005e29341c8850f0d5a0dec43d8a1b1c7a1b32017c02f00322a840498a99002625fc05b806e805f01244fe80931532004c915897e8027012401a809300322a8454c8133219e205c41a8cc513fa204c3f080130e5600a4543802f14f6014403b84272046127c4de8b9f149a1ab443986371aa2135480440778be603f401a802900a701940b64051809200d400c8aa1153204cc8678817106a33144fe8a87005e29ec2f980fd10261f840098053005202bc39d845708aa297c1e68427202e0fd480081c7038a23347e2402f8092006454c8133219e205c41a80131c31006654c8093009200d400c8015005e25fc3f389fd00a2069c8ef81ed13790146024872b012629348628f9e805f2f14240801900922a6409990cf102a1ff438d80d1150e18dc258401980922a640998a87219e20543fe802f12fe2f14277848101d218dc258803f0286014400c81d0805f012454c8035150e024c3f389fd005e2e7c5268a99012602e40248133219e204c850818f23de252a019d0cf10261f8403b8bec805f024c05c8049153204cc86788170eaa204c3f0872b0996232c4de810907d200cc01089210b5e0384071802f028e01de2ec850d08a901be5cf89bc80db084c10b8e7280d709e401f40038006297202cc00300b101a600189ba80cf000c5fd4065800603fa02fc00318e901760018fe080ab000c4a1405380061cca027c00301550136001897c8097000c51c404980062a72023c003152d01160018a908087000c4a4404180062a7a011c003004500fe001805c806f000c029400d8006022a002c2630a39000e309800d000600d4002816c801b184c0028035247a0034027824b0006184c0cf400d8006184c0244005801a00fc002846f000e00dc89492ef064900fe002846f22ae010417880050c2a11bc02a800d22ae33ac0238003006a010c4d68069056a00fa021c00508de019a020c46300090036002846f00860ad48ab81050cca003402182b50e6200142f380030c2601041934043801a00141a6846f008e26b4063800f123e26fc04e89b8801b0014006846f22ae0ae201cc07900f6028a00eca7311d50036002846f08c6455c040836c800b000c2db8613053200e40028263008e0bb42db80030c26247c063807505760a6c13f400588ee231423b8047001a0074022895f00ca0014022800d008e010c025804c8087000c086400d806a00342db80030c260a6402388d5008e16dc021805f0006184c14c89ae8087011c67581790e6216dc001861326620a64021406780aa28c201cc0470072011434a8006807316dc03380390bd22f6c2cc80990e0648941b740398b6e000c309803880cf01140bc85b70576098c1b783650e6219ec11c88b7140e0e6c87440458b6e011202fc0030c260932021c00700862352023c0030c261c642db846f04f22d7c8ab8104808b000c5a6400d8006184c006403f9e823eac118402b81c6042a001c00300be098c001cbb3007e000c01581d70c260db402a82f11ab60114231804f04960212022cec3020900fe001802b03ae2ecc30985f7008e35046a78d6d1ade341401f8289008a0a441b78d2505da04fa015c10500ce2ecc0158003145a33d2033cbb300d62ecc082833501d60352002c93d08de00744b9806f0106273c4e390dd0eaa205c625921513a600144ea405f803a044a02bce2f11a63502024cd5f19ae113c6b74005800a147201ac93d010e29ac10680c9006a01dc5378e7b00d900d6064808714d6083401a8a6321ba1d5440b808714d60834285403580ae29ac043893d08de29b40af8a6f009227bc064820d202e109c8678c89102a205c40e81df03c6038c07087670eaa017c0c38181020e299c672873f006a021c53588a71156003c5328a71099e051412a8a6912e60314033906d10b5015e2378a6d010e29ac20880c9127a083401488a707ca0fd42318421083e299c6a78d6d1ade357c0b584b9219e152c2ba85870ce2205c02b809e80ef032449e808714d608348ab8a57001e29c4392809d043230341a68ce50e7e204440b8a630cf61eb43aa810b03be) (ReplayFast.packedGroup 5 0x369440a88170ece1d54085810703c602bc0218e310302061c00a814306aa3974012804a802700d4003800521be205c3aa8107015e20d440a87671912038c0f180df002e008c01b801f00ba303410680b5007e00840068049084e114c2d5894d000e000c0148e310302061c00a8143147a004c012cc4107d50086057841100520f342288601001a15e402484631fb2206c82887bd07aa35bc80084d507923f1200fc41100ba30341068029009a25d44c0887d21be322407e881701c600d441a80310b5631841f4803d0af215d42ec80af016a0124213846308a63f6440d83f120a218ec8904005800e017403180230006001c03580c7173e030c356804f005200d46d285ab102620a43658637000a35ba00bc017003b00d400dc06300d6031c02781ab000e1e7c04380f8802f001c02e801f0069001e01b80030036011c0018007002e025453b80e701e601ac4dc894700ea47ac58287530e9e1d441f28767216642845418083029621ec5458a4917564a0c97d8087179a07d49018c2c802f001c0d58095002e251c0128075001e445402b400f801e000a00dc00f1535005e04a801700ea251a00bc003000e03cc04a8a83128e052c00d8a3717c205a400b817e8037003c54d801b1ad22a2a00dc14b01e6020c3b187650ffe201485080cd10f62a3c6108a48800f00dc03589b9000625ec0078095128e01d400d912b000e098c1b28d410f16066c00e8023185a0cbc02c401d812a08240238a7721ba2c143a983e50ece2eac8be8a8a803725ec00d8003003a098c03e851c803b006c001800f153602544a380750052029430c401b8036000c4a3809500ea007454580210f562184017800704c60d8c8548ce1047e33ba00ec01b00d626e4001897b012a251c03a82ef19da1084941401b800601ac4dc897b128e025403a8a830412011c0a1801d05de4384941801b14ed00760a18a8b0042218442087ab128e05ac176806b0006003c04a820900ea0514017917d000e1d8c13183630ffe350451b801d2412025c339402f808e01ac4dc800312f6003c54d8723069a2f8400984d114921ab403b86371f5e00d2010c06b1372000c4bd8095128e082403a80290ed61d5c8be8be100260fac08380af00f5007654d86ad008e1c8c01a85ab0c061b2c37d81f2802705bc0b981211cb9000e0098095000608244a3400380262a0c54c806b012a007400184110042251c03a845b06c2017c0038a8b07ea098c6a0802f10aa1dac3ab807f030d00be4a3809500ea06241b0845b0cde01542be86910d2618f433583ad0f664be46ac40218026251c0098a831532025403a814b19d2005e3b481c10069)))) (q (q (ReplayFast.packedGroup 4 0x1cc00c914e80130004003805d008201140048427000e013c009902f0085004e01a8029015e00340118011823603f40294009800e013c10690cb102e1d54408880522e2077c8f48042800b15e42d4860080030014000800900f20212004c001000a00e405d4001800a001c014806b0012004c000804f018e044401a90cf0b56204c94587e10496115422b8427079a41340b6400180460014038807300ea001c106801300220024265805d005201ac0008919008621d448f893f21be0e9c40980e1006a1f842d5845508ae00cc21383cd024a405c0b683f90241004e009800480230014008801380c601d44a640118046001c00e81ab000a00d401f8161173e0402004c0090045002e02e804100c6227c4ff40098012001401a800b0036029a005c07500210026002802d000e01ac00581110146031c0318b9f01861ab402780d901b606ac01a8da50b5631848a28811103a4a2c43985d90bb60e5c3d68579015a18ec3bd87790e8e1e9405f8009011a023c04880d305aa0dfa005c29b005a0174106807500e2040c2888811102e1eb441a894d008621d443c891f173e24e41d886ad006a16ac63080b10c0221cc2ec85db0af2250431d87790f22002c12d8193017a04ac1bf4005800e000c014806b002e00141068023006e007c00980690082) (ReplayFast.packedGroup 3 0x1ba005c0090002001c02e802900d6437c40888170fca20143aa800d137e002c54a8035085229f40098427002202bc817894c8027083402e9183149e49fc4a686a723d6077c269400d8012001c000806b000a26dc106805d21be46a44fb8817106a00d47308a75001a02bc8178944801b00d401481e100210016004800721be205c41a8005041a1d5401588130fc22044402805d006e10440148035007e31842d585d90bb600f40118013001a00d42d590df102220142088017016202d40088427099a127c1e18019094e22ca00bc5ab1bf5004e2d5820d18c2176c2ec80af0522009c91383e908ae01b41e0843103be)) (q (ReplayFast.packedGroup 2 0x428440888050006018c03080a724fa064435580ad193a016c00a80a3042a03e49b1808106aa02a2004c00700ba00040058509102e20d440988290fc2018c03086ab00d6031c0048037000600a401a85ab0c061b2c01185dd0c6e030400684270166009c72580af1881003607e9017002214741fb8421015e) (q (ReplayFast.packedGroup 1 0x2532000c0090002001c02e90d90a22205c3aa8003000a25e4540800b128900160028002801701d406b91e88007001c02e800921b2000428888131052) (ReplayFast.packedGroup 0 0x1e000c003805d0012436428888170eaa00044c08a890016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30179 : (runProg 6 (evenMask 217) (s30179,get4 s30179 0) p30179).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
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
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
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
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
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
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h32 h44 h46 h76 h82 h84 h88 h94 h96 h102 h104 h106 h108 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30179 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3718,(R (R (R Z7844 u44 44) u46 46) u108 108),(R u1 Z3 1)⟩,⟨(R u79 Z757 79),(R (R Z5477 u102 102) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1808,Z6402,Z1808,Z1808⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7034 u116 116),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4147 u32 32) u96 96),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1084,(R (R (R Z5733 u32 32) u96 96) u106 106),Z1084,Z1084⟩,⟨Z2083,(R Z6615 u46 46),Z2083,Z2083⟩,⟨(R u127 Z3061 127),(R (R Z7224 u82 82) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z353,(R (R Z4854 u32 32) u96 96),Z353,Z353⟩,⟨Z1298,Z5990,Z1298,Z1298⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6755 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3248 127),Z7356,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z5147 u32 32) u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1490,(R Z6176 u82 82),Z1490,Z1490⟩,⟨(R u20 Z2667 20),Z6885,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3493,(R (R (R Z7678 u44 44) u46 46) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3767,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z889,(R Z5556 u102 102),Z889,Z889⟩,⟨(R u104 Z1851 104),Z6456,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2932 49),Z7097,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4470 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1154 u24 24),(R (R Z5752 u32 32) u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2133 u106 106),(R (R (R Z6675 u44 44) u46 46) u108 108),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z7247 u82 82) u94 94),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4942 u76 76),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R (R Z1336 u82 82) u94 94),Z6023,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u113 Z2525 113),Z6783,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),Z7421,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z657 79),Z5337,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1518,(R Z6211 u82 82),Z1518,Z1518⟩,⟨Z2753,(R (R Z6914 u82 82) u116 116),Z2753,Z2753⟩,⟨Z3559,(R (R (R (R Z7723 u44 44) u46 46) u94 94) u108 108),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3831,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z978 20),(R (R Z5621 u102 102) u112 112),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z1918 u102 102),(R (R (R Z6516 u44 44) u94 94) u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2979,(R (R Z7158 u44 44) u108 108),Z2979,Z2979⟩⟩,⟨⟨Z270,(R (R (R Z4538 u32 32) u96 96) u112 112),Z270,Z270⟩,⟨(R (R u88 Z1232 88) u96 96),(R (R Z5803 u102 102) u112 112),(R (R u88 Z1232 88) u96 96),(R (R u88 Z1232 88) u96 96)⟩,⟨(R Z2236 u108 108),(R Z6706 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3166 127),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z455,(R (R (R (R Z5005 u32 32) u76 76) u96 96) u106 106),Z455,Z455⟩,⟨Z1387,(R (R Z6083 u44 44) u108 108),Z1387,Z1387⟩,⟨(R u49 Z2542 49),(R (R (R Z6834 u44 44) u94 94) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,(R (R Z7481 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z708,(R Z5373 u102 102),Z708,Z708⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6248,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2788,(R Z6943 u116 116),Z2788,Z2788⟩,⟨Z3635,(R (R (R Z7759 u44 44) u46 46) u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3878,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1052,(R (R Z5716 u32 32) u96 96),Z1052,Z1052⟩,⟨(R Z2002 u40 40),Z6562,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z3015 u106 106),(R (R Z7184 u46 46) u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u15 Z302 15),(R (R (R Z4740 u32 32) u76 76) u96 96),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1280,Z5891,Z1280,Z1280⟩,⟨Z2339,(R Z6731 u82 82),Z2339,Z2339⟩,⟨Z3224,Z7301,Z3224,Z3224⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5084 u112 112),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u20 Z1414 20),Z6138,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2596 49),(R Z6860 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3420,(R (R Z7640 u94 94) u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z734 15),(R Z5414 u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1762 u106 106),(R Z6308 u94 94),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u63 Z2826 63),Z6995,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3672,(R Z7795 u116 116),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3737,(R (R Z7848 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R u15 Z763 15),(R Z5525 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1813,Z6412,Z1813,Z1813⟩,⟨(R u104 Z2888 104),(R Z7047 u82 82),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4272 u32 32) u96 96),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1094,(R (R (R Z5737 u32 32) u96 96) u106 106),Z1094,Z1094⟩,⟨Z2095,Z6624,Z2095,Z2095⟩,⟨Z3071,(R Z7229 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4858 u32 32) u96 96),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1302,Z5995,Z1302,Z1302⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R Z6761 u82 82) u116 116),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u127 Z3252 127),Z7361,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z5174 u106 106) u112 112),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1494 u94 94),(R (R Z6190 u82 82) u94 94),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2707 49),(R (R Z6896 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3517,(R (R Z7682 u46 46) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3774,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z960,(R Z5569 u106 106),Z960,Z960⟩,⟨Z1873,Z6472,Z1873,Z1873⟩,⟨(R u113 Z2947 113),(R Z7107 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4518 u32 32) u96 96) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1161 88),(R Z5759 u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2145,(R (R (R Z6680 u44 44) u108 108) u116 116),Z2145,Z2145⟩,⟨(R u63 Z3125 63),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4951 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1362,(R Z6035 u82 82),Z1362,Z1362⟩,⟨(R u113 Z2529 113),Z6791,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3270 63),Z7432,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z669,(R (R Z5352 u32 32) u96 96),Z669,Z669⟩,⟨(R Z1522 u32 32),(R (R (R Z6216 u44 44) u82 82) u108 108),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨Z2764,Z6919,Z2764,Z2764⟩,⟨Z3575,(R (R (R Z7727 u46 46) u94 94) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3847,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z985 20),(R (R (R Z5659 u32 32) u96 96) u112 112),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1923,(R Z6528 u94 94),Z1923,Z1923⟩,⟨Z2989,(R (R (R Z7164 u44 44) u108 108) u116 116),Z2989,Z2989⟩⟩,⟨⟨Z275,(R (R Z4544 u32 32) u96 96),Z275,Z275⟩,⟨Z1239,(R (R Z5813 u102 102) u112 112),Z1239,Z1239⟩,⟨Z2241,Z6715,Z2241,Z2241⟩,⟨Z3195,(R (R (R (R Z7284 u44 44) u82 82) u108 108) u116 116),Z3195,Z3195⟩⟩,⟨⟨Z471,(R (R (R Z5009 u32 32) u76 76) u96 96),Z471,Z471⟩,⟨Z1392,Z6095,Z1392,Z1392⟩,⟨(R u49 Z2546 49),(R Z6838 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3375,(R (R Z7573 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z5383 u102 102) u106 106),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6256,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2797,Z6974,Z2797,Z2797⟩,⟨Z3642,(R (R Z7763 u46 46) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3882,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1059,(R (R (R Z5720 u32 32) u96 96) u102 102),Z1059,Z1059⟩,⟨(R u104 Z2009 104),Z6571,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3019 63),(R Z7190 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4788 u32 32) u96 96),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1286,Z5960,Z1286,Z1286⟩,⟨Z2344,Z6738,Z2344,Z2344⟩,⟨(R Z3228 u94 94),Z7322,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z518 15),(R Z5111 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z6151 u44 44) u108 108),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u113 Z2632 113),Z6873,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3436,Z7644,Z3436,Z3436⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5432 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1783,Z6314,Z1783,Z1783⟩,⟨(R u127 Z2841 127),Z7000,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3683,(R (R Z7810 u44 44) u108 108),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z5535 u32 32) u96 96) u106 106),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1818,(R (R Z6432 u44 44) u108 108),Z1818,Z1818⟩,⟨(R u88 Z2900 88),Z7058,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u1 Z200 1),Z4296,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1105 88),(R (R Z5744 u32 32) u96 96),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2105,(R Z6658 u46 46),Z2105,Z2105⟩,⟨(R Z3095 u44 44),(R (R Z7235 u82 82) u116 116),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4879 u112 112),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1306,(R (R Z6010 u44 44) u108 108),Z1306,Z1306⟩,⟨(R (R Z2479 u40 40) u44 44),Z6767,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3256 127),(R Z7385 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z622 15),Z5313,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1499,(R Z6196 u82 82),Z1499,Z1499⟩,⟨(R u113 Z2732 113),(R Z6902 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3525,(R Z7689 u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3816,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z964 u84 84),(R (R Z5598 u32 32) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1880,(R Z6482 u116 116),Z1880,Z1880⟩,⟨(R u113 Z2956 113),(R Z7127 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z251,(R (R Z4524 u32 32) u96 96),Z251,Z251⟩,⟨Z1181,(R Z5775 u112 112),Z1181,Z1181⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z6687 u44 44) u108 108),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u127 Z3151 127),(R Z7256 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4975 u76 76) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1370,Z6051,Z1370,Z1370⟩,⟨(R u113 Z2533 113),Z6819,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3295 127),(R Z7442 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z693 u46 46),(R (R Z5365 u32 32) u96 96),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6223 u82 82) u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2773,(R (R Z6927 u44 44) u108 108),Z2773,Z2773⟩,⟨Z3596,(R (R Z7736 u44 44) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u20 Z996 20) u24 24),(R (R Z5676 u102 102) u112 112),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z1943,Z6547,Z1943,Z1943⟩,⟨Z2998,(R Z7171 u116 116),Z2998,Z2998⟩⟩,⟨⟨Z290,(R (R Z4548 u32 32) u96 96),Z290,Z290⟩,⟨Z1254,(R Z5828 u112 112),Z1254,Z1254⟩,⟨(R Z2318 u46 46),Z6721,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3203 u46 46),(R (R Z7288 u46 46) u82 82),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨Z478,(R (R (R Z5022 u76 76) u102 102) u106 106),Z478,Z478⟩,⟨Z1397,Z6110,Z1397,Z1397⟩,⟨(R u49 Z2550 49),(R Z6844 u46 46),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3393,(R (R Z7592 u44 44) u108 108),Z3393,Z3393⟩⟩,⟨⟨(R Z722 u94 94),(R Z5387 u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1734,Z6272,Z1734,Z1734⟩,⟨(R Z2803 u102 102),Z6980,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3649,(R Z7767 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),(R (R Z4007 u32 32) u96 96),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1071,(R (R (R Z5724 u32 32) u96 96) u102 102),Z1071,Z1071⟩,⟨(R u104 Z2063 104),(R Z6587 u46 46),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u63 Z3030 63),(R (R Z7199 u82 82) u116 116),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4815 u32 32) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1290,Z5966,Z1290,Z1290⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z6746,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3234 63),Z7333,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5138 u32 32) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1447,Z6162,Z1447,Z1447⟩,⟨(R u113 Z2636 113),(R (R Z6877 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3455,Z7650,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5456 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1788,(R (R Z6331 u44 44) u108 108),Z1788,Z1788⟩,⟨(R u127 Z2850 127),Z7014,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3699,(R (R (R Z7833 u44 44) u46 46) u108 108),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5539 u32 32) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1834,Z6448,Z1834,Z1834⟩,⟨(R u49 Z2920 49),Z7066,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4379 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R (R Z5748 u32 32) u96 96) u112 112),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2121,Z6667,Z2121,Z2121⟩,⟨Z3110,(R (R (R (R Z7243 u44 44) u82 82) u94 94) u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u104 Z394 104),(R (R (R Z4910 u32 32) u76 76) u96 96),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1318,(R Z6015 u46 46),Z1318,Z1318⟩,⟨(R u49 Z2518 49),(R Z6776 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3260 127),(R (R Z7391 u44 44) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5329 u32 32) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1508,(R Z6202 u82 82),Z1508,Z1508⟩,⟨(R u113 Z2743 113),(R Z6907 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3542,(R Z7695 u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3827,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z969,(R (R Z5605 u32 32) u96 96),Z969,Z969⟩,⟨Z1896,(R Z6495 u94 94),Z1896,Z1896⟩,⟨Z2968,(R Z7134 u116 116),Z2968,Z2968⟩⟩,⟨⟨Z262,(R (R Z4532 u32 32) u96 96),Z262,Z262⟩,⟨(R u88 Z1224 88),(R (R Z5792 u102 102) u112 112),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R Z2214 u44 44),(R Z6698 u46 46),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3162 127),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4991 u32 32) u76 76) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1377,Z6067,Z1377,Z1377⟩,⟨(R u113 Z2537 113),(R Z6826 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,(R Z7458 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R Z697 u46 46),(R (R (R Z5369 u32 32) u96 96) u112 112),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6232 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2778,(R Z6935 u94 94),Z2778,Z2778⟩,⟨Z3613,(R Z7744 u46 46),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1045,(R (R (R Z5710 u32 32) u96 96) u106 106),Z1045,Z1045⟩,⟨Z1977,(R Z6554 u46 46),Z1977,Z1977⟩,⟨Z3009,(R (R Z7177 u82 82) u94 94),Z3009,Z3009⟩⟩,⟨⟨(R Z297 u102 102),Z4584,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1262,(R (R Z5849 u106 106) u112 112),Z1262,Z1262⟩,⟨Z2328,(R Z6727 u46 46),Z2328,Z2328⟩,⟨Z3214,(R Z7292 u82 82),Z3214,Z3214⟩⟩,⟨⟨Z502,(R (R Z5032 u76 76) u112 112),Z502,Z502⟩,⟨Z1404,Z6131,Z1404,Z1404⟩,⟨(R u113 Z2575 113),(R Z6853 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3399,(R (R Z7625 u44 44) u108 108),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5399 u106 106) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1754,Z6288,Z1754,Z1754⟩,⟨(R u63 Z2808 63),(R (R Z6988 u46 46) u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3665,(R (R Z7789 u44 44) u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R (R Z4079 u32 32) u76 76) u96 96),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1076,(R (R Z5729 u32 32) u96 96),Z1076,Z1076⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),Z6596,(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨(R u127 Z3050 127),(R Z7218 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4850 u32 32) u96 96) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1294,Z5982,Z1294,Z1294⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R Z6751 u82 82),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3239 63),Z7341,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5143 u32 32) u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1455,Z6168,Z1455,Z1455⟩,⟨(R u20 Z2660 20),(R Z6881 u116 116),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3465,(R (R Z7662 u44 44) u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5460 u32 32) u96 96) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1798,Z6343,Z1798,Z1798⟩,⟨Z2860,(R (R (R Z7028 u44 44) u108 108) u116 116),Z2860,Z2860⟩,⟨Z3706,(R (R Z7837 u46 46) u116 116),Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,(R (R (R Z7845 u44 44) u46 46) u108 108),(R u1 Z4 1)⟩,⟨(R u15 Z759 15),Z5509,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1809,(R Z6408 u94 94),Z1809,Z1809⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7035 u116 116),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4148 u32 32) u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1085,(R (R (R (R Z5734 u32 32) u96 96) u106 106) u112 112),Z1085,Z1085⟩,⟨Z2084,(R Z6618 u116 116),Z2084,Z2084⟩,⟨(R u127 Z3062 127),(R Z7226 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z354,(R (R (R Z4855 u32 32) u96 96) u112 112),Z354,Z354⟩,⟨Z1299,Z5991,Z1299,Z1299⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6756 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),(R (R Z7357 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z5153 u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1491,(R Z6182 u82 82),Z1491,Z1491⟩,⟨Z2668,Z6891,Z2668,Z2668⟩,⟨Z3495,(R (R (R Z7679 u44 44) u108 108) u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3769,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,(R Z5558 u102 102),Z917,Z917⟩,⟨(R u104 Z1857 104),Z6460,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2940 113),Z7099,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4472 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1156 88),(R (R Z5754 u102 102) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2134 u106 106),(R (R (R Z6676 u44 44) u46 46) u108 108),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7248 u82 82),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4943 u76 76) u102 102),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R (R Z1339 u82 82) u94 94),Z6024,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u113 Z2526 113),Z6784,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),(R Z7423 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z658 79),Z5339,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1519,(R Z6212 u82 82),Z1519,Z1519⟩,⟨Z2755,(R Z6915 u82 82),Z2755,Z2755⟩,⟨Z3560,(R (R (R (R Z7724 u44 44) u94 94) u108 108) u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3832,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z979 20),(R (R Z5653 u32 32) u96 96),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R Z1919 u102 102),(R (R Z6519 u46 46) u94 94),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2981,(R Z7159 u46 46),Z2981,Z2981⟩⟩,⟨⟨Z271,(R (R (R Z4539 u32 32) u96 96) u112 112),Z271,Z271⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5807 u102 102) u112 112),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R Z2237 u108 108),Z6712,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3175,(R (R Z7279 u46 46) u82 82),Z3175,Z3175⟩⟩,⟨⟨Z459,(R (R (R Z5006 u32 32) u76 76) u96 96),Z459,Z459⟩,⟨Z1388,(R (R Z6084 u44 44) u108 108),Z1388,Z1388⟩,⟨(R u49 Z2543 49),(R (R Z6835 u46 46) u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,(R Z7486 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z710,Z5379,Z710,Z710⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6250 u94 94),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2790,Z6969,Z2790,Z2790⟩,⟨Z3637,(R (R (R Z7760 u44 44) u108 108) u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1053,(R (R (R Z5717 u32 32) u96 96) u102 102),Z1053,Z1053⟩,⟨(R u104 Z2004 104),Z6563,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z3016 u106 106),(R (R Z7185 u82 82) u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4742 u76 76) u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1282,(R (R Z5934 u44 44) u108 108),Z1282,Z1282⟩,⟨Z2340,Z6732,Z2340,Z2340⟩,⟨(R Z3225 u94 94),(R Z7304 u116 116),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z510 u106 106),Z5086,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1424,Z6139,Z1424,Z1424⟩,⟨(R u49 Z2597 49),Z6861,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3432,(R Z7641 u94 94),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z735 15),Z5417,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6310,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u127 Z2834 127),(R (R Z6996 u44 44) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3675,(R (R Z7803 u44 44) u108 108),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R (R Z7849 u46 46) u116 116),(R u1 Z18 1)⟩,⟨(R u15 Z765 15),(R (R Z5532 u32 32) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1814,Z6419,Z1814,Z1814⟩,⟨(R u88 Z2889 88),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z194,(R Z4278 u102 102),Z194,Z194⟩,⟨Z1095,(R (R (R Z5739 u32 32) u96 96) u112 112),Z1095,Z1095⟩,⟨Z2096,Z6628,Z2096,Z2096⟩,⟨Z3086,(R Z7230 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4859 u102 102),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1303,Z5998,Z1303,Z1303⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R Z6762 u82 82),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨(R u127 Z3253 127),(R (R Z7372 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z618,(R Z5175 u106 106),Z618,Z618⟩,⟨(R Z1495 u94 94),(R (R Z6192 u82 82) u94 94),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2719 49),Z6899,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3521,(R Z7683 u46 46),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z35,Z3794,Z35,Z35⟩,⟨Z961,Z5585,Z961,Z961⟩,⟨Z1874,(R (R Z6473 u44 44) u108 108),Z1874,Z1874⟩,⟨(R u113 Z2952 113),(R (R Z7113 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4519 u32 32) u96 96) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1162 88),(R Z5760 u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2146,(R (R Z6682 u44 44) u108 108),Z2146,Z2146⟩,⟨(R u63 Z3127 63),(R (R Z7253 u46 46) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4955 u32 32) u76 76) u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1364,(R Z6036 u82 82),Z1364,Z1364⟩,⟨(R u113 Z2530 113),(R (R Z6813 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3272 63),(R (R (R Z7439 u44 44) u94 94) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z671,(R Z5354 u102 102),Z671,Z671⟩,⟨Z1525,(R (R Z6218 u46 46) u82 82),Z1525,Z1525⟩,⟨Z2767,Z6920,Z2767,Z2767⟩,⟨Z3578,(R (R Z7728 u46 46) u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3848,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z986 20),(R (R Z5660 u32 32) u96 96),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1930,Z6538,Z1930,Z1930⟩,⟨Z2990,(R (R Z7165 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨Z281,(R (R Z4545 u32 32) u96 96),Z281,Z281⟩,⟨Z1242,(R Z5814 u102 102),Z1242,Z1242⟩,⟨Z2295,Z6716,Z2295,Z2295⟩,⟨(R Z3198 u46 46),(R (R (R Z7285 u44 44) u82 82) u108 108),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z472,(R (R (R Z5010 u32 32) u76 76) u96 96),Z472,Z472⟩,⟨Z1393,(R Z6102 u82 82),Z1393,Z1393⟩,⟨(R u49 Z2547 49),Z6840,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3378,Z7577,Z3378,Z3378⟩⟩,⟨⟨Z719,(R Z5384 u102 102),Z719,Z719⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6262,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2800 u102 102),(R (R Z6977 u44 44) u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3644,(R Z7764 u46 46),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1064,(R (R (R (R Z5721 u32 32) u96 96) u102 102) u112 112),Z1064,Z1064⟩,⟨(R u104 Z2010 104),Z6579,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3023 63),(R (R Z7191 u82 82) u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4789,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1287,(R Z5962 u82 82),Z1287,Z1287⟩,⟨Z2345,Z6742,Z2345,Z2345⟩,⟨(R Z3229 u94 94),Z7324,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z519 15),Z5112,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z6152 u44 44) u108 108),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2633 113),(R (R (R Z6874 u44 44) u46 46) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3437,(R (R Z7647 u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5443 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1785,Z6319,Z1785,Z1785⟩,⟨(R u127 Z2846 127),(R Z7006 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3684,(R (R Z7812 u46 46) u116 116),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5536 u32 32) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1821,(R Z6438 u116 116),Z1821,Z1821⟩,⟨(R u104 (R u88 Z2901 88) 104),Z7062,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4326 u32 32) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1106 88),(R (R Z5745 u32 32) u96 96),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2107,(R Z6660 u46 46),Z2107,Z2107⟩,⟨(R Z3096 u44 44),(R Z7236 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4885 u106 106) u112 112),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1307,(R (R Z6011 u44 44) u108 108),Z1307,Z1307⟩,⟨(R u49 Z2510 49),(R Z6768 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),Z7387,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z630 15),Z5315,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1505,(R Z6198 u82 82),Z1505,Z1505⟩,⟨(R u113 Z2733 113),(R Z6904 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3528,(R (R (R Z7692 u44 44) u94 94) u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3817,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z965 u84 84),(R (R (R Z5599 u32 32) u96 96) u102 102),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1892,(R Z6483 u116 116),Z1892,Z1892⟩,⟨(R u113 Z2958 113),Z7129,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z256,(R (R (R Z4525 u32 32) u96 96) u106 106),Z256,Z256⟩,⟨(R u88 Z1211 88),(R Z5779 u112 112),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z6688 u44 44) u108 108),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u127 Z3152 127),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4976 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1371,Z6054,Z1371,Z1371⟩,⟨(R u113 Z2534 113),Z6820,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R (R Z3316 u96 96) u112 112),Z7444,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R Z694 u46 46),(R (R (R Z5366 u32 32) u96 96) u106 106),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6226 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2775,(R Z6929 u116 116),Z2775,Z2775⟩,⟨Z3598,Z7739,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1023,(R Z5683 u112 112),Z1023,Z1023⟩,⟨(R (R Z1945 u40 40) u46 46),Z6548,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨Z3002,(R Z7173 u82 82),Z3002,Z3002⟩⟩,⟨⟨Z294,(R (R Z4550 u32 32) u96 96),Z294,Z294⟩,⟨Z1256,(R (R Z5839 u106 106) u112 112),Z1256,Z1256⟩,⟨(R Z2319 u46 46),Z6722,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3208,(R (R Z7289 u46 46) u82 82),Z3208,Z3208⟩⟩,⟨⟨Z483,(R (R (R Z5025 u76 76) u102 102) u112 112),Z483,Z483⟩,⟨Z1398,Z6112,Z1398,Z1398⟩,⟨(R u49 Z2551 49),Z6846,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3394,(R (R Z7600 u44 44) u108 108),Z3394,Z3394⟩⟩,⟨⟨(R Z723 u94 94),(R Z5388 u102 102),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1735,(R (R Z6276 u44 44) u108 108),Z1735,Z1735⟩,⟨(R Z2804 u102 102),(R Z6982 u94 94),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3651,Z7768,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),(R (R Z4008 u32 32) u96 96),(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1072,(R (R (R Z5725 u32 32) u96 96) u106 106),Z1072,Z1072⟩,⟨(R u104 Z2066 104),(R Z6590 u116 116),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z3037 63),(R Z7200 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4827 u32 32) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1291,Z5968,Z1291,Z1291⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z6747,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3235 63),(R (R Z7338 u44 44) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5139 u32 32) u96 96) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1452,Z6163,Z1452,Z1452⟩,⟨(R Z2645 u116 116),(R (R Z6878 u46 46) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3458,(R (R Z7655 u44 44) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5457 u32 32) u96 96) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1789,(R Z6334 u46 46),Z1789,Z1789⟩,⟨(R u127 Z2852 127),(R (R Z7022 u44 44) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3701,(R (R (R Z7834 u44 44) u108 108) u116 116),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5540 u32 32) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z6450 u94 94),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u49 Z2921 49),Z7067,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4380 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1129,(R (R (R Z5749 u32 32) u96 96) u112 112),Z1129,Z1129⟩,⟨Z2122,Z6668,Z2122,Z2122⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R (R Z7244 u46 46) u82 82) u94 94),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4912 u76 76) u102 102),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1324,(R Z6018 u116 116),Z1324,Z1324⟩,⟨(R u49 Z2521 49),Z6777,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3261 127),(R (R Z7392 u46 46) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z5331 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1509,(R Z6203 u82 82),Z1509,Z1509⟩,⟨(R u113 Z2744 113),(R Z6909 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3543,(R (R Z7702 u94 94) u116 116),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3828,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z972 20),(R (R Z5606 u32 32) u96 96),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1897,(R Z6503 u94 94),Z1897,Z1897⟩,⟨Z2971,Z7135,Z2971,Z2971⟩⟩,⟨⟨Z263,(R (R Z4534 u32 32) u96 96),Z263,Z263⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R (R Z5798 u102 102) u106 106) u112 112),(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨Z2229,(R Z6700 u46 46),Z2229,Z2229⟩,⟨(R u127 Z3163 127),(R (R Z7268 u46 46) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5002 u32 32) u76 76) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1381,Z6071,Z1381,Z1381⟩,⟨(R u113 Z2538 113),Z6827,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3321,Z7466,Z3321,Z3321⟩⟩,⟨⟨Z702,(R (R Z5370 u32 32) u96 96),Z702,Z702⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6234,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2779,Z6936,Z2779,Z2779⟩,⟨Z3620,(R (R Z7754 u44 44) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3873,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1046,(R (R (R Z5713 u32 32) u96 96) u112 112),Z1046,Z1046⟩,⟨Z1989,(R Z6555 u46 46),Z1989,Z1989⟩,⟨(R Z3012 u106 106),(R Z7178 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4606 u102 102) u112 112),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1264,(R Z5853 u112 112),Z1264,Z1264⟩,⟨Z2329,(R Z6728 u116 116),Z2329,Z2329⟩,⟨Z3215,Z7294,Z3215,Z3215⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R Z5038 u76 76) u106 106) u112 112),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u20 Z1408 20),Z6132,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6854,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3412,(R (R Z7626 u44 44) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z730 15),(R Z5401 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1759 u102 102) u106 106),Z6290,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u63 Z2811 63),(R (R Z6989 u94 94) u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3668,(R (R Z7790 u44 44) u108 108),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R (R Z4080 u32 32) u76 76) u96 96),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1081,(R (R Z5730 u32 32) u96 96),Z1081,Z1081⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6607,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u127 Z3051 127),(R Z7219 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4851 u32 32) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1295,Z5983,Z1295,Z1295⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6752 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3241 63),(R (R (R Z7348 u44 44) u94 94) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z568,(R (R (R Z5144 u32 32) u96 96) u112 112),Z568,Z568⟩,⟨Z1470,(R Z6170 u82 82),Z1470,Z1470⟩,⟨Z2664,(R Z6882 u116 116),Z2664,Z2664⟩,⟨Z3467,(R Z7663 u46 46),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5461 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1799,Z6344,Z1799,Z1799⟩,⟨Z2870,(R (R Z7029 u44 44) u108 108),Z2870,Z2870⟩,⟨Z3708,(R Z7839 u46 46),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,(R (R (R Z7846 u44 44) u108 108) u116 116),(R u1 Z5 1)⟩,⟨(R u15 Z760 15),(R (R Z5510 u32 32) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1811,Z6410,Z1811,Z1811⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7042 u82 82) u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4267,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1086,(R (R (R Z5735 u32 32) u96 96) u106 106),Z1086,Z1086⟩,⟨Z2089,(R Z6619 u116 116),Z2089,Z2089⟩,⟨(R u127 Z3063 127),(R (R Z7227 u82 82) u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4856 u32 32) u96 96),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1300,Z5992,Z1300,Z1300⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),(R Z7359 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z5161 u102 102) u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1492,(R Z6186 u82 82),Z1492,Z1492⟩,⟨Z2700,Z6893,Z2700,Z2700⟩,⟨Z3496,(R (R Z7680 u44 44) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3771,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z922 20),Z5561,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6464,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u113 Z2943 113),(R (R Z7102 u44 44) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4516 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1158 88),(R (R Z5757 u102 102) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2135,(R (R (R Z6678 u44 44) u108 108) u116 116),Z2135,Z2135⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7249 u82 82),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z406,(R Z4949 u76 76),Z406,Z406⟩,⟨(R (R Z1340 u82 82) u94 94),Z6028,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u113 Z2527 113),(R (R Z6788 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3267 63),Z7426,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z659 79),Z5340,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1520,(R (R (R Z6214 u44 44) u82 82) u108 108),Z1520,Z1520⟩,⟨Z2761,(R Z6916 u82 82),Z2761,Z2761⟩,⟨Z3561,(R (R (R Z7725 u44 44) u94 94) u108 108),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3842,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z980 20),(R (R (R Z5654 u32 32) u96 96) u102 102),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1920 u102 102),(R (R Z6522 u94 94) u116 116),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2984,(R Z7160 u116 116),Z2984,Z2984⟩⟩,⟨⟨Z272,(R (R (R Z4540 u32 32) u96 96) u112 112),Z272,Z272⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R Z5811 u102 102) u112 112),(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R u88 (R Z1234 u84 84) 88) u96 96)⟩,⟨(R Z2238 u108 108),Z6713,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3177,(R Z7282 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z463,(R (R (R Z5007 u32 32) u76 76) u96 96),Z463,Z463⟩,⟨Z1389,(R Z6090 u116 116),Z1389,Z1389⟩,⟨(R u49 Z2544 49),(R (R Z6836 u94 94) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,(R Z7487 u116 116),Z3327,Z3327⟩⟩,⟨⟨Z712,Z5381,Z712,Z712⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6252 u94 94),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2792,(R Z6971 u94 94),Z2792,Z2792⟩,⟨Z3639,(R (R Z7761 u44 44) u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1057,(R (R (R (R Z5718 u32 32) u96 96) u102 102) u106 106),Z1057,Z1057⟩,⟨(R u104 Z2006 104),Z6566,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z3017 u106 106),(R Z7186 u82 82),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4757 u32 32) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1283,(R Z5943 u116 116),Z1283,Z1283⟩,⟨Z2342,Z6733,Z2342,Z2342⟩,⟨(R Z3226 u94 94),Z7305,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5091 u32 32) u96 96),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z6147,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2598 49),(R (R Z6869 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3433,(R Z7642 u94 94),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z738 15),Z5419,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1765,Z6311,Z1765,Z1765⟩,⟨(R u127 Z2837 127),(R Z6997 u46 46),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3680,(R (R (R Z7808 u44 44) u46 46) u108 108),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3741,(R (R Z7850 u46 46) u116 116),(R u65 Z19 65)⟩,⟨(R u15 Z767 15),(R (R (R Z5533 u32 32) u96 96) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1815,(R (R Z6430 u44 44) u108 108),Z1815,Z1815⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z7050 u82 82) u116 116),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u1 Z195 1),Z4284,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1096,(R (R Z5740 u32 32) u96 96),Z1096,Z1096⟩,⟨Z2102,(R (R Z6655 u44 44) u108 108),Z2102,Z2102⟩,⟨(R Z3092 u44 44),(R (R (R Z7233 u44 44) u82 82) u108 108),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4864 u112 112),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1304,Z6006,Z1304,Z1304⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z6763 u82 82),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u127 Z3254 127),Z7375,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z5179 u112 112),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1496 u94 94),(R Z6194 u82 82),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2727 113),Z6900,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3522,(R Z7685 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3810,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z962,(R (R Z5587 u32 32) u96 96),Z962,Z962⟩,⟨Z1875,(R (R Z6474 u44 44) u108 108),Z1875,Z1875⟩,⟨(R u113 Z2953 113),Z7117,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z244,(R (R (R Z4520 u32 32) u96 96) u102 102),Z244,Z244⟩,⟨Z1168,(R (R Z5770 u106 106) u112 112),Z1168,Z1168⟩,⟨Z2156,(R (R Z6683 u44 44) u108 108),Z2156,Z2156⟩,⟨(R u63 Z3128 63),(R (R Z7254 u82 82) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4968 u32 32) u76 76) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1366,Z6038,Z1366,Z1366⟩,⟨(R u113 Z2531 113),Z6817,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3291 127),(R (R Z7440 u46 46) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z679,(R (R Z5363 u32 32) u96 96),Z679,Z679⟩,⟨(R Z1526 u32 32),(R (R Z6219 u46 46) u82 82),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2768,Z6922,Z2768,Z2768⟩,⟨Z3589,(R (R Z7730 u94 94) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3849,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u20 Z990 20),(R (R Z5661 u32 32) u96 96),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1931,Z6539,Z1931,Z1931⟩,⟨Z2992,(R (R Z7166 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨Z284,(R (R Z4546 u32 32) u96 96),Z284,Z284⟩,⟨Z1248,(R (R Z5819 u106 106) u112 112),Z1248,Z1248⟩,⟨(R Z2316 u46 46),Z6719,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3200 u46 46),(R (R (R Z7286 u44 44) u82 82) u108 108),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z474,(R (R (R Z5011 u32 32) u76 76) u96 96),Z474,Z474⟩,⟨Z1394,Z6106,Z1394,Z1394⟩,⟨(R u49 Z2548 49),Z6842,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3380,(R (R (R Z7583 u44 44) u94 94) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R Z720 u94 94),(R Z5385 u102 102),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1712,Z6264,Z1712,Z1712⟩,⟨Z2801,(R Z6978 u46 46),Z2801,Z2801⟩,⟨Z3645,(R Z7765 u46 46),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4005 u32 32) u96 96),Z139,Z139⟩,⟨Z1065,(R (R (R Z5722 u32 32) u96 96) u102 102),Z1065,Z1065⟩,⟨Z2029,(R (R Z6583 u44 44) u108 108),Z2029,Z2029⟩,⟨(R u63 Z3024 63),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4790 u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1288,(R Z5963 u82 82),Z1288,Z1288⟩,⟨Z2347,(R (R Z6743 u44 44) u108 108),Z2347,Z2347⟩,⟨(R u63 Z3232 63),Z7330,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5116 u32 32) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z6155 u46 46),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2634 113),(R (R (R Z6875 u44 44) u108 108) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3439,(R Z7648 u46 46),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5454 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1786,Z6326,Z1786,Z1786⟩,⟨(R u127 Z2847 127),(R (R Z7011 u44 44) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3686,(R Z7813 u46 46),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5537 u32 32) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1822,Z6443,Z1822,Z1822⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z7063 u44 44) u108 108),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4328 u32 32) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1112,(R (R Z5746 u32 32) u96 96),Z1112,Z1112⟩,⟨Z2108,(R Z6662 u116 116),Z2108,Z2108⟩,⟨(R Z3097 u44 44),(R Z7237 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4890 u112 112),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1308,(R (R Z6012 u44 44) u108 108),Z1308,Z1308⟩,⟨(R u49 Z2511 49),(R (R Z6774 u44 44) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3258 127),(R (R (R Z7389 u44 44) u108 108) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5316 u32 32) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1506,(R Z6199 u82 82),Z1506,Z1506⟩,⟨(R u113 Z2738 113),(R Z6905 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3536,(R (R Z7693 u46 46) u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5601 u32 32) u96 96) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1893,Z6490,Z1893,Z1893⟩,⟨Z2961,(R (R Z7132 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨Z260,(R (R (R Z4528 u32 32) u96 96) u106 106),Z260,Z260⟩,⟨(R u88 Z1212 88),Z5787,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2189,(R (R Z6691 u46 46) u116 116),Z2189,Z2189⟩,⟨(R u127 Z3153 127),(R (R Z7261 u46 46) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4978 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1375,(R Z6059 u94 94),Z1375,Z1375⟩,⟨(R u113 Z2535 113),(R (R Z6824 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,(R (R Z7448 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z695 u46 46),(R (R Z5367 u32 32) u96 96),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6228 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2776,Z6930,Z2776,Z2776⟩,⟨Z3602,Z7740,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3863,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1025,(R Z5698 u112 112),Z1025,Z1025⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R Z6551 u44 44) u108 108),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨Z3004,(R Z7175 u82 82),Z3004,Z3004⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4552 u32 32) u96 96),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1259,(R (R Z5843 u106 106) u112 112),Z1259,Z1259⟩,⟨Z2326,Z6723,Z2326,Z2326⟩,⟨Z3209,(R (R Z7290 u82 82) u116 116),Z3209,Z3209⟩⟩,⟨⟨Z484,(R (R Z5026 u76 76) u102 102),Z484,Z484⟩,⟨(R u20 Z1402 20),Z6118,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u113 Z2572 113),Z6847,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3395,(R (R (R Z7623 u44 44) u46 46) u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z726 15),(R Z5389 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1736,(R Z6282 u116 116),Z1736,Z1736⟩,⟨(R Z2805 u102 102),(R Z6984 u94 94),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3654,(R (R (R Z7787 u44 44) u46 46) u108 108),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R (R Z4077 u32 32) u76 76) u96 96),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1074,(R (R Z5727 u32 32) u96 96),Z1074,Z1074⟩,⟨(R u104 Z2075 104),Z6594,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u127 Z3045 127),(R Z7215 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4838 u32 32) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1292,Z5970,Z1292,Z1292⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6748 u82 82),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3237 63),(R Z7339 u46 46),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5140 u32 32) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1453,Z6164,Z1453,Z1453⟩,⟨(R u20 Z2654 20),(R Z6879 u46 46),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3460,(R Z7657 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5458 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1796,(R Z6336 u46 46),Z1796,Z1796⟩,⟨Z2855,Z7026,Z2855,Z2855⟩,⟨Z3703,(R (R Z7835 u44 44) u108 108),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3764,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5541 u32 32) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z6452 u94 94),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u49 Z2927 49),Z7095,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4426 u32 32) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1151 u24 24),(R (R Z5750 u32 32) u96 96),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2130 u106 106),Z6670,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3119 u116 116),(R (R (R Z7245 u82 82) u94 94) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4917 u76 76) u112 112),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1330,(R Z6019 u116 116),Z1330,Z1330⟩,⟨(R u49 Z2522 49),Z6780,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3263 127),(R Z7395 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z648 79),Z5332,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1510,(R Z6204 u82 82),Z1510,Z1510⟩,⟨(R u113 Z2745 113),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3553,(R (R Z7708 u46 46) u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3829,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z973 20),(R (R Z5607 u32 32) u96 96),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1911,(R (R (R Z6514 u44 44) u94 94) u108 108),Z1911,Z1911⟩,⟨Z2977,(R (R Z7147 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨Z267,(R (R Z4536 u32 32) u96 96),Z267,Z267⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R Z5799 u102 102) u106 106),(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨Z2230,(R Z6702 u116 116),Z2230,Z2230⟩,⟨(R u127 Z3164 127),(R (R Z7269 u82 82) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R (R Z5003 u32 32) u76 76) u96 96) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1382,Z6079,Z1382,Z1382⟩,⟨(R u113 Z2540 113),(R Z6829 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3322,(R (R (R Z7479 u44 44) u46 46) u108 108),Z3322,Z3322⟩⟩,⟨⟨Z704,(R (R Z5371 u32 32) u96 96),Z704,Z704⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6242,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2781,(R (R Z6941 u44 44) u108 108),Z2781,Z2781⟩,⟨Z3632,(R Z7755 u46 46),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1048,(R (R Z5714 u32 32) u96 96),Z1048,Z1048⟩,⟨Z1990,(R Z6558 u116 116),Z1990,Z1990⟩,⟨Z3013,(R Z7180 u82 82),Z3013,Z3013⟩⟩,⟨⟨(R Z299 u102 102),(R Z4678 u112 112),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1265,(R Z5870 u112 112),Z1265,Z1265⟩,⟨Z2330,Z6729,Z2330,Z2330⟩,⟨Z3217,(R Z7296 u94 94),Z3217,Z3217⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5055 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u20 Z1409 20),Z6135,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2594,Z6855,Z2594,Z2594⟩,⟨Z3417,(R Z7631 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z731 15),(R Z5408 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1760 u102 102) u106 106),Z6292,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u63 Z2814 63),(R Z6990 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3670,(R Z7792 u46 46),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z174,(R (R Z4145 u32 32) u96 96),Z174,Z174⟩,⟨Z1082,(R (R Z5731 u32 32) u96 96),Z1082,Z1082⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R Z6611 u44 44) u108 108),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u127 Z3056 127),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4852 u32 32) u96 96) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1296,Z5984,Z1296,Z1296⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6753 u82 82) u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3244 63),(R (R Z7349 u46 46) u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z579,(R (R Z5145 u32 32) u96 96),Z579,Z579⟩,⟨Z1471,(R Z6172 u82 82),Z1471,Z1471⟩,⟨(R u20 Z2665 20),Z6883,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3488,Z7665,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5462 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1800,Z6346,Z1800,Z1800⟩,⟨(R Z2880 u40 40),(R (R Z7031 u46 46) u116 116),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3710,(R Z7841 u116 116),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3735,(R (R (R Z7847 u44 44) u108 108) u116 116),(R u1 Z8 1)⟩,⟨(R u15 Z762 15),(R (R Z5521 u32 32) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1812,Z6411,Z1812,Z1812⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7043 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4270 u32 32) u96 96),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1093,(R (R (R Z5736 u32 32) u96 96) u106 106),Z1093,Z1093⟩,⟨Z2090,Z6623,Z2090,Z2090⟩,⟨Z3068,(R Z7228 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4857 u32 32) u96 96),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1301,Z5994,Z1301,Z1301⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6760 u46 46) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3251 127),Z7360,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z5168 u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1493,(R Z6187 u82 82),Z1493,Z1493⟩,⟨(R u49 Z2706 49),Z6895,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3510,(R (R Z7681 u44 44) u108 108),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3773,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z934,(R (R Z5568 u106 106) u112 112),Z934,Z934⟩,⟨Z1871,Z6470,Z1871,Z1871⟩,⟨(R u113 Z2946 113),Z7106,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4517 u32 32) u96 96) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1159 88),(R Z5758 u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2144,(R (R (R Z6679 u44 44) u108 108) u116 116),Z2144,Z2144⟩,⟨Z3124,(R Z7251 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z414 1),(R Z4950 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,(R Z6034 u82 82),Z1341,Z1341⟩,⟨(R u113 Z2528 113),(R Z6790 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3269 63),(R (R Z7429 u44 44) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5341 u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1521 u32 32),(R (R (R Z6215 u44 44) u82 82) u108 108),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2762,Z6917,Z2762,Z2762⟩,⟨Z3572,(R (R (R Z7726 u44 44) u94 94) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3845,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z984 20),(R (R (R Z5656 u32 32) u96 96) u106 106),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z1922 u102 102),(R Z6527 u94 94),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2987,(R (R (R Z7163 u44 44) u46 46) u108 108),Z2987,Z2987⟩⟩,⟨⟨Z273,(R (R Z4542 u32 32) u96 96),Z273,Z273⟩,⟨Z1235,(R (R Z5812 u102 102) u112 112),Z1235,Z1235⟩,⟨(R Z2240 u108 108),(R Z6714 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3192,(R (R (R (R Z7283 u44 44) u46 46) u82 82) u108 108),Z3192,Z3192⟩⟩,⟨⟨Z466,(R (R (R (R Z5008 u32 32) u76 76) u96 96) u112 112),Z466,Z466⟩,⟨Z1390,(R Z6091 u116 116),Z1390,Z1390⟩,⟨(R u49 Z2545 49),(R Z6837 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3372,(R Z7567 u94 94),Z3372,Z3372⟩⟩,⟨⟨Z715,(R Z5382 u102 102),Z715,Z715⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6255,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2794,Z6972,Z2794,Z2794⟩,⟨Z3641,(R (R Z7762 u44 44) u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1058,(R (R (R Z5719 u32 32) u96 96) u102 102),Z1058,Z1058⟩,⟨(R u104 Z2007 104),Z6568,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3018,(R Z7187 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z309 15),(R Z4764 u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1285,Z5955,Z1285,Z1285⟩,⟨Z2343,(R Z6737 u94 94),Z2343,Z2343⟩,⟨(R Z3227 u94 94),Z7306,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z512,(R (R Z5104 u32 32) u96 96),Z512,Z512⟩,⟨(R (R Z1442 u84 84) u96 96),Z6148,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u49 Z2610 49),(R Z6870 u46 46),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3434,Z7643,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5420 u32 32) u96 96),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1770,Z6312,Z1770,Z1770⟩,⟨(R u127 Z2840 127),(R Z6998 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3682,(R (R (R Z7809 u44 44) u108 108) u116 116),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R Z7852 u116 116),(R u65 Z20 65)⟩,⟨(R u79 Z786 79),(R (R Z5534 u32 32) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1817,(R (R Z6431 u44 44) u108 108),Z1817,Z1817⟩,⟨(R u104 Z2899 104),(R Z7052 u82 82),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u1 Z199 1),Z4292,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1100 u24 24),(R (R (R Z5743 u32 32) u96 96) u112 112),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2104,(R (R Z6656 u44 44) u108 108),Z2104,Z2104⟩,⟨(R Z3094 u44 44),(R (R Z7234 u46 46) u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4873 u102 102),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1305,Z6007,Z1305,Z1305⟩,⟨(R (R Z2478 u40 40) u46 46),Z6764,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u127 Z3255 127),(R (R Z7383 u44 44) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z5183 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1497 u94 94),(R Z6195 u82 82),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2731 113),(R Z6901 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3524,(R Z7688 u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3813,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z963,(R Z5589 u102 102),Z963,Z963⟩,⟨Z1879,(R (R Z6476 u44 44) u108 108),Z1879,Z1879⟩,⟨(R u113 Z2955 113),(R (R (R Z7123 u44 44) u94 94) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z247,(R (R Z4522 u32 32) u96 96),Z247,Z247⟩,⟨Z1174,Z5774,Z1174,Z1174⟩,⟨(R (R Z2158 u44 44) u46 46),(R (R Z6684 u44 44) u108 108),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u63 Z3140 63),(R Z7255 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4970 u76 76) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,Z6043,Z1369,Z1369⟩,⟨(R u113 Z2532 113),(R Z6818 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),(R (R Z7441 u94 94) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z688,(R (R (R Z5364 u32 32) u96 96) u102 102),Z688,Z688⟩,⟨Z1553,(R (R Z6222 u82 82) u116 116),Z1553,Z1553⟩,⟨Z2769,Z6924,Z2769,Z2769⟩,⟨Z3595,(R (R Z7731 u94 94) u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨(R (R u20 Z991 20) u24 24),(R (R Z5662 u32 32) u96 96),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z1934,Z6540,Z1934,Z1934⟩,⟨Z2995,(R Z7169 u46 46),Z2995,Z2995⟩⟩,⟨⟨Z287,(R (R Z4547 u32 32) u96 96),Z287,Z287⟩,⟨Z1251,(R Z5824 u112 112),Z1251,Z1251⟩,⟨(R Z2317 u46 46),(R Z6720 u94 94),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R Z3201 u46 46),(R (R (R Z7287 u46 46) u82 82) u116 116),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z475,(R (R Z5012 u76 76) u102 102),Z475,Z475⟩,⟨(R u20 Z1396 20),Z6108,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u49 Z2549 49),(R (R Z6843 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3392,(R Z7587 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z5386 u102 102) u112 112),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1723,Z6270,Z1723,Z1723⟩,⟨(R Z2802 u102 102),(R Z6979 u116 116),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3647,(R Z7766 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4006 u32 32) u96 96),Z141,Z141⟩,⟨Z1070,(R (R (R Z5723 u32 32) u96 96) u102 102),Z1070,Z1070⟩,⟨(R u104 Z2062 104),(R (R Z6584 u44 44) u108 108),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u63 Z3025 63),(R (R Z7198 u46 46) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4795 u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1289,(R Z5964 u82 82),Z1289,Z1289⟩,⟨Z2384,(R Z6745 u116 116),Z2384,Z2384⟩,⟨(R u63 Z3233 63),Z7331,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5127 u32 32) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z6158 u116 116),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2635 113),(R (R Z6876 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3452,(R Z7649 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5455 u32 32) u96 96) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1787,(R (R Z6330 u44 44) u108 108),Z1787,Z1787⟩,⟨(R u127 Z2849 127),(R Z7012 u46 46),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3697,(R Z7815 u116 116),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3761,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5538 u32 32) u96 96) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1828,Z6444,Z1828,Z1828⟩,⟨Z2912,(R Z7065 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4377 u32 32) u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 Z1118 88),(R (R (R Z5747 u32 32) u96 96) u112 112),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2109,(R Z6663 u116 116),Z2109,Z2109⟩,⟨Z3101,(R (R Z7238 u82 82) u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u88 Z393 88),(R Z4894 u112 112),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1317,(R Z6014 u46 46),Z1317,Z1317⟩,⟨(R u49 Z2515 49),(R Z6775 u46 46),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3259 127),(R (R Z7390 u44 44) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z645 79),Z5328,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1507,(R Z6200 u82 82),Z1507,Z1507⟩,⟨(R u113 Z2739 113),(R (R Z6906 u82 82) u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3539,(R (R Z7694 u94 94) u116 116),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5604 u32 32) u96 96) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1894,Z6492,Z1894,Z1894⟩,⟨Z2965,(R Z7133 u46 46),Z2965,Z2965⟩⟩,⟨⟨Z261,(R (R Z4530 u32 32) u96 96),Z261,Z261⟩,⟨(R u88 Z1218 88),(R Z5791 u102 102),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2212 u44 44),(R Z6695 u46 46),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3154 127),(R (R Z7262 u82 82) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4980 u32 32) u76 76) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1376,Z6063,Z1376,Z1376⟩,⟨(R u113 Z2536 113),(R Z6825 u46 46),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,(R Z7450 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R Z696 u46 46),(R (R Z5368 u32 32) u96 96),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6230 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2777,Z6934,Z2777,Z2777⟩,⟨Z3604,(R (R Z7743 u44 44) u108 108),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3864,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1044,(R (R (R Z5708 u32 32) u96 96) u102 102),Z1044,Z1044⟩,⟨(R (R Z1950 u40 40) u46 46),(R (R Z6552 u44 44) u108 108),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨Z3006,(R Z7176 u82 82),Z3006,Z3006⟩⟩,⟨⟨(R Z296 u102 102),Z4580,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1260,(R (R Z5847 u106 106) u112 112),Z1260,Z1260⟩,⟨Z2327,(R (R Z6726 u44 44) u108 108),Z2327,Z2327⟩,⟨Z3211,(R (R Z7291 u82 82) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z491,(R (R Z5028 u76 76) u102 102),Z491,Z491⟩,⟨(R u20 Z1403 20),Z6130,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2573 113),(R (R Z6851 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3397,(R (R (R Z7624 u44 44) u108 108) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z727 15),(R Z5393 u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1737,Z6286,Z1737,Z1737⟩,⟨Z2806,(R (R (R Z6987 u44 44) u94 94) u108 108),Z2806,Z2806⟩,⟨Z3661,(R (R (R Z7788 u44 44) u108 108) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z159,(R (R (R Z4078 u32 32) u76 76) u96 96),Z159,Z159⟩,⟨Z1075,(R (R (R Z5728 u32 32) u96 96) u112 112),Z1075,Z1075⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),Z6595,(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨(R u127 Z3049 127),(R (R Z7216 u82 82) u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4849 u32 32) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1293,Z5978,Z1293,Z1293⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6749 u82 82),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3238 63),(R Z7340 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5141 u32 32) u96 96) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1454,Z6166,Z1454,Z1454⟩,⟨(R u20 Z2656 20),(R Z6880 u46 46),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3463,Z7658,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5459 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1797,(R Z6338 u116 116),Z1797,Z1797⟩,⟨Z2859,(R (R (R Z7027 u44 44) u46 46) u108 108),Z2859,Z2859⟩,⟨Z3704,(R (R Z7836 u44 44) u108 108),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3765,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5552 u102 102) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1845 104),Z6454,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2930 49),(R Z7096 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4428 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1153 u24 24),(R (R Z5751 u32 32) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2131 u106 106),Z6672,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3120 u108 108),(R (R Z7246 u82 82) u94 94),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u104 Z397 104),(R (R (R Z4941 u32 32) u76 76) u96 96),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R (R Z1335 u82 82) u94 94),Z6022,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u49 Z2524 49),(R Z6782 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3264,(R Z7396 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z656 79),Z5335,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1517,(R Z6210 u82 82),Z1517,Z1517⟩,⟨Z2750,(R (R Z6913 u46 46) u82 82),Z2750,Z2750⟩,⟨Z3557,(R Z7710 u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z974 20),(R (R Z5618 u102 102) u106 106),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1912,(R (R (R Z6515 u44 44) u94 94) u108 108),Z1912,Z1912⟩,⟨Z2978,Z7150,Z2978,Z2978⟩⟩,⟨⟨Z268,(R (R (R Z4537 u32 32) u96 96) u112 112),Z268,Z268⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z5802 u102 102),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2235,(R Z6703 u116 116),Z2235,Z2235⟩,⟨(R u127 Z3165 127),(R Z7270 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5004 u32 32) u76 76) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1383,(R (R Z6082 u44 44) u108 108),Z1383,Z1383⟩,⟨Z2541,(R Z6830 u94 94),Z2541,Z2541⟩,⟨Z3324,(R (R (R Z7480 u44 44) u108 108) u116 116),Z3324,Z3324⟩⟩,⟨⟨Z706,(R (R Z5372 u32 32) u96 96),Z706,Z706⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6246,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2783,(R Z6942 u46 46),Z2783,Z2783⟩,⟨Z3633,(R Z7756 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1051,(R (R Z5715 u32 32) u96 96),Z1051,Z1051⟩,⟨(R Z2001 u40 40),(R Z6559 u116 116),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3014 u106 106),(R (R (R Z7183 u44 44) u82 82) u108 108),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z300,(R Z4735 u76 76),Z300,Z300⟩,⟨Z1273,Z5872,Z1273,Z1273⟩,⟨Z2338,Z6730,Z2338,Z2338⟩,⟨Z3220,Z7297,Z3220,Z3220⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5077 u32 32) u96 96),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1410,Z6136,Z1410,Z1410⟩,⟨(R u49 Z2595 49),(R (R Z6858 u44 44) u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3418,(R (R (R Z7638 u44 44) u94 94) u108 108),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z732 15),(R Z5412 u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1761 u102 102),Z6300,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u63 Z2815 63),Z6992,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3671,(R Z7794 u116 116),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4146 u32 32) u96 96),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1083,(R (R (R Z5732 u32 32) u96 96) u106 106),Z1083,Z1083⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R Z6612 u44 44) u108 108),(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨(R u127 Z3057 127),(R (R Z7223 u46 46) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z349,(R (R Z4853 u32 32) u96 96),Z349,Z349⟩,⟨Z1297,(R Z5987 u94 94),Z1297,Z1297⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6754 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3247 63),(R (R Z7350 u94 94) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z586,(R (R Z5146 u32 32) u96 96),Z586,Z586⟩,⟨Z1473,(R Z6174 u82 82),Z1473,Z1473⟩,⟨(R u20 Z2666 20),(R Z6884 u82 82),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3491,(R (R Z7673 u44 44) u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5463 u32 32) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1801,Z6348,Z1801,Z1801⟩,⟨(R Z2881 u24 24),(R Z7032 u46 46),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3716,(R (R (R (R Z7843 u44 44) u46 46) u108 108) u116 116),Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30179 ok30179)
