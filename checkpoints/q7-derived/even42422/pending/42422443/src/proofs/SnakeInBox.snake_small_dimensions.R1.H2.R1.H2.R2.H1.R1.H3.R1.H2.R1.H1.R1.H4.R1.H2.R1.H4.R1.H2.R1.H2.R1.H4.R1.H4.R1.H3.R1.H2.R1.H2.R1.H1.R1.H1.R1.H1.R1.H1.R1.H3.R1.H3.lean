import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s30837 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195235) (lf 134148203970640) (lf 57349)) (node (lf 15101075617) (lf 107764958093380) (lf 15101075617) (lf 15101075617)) (node (lf 12470512453668972429395) (lf 122608700489796) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 140753663541484) (lf 891813891221798932) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5033385995) (lf 123154966773776) (lf 5033385995) (lf 5033385995)) (node (lf 8781505959233624260750) (lf 945832893937762316) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804250415255) (lf 134153237332048) (lf 135804250415255) (lf 135804250415255)) (node (lf 9298289549712696230074) (lf 1044932977064558628) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570453523) (lf 138549740404776) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124558541550665770) (lf 111057050353700) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 106390194929471084095471648) (lf 765686706262540296) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3219847) (lf 9002983976757023670310) (lf 3219847) (lf 3219847))) (node (node (lf 14698373275) (lf 131956428636256) (lf 14698373275) (lf 14698373275)) (node (lf 1468220762757849094) (lf 882803389875388466) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 131957033582820) (lf 9002677717688710758412) (lf 131957033582820) (lf 131957033582820)) (node (lf 3440955) (lf 134152767570000) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583082487942) (lf 105015709597704) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1089990970819895442) (lf 1004413780866187334) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 16577880243) (lf 9002857866071852417044) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321394720907) (lf 105563585773596) (lf 86321394720907) (lf 86321394720907)) (node (lf 3959840787) (lf 747678908379611156) (lf 3959840787) (lf 3959840787)) (node (lf 123709622509781) (lf 122610042765400) (lf 123709622509781) (lf 123709622509781)) (node (lf 141304224653501) (lf 972880879511109668) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 172037) (lf 102266795671606) (lf 172037) (lf 172037)) (node (lf 68723839311931) (lf 129749620613156) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925351) (lf 747672310303211528) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 1098979476094484530) (lf 3326221) (lf 3326221))) (node (node (lf 103914654638221) (lf 116562057658446) (lf 103914654638221) (lf 103914654638221)) (node (lf 12175328519692063694858) (lf 122607492628530) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16040943787) (lf 1044936278015803404) (lf 16040943787) (lf 16040943787)) (node (lf 3211591) (lf 8707746011679214305340) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1006706695) (lf 3539325) (lf 1006706695) (lf 1006706695)) (node (lf 128104447402121) (lf 74773166784520) (lf 128104447402121) (lf 128104447402121)) (node (lf 64327403610181) (lf 111063492853834) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135041812513980628) (lf 945837291782946836) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 11745239183) (lf 138548935098396) (lf 11745239183) (lf 11745239183)) (node (lf 4093943829) (lf 105013293219860) (lf 4093943829) (lf 4093943829)) (node (lf 1126021967331868826) (lf 134155384815708) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2105583) (lf 118753162035236) (lf 2105583) (lf 2105583))) (node (node (lf 5838921751) (lf 138550948364346) (lf 5838921751) (lf 5838921751)) (node (lf 138551351550108) (lf 1004418176765280294) (lf 138551351550108) (lf 138551351550108)) (node (lf 16443580645) (lf 846751502105542664) (lf 16443580645) (lf 16443580645)) (node (lf 3408159) (lf 9002956961756329164850) (lf 3408159) (lf 3408159))) (node (node (lf 86441664369572614215221262) (lf 138553095848026) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129755929673868) (lf 12348809296) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175177957) (lf 9002983962463372509196) (lf 16175177957) (lf 16175177957)) (node (lf 3211601) (lf 1062957271447371844) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1122313) (lf 105562780467216) (lf 1122313) (lf 1122313)) (node (lf 128655344124075) (lf 765688908842614796) (lf 128655344124075) (lf 128655344124075)) (node (lf 134704738771093) (lf 1099000918181838922) (lf 134704738771093) (lf 134704738771093)) (node (lf 1693418338862825560) (lf 972868784883023908) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 5435957257) (lf 1376296) (lf 5435957257) (lf 5435957257)) (node (lf 100617327796375) (lf 1098983322371915796) (lf 100617327796375) (lf 100617327796375)) (node (lf 12839492372788973043740) (lf 630578720796672008) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8658067521) (lf 1099008059235991588) (lf 8658067521) (lf 8658067521))) (node (node (lf 1261056276323008520) (lf 117661569302606) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 1153027620231119008) (lf 891806191083634730) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577798375) (lf 1098953083654373384) (lf 16577798375) (lf 16577798375)) (node (lf 3506479) (lf 945864785747656774) (lf 3506479) (lf 3506479))) (node (node (lf 1318945) (lf 8043744303011894837332) (lf 1318945) (lf 1318945)) (node (lf 1071978770998018190) (lf 1004413780195098684) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8855513644349823500462) (lf 7969741118750436147220) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3440987) (lf 972886377337913414) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 155655) (lf 3342691) (lf 972892974407680082) (lf 155655)) (node (lf 10847144912193109426215) (lf 127556167467103) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 12470512453668972421138) (lf 1004421477313478724) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 8255348851) (lf 972878684514615316) (lf 8255348851) (lf 8255348851))) (node (node (lf 11476770955) (lf 8855364976076177129488) (lf 11476770955) (lf 11476770955)) (node (lf 4362461201) (lf 1004421473555382284) (lf 4362461201) (lf 4362461201)) (node (lf 9076798002144061571222) (lf 1004421478253002834) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329366109) (lf 107764488110116) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013707411) (lf 8855446054063609479208) (lf 12013707411) (lf 12013707411)) (node (lf 138001394393267) (lf 115461539381284) (lf 138001394393267) (lf 138001394393267)) (node (lf 140752589668512) (lf 882780298319003656) (lf 140752589668512) (lf 140752589668512)) (node (lf 3293443) (lf 882798990822244394) (lf 3293443) (lf 3293443))) (node (node (lf 51129237020685) (lf 8855364992568851546158) (lf 51129237020685) (lf 51129237020685)) (node (lf 127008023109831) (lf 1004411580500721714) (lf 127008023109831) (lf 127008023109831)) (node (lf 131957033582760) (lf 828753600296828940) (lf 131957033582760) (lf 131957033582760)) (node (lf 3408193) (lf 1098993770148298834) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 2751782949) (lf 1004410478170505224) (lf 2751782949) (lf 2751782949)) (node (lf 48933972369477) (lf 1004418178912763974) (lf 48933972369477) (lf 48933972369477)) (node (lf 9224480056519836713138) (lf 8707745989688981749780) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731940485) (lf 117658213859356) (lf 9731940485) (lf 9731940485)) (node (lf 133603213598867) (lf 801722103908155412) (lf 133603213598867) (lf 133603213598867)) (node (lf 14564376788) (lf 1062968266563772504) (lf 14564376788) (lf 14564376788)) (node (lf 1153060609606975676) (lf 1098981670956531748) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 117108525670533) (lf 116560447045686) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362575901) (lf 134155384815652) (lf 4362575901) (lf 4362575901)) (node (lf 1876069) (lf 8707610875103090622472) (lf 1876069) (lf 1876069)) (node (lf 3424531) (lf 846774592655032370) (lf 3424531) (lf 3424531))) (node (node (lf 846764701413228692) (lf 131955220676686) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15772377291) (lf 1062972119552196658) (lf 15772377291) (lf 15772377291)) (node (lf 9224444023324234301610) (lf 7969840193544191967244) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342663) (lf 1098981670956695612) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4765048839) (lf 3506559) (lf 4765048839) (lf 4765048839)) (node (lf 127554691580040) (lf 1044957718224109576) (lf 127554691580040) (lf 127554691580040)) (node (lf 51132995510293) (lf 1004418179181199434) (lf 51132995510293) (lf 51132995510293)) (node (lf 974903) (lf 8707836061681529323540) (lf 974903) (lf 974903))) (node (node (lf 11745222791) (lf 8265096193911231774748) (lf 11745222791) (lf 11745222791)) (node (lf 1387141673934684180) (lf 945837291984273428) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 68725987057755) (lf 1099005860212703327) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056431) (lf 134148203872292) (lf 2056431) (lf 2056431))) (node (node (lf 14429642887) (lf 117660629778496) (lf 14429642887) (lf 14429642887)) (node (lf 516143) (lf 1044957720237375526) (lf 516143) (lf 516143)) (node (lf 16443547845) (lf 882780299124572168) (lf 16443547845) (lf 16443547845)) (node (lf 3178789) (lf 1098976173398655026) (lf 3178789) (lf 3178789))) (node (node (lf 1564833) (lf 7896161339924160348238) (lf 1564833) (lf 1564833)) (node (lf 61028331806795) (lf 122610043519064) (lf 61028331806795) (lf 61028331806795)) (node (lf 1957999) (lf 801722100888141844) (lf 1957999) (lf 1957999)) (node (lf 3342673) (lf 8707809066472044118084) (lf 3342673) (lf 3342673)))) (node (node (node (lf 92918464454791) (lf 117657408552976) (lf 92918464454791) (lf 92918464454791)) (node (lf 1433647) (lf 105015709630476) (lf 1433647) (lf 1433647)) (node (lf 1098997070630109332) (lf 118760074313808) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8389615707) (lf 1098969576328445988) (lf 8389615707) (lf 8389615707))) (node (node (lf 720655664502898824) (lf 119858042454056) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653869361651826838) (lf 122606955348004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778331) (lf 666607514057605128) (lf 778331) (lf 778331)) (node (lf 8657969249) (lf 972878685722574886) (lf 8657969249) (lf 8657969249))) (node (node (lf 3959644179) (lf 138552290541646) (lf 3959644179) (lf 3959644179)) (node (lf 178127595151364) (lf 93464864358442) (lf 178127595151364) (lf 178127595151364)) (node (lf 16040911015) (lf 9002983960264349253640) (lf 16040911015) (lf 16040911015)) (node (lf 3326257) (lf 1098987173078532166) (lf 3326257) (lf 3326257))) (node (node (lf 6509830173) (lf 8855446078252865290324) (lf 6509830173) (lf 6509830173)) (node (lf 62127843434513) (lf 1004421476776607804) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722695761) (lf 7231889370199221420052) (lf 62129722695761) (lf 62129722695761)) (node (lf 3277149) (lf 111056849076298) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 1062968266563747928) (lf 1138821)) (node (lf 96218610196615) (lf 1004384089891045384) (lf 96218610196615) (lf 96218610196615)) (node (lf 133605361361107) (lf 1044942872669577284) (lf 133605361361107) (lf 133605361361107)) (node (lf 8255332435) (lf 1098979474081218580) (lf 8255332435) (lf 8255332435))) (node (node (lf 13624500363) (lf 8265123208911926280208) (lf 13624500363) (lf 13624500363)) (node (lf 7583834153) (lf 1044912086343999500) (lf 7583834153) (lf 7583834153)) (node (lf 5973401685) (lf 1044950569250971730) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658419772) (lf 115461069619236) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12013756563) (lf 1425454) (lf 12013756563) (lf 12013756563)) (node (lf 138001260109979) (lf 118753631862820) (lf 138001260109979) (lf 138001260109979)) (node (lf 942181) (lf 972852292208590856) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 9002893906963499352106) (lf 3178761) (lf 3178761))) (node (node (lf 85837127537679366701088780) (lf 113262583201856) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 126457663250566) (lf 97862910869554) (lf 126457663250566) (lf 126457663250566)) (node (lf 7315742763) (lf 8707664920497642422284) (lf 7315742763) (lf 7315742763)) (node (lf 3547567) (lf 1098997068683182168) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3506553) (lf 4630814725) (lf 4630814725)) (node (lf 7046766631) (lf 909801897895477256) (lf 7046766631) (lf 7046766631)) (node (lf 64327672045651) (lf 1044943978019749958) (lf 64327672045651) (lf 64327672045651)) (node (lf 958549) (lf 909808494763917332) (lf 958549) (lf 958549))) (node (node (lf 1171471) (lf 138548935098396) (lf 1171471) (lf 1171471)) (node (lf 133053390676114) (lf 1004406080929234964) (lf 133053390676114) (lf 133053390676114)) (node (lf 51133398278219) (lf 1099000919121363032) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056887) (lf 107758314094628) (lf 1056887) (lf 1056887))) (node (node (lf 954848892909928580) (lf 131953610063926) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115557187741) (lf 122607895887910) (lf 106115557187741) (lf 106115557187741)) (node (lf 7047258149) (lf 7969795155348894924808) (lf 7047258149) (lf 7047258149)) (node (lf 3490073) (lf 9002893911361545863218) (lf 3490073) (lf 3490073))) (node (node (lf 270359) (lf 123159530176596) (lf 270359) (lf 270359)) (node (lf 15906463941) (lf 105015978426428) (lf 15906463941) (lf 15906463941)) (node (lf 1639371844329750628) (lf 945832893065330700) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3260747) (lf 9003074060844199149628) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11208302727) (lf 8043483056850111528976) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 1098953083654496264) (lf 1400875) (lf 1400875)) (node (lf 119311307530437) (lf 111057050501194) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781975) (lf 1098959680724238356) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140973581) (lf 8855419025868775440412) (lf 1140973581) (lf 1140973581)) (node (lf 1499191) (lf 1004421474092253204) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 5460866824533992112136) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023615) (lf 1044953867785797668) (lf 2023615) (lf 2023615))) (node (node (lf 2214764553) (lf 138551351017536) (lf 2214764553) (lf 2214764553)) (node (lf 1564847) (lf 860285396771553322) (lf 1564847) (lf 1564847)) (node (lf 7986815079) (lf 8707745983091911983112) (lf 7986815079) (lf 7986815079)) (node (lf 3326245) (lf 972880885953790012) (lf 3326245) (lf 3326245))) (node (node (lf 1564827) (lf 8043744299713359953998) (lf 1564827) (lf 1564827)) (node (lf 100949364644900102929465358) (lf 129757338861676) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194343) (lf 81369229459476) (lf 16175194343) (lf 16175194343)) (node (lf 3277139) (lf 8707836088069808390212) (lf 3277139) (lf 3277139)))) (node (node (node (lf 756683911430455428) (lf 138548129792016) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 96218744414351) (lf 891817738975625228) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106587207) (lf 6376095824) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599019) (lf 93464662720548) (lf 16980599019) (lf 16980599019))) (node (node (lf 87970662170760) (lf 95668786282536) (lf 87970662170760) (lf 87970662170760)) (node (lf 105565532897448) (lf 105015977410596) (lf 105565532897448) (lf 105565532897448)) (node (lf 1827035) (lf 7453151213295266594824) (lf 1827035) (lf 1827035)) (node (lf 17249050849) (lf 8560136018197622521894) (lf 17249050849) (lf 17249050849))) (node (node (lf 10537361555) (lf 131955623329876) (lf 10537361555) (lf 10537361555)) (node (lf 14295801989) (lf 122606955757610) (lf 14295801989) (lf 14295801989)) (node (lf 9076870068535266164902) (lf 666609713080860684) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359031) (lf 111063023190090) (lf 3359031) (lf 3359031))) (node (node (lf 4362346513) (lf 9298140915524447191126) (lf 4362346513) (lf 4362346513)) (node (lf 1513271052884099088) (lf 1099000917242314812) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7584194641) (lf 6936777493816350752788) (lf 7584194641) (lf 7584194641)) (node (lf 3375457) (lf 8707836091368343273546) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204363) (lf 3244397) (lf 1099005860212703324) (lf 1204363)) (node (lf 100617059360903) (lf 1004393985495842824) (lf 100617059360903) (lf 100617059360903)) (node (lf 133605092909203) (lf 1098986069003329604) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846332147) (lf 7748479269057321205780) (lf 16846332147) (lf 16846332147))) (node (node (lf 1206973497100812292) (lf 8855193845887406506012) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1369155862459121680) (lf 1099000914021089292) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 6510288981) (lf 1098993770618060882) (lf 6510288981) (lf 6510288981)) (node (lf 139105067245757) (lf 129754720993316) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1220629) (lf 119858445107246) (lf 1220629) (lf 1220629)) (node (lf 9224227824150619963546) (lf 14966030372) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1594336947366314084) (lf 1098953083654012936) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 3326217) (lf 9002983978956046925866) (lf 3326217) (lf 3326217))) (node (node (lf 103914386186389) (lf 7896134310629814681664) (lf 103914386186389) (lf 103914386186389)) (node (lf 1486246157188972619) (lf 972882534818578482) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16846266603) (lf 101164465651724) (lf 16846266603) (lf 16846266603)) (node (lf 3260741) (lf 1062977067757174888) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10000375941) (lf 3375485) (lf 10000375941) (lf 10000375941)) (node (lf 57727112224777) (lf 945830694914506760) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327135158293) (lf 1062958370959122502) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135041812513980628) (lf 81370035126292) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5301723143) (lf 117658213859356) (lf 5301723143) (lf 5301723143)) (node (lf 7852236851) (lf 891794096455729172) (lf 7852236851) (lf 7852236851)) (node (lf 138003407855819) (lf 129749620613212) (lf 138003407855819) (lf 138003407855819)) (node (lf 974943) (lf 108857825738788) (lf 974943) (lf 974943))) (node (node (lf 712727) (lf 116560715481146) (lf 712727) (lf 712727)) (node (lf 105565801365660) (lf 1004411579695415334) (lf 105565801365660) (lf 105565801365660)) (node (lf 7852564549) (lf 101164197216264) (lf 7852564549) (lf 7852564549)) (node (lf 3440925) (lf 972875381953134642) (lf 3440925) (lf 3440925))) (node (node (lf 221199) (lf 131955757547606) (lf 221199) (lf 221199)) (node (lf 15839346884) (lf 122608835559494) (lf 15839346884) (lf 15839346884)) (node (lf 139104396091627) (lf 1062926485121794060) (lf 139104396091627) (lf 139104396091627)) (node (lf 3457359) (lf 9002920942854914785348) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208417415) (lf 92368640737296) (lf 11208417415) (lf 11208417415)) (node (lf 1342130966965346314) (lf 105012755988492) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 117112149942421) (lf 1044957722653294666) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852597337) (lf 101166210138148) (lf 7852597337) (lf 7852597337))) (node (node (lf 44531361882121) (lf 95668786282536) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107957911) (lf 1044957719029415956) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718556701) (lf 6936606350433440595976) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445859000902036996286) (lf 129749620588580) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1261025489326342152) (lf 1785946) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 141300197728441) (lf 1004406082405629994) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449927719) (lf 972852292208951304) (lf 7449927719) (lf 7449927719)) (node (lf 3162411) (lf 1044942878038360132) (lf 3162411) (lf 3162411))) (node (node (lf 1826967) (lf 8265123242996786741326) (lf 1826967) (lf 1826967)) (node (lf 131405532684431) (lf 882810542942093372) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943791) (lf 1062930883167944724) (lf 16040943791) (lf 16040943791)) (node (lf 3359063) (lf 9003074065242245660740) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1138699) (lf 113259361976336) (lf 1138699) (lf 1138699)) (node (lf 855780147877691534) (lf 909804096918732812) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103367511432038939215052822) (lf 127558314950736) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315707) (lf 882803388063301668) (lf 16846315707) (lf 16846315707))) (node (node (lf 3422724115) (lf 117659019165736) (lf 3422724115) (lf 3422724115)) (node (lf 12886417576) (lf 122608700391460) (lf 12886417576) (lf 12886417576)) (node (lf 53332555800657) (lf 666607517815701512) (lf 53332555800657) (lf 53332555800657)) (node (lf 17248821441) (lf 9002893904764476096550) (lf 17248821441) (lf 17248821441))) (node (node (lf 12550627475) (lf 131955757547606) (lf 12550627475) (lf 12550627475)) (node (lf 56630687948871) (lf 1099000916034355242) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584161833) (lf 666609716033650700) (lf 7584161833) (lf 7584161833)) (node (lf 3506487) (lf 118759604551760) (lf 3506487) (lf 3506487))) (node (node (lf 12953329821) (lf 9298167939321234718810) (lf 12953329821) (lf 12953329821)) (node (lf 50033618231379) (lf 909834883244310596) (lf 50033618231379) (lf 50033618231379)) (node (lf 141303419347177) (lf 8560090972305744085012) (lf 141303419347177) (lf 141303419347177)) (node (lf 3490145) (lf 118753430536272) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 90117) (lf 3228003) (lf 1062977062656868432) (lf 90117)) (node (lf 1315106069458231300) (lf 122608834625599) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 12470404365078758055954) (lf 945863680263340100) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 140753663541480) (lf 909828289731313684) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5033517067) (lf 131951059927056) (lf 5033517067) (lf 5033517067)) (node (lf 4362461225) (lf 1004418175020449804) (lf 4362461225) (lf 4362461225)) (node (lf 118211661586583) (lf 134148203995216) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 1062947375842476068) (lf 2072701) (lf 2072701))) (node (node (lf 82814444134824463330082835) (lf 8855392010868080934952) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 94905178124558541550665754) (lf 122609103093796) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106390194929471083827036192) (lf 801715503818375176) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3227907) (lf 7231925411090868355114) (lf 3227907) (lf 3227907))) (node (node (lf 1286173) (lf 138553498501216) (lf 1286173) (lf 1286173)) (node (lf 1468229558850871302) (lf 1004410480989077554) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1080992019110461608) (lf 101164465291276) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3522875) (lf 972892980581695570) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483101701) (lf 3457393) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981128999046) (lf 101164197339144) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1089990970954113170) (lf 108864469598278) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16846315731) (lf 7748515297854340235284) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731940491) (lf 1277980) (lf 9731940491) (lf 9731940491)) (node (lf 102816619585683) (lf 1004393986301149204) (lf 102816619585683) (lf 102816619585683)) (node (lf 123159866687700) (lf 1044953867785855064) (lf 123159866687700) (lf 123159866687700)) (node (lf 139104664527037) (lf 103360267517988) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 696341) (lf 105565330604086) (lf 696341) (lf 696341)) (node (lf 4094124061) (lf 129757338239012) (lf 4094124061) (lf 4094124061)) (node (lf 1990887) (lf 7969741112153366380552) (lf 1990887) (lf 1990887)) (node (lf 3440913) (lf 7231970451485188653106) (lf 3440913) (lf 3440913))) (node (node (lf 103914386137229) (lf 117661569302606) (lf 103914386137229) (lf 103914386137229)) (node (lf 14698537163) (lf 1044940128856637490) (lf 14698537163) (lf 14698537163)) (node (lf 16846250187) (lf 1062950676525318156) (lf 16846250187) (lf 16846250187)) (node (lf 3227975) (lf 9002893916859104002108) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2617319431) (lf 3359103) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160329) (lf 122604674056200) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933972254741) (lf 111057050402890) (lf 48933972254741) (lf 48933972254741)) (node (lf 138554908639444) (lf 9002956945263654748180) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 13892722831) (lf 8043708243428550230044) (lf 13892722831) (lf 13892722831)) (node (lf 7852236837) (lf 81370236452884) (lf 7852236837) (lf 7852236837)) (node (lf 1126021967331803290) (lf 1062977068226936936) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2105567) (lf 6174670884) (lf 2105567) (lf 2105567))) (node (node (lf 12282159251) (lf 1572928) (lf 12282159251) (lf 12282159251)) (node (lf 532543) (lf 972868785353195558) (lf 532543) (lf 532543)) (node (lf 15638241477) (lf 7969840191345168711688) (lf 15638241477) (lf 15638241477)) (node (lf 3440927) (lf 9002983983354093436978) (lf 3440927) (lf 3440927))) (node (node (lf 1319067) (lf 131956428636256) (lf 1319067) (lf 1319067)) (node (lf 15839297676) (lf 14966784080) (lf 15839297676) (lf 15839297676)) (node (lf 16980517101) (lf 1062926485121892364) (lf 16980517101) (lf 16980517101)) (node (lf 3244369) (lf 1098986069003206724) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1140924423) (lf 1179664) (lf 1140924423) (lf 1140924423)) (node (lf 128654538793098) (lf 1004396184787566604) (lf 128654538793098) (lf 128654538793098)) (node (lf 134704470204565) (lf 115461539381328) (lf 134704470204565) (lf 134704470204565)) (node (lf 1693423836555182168) (lf 91265639432228) (lf 1693423836555182168) (lf 1693423836555182168))) (node (node (lf 82209907356971112272592904) (lf 113260972589096) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 135801968418983) (lf 1098959680724262932) (lf 135801968418983) (lf 135801968418983)) (node (lf 12839492374438441811996) (lf 8559919828922833928200) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1056881) (lf 9002812839971183280166) (lf 1056881) (lf 1056881))) (node (node (lf 1269787) (lf 119860592590926) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 1004411579963850794) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 972852292477452296) (lf 15638257863) (lf 15638257863)) (node (lf 3178801) (lf 972886383511928902) (lf 3178801) (lf 3178801))) (node (node (lf 270365) (lf 8265105231896812109908) (lf 270365) (lf 270365)) (node (lf 8781650092016033906830) (lf 103360469008444) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 747678908178284564) (lf 1974385) (lf 1974385)) (node (lf 3178845) (lf 8707836089169320017990) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 155659) (lf 3178857) (lf 9002984000946279481426) (lf 155659)) (node (lf 10847144907794660253702) (lf 630578720997998600) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 120410953392339) (lf 107758515617860) (lf 120410953392339) (lf 120410953392339)) (node (lf 7852679251) (lf 101165002620948) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624254603) (lf 8043735258429244735504) (lf 13624254603) (lf 13624254603)) (node (lf 7583834159) (lf 76972190040076) (lf 7583834159) (lf 7583834159)) (node (lf 9076798002144061472918) (lf 115461539463250) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329366077) (lf 108863999754276) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161191059) (lf 100067235512366) (lf 14161191059) (lf 14161191059)) (node (lf 103916399583387) (lf 115455096930340) (lf 103916399583387) (lf 103916399583387)) (node (lf 1153045214564909216) (lf 909801896485879816) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3318163) (lf 7969876238833885413418) (lf 3318163) (lf 3318163))) (node (node (lf 51131384569877) (lf 8265105211006091182126) (lf 51131384569877) (lf 51131384569877)) (node (lf 118211393151111) (lf 909832140035276850) (lf 118211393151111) (lf 118211393151111)) (node (lf 131957033566376) (lf 747674509326467084) (lf 131957033566376) (lf 131957033566376)) (node (lf 3440961) (lf 118759604584536) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630618117) (lf 3375481) (lf 4630618117) (lf 4630618117)) (node (lf 22542605918217) (lf 891817738707189768) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327403610195) (lf 1004421477447696454) (lf 64327403610195) (lf 64327403610195)) (node (lf 2007157) (lf 9002893894868871446548) (lf 2007157) (lf 2007157))) (node (node (lf 10537279629) (lf 119857237147676) (lf 10537279629) (lf 10537279629)) (node (lf 102266796662930) (lf 1004400583371014164) (lf 102266796662930) (lf 102266796662930)) (node (lf 15034163414) (lf 1062972122102333528) (lf 15034163414) (lf 15034163414)) (node (lf 1153060609606910140) (lf 107757508788260) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 85771907383428) (lf 117659958689846) (lf 85771907383428) (lf 85771907383428)) (node (lf 8389140541) (lf 1004396186532397094) (lf 8389140541) (lf 8389140541)) (node (lf 7315726437) (lf 8560054936911655288840) (lf 7315726437) (lf 7315726437)) (node (lf 3375385) (lf 9002857882564526833714) (lf 3375385) (lf 3375385))) (node (node (lf 846764701413228684) (lf 138552290541646) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 14698504331) (lf 1098983324385181746) (lf 14698504331) (lf 14698504331)) (node (lf 1941613) (lf 882782498147827724) (lf 1941613) (lf 1941613)) (node (lf 3162443) (lf 972880879779774524) (lf 3162443) (lf 3162443)))) (node (node (node (lf 79187223900077411688054791) (lf 3539327) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1044936279962468488) (lf 1062954524547579912) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327672045589) (lf 972888583004946506) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986667575) (lf 9002983966861419020308) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706439) (lf 9298113862040845713436) (lf 13892706439) (lf 13892706439)) (node (lf 1387172460931465252) (lf 1004418175557320724) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 53332555816989) (lf 1099005867393450088) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056415) (lf 115454895603748) (lf 2056415) (lf 2056415))) (node (node (lf 14429905047) (lf 119859653066816) (lf 14429905047) (lf 14429905047)) (node (lf 1581247) (lf 1062972118746890278) (lf 1581247) (lf 1581247)) (node (lf 1099008067021611204) (lf 7748515291257270468616) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3195173) (lf 9003056040948131495986) (lf 3195173) (lf 3195173))) (node (node (lf 1826977) (lf 8043735292514105196622) (lf 1826977) (lf 1826977)) (node (lf 61028331806791) (lf 14966784092) (lf 61028331806791) (lf 61028331806791)) (node (lf 7584211023) (lf 101165002162196) (lf 7584211023) (lf 7584211023)) (node (lf 3162451) (lf 9002956971651933814852) (lf 3162451) (lf 3162451)))) (node (node (node (lf 92918464454789) (lf 119856431841296) (lf 92918464454789) (lf 92918464454789)) (node (lf 3154468903) (lf 1004406080392364044) (lf 3154468903) (lf 3154468903)) (node (lf 1098995421161226388) (lf 118753631862864) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8389615675) (lf 101166478606372) (lf 8389615675) (lf 8389615675))) (node (node (lf 720655664502898824) (lf 123156577386536) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653868811560468630) (lf 122607492284452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778327) (lf 6567707497755597504520) (lf 778327) (lf 778327)) (node (lf 8657969217) (lf 101166210580518) (lf 8657969217) (lf 8657969217))) (node (node (lf 3959644171) (lf 117661971955796) (lf 3959644171) (lf 3959644171)) (node (lf 1459221260487139332) (lf 1004418177033715754) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 16577781959) (lf 1098953083654471688) (lf 16577781959) (lf 16577781959)) (node (lf 3375413) (lf 111063023091786) (lf 3375413) (lf 3375413))) (node (node (lf 270353) (lf 9298167936022699835476) (lf 270353) (lf 270353)) (node (lf 62128917192721) (lf 122608163717180) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584194665) (lf 7969759133148945661972) (lf 7584194665) (lf 7584194665)) (node (lf 3293533) (lf 1044946171204337738) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 1098997064119582808) (lf 1204357)) (node (lf 127005338443943) (lf 105012487553032) (lf 127005338443943) (lf 127005338443943)) (node (lf 120410819158163) (lf 1044957722250641476) (lf 120410819158163) (lf 120410819158163)) (node (lf 7718199347) (lf 7231970434992514236436) (lf 7718199347) (lf 7718199347))) (node (node (lf 7453250302387237781643) (lf 9298140877041540218896) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583637521) (lf 1044957718492545036) (lf 7583637521) (lf 7583637521)) (node (lf 6510288983) (lf 1044957723190165586) (lf 6510288983) (lf 6510288983)) (node (lf 114852675792889672658288700) (lf 118759604551716) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14161240211) (lf 113261375242286) (lf 14161240211) (lf 14161240211)) (node (lf 7010609527555859234970) (lf 122610042732580) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 876647) (lf 74772964999176) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 93464663031850) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736280084) (lf 116561118134336) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 126458200121478) (lf 122607492530226) (lf 126458200121478) (lf 126458200121478)) (node (lf 8255266891) (lf 9002812825677532119052) (lf 8255266891) (lf 8255266891)) (node (lf 3178821) (lf 127555697705052) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 3539321) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241161) (lf 1004413776705437704) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132995624981) (lf 1044943972181205062) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389566549) (lf 9002920916466635718676) (lf 8389566549) (lf 8389566549))) (node (node (lf 3154255887) (lf 8264925057125391384604) (lf 3154255887) (lf 3154255887)) (node (lf 1089973376620322962) (lf 882810540257738772) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 67626206978131) (lf 127556167467100) (lf 67626206978131) (lf 67626206978131)) (node (lf 1056863) (lf 1062957271447273508) (lf 1056863) (lf 1056863))) (node (node (lf 116558702747780) (lf 138550679928886) (lf 116558702747780) (lf 116558702747780)) (node (lf 139101174472891) (lf 1004406082137194534) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852630117) (lf 801715506637062152) (lf 7852630117) (lf 7852630117)) (node (lf 3244315) (lf 891810588928819250) (lf 3244315) (lf 3244315))) (node (node (lf 516129) (lf 131955623329876) (lf 516129) (lf 516129)) (node (lf 13624713357) (lf 107764958822468) (lf 13624713357) (lf 13624713357)) (node (lf 1639378441600868458) (lf 972854491232206860) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3293515) (lf 891820483728162884) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13355786375) (lf 8264843985735028801552) (lf 13355786375) (lf 13355786375)) (node (lf 1342104577880973322) (lf 1099000913752653832) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 134704738771155) (lf 122609103241290) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577781943) (lf 8707908119275567382548) (lf 16577781943) (lf 16577781943))) (node (node (lf 1140973577) (lf 9298140883638609985564) (lf 1140973577) (lf 1140973577)) (node (lf 11437512784544503578646) (lf 81370236551188) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 68725987057749) (lf 630578717038575624) (lf 68725987057749) (lf 68725987057749)) (node (lf 1958111) (lf 1062968266563715108) (lf 1958111) (lf 1958111))) (node (node (lf 5972959253) (lf 1687630) (lf 5972959253) (lf 5972959253)) (node (lf 1581121) (lf 1004400584847409194) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 9002893888271801679880) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 1098981675520393276) (lf 3162407) (lf 3162407))) (node (node (lf 1826971) (lf 8265105228598277226574) (lf 1826971) (lf 1826971)) (node (lf 100949364644900102929432590) (lf 134153237889140) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194319) (lf 972858889278357524) (lf 16175194319) (lf 16175194319)) (node (lf 3293523) (lf 9002983993249698086980) (lf 3293523) (lf 3293523)))) (node (node (node (lf 92368171745412) (lf 105562780467216) (lf 92368171745412) (lf 92368171745412)) (node (lf 131403384971431) (lf 891789698409218060) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426781003847) (lf 14966030416) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599003) (lf 1062942977795899428) (lf 16980599003) (lf 16980599003))) (node (node (lf 87970662154376) (lf 105564391079976) (lf 87970662154376) (lf 87970662154376)) (node (lf 12886417590) (lf 122608163455012) (lf 12886417590) (lf 12886417590)) (node (lf 1827031) (lf 666607517010395144) (lf 1827031) (lf 1827031)) (node (lf 17249050817) (lf 882796791798988838) (lf 17249050817) (lf 17249050817))) (node (node (lf 10537361547) (lf 138552693194836) (lf 10537361547) (lf 10537361547)) (node (lf 15369543813) (lf 1044940128319766570) (lf 15369543813) (lf 15369543813)) (node (lf 1908841) (lf 6567707499954620760076) (lf 1908841) (lf 1908841)) (node (lf 3408183) (lf 1062960575082758218) (lf 3408183) (lf 3408183))) (node (node (lf 6509830161) (lf 8855446079352376918102) (lf 6509830161) (lf 6509830161)) (node (lf 12396716473473078771728) (lf 891820491177246788) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7584161873) (lf 7231925398996240449556) (lf 7584161873) (lf 7584161873)) (node (lf 3408225) (lf 9002983996548232970314) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 80273610948740) (lf 3260781) (lf 1099008059235991644) (lf 80273610948740)) (node (lf 127005875364007) (lf 860280996443275272) (lf 127005875364007) (lf 127005875364007)) (node (lf 1089990970954121427) (lf 1099000917779185732) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16443662547) (lf 7969840197942238478356) (lf 16443662547) (lf 16443662547))) (node (node (lf 1206980094371930122) (lf 95667980976156) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1369155863667081232) (lf 105013292859412) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 6510288981) (lf 1098993765584724050) (lf 6510288981) (lf 6510288981)) (node (lf 139105067180221) (lf 134152767569956) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 172051) (lf 123156980039726) (lf 172051) (lf 172051)) (node (lf 9224227823600260169882) (lf 127556167467044) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892581) (lf 6567788562548890320904) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 846777896961278002) (lf 3178765) (lf 3178765))) (node (node (lf 103914386186381) (lf 8855365002464456196160) (lf 103914386186381) (lf 103914386186381)) (node (lf 1486237360290619402) (lf 1004421476105519154) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 15906726091) (lf 945857086213472268) (lf 15906726091) (lf 15906726091)) (node (lf 3293509) (lf 1099008063799459948) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221601413) (lf 3391869) (lf 13221601413) (lf 13221601413)) (node (lf 7046766601) (lf 1004418174752014344) (lf 7046766601) (lf 7046766601)) (node (lf 51133264076869) (lf 1062972120894373958) (lf 51133264076869) (lf 51133264076869)) (node (lf 138554908754148) (lf 1044916484390387732) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5301985295) (lf 119857237147676) (lf 5301985295) (lf 5301985295)) (node (lf 3422855189) (lf 1004411578487455764) (lf 3422855189) (lf 3422855189)) (node (lf 138003407855771) (lf 129757338239068) (lf 138003407855771) (lf 138003407855771)) (node (lf 115457138689183988937637950) (lf 1098987168514752548) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3691175955) (lf 119859250413626) (lf 3691175955) (lf 3691175955)) (node (lf 138551351550138) (lf 1004413778718703654) (lf 138551351550138) (lf 138551351550138)) (node (lf 7852564517) (lf 972878683709308936) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 97862709542962) (lf 3490077) (lf 3490077))) (node (node (lf 778267) (lf 138552827412566) (lf 778267) (lf 778267)) (node (lf 13557596300) (lf 111063023042623) (lf 13557596300) (lf 13557596300)) (node (lf 16175177963) (lf 1098955282677628940) (lf 16175177963) (lf 16175177963)) (node (lf 3490127) (lf 972885277557784644) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13355901063) (lf 95667175669776) (lf 13355901063) (lf 13355901063)) (node (lf 102816082649227) (lf 122604942032908) (lf 102816082649227) (lf 102816082649227)) (node (lf 134704470319253) (lf 1062960569982378058) (lf 134704470319253) (lf 134704470319253)) (node (lf 13872528069060857757784) (lf 846767993437601828) (lf 13872528069060857757784) (lf 13872528069060857757784))) (node (node (lf 44532435656717) (lf 100066832859176) (lf 44532435656717) (lf 44532435656717)) (node (lf 135802102669491) (lf 1062954525352886292) (lf 135802102669491) (lf 135802102669491)) (node (lf 12839492374438441861204) (lf 7231754255613330292744) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105473) (lf 134148203970596) (lf 2105473) (lf 2105473))) (node (node (lf 1261056276323024916) (lf 1835104) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 869299194305118368) (lf 882810541734133802) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7986798631) (lf 74772965359624) (lf 7986798631) (lf 7986798631)) (node (lf 3195179) (lf 1062957276547874884) (lf 3195179) (lf 3195179))) (node (node (lf 1564815) (lf 8855419053356566134862) (lf 1564815) (lf 1564815)) (node (lf 1071978770998051014) (lf 1004410481660166204) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040911055) (lf 1098959680723779604) (lf 16040911055) (lf 16040911055)) (node (lf 3424599) (lf 7969903275824812474438) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2885787659) (lf 116557896908816) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664260774) (lf 105012756348940) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311441748167) (lf 129755190755408) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846250203) (lf 97861903990820) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570207763) (lf 119858042454056) (lf 5570207763) (lf 5570207763)) (node (lf 1531963) (lf 108858027065380) (lf 1531963) (lf 1531963)) (node (lf 70925010313297) (lf 8707529810309797806088) (lf 70925010313297) (lf 70925010313297)) (node (lf 1157563658807279808) (lf 91265639776294) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 14698111123) (lf 123159932829786) (lf 14698111123) (lf 14698111123)) (node (lf 47834057990151) (lf 105015709941810) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282160193960349040680) (lf 7969660049559096819724) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3522871) (lf 12348784720) (lf 3522871) (lf 3522871))) (node (node (lf 15100813469) (lf 122606687084582) (lf 15100813469) (lf 15100813469)) (node (lf 63228026216531) (lf 1004413780731969604) (lf 63228026216531) (lf 63228026216531)) (node (lf 1153054011731837160) (lf 9002812830075578630164) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3514795) (lf 1044953867785797712) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3260771) (lf 1099005860212703312) (lf 155653)) (node (lf 1368103) (lf 122610042732607) (lf 1368103) (lf 1368103)) (node (lf 12470512451469814947858) (lf 1004418178778546244) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 140753663525096) (lf 101165002522644) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 9597722763) (lf 138548129792016) (lf 9597722763) (lf 9597722763)) (node (lf 3154452497) (lf 972882532268441612) (lf 3154452497) (lf 3154452497)) (node (lf 9076798002144061571270) (lf 134155384815696) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 70926889558077) (lf 1098976173398310948) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10134659219) (lf 8265123222106065813544) (lf 10134659219) (lf 10134659219)) (node (lf 103916399648939) (lf 6375997476) (lf 103916399648939) (lf 103916399648939)) (node (lf 140752589668568) (lf 101164196855816) (lf 140752589668568) (lf 140752589668568)) (node (lf 3252619) (lf 101166478917674) (lf 3252619) (lf 3252619))) (node (node (lf 51129237069845) (lf 138554572243056) (lf 51129237069845) (lf 51129237069845)) (node (lf 1468229559387742214) (lf 891817741525762098) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1080992019110461608) (lf 76971182948364) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3350935) (lf 115461069701202) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981531652230) (lf 882810539452432392) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1744981) (lf 108858027147334) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 7969876226739257507860) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537246859) (lf 113260167282716) (lf 10537246859) (lf 10537246859)) (node (lf 133603213631667) (lf 1004396185324437524) (lf 133603213631667) (lf 133603213631667)) (node (lf 123159866687700) (lf 1044957723592818776) (lf 123159866687700) (lf 123159866687700)) (node (lf 1153060609606975724) (lf 1044938474622779428) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5704491029) (lf 1490998) (lf 5704491029) (lf 5704491029)) (node (lf 8389107771) (lf 134153237332004) (lf 8389107771) (lf 8389107771)) (node (lf 1990891) (lf 747672311108517896) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 846774591849726002) (lf 3457297) (lf 3457297))) (node (node (lf 6936696433977169445004) (lf 119860592590926) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15772278987) (lf 1044957721042681906) (lf 15772278987) (lf 15772278987)) (node (lf 16846250155) (lf 1098979473544347660) (lf 16846250155) (lf 16846250155)) (node (lf 3260743) (lf 972880879511273532) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4764803079) (lf 3383707) (lf 4764803079) (lf 4764803079)) (node (lf 101166412513416) (lf 1044940126038065160) (lf 101166412513416) (lf 101166412513416)) (node (lf 64327403610133) (lf 122609103142986) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023543) (lf 972858889547218964) (lf 2023543) (lf 2023543))) (node (node (lf 11745222795) (lf 8265069172313467502620) (lf 11745222795) (lf 11745222795)) (node (lf 7852236821) (lf 122605479264276) (lf 7852236821) (lf 7852236821)) (node (lf 9224371956382669815962) (lf 1062977062656868447) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105535) (lf 127550328799268) (lf 2105535) (lf 2105535))) (node (node (lf 14429642899) (lf 113262583201856) (lf 14429642899) (lf 14429642899)) (node (lf 516155) (lf 1004421475300212774) (lf 516155) (lf 516155)) (node (lf 16443613413) (lf 846751502910849032) (lf 16443613413) (lf 16443613413)) (node (lf 3490079) (lf 1044932977064902706) (lf 3490079) (lf 3490079))) (node (node (lf 1319063) (lf 138553498501216) (lf 1319063) (lf 1319063)) (node (lf 1695823) (lf 122609640865874) (lf 1695823) (lf 1695823)) (node (lf 16980484325) (lf 8707908114877520871436) (lf 16980484325) (lf 16980484325)) (node (lf 3260753) (lf 7969939303522319876164) (lf 3260753) (lf 3260753)))) (node (node (node (lf 2751602697) (lf 113259361976336) (lf 2751602697) (lf 2751602697)) (node (lf 128655344099466) (lf 860285394758287372) (lf 128655344099466) (lf 128655344099466)) (node (lf 1098997070630109380) (lf 115455096930384) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1693423836420964440) (lf 1044926379994693668) (lf 1693423836420964440) (lf 1693423836420964440))) (node (node (lf 79724190736521) (lf 116559507521576) (lf 79724190736521) (lf 79724190736521)) (node (lf 7010591510958326464662) (lf 1099000914557960212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 8707493781512778776584) (lf 1826911) (lf 1826911)) (node (lf 1056865) (lf 909828290939273254) (lf 1056865) (lf 1056865))) (node (node (lf 3959660571) (lf 123159127523406) (lf 3959660571) (lf 3959660571)) (node (lf 178127595274309) (lf 1004413778987139114) (lf 178127595274309) (lf 178127595274309)) (node (lf 15638257831) (lf 8560262102494514708488) (lf 15638257831) (lf 15638257831)) (node (lf 3244337) (lf 108863999934534) (lf 3244337) (lf 3244337))) (node (node (lf 2214830097) (lf 8265123246295321624660) (lf 2214830097) (lf 2214830097)) (node (lf 62128917192783) (lf 1004418178241675324) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946281) (lf 9002758786880050085908) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195229) (lf 1098987168514932806) (lf 3195229) (lf 3195229))))) (node (node (node (node (lf 1161938600137375748) (lf 3211625) (lf 1098993765584699474) (lf 1161938600137375748)) (node (lf 10847144912192706764806) (lf 860268901815189512) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 133605092925651) (lf 122608700588100) (lf 133605092925651) (lf 133605092925651)) (node (lf 7852679219) (lf 1044936278552674324) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476787339) (lf 9298113855443775946768) (lf 11476787339) (lf 11476787339)) (node (lf 7583686673) (lf 122604942491660) (lf 7583686673) (lf 7583686673)) (node (lf 9076798001593970114710) (lf 115455097012306) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329235005) (lf 111063023042596) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12013723795) (lf 102266258800686) (lf 12013723795) (lf 12013723795)) (node (lf 138001394393259) (lf 122609640030244) (lf 138001394393259) (lf 138001394393259)) (node (lf 843877) (lf 74772159692808) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 882798991627550762) (lf 3326211) (lf 3326211))) (node (node (lf 51131384569869) (lf 123157516910646) (lf 51131384569869) (lf 51131384569869)) (node (lf 126458200178887) (lf 1004413779524010034) (lf 126458200178887) (lf 126458200178887)) (node (lf 1925227) (lf 7969759128750899150860) (lf 1925227) (lf 1925227)) (node (lf 3506497) (lf 1044953873154637912) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483200005) (lf 3424633) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241189) (lf 1004411577682149384) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933972369429) (lf 108858027245638) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389566549) (lf 9002902902068126203924) (lf 8389566549) (lf 8389566549))) (node (node (lf 10537246853) (lf 123155772080156) (lf 10537246853) (lf 10537246853)) (node (lf 133053390700723) (lf 105015709696020) (lf 133053390700723) (lf 133053390700723)) (node (lf 15034163412) (lf 1098997069152944216) (lf 15034163412) (lf 15034163412)) (node (lf 1139548161054703804) (lf 945863679390810148) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 116558702747794) (lf 119858981978166) (lf 116558702747794) (lf 116558702747794)) (node (lf 68723839311901) (lf 1004400584578973734) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852597349) (lf 8707628889501600137224) (lf 7852597349) (lf 7852597349)) (node (lf 3408153) (lf 882803389674061874) (lf 3408153) (lf 3408153))) (node (node (lf 846763051944411276) (lf 117661971955796) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 129207314800843) (lf 1098976173398679602) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594314408036) (lf 8707745985290935238668) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195211) (lf 9002983988851651575868) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9597689991) (lf 85771570872336) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279962468488) (lf 1062924286098661384) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327135043605) (lf 972888576562495562) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 1044916484390486036) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892968591) (lf 8043744272225569259548) (lf 13892968591) (lf 13892968591)) (node (lf 1387172460931465236) (lf 972882532805312532) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 68725718605909) (lf 1099008059235991647) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056383) (lf 1098993765584617508) (lf 2056383) (lf 2056383))) (node (node (lf 963870385950048390) (lf 123158187999296) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564859) (lf 1098969576328912934) (lf 1564859) (lf 1564859)) (node (lf 1892455) (lf 7969876220142187741192) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 9003074055346641010738) (lf 3227941) (lf 3227941))) (node (node (lf 1269911) (lf 8265096221399022469198) (lf 1269911) (lf 1269911)) (node (lf 44535523106831) (lf 127556168122472) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449731119) (lf 846758097832935444) (lf 7449731119) (lf 7449731119)) (node (lf 3195219) (lf 972885277826285636) (lf 3195219) (lf 3195219)))) (node (node (node (lf 756683911430455428) (lf 123154966773776) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7449468967) (lf 882782499154460684) (lf 7449468967) (lf 7449468967)) (node (lf 1098997070629994644) (lf 122610042732624) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 8255135803) (lf 882798990016725028) (lf 8255135803) (lf 8255135803))) (node (node (lf 79724123619464) (lf 131952670539816) (lf 79724123619464) (lf 79724123619464)) (node (lf 106115288719529) (lf 12819300388) (lf 106115288719529) (lf 106115288719529)) (node (lf 778319) (lf 6936642379230459625480) (lf 778319) (lf 778319)) (node (lf 8657838145) (lf 1044936279760633894) (lf 8657838145) (lf 8657838145))) (node (node (lf 6107389979) (lf 119860995244116) (lf 6107389979) (lf 6107389979)) (node (lf 1459221260487139332) (lf 972882534281707562) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 16577781927) (lf 9003056017858387312648) (lf 16577781927) (lf 16577781927)) (node (lf 3391797) (lf 945866984770912330) (lf 3391797) (lf 3391797))) (node (node (lf 532513) (lf 8265123247394833252438) (lf 532513) (lf 532513)) (node (lf 1513271053890756686) (lf 1044957721713770556) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926084186193) (lf 9002776801278559600660) (lf 70926084186193) (lf 70926084186193)) (node (lf 3342685) (lf 1098989367538090058) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1138823) (lf 3178861) (lf 8707908156658962727000) (lf 1138823)) (node (lf 100616656707719) (lf 74773166325768) (lf 100616656707719) (lf 100616656707719)) (node (lf 133605361377491) (lf 1062957271447494724) (lf 133605361377491) (lf 133605361377491)) (node (lf 111830139851395719213236274) (lf 7453331363877431509012) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1155085) (lf 9298167898639304491024) (lf 1155085) (lf 1155085)) (node (lf 7583834129) (lf 1062926485121916940) (lf 7583834129) (lf 7583834129)) (node (lf 6510288983) (lf 1062964968028889170) (lf 6510288983) (lf 6510288983)) (node (lf 114852675792889672121417788) (lf 12348784676) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14161436819) (lf 116559910174766) (lf 14161436819) (lf 14161436819)) (node (lf 9224227824150620029098) (lf 12818546724) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942183) (lf 1044909887320260616) (lf 942183) (lf 942183)) (node (lf 3227913) (lf 1044928579018293290) (lf 3227913) (lf 3227913))) (node (node (lf 85837127663781805736280076) (lf 119859653066816) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1035945575865442438) (lf 945860937054306354) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7181262891) (lf 891813890684928012) (lf 7181262891) (lf 7181262891)) (node (lf 3195205) (lf 129754720993372) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 2751766537) (lf 105012487913480) (lf 2751766537) (lf 2751766537)) (node (lf 64327135158341) (lf 1044957722384859206) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664576213) (lf 945837291111841812) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5301739535) (lf 8265006121918684200988) (lf 5301739535) (lf 5301739535)) (node (lf 4094058533) (lf 882786897200971796) (lf 4094058533) (lf 4094058533)) (node (lf 51133398278171) (lf 127550328922204) (lf 51133398278171) (lf 51133398278171)) (node (lf 1007735) (lf 1098986069003108388) (lf 1007735) (lf 1007735))) (node (node (lf 188423) (lf 105565599039546) (lf 188423) (lf 188423)) (node (lf 139100906021021) (lf 882796792805621798) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693637) (lf 8560090965708674318344) (lf 7315693637) (lf 7315693637)) (node (lf 3375389) (lf 9002902918560800620594) (lf 3375389) (lf 3375389))) (node (node (lf 778273) (lf 119861129461846) (lf 778273) (lf 778273)) (node (lf 15906463885) (lf 122608701341764) (lf 15906463885) (lf 15906463885)) (node (lf 1639378441399517284) (lf 76971988615180) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3342667) (lf 7969885260326791331908) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11208351879) (lf 9297861653864642740240) (lf 11208351879) (lf 11208351879)) (node (lf 1342130966965370923) (lf 666609717040283660) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 119311307530389) (lf 1044946177043005514) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577650871) (lf 9003056024455457079316) (lf 16577650871) (lf 16577650871))) (node (node (lf 44531361898505) (lf 8855446047466539712540) (lf 44531361898505) (lf 44531361898505)) (node (lf 11437512784544503480342) (lf 122605479362580) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332555767837) (lf 6567671468958578475016) (lf 53332555767837) (lf 53332555767837)) (node (lf 1958079) (lf 1098997064119549988) (lf 1958079) (lf 1958079))) (node (node (lf 5972860937) (lf 1736788) (lf 5972860937) (lf 5972860937)) (node (lf 11806492703664705601568) (lf 105015709876266) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274535) (lf 7969903241739952013320) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 107764488208452) (lf 3211559) (lf 3211559))) (node (node (lf 1237135) (lf 8855401038958056620110) (lf 1237135) (lf 1237135)) (node (lf 131405532717255) (lf 134152767570015) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194287) (lf 81370034765844) (lf 16175194287) (lf 16175194287)) (node (lf 3342675) (lf 1098986069003305028) (lf 3342675) (lf 3342675)))) (node (node (node (lf 92368641532038) (lf 7822284257551779889168) (lf 92368641532038) (lf 92368641532038)) (node (lf 131403384971407) (lf 1004411577950584844) (lf 131403384971407) (lf 131403384971407)) (node (lf 103366625961301253300994070) (lf 127556167467088) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980598971) (lf 101167015542820) (lf 16980598971) (lf 16980598971))) (node (node (lf 1204243) (lf 8855301938875533361192) (lf 1204243) (lf 1204243)) (node (lf 12416630952) (lf 107764957872164) (lf 12416630952) (lf 12416630952)) (node (lf 1827023) (lf 7748299118475156291592) (lf 1827023) (lf 1827023)) (node (lf 17248952545) (lf 7969876236634862157862) (lf 17248952545) (lf 17248952545))) (node (node (lf 12550643867) (lf 119861129461846) (lf 12550643867) (lf 12550643867)) (node (lf 125358554259588) (lf 1044957720505810986) (lf 125358554259588) (lf 125358554259588)) (node (lf 7584161895) (lf 828743704692031500) (lf 7584161895) (lf 7584161895)) (node (lf 3424567) (lf 1098989372101787722) (lf 3424567) (lf 3424567))) (node (node (lf 6510092321) (lf 9298167937122211463254) (lf 6510092321) (lf 6510092321)) (node (lf 1513271053890756624) (lf 891820484734795844) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 111225898279995991999184976) (lf 801722102901522452) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3440993) (lf 1098989367538188362) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1089541) (lf 3309933) (lf 9003074085033454960744) (lf 1089541)) (node (lf 819750800968704134) (lf 860285394489851912) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 981902380739747986) (lf 909835989198389318) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16443662515) (lf 846758099980615700) (lf 16443662515) (lf 16443662515))) (node (node (lf 1206980094170578948) (lf 100066027552796) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1466419) (lf 81370236092436) (lf 1466419) (lf 1466419)) (node (lf 729173) (lf 1099000918718709842) (lf 729173) (lf 729173)) (node (lf 141304224719085) (lf 882808885621522468) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 237589) (lf 131953073193006) (lf 237589) (lf 237589)) (node (lf 1548349) (lf 127550328922148) (lf 1548349) (lf 1548349)) (node (lf 1925349) (lf 828753600028393480) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 101167015788594) (lf 3244301) (lf 3244301))) (node (node (lf 88521223348365) (lf 8043744292016778559552) (lf 88521223348365) (lf 88521223348365)) (node (lf 1486246156383641610) (lf 105015306584114) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 15906726059) (lf 972878683977744396) (lf 15906726059) (lf 15906726059)) (node (lf 3342661) (lf 882808886426894396) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (node (lf 101716168335497) (lf 972852292678778888) (lf 101716168335497) (lf 101716168335497)) (node (lf 64327672078421) (lf 1098987168514957382) (lf 64327672078421) (lf 64327672078421)) (node (lf 138554908754132) (lf 1062930883168305172) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 9731956875) (lf 123155772080156) (lf 9731956875) (lf 9731956875)) (node (lf 7852154917) (lf 909808494965243924) (lf 7852154917) (lf 7852154917)) (node (lf 1126021967331868874) (lf 134153237332060) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105595) (lf 972888576092618788) (lf 2105595) (lf 2105595))) (node (node (lf 5838659603) (lf 123157785346106) (lf 5838659603) (lf 5838659603)) (node (lf 1135012671898730652) (lf 91265841102886) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 6778560549) (lf 1044936277747367944) (lf 6778560549) (lf 6778560549)) (node (lf 3522845) (lf 1044932977064804402) (lf 3522845) (lf 3522845))) (node (node (lf 188431) (lf 123159932829786) (lf 188431) (lf 188431)) (node (lf 129755929673868) (lf 122609103994954) (lf 129755929673868) (lf 129755929673868)) (node (lf 16980484331) (lf 972854491500707852) (lf 16980484331) (lf 16980484331)) (node (lf 3539279) (lf 107758314192964) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13356032135) (lf 100065222246416) (lf 13356032135) (lf 13356032135)) (node (lf 129205167055019) (lf 1004393985764278284) (lf 129205167055019) (lf 129205167055019)) (node (lf 134704738771141) (lf 1062972121162809418) (lf 134704738771141) (lf 134704738771141)) (node (lf 1693423836555280488) (lf 882796790993436708) (lf 1693423836555280488) (lf 1693423836555280488))) (node (node (lf 5435957261) (lf 102265856147496) (lf 5435957261) (lf 5435957261)) (node (lf 101717107859607) (lf 1062930883168428052) (lf 101717107859607) (lf 101717107859607)) (node (lf 12839366271999406669852) (lf 630578719991365640) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1056893) (lf 1062977062656868388) (lf 1056893) (lf 1056893))) (node (node (lf 1261056275651919880) (lf 1966192) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1153027620231151800) (lf 1004410480452206634) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6912794663) (lf 1044909887320621064) (lf 6912794663) (lf 6912794663)) (node (lf 3309867) (lf 909835988728627270) (lf 3309867) (lf 3309867))) (node (node (lf 1826959) (lf 9298140911126400680014) (lf 1826959) (lf 1826959)) (node (lf 999912930287337614) (lf 891816086688284732) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040911023) (lf 828753600833699860) (lf 16040911023) (lf 16040911023)) (node (lf 3490135) (lf 1044943972181082182) (lf 3490135) (lf 3490135)))) (node (node (node (lf 5033271307) (lf 117657408552976) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176664260750) (lf 76972189941772) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804250415315) (lf 129749620613200) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846250171) (lf 972875381952888868) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570224147) (lf 123156577386536) (lf 5570224147) (lf 5570224147)) (node (lf 33539064487979) (lf 122608834625572) (lf 33539064487979) (lf 33539064487979)) (node (lf 106390194929471084095537232) (lf 9002677715489687502856) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3162371) (lf 1044926379995037734) (lf 3162371) (lf 3162371))) (node (node (lf 12550627467) (lf 131956025983066) (lf 12550627467) (lf 12550627467)) (node (lf 56630687883271) (lf 860290894866645042) (lf 56630687883271) (lf 56630687883271)) (node (lf 132506789404841) (lf 8559955859918876213260) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359035) (lf 127555697705040) (lf 3359035) (lf 3359035))) (node (node (lf 12953329809) (lf 122607492390962) (lf 12953329809) (lf 12953329809)) (node (lf 50033618214931) (lf 107764957970500) (lf 50033618214931) (lf 50033618214931)) (node (lf 1153054011731837160) (lf 846777894948012052) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3539297) (lf 1062968266563715152) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 90119) (lf 3309923) (lf 1099008059235991632) (lf 90119)) (node (lf 30239724216359) (lf 127558314950719) (lf 30239724216359) (lf 30239724216359)) (node (lf 12470512453668838203410) (lf 972885278027612228) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 1990771) (lf 945857086750343188) (lf 1990771) (lf 1990771))) (node (node (lf 10403029131) (lf 7896134284241535614992) (lf 10403029131) (lf 10403029131)) (node (lf 7583686697) (lf 972854491702034444) (lf 7583686697) (lf 7583686697)) (node (lf 8191327264458147414166) (lf 972892974609006674) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 70926889492573) (lf 103366441533476) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10403094675) (lf 8855419032465845207080) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648923) (lf 14965932068) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709958062240) (lf 846751500763168776) (lf 123709958062240) (lf 123709958062240)) (node (lf 3285391) (lf 972878685991010346) (lf 3285391) (lf 3285391))) (node (node (lf 33537050976269) (lf 123156980039726) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027736550504854511622) (lf 891810589130145842) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 128108541542568) (lf 972854491231846412) (lf 128108541542568) (lf 128108541542568)) (node (lf 3375425) (lf 1062964973129269330) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409392645) (lf 3539315) (lf 1409392645) (lf 1409392645)) (node (lf 1384489) (lf 882780300131205128) (lf 1384489) (lf 1384489)) (node (lf 51133264076883) (lf 122608834707526) (lf 51133264076883) (lf 51133264076883)) (node (lf 16309182643) (lf 882786896999645204) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321394720901) (lf 116558702215196) (lf 86321394720901) (lf 86321394720901)) (node (lf 133602945163411) (lf 860285395295158292) (lf 133602945163411) (lf 133602945163411)) (node (lf 123159866687700) (lf 1062968272133914712) (lf 123159866687700) (lf 123159866687700)) (node (lf 9445872513900345131196) (lf 1062952873400696868) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 117108525670547) (lf 113261912113206) (lf 117108525670547) (lf 117108525670547)) (node (lf 68723570860061) (lf 134148203995172) (lf 68723570860061) (lf 68723570860061)) (node (lf 133056612319460) (lf 8560036922513145774088) (lf 133056612319460) (lf 133056612319460)) (node (lf 3490065) (lf 7969840214434912895026) (lf 3490065) (lf 3490065))) (node (node (lf 720662262378037388) (lf 123159127523406) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13893197963) (lf 1062954527366152242) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 846753701128798220) (lf 15772246187) (lf 15772246187)) (node (lf 3293511) (lf 103360267681852) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764852231) (lf 3441023) (lf 4764852231) (lf 4764852231)) (node (lf 127555698237606) (lf 1044909887320743944) (lf 127555698237606) (lf 127555698237606)) (node (lf 64327672045637) (lf 945866978798223434) (lf 64327672045637) (lf 64327672045637)) (node (lf 974935) (lf 8560262109091584475156) (lf 974935) (lf 974935))) (node (node (lf 13892706443) (lf 8043735265026314502172) (lf 13892706443) (lf 13892706443)) (node (lf 7852040213) (lf 945860935041040404) (lf 7852040213) (lf 7852040213)) (node (lf 53332555817045) (lf 1062977070374420584) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056439) (lf 129749620490276) (lf 2056439) (lf 2056439))) (node (node (lf 12282159239) (lf 116561118134336) (lf 12282159239) (lf 12282159239)) (node (lf 516151) (lf 122606687322150) (lf 516151) (lf 516151)) (node (lf 15906676933) (lf 8560136001704948105224) (lf 15906676933) (lf 15906676933)) (node (lf 3522847) (lf 1062947375842820146) (lf 3522847) (lf 3522847))) (node (node (lf 1319055) (lf 138554572243056) (lf 1319055) (lf 1319055)) (node (lf 44535523139655) (lf 118760075100248) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135039063399416036) (lf 9003074034455920082956) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3293521) (lf 945863680062013508) (lf 3293521) (lf 3293521)))) (node (node (node (lf 9740061023700435124228) (lf 116557896908816) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1053944579064422538) (lf 1004400582834143244) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 972894631594852500) (lf 122609640030288) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2056315) (lf 1062940778772611108) (lf 2056315) (lf 2056315))) (node (node (lf 88520417976457) (lf 117659019165736) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653869361651925142) (lf 122606686879780) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794719) (lf 9002641686692668473352) (lf 794719) (lf 794719)) (node (lf 1056833) (lf 101166210482214) (lf 1056833) (lf 1056833))) (node (node (lf 6107144219) (lf 131955220676686) (lf 6107144219) (lf 6107144219)) (node (lf 178126521409540) (lf 105014769614890) (lf 178126521409540) (lf 178126521409540)) (node (lf 16040911047) (lf 8707836055084459556872) (lf 16040911047) (lf 16040911047)) (node (lf 3309873) (lf 1062958376059502662) (lf 3309873) (lf 3309873))) (node (node (lf 4362346525) (lf 9298140914424935563348) (lf 4362346525) (lf 4362346525)) (node (lf 53331750412305) (lf 972882535489667132) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856946257) (lf 6936741465019331723284) (lf 62129856946257) (lf 62129856946257)) (node (lf 3244381) (lf 972888576092667978) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1106053) (lf 3228009) (lf 1044953867785830488) (lf 1106053)) (node (lf 100617059377319) (lf 666607518017028104) (lf 100617059377319) (lf 100617059377319)) (node (lf 118211795902611) (lf 1044942878508122180) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986896979) (lf 1062950677062189076) (lf 7986896979) (lf 7986896979))) (node (node (lf 11476885643) (lf 8265105194513416765456) (lf 11476885643) (lf 11476885643)) (node (lf 4362412049) (lf 1044940126306500620) (lf 4362412049) (lf 4362412049)) (node (lf 1777753) (lf 122609640112210) (lf 1777753) (lf 1777753)) (node (lf 68726792364093) (lf 12348686372) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14161207443) (lf 105564793733166) (lf 14161207443) (lf 14161207443)) (node (lf 138001260109995) (lf 118760074313764) (lf 138001260109995) (lf 138001260109995)) (node (lf 876645) (lf 945830694041714696) (lf 876645) (lf 876645)) (node (lf 3457287) (lf 8707746001783609655338) (lf 3457287) (lf 3457287))) (node (node (lf 85835946946058649289785356) (lf 8043744288718243676218) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 117661570228358) (lf 105015306485810) (lf 117661570228358) (lf 117661570228358)) (node (lf 7315742795) (lf 801717704855011340) (lf 7315742795) (lf 7315742795)) (node (lf 3522881) (lf 1062968271664152664) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 2751782921) (lf 909832137216704520) (lf 2751782921) (lf 2751782921)) (node (lf 51132995625029) (lf 122608834805830) (lf 51132995625029) (lf 51132995625029)) (node (lf 1024117) (lf 909808493958610964) (lf 1024117) (lf 1024117))) (node (node (lf 702640716170477700) (lf 131951865233436) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 133053122240658) (lf 101165002645524) (lf 133053122240658) (lf 133053122240658)) (node (lf 1794139) (lf 1098997064119607384) (lf 1794139) (lf 1794139)) (node (lf 1153060609204256956) (lf 972885277557686308) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 116558232961156) (lf 123157516910646) (lf 116558232961156) (lf 116558232961156)) (node (lf 8389107741) (lf 105015709843494) (lf 8389107741) (lf 8389107741)) (node (lf 7047258181) (lf 7231925392399170682888) (lf 7047258181) (lf 7047258181)) (node (lf 3424537) (lf 8707746006181656166450) (lf 3424537) (lf 3424537))) (node (node (lf 846764701413179532) (lf 119860995244116) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1053962173398212746) (lf 1099000916571226162) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 13429788193594314408036) (lf 891789697402585100) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3244363) (lf 1098981670956793916) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10134560903) (lf 85771570872336) (lf 10134560903) (lf 10134560903)) (node (lf 127555698237576) (lf 1098983321566609416) (lf 127555698237576) (lf 127555698237576)) (node (lf 102762974726248130400632852) (lf 1004421477716131914) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880247) (lf 1062930883168403476) (lf 16577880247) (lf 16577880247))) (node (node (lf 1187857) (lf 8265123215508996046876) (lf 1187857) (lf 1187857)) (node (lf 1387172460931350548) (lf 972858889748545556) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 51133398294557) (lf 1099008066416705644) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023663) (lf 118753430536228) (lf 2023663) (lf 2023663))) (node (node (lf 1543675913) (lf 131954281152576) (lf 1543675913) (lf 1543675913)) (node (lf 1564855) (lf 1099000915765919782) (lf 1564855) (lf 1564855)) (node (lf 7449944167) (lf 882780299929878536) (lf 7449944167) (lf 7449944167)) (node (lf 3309861) (lf 103366441697340) (lf 3309861) (lf 3309861))) (node (node (lf 1269903) (lf 9298113889528636407886) (lf 1269903) (lf 1269903)) (node (lf 100949364644900102929465414) (lf 127558315606120) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194347) (lf 882786895388770324) (lf 16175194347) (lf 16175194347)) (node (lf 3227987) (lf 8560262135479863541828) (lf 3227987) (lf 3227987)))) (node (node (node (lf 79174032212100) (lf 131951059927056) (lf 79174032212100) (lf 79174032212100)) (node (lf 91277957943849737030778894) (lf 1004410478438940684) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761367) (lf 12818546768) (lf 1761367) (lf 1761367)) (node (lf 16980599027) (lf 93463857414180) (lf 16980599027) (lf 16980599027))) (node (node (lf 87970662170764) (lf 138549740404776) (lf 87970662170764) (lf 87970662170764)) (node (lf 105565532897448) (lf 14966784036) (lf 105565532897448) (lf 105565532897448)) (node (lf 1843423) (lf 7231790284410349322248) (lf 1843423) (lf 1843423)) (node (lf 17249050865) (lf 1062950678270148646) (lf 17249050865) (lf 17249050865))) (node (node (lf 85232590957988797898440714) (lf 123159530176596) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 15369674949) (lf 1004421475568648234) (lf 15369674949) (lf 15369674949)) (node (lf 15503777959) (lf 9003074032256896827400) (lf 15503777959) (lf 15503777959)) (node (lf 3424565) (lf 972888582535184458) (lf 3424565) (lf 3424565))) (node (node (lf 794657) (lf 8855419057754612645974) (lf 794657) (lf 794657)) (node (lf 1513262256791076880) (lf 1098983325056270396) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8657969261) (lf 828760197903564820) (lf 8657969261) (lf 8657969261)) (node (lf 3318163) (lf 972888576361168970) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 9003074076237361938520) (lf 1204359)) (node (lf 127005875314855) (lf 747672311309844488) (lf 127005875314855) (lf 127005875314855)) (node (lf 120410953375891) (lf 1098986074036666436) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577896691) (lf 846758099175309332) (lf 16577896691) (lf 16577896691))) (node (node (lf 9887580933094851559428) (lf 92369446043676) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1369129474180055056) (lf 1098955282677751820) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 729175) (lf 1062972121699680338) (lf 729175) (lf 729175)) (node (lf 139105067245805) (lf 127555697704996) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 7748434236364146507923) (lf 117659421818926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029082) (lf 6376095780) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942187) (lf 1062924286098178056) (lf 942187) (lf 942187)) (node (lf 3293449) (lf 972870984175124522) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 123158187999296) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663051) (lf 1004418177570586674) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 909828289194442764) (lf 16040960235) (lf 16040960235)) (node (lf 3227973) (lf 134152767570012) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (node (lf 7046766629) (lf 74773166686216) (lf 7046766629) (lf 7046766629)) (node (lf 46734814781461) (lf 1062958376529264710) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664461525) (lf 972858889278717972) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5301723147) (lf 113260167282716) (lf 5301723147) (lf 5301723147)) (node (lf 4094058517) (lf 1004410478975811604) (lf 4094058517) (lf 4094058517)) (node (lf 104576584825608357357895706) (lf 127558314950748) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007711) (lf 972886377069330468) (lf 1007711) (lf 1007711))) (node (node (lf 450583) (lf 1523770) (lf 450583) (lf 450583)) (node (lf 139101174472861) (lf 1004410480183771174) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315693605) (lf 9002812823478508863496) (lf 7315693605) (lf 7315693605)) (node (lf 3391773) (lf 9002920932959310135346) (lf 3391773) (lf 3391773))) (node (node (lf 221207) (lf 123159664394326) (lf 221207) (lf 221207)) (node (lf 15906414733) (lf 108864470450246) (lf 15906414733) (lf 15906414733)) (node (lf 1639378441600868452) (lf 1044912086343876620) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3359055) (lf 7969903274725300846660) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355835527) (lf 92368640737296) (lf 13355835527) (lf 13355835527)) (node (lf 1342130966160039946) (lf 1004384090159480844) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 134704470319301) (lf 1044946171204460618) (lf 134704470319301) (lf 134704470319301)) (node (lf 1112522164304265398) (lf 9003074038853966594068) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1140957193) (lf 9298167905236374257692) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957927) (lf 1044916484390510612) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057693) (lf 828739306377019400) (lf 68725987057693) (lf 68725987057693)) (node (lf 1827007) (lf 127550328897572) (lf 1827007) (lf 1827007))) (node (node (lf 5972959241) (lf 1753174) (lf 5972959241) (lf 5972959241)) (node (lf 106115557171361) (lf 860290894329774122) (lf 106115557171361) (lf 106115557171361)) (node (lf 7449927751) (lf 9002920909869565952008) (lf 7449927751) (lf 7449927751)) (node (lf 3309863) (lf 972885284000301124) (lf 3309863) (lf 3309863))) (node (node (lf 1564823) (lf 9298122896727891165262) (lf 1564823) (lf 1564823)) (node (lf 113813078204559) (lf 134155385372788) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943823) (lf 1044916484390027284) (lf 16040943823) (lf 16040943823)) (node (lf 3424597) (lf 8707908145663846449220) (lf 3424597) (lf 3424597)))) (node (node (node (lf 92368641532036) (lf 8265006115321614434320) (lf 92368641532036) (lf 92368641532036)) (node (lf 131403384938639) (lf 909832137485139980) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038939215151126) (lf 127550328922192) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846315739) (lf 846774590507466788) (lf 16846315739) (lf 16846315739))) (node (node (lf 1812111379) (lf 113260972589096) (lf 1812111379) (lf 1812111379)) (node (lf 105565532897448) (lf 107758515421220) (lf 105565532897448) (lf 105565532897448)) (node (lf 1843297) (lf 7969660047360073564168) (lf 1843297) (lf 1843297)) (node (lf 17248952513) (lf 882796792604295206) (lf 17248952513) (lf 17248952513))) (node (node (lf 14698127515) (lf 123159664394326) (lf 14698127515) (lf 14698127515)) (node (lf 1630279) (lf 1062972119015325738) (lf 1630279) (lf 1630279)) (node (lf 7584161893) (lf 7231790286609372577804) (lf 7584161893) (lf 7584161893)) (node (lf 3473719) (lf 115461069619280) (lf 3473719) (lf 3473719))) (node (node (lf 10805813393) (lf 8855446081551400173658) (lf 10805813393) (lf 10805813393)) (node (lf 1728595) (lf 1004411581708681284) (lf 1728595) (lf 1728595)) (node (lf 132507192107241) (lf 7969795161945964691476) (lf 132507192107241) (lf 132507192107241)) (node (lf 3473761) (lf 115454895603792) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 872488965) (lf 3342701) (lf 872488965) (lf 872488965)) (node (lf 1035927981531660455) (lf 1004400582565707784) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1089988771796639890) (lf 909835982755938374) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16577880275) (lf 8707709960891962720276) (lf 16577880275) (lf 16577880275))) (node (node (lf 1206980094371930116) (lf 102265050841116) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 3959873587) (lf 122605478903828) (lf 3959873587) (lf 3959873587)) (node (lf 794713) (lf 118753631895640) (lf 794713) (lf 794713)) (node (lf 141304224719037) (lf 103359462211620) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5704491029) (lf 138550143057966) (lf 5704491029) (lf 5704491029)) (node (lf 4362575931) (lf 127558314950692) (lf 4362575931) (lf 4362575931)) (node (lf 1990885) (lf 6936723444023752441864) (lf 1990885) (lf 1990885)) (node (lf 3293453) (lf 972878686527881266) (lf 3293453) (lf 3293453))) (node (node (lf 103914654638229) (lf 8265105220901695832128) (lf 103914654638229) (lf 103914654638229)) (node (lf 1486246157188947978) (lf 97862910967858) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 16040943819) (lf 101164465750028) (lf 16040943819) (lf 16040943819)) (node (lf 3162439) (lf 882808887232200764) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1105927) (lf 3506557) (lf 1105927) (lf 1105927)) (node (lf 128105521160359) (lf 1004421473286946824) (lf 128105521160359) (lf 128105521160359)) (node (lf 51133264076821) (lf 1099000917913403462) (lf 51133264076821) (lf 51133264076821)) (node (lf 134706416615636) (lf 1098959680724140052) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 9731956871) (lf 131951865233436) (lf 9731956871) (lf 9731956871)) (node (lf 7852154901) (lf 1004413777510744084) (lf 7852154901) (lf 7852154901)) (node (lf 999919527894007962) (lf 134148203995228) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2105591) (lf 111056849027108) (lf 2105591) (lf 2105591))) (node (node (lf 3691175943) (lf 131953878499386) (lf 3691175943) (lf 3691175943)) (node (lf 138551150198940) (lf 122606687223846) (lf 138551150198940) (lf 138551150198940)) (node (lf 15906709733) (lf 7231970428395444469768) (lf 15906709733) (lf 15906709733)) (node (lf 3359007) (lf 1098976173398556722) (lf 3359007) (lf 3359007))) (node (node (lf 778263) (lf 131956025983066) (lf 778263) (lf 778263)) (node (lf 15839346828) (lf 12819300432) (lf 15839346828) (lf 15839346828)) (node (lf 139104396091621) (lf 8707836057283482812428) (lf 139104396091621) (lf 139104396091621)) (node (lf 3178833) (lf 1044942872669454404) (lf 3178833) (lf 3178833)))) (node (node (node (lf 7305658333200028598407) (lf 102264245534736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102266259726474) (lf 860280996711710732) (lf 102266259726474) (lf 102266259726474)) (node (lf 119311307415701) (lf 1098989367538212938) (lf 119311307415701) (lf 119311307415701)) (node (lf 1693423836555280472) (lf 91264834125860) (lf 1693423836555280472) (lf 1693423836555280472))) (node (node (lf 2214731785) (lf 105564391079976) (lf 2214731785) (lf 2214731785)) (node (lf 135802102669479) (lf 1062972117538930708) (lf 135802102669479) (lf 135802102669479)) (node (lf 12839492374438441861148) (lf 7969624018563054534664) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8658067553) (lf 1099005860212703268) (lf 8658067553) (lf 8658067553))) (node (node (lf 1261056276323024904) (lf 2064508) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 1153027620231151776) (lf 891817740988891178) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040927463) (lf 1062924286098538504) (lf 16040927463) (lf 16040927463)) (node (lf 3326251) (lf 108863999836230) (lf 3326251) (lf 3326251))) (node (node (lf 8191210140627507527822) (lf 9298167932724164952142) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1071978770998050958) (lf 1004411581171810364) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040714415) (lf 6936723450620822208532) (lf 16040714415) (lf 16040714415)) (node (lf 3539287) (lf 1062958370958999622) (lf 3539287) (lf 3539287)))) (node (node (node (lf 2885804043) (lf 119856431841296) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176664227982) (lf 122604942393356) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441649815) (lf 129757338239056) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846119099) (lf 97862709297188) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570256915) (lf 131952670539816) (lf 5570256915) (lf 5570256915)) (node (lf 94902964506261946789871642) (lf 111063492804644) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 106390194929471084095537184) (lf 747672307484622856) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3187075) (lf 1062940778772955174) (lf 3187075) (lf 3187075))) (node (node (lf 14698111115) (lf 138553095848026) (lf 14698111115) (lf 14698111115)) (node (lf 1468229559387799623) (lf 882810542271004722) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 132506789388457) (lf 8707529812508821061644) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391803) (lf 129754720993360) (lf 3391803) (lf 3391803))) (node (node (lf 15100813457) (lf 122608163479612) (lf 15100813457) (lf 15100813457)) (node (lf 63227757748243) (lf 107758515519556) (lf 63227757748243) (lf 63227757748243)) (node (lf 132507124990184) (lf 882806691967041556) (lf 132507124990184) (lf 132507124990184)) (node (lf 3162467) (lf 1098997064119550032) (lf 3162467) (lf 3162467)))))))
set_option maxRecDepth 524288 in
private def p30837 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43a608a842285a70d1c16950e785c21e52872c02506d1438e02b80cd0729438616b903aa1bf006c82082a705cd43762799043003605c40ef50db8392076c07550d989ce14040c890d78fe61cde41e8736a1ab127c832466f8ce219bc29350d383fa434606080f0a19f167c2f050cd86960d82863c5410b050f7e27a80cd07bd42fe33b8411098142be3c687f98ff61fe2854c1fd01e1424601c8105003505b6336816d060542361a6867d2107173c36c481989e20d3433f86d88eb3189c08a82ae8e2703040fe80e8835f185c31f41ad835a070c0d7470b8a32420c2da47058aba01241c246ff8406152e033874b05c320dc38942558a3e14a41708f8d0a7e15047498f8f1f221c2c2a582c31ea242a415e908d1e3e1e4c3cb82b10dfe1c1417d83050eb22064783859104aa0a1c2d8470b8e9e1c2c3cd908d85c23e342a18f570a8214fc7c7908d1b3a3a4c0188f910a520b1c16182bd1c123d4478f81090072068c098842506d9152e1708f8d0a863d5c74980310a52080a170c2e11a763a4c11c90bf0a963dbc29490c70a8e3e3c2c782030e9a1c1440c90910bd616ba848d0c70a8e3e3c84890af1f21431e1708d3b1d2608e48488f911eae431c16382c3057a38247a88f1f021241f46ce90cb807243260d1812aa18f0b8469d8f57217e14a484950c58f26430e318836aa18319d436c50bf80463a4a85ec6ef0d49152e1708d3b21223e44294854b1eae151c7498f8f04723e2c7bc86890bd2080c2d990b7a1361d322a5d0b70f361c2c3a7836305c234ec84885731d26152c11c83b520fa367285dc6730d4942e60c1812aa16f14a41b450a78472080a840c6890b6941ee00f80d901311d4e3cf879285c30b847c7852921223e442a38f5720f61e6c385874f1d26429c84742e19d2616ac3a990910ae6152c84082e0a16b1464841c815106a1ffa170c5730b5642442a587531f223dbc0458d9d0052420c3ac86ff0e920b8415e8f1ea1071d4c7b780911e0e16442b985ab2122152c03c825905f6420a859c5eb0b6142c6067806ea15f1a247c550ad8bd242ae2c785b08ea73a4c8488f910ea600d41638e088ea73a4c3a990911f22006c854c2c7057a38240848f1ea14b16442d850a38d1616ca3a9c753214a3d4428e8bc717923a4c0148d9d21523c1c8518264a1531d4c74980511dd208b48538f8f00a63d8c2a9803f04d61d6c82950a78a8e3a4c0188f56a14b42447c882c31d25425e0578197033a077a3a9c753212e3a4a851c04f009a003c84c90a18616077a84fc3690b6a42763cb909b9052206284cc1a101ce02ba84bc0511dd214a411682028ea73a4c01f80531ec61d2437f875300a23ba42a9822d0416425c1358f06a12f014c7b1855300a23ba43a486ff0ea600fc116820b04d2147413150958bd615ea848c5290a923a4c7ab80312122424e3a7870b0f360da2848ce930a923d5c0188529211d421e8438758a11f08dc10142e18a863e34294851f0a362f1c5e482c7040638241138239045a0b0c01e81091a763ba415882af1ea201441708221060e006c06281df033e04aa846ce930b5600a47c885290a3e0d8c2a5908d058e3c7c70482c302120ac47a882fb060a3c1c03d859104b21d6437f8793102a0db431985b4a11b1504845ce93057a3e42844c65502960b9a3d5c7ab210f20d43c9508581ae34ea841c51f003215247c88e93057a0ac478f50818a8e3e3c2c78e930a923e44294851f00f200648408e0921063e2c3448107102a1bfc3d5839f095e12c42108f82a107151c7c7858f0a923e4429484591f163e0c34484b1020e41341cf50818a920b1c7c8507f802a0044037507d805614f4101507b86ca111c7c550798a7200bc226836ca0ef19540a58488a0eb062404f50738272191c838c15f20df198c836c7310ff620c2835c5d30c0141a60e381c504fe1b3c17450678baa09fa832c347026e192416a86630ee2211441541338ce61302096c133002604b203bc089015d01d603b800f00e9418e277850aa0c3159411f905f85ba16de02c82228b6716dc28785b28c0b041409545ff8bfe1b0430241078b1e16d2082c107020a077a1efc5df07bd41761a8827c8d5f13d42ef83e28d5b1ab435e86aea09f000c827505b89ea0f7a3d3c7ef0f4d416641a87aa8f3f1bfc3cf5057906a1d6282ac7a10f59414e00190518b22095a3e8c0af003204aa383c7070fa12036000855307051c06380880c8f431c043d0504f8b1e0e723d9c7af10521f3a3aec39d0f661d72826c7ab106a20523adc75b04151d5641b8754a09715042a18eb484f30d4413c47b38e161eca3adc755106e1d6a824c45f06e9411e41a8752a08b042c22a81308e4b20943925043828a052400d5041828e050c00d435f86960d7a81fc67302ee130281ec6010a7e180a81dc05d044540e627883a307bd40de19881f906bd40d608482ae8c8701a4035801a8c7b190c28f863c927740d418f893b127a131c49c5035928e252c263894c9f3317cc2f88f98a0670424818c61d055d40be0e381cf035540b616b82f2a057148c1528224a0531b1435e8175062d3c6e78d902905720b0c73a50299d360ad47904f1b9d0e3c6c15e8f52a04f015402c81dea04b00e4098502388860d9a810d0212046007c0118d70a0474084674802919a140860108027005a334a80fc1f506a9) (ReplayFast.packedGroup 6 0x46ce37b8602a3631a548d7c8050f1145c68b883a30196031c25f8413003546b633991ab82ee46028d4c5ab0781469e281916902bd46960568129034d468e3808816a3431bc4882519f84f209fc2ec8264a31319cc8c4519d8ea21e728cdc3552206057a8ccc6f52209465e00982ae908319e44205195817e03c2420c17905520c6a39ec73d1081464e0ff80c301e146460288220a31f1594110518d83f614228c5c1770985462620584bca30f16ac1e15185839e03aa8c1c40b026546061d184c2a2ff030c8bec0ab01dd45ee0c0867f098545e6060905ca2ef171431b86a4a1af435c0ca50f7818243da88bc5410b0d444633984c2a20b07fc284472d8e6e1cb2881c7310f1943de2ea905ca1bf177c82e50d98a86158c2c350c58e0e1e6284cc8050fe50d861a58360a12f0da43cd8732a1071d7c39f5081809a013c0ef50758a7e160a839c5d307c141a629f9142a047174c2fd501f8dbe135c27f484b822a189c1584849812a03b2423c539218909de1a88276908b00e484b4843869e437a41ec351222d20ee0f490d8906f125c83948358dca4412417c02720e920a62999080904f009488846718ce2420a3aec0830eb92096277910290470d0c87b40f38b2a03ca410c6f70c0120260e490688ff700cc84c47ef8a62423a280c4e70a010b561a382d486030d14180426f869209ba3ddc343203d0d561a183548f2300bc81144b789d212da1e8c4ed07a11ca63c887288f1f1e443c747838f221e0a3bdc7910ef507063fd81c08e771fec39d47858ff61eea393c7fb0e4d1cc63fd8730801b1e1400647698f0a1da23a8c7850ea11c863c287208e331e1438c47098fde1c223f5c7ef0fd51f1e3f787c68e3f1fbc38f47d38fde1f4a025c8250095201e41288228f7320943dc4103905e040a3ebc82f0fad1dbe417876e8fb720bc3ed4805907a20ea3bfc83d0efd1db641e876c8fff21143ff470d908a1c323ecc8450fb11ede42287b68efb21143be4771908a1dc23f4c8210fd105be414816e8fcf20a43f347c390521f0a3d7c8290f5d1d9641487648e3b20a438e47c1906e1f023a1c8350e851bf641a86fc8f9720d43e546bb90961aea401c8490d75200642386ba8fff210c35d4615904e185228cc8050a311d1e40185188e8b200428c47438ffe146239fc8090a311cce403851883831d140e047298e8e0702387c74303811c3639f81c082df1ccc0b741038e52040a025c70f00950036386800c8e131c2400647038e06003237ec6fd00190bfe1a282fe86070d14181447789d611da23ac4eb08e911e62758478879f13b41e743d389da0f4a27fc4e709fd13f627384fca2af07d48ab514b869a452a099c4f102650d861008360a2530d34894512181564482870c56f21c143d60f990f4a2171654885517583fa43f2874c62721d145ce0fd906282db0d140b650bf89e242fa833c35120cd41262a1904884f70d4413d428186a20a021f1c4f507c512f627884bc87bb13d41ee43db89ea0f6a1f0c4f507c10ba61a782e885d70d3c175431b869a0c6a18ac34d06290c4e1a68312891b13cc246448b89e6122a244c4f309110b961a782e485cf0d3c1735037869a40da242c4f30909121e279848686bb0d2c1ae435b86960d6a8b8c5d32071131627884c4898313c426044bf89e212fa261c4f10985141e27785068a0b13bc282450989de142287dc1f921f541de2799076a1130d3c844516f8a8218ea8b6c0f100aa08828b5c15b22d31fd4397c82f0e5d09f610e82230ad209f28b3c10b02611d063a081c0a2cb00bc1b551638a82160c291863a8fbb1fec3ee4775905e1dd28b0c1f906bd457e2dc85bf0a4d09de36c827703bd457602e856f0729456e06480c50035456686b9144a2af139c37684fea2ab0d440609066a2a710e47e351518a7e161a8a7c6e5093213548a281e9229b1ff40c9873d8f221cf28a5c6750629140e2738502a01f00dc1ba4fcf8aca161a723cfcf1c8e112480751498ba2173c29351478fea20b6417882ca28b139c0f484d509fd35166a2914503160634668514599f2061c67051438aca160a6a2cced19b206246a2514180a200d4036513f9ca23f5421b900ca27b1afc36386a4a277189c08a841ea27344b429351378b4e149a18bc34d062d44d6028806c8ebf1e143af513382161082897d12f163144c627984ef094d44be58684271625106e27884f3083544b62b685690db144ae085841ea25319d418b50838dde420a38bc7ef0e2d449e01a8072a24b158c1c851238aca087a890c1f7066a447218cc34d0631447e1a68675063144760ba81aaa237169c0488264a2331b74317869284ff0d4413f425380f6094a88bc27b222b17742ec8526a22701ec12c43618df20d82888c52f06d5443e82b871a99af03740708cd68ebb16543ae910aa21b00ac1b6510b810609621b6c53506d9421e29a859100f600ac12c908706d91e6e3f7879aa2131514351863aa07715bc81d5107824a064a882c49909fd440e37c8508a2031bcc35550ff8df208041af50fd818203ba87dc33721f31bcc1af50f78dc20d5287ac4e70dd20fac28050f383fa0d7a878c53506d141ee03d907aa1df17c46a450ed89ea13cc1ca50d183fe4342285c6f90a1503ce041825681db03cc0e380ec8a1713bc100850aa1d743ac29d85371fb143ae75985331d69)) (q (ReplayFast.packedGroup 6 0x8fc5d88b2f069e0d44891823f177e2cbc1a783510aca0894007801702564c24011834f165e0d448918227047e090496d8183034629a45db8cd70e2a1c7404f530b8c02160296bc34f165e0d44891823f0aca089400792d7002e2f4c231812ea5af4b5c597834f06a2448c11f8bb2a5af4b5c5975309869e2cbc1a89123047e2bb2983c02506d6439c03353058b3a099a96bc34f06a2448c11f8aed0062089c29e9293a126080a885c7a70e65420e2ca908322152ede5db8a69008a4a4a12fc34d069e0d4413092d704bd2c6e58d85310a5e2bd258dcc0f0a7a2c6a832c49d20c91c3e3ba870ea607236414488dea6030d341a7810905654bf609c925525d741b40ad529381ae019a861c5250c7528761a6834b25f2287457a8b7f25fa0ad460b929917b1287650e8baba55a2bb250ec34d0696430c50e82b525d64a4c19d8baaa5ff003c00b812ea5271a8c5d5d2ad17612e8e11e9290972b089c1a7834b046e0bbc5e64a1da5f22eac5d18b95044e08e49488a1c972b00c410185450e9e1e6c1b584250c7e186c5ca842f1739430e01892f9057a2dec949822704061d3c3cd90c2a5fb2bd497dc2bd16fd4be61a6834f06a24bde15682ab0a46005c11252f5869a0d3c60b92bf16fd4bce03d8098a5e31c042bd52ef869a0d44976c5a70122099a975c34f06960bcc5e952e9a38a15ea973c02300422a6a8e0d1c10ef14b961e38c6f0962318a560cc6f03122b02971c49f13d94b863058404911f125c24f888ea5bf1f4c3a752dd8daa1b1430181db07c22a3c5388a77078e17cc44452db869e0d4496cc56f00ba089296bc521002a0892926c07d249a027296ac55306fd4b4e23d92d180a60e4a967c07d01394b363bc873102b54b2e1db81a6a593186c31c52c7869a0d3c08a86270565412601e90488b5f426c2d752c5a5720262957c34d06a24aba961c34d06a246e2960c52b21654afe30e82aca57b01ec04e52bb803204ba95cc71d0e994ade01e91eca56b150c1ba52b38a8218fa958c03525414abe044825ea55b0d3c1a582f2a557154c954c04507094a9e23d912aa54b184c951c10108094a86085812ea53f152422e900ea3db15248f64b2f869e0d2c1798b2ea53b118c94dc03d06e94a66351833aa52f150c80752958c3644ca949c34f06960bba948c34f06a24a3e028821ca4d3125c934528d868a19ac3ff528b8ee21e1a944d2892516269c1f48880a5170fac1f28878a513220c4d483e713854a1e018919d86ca467410144198a460e4420c848c8c43189431046958cd61a52942ce051f024a0e1638e8ea50318d431b9114a4ff1afc245527d83fe1bd4831527b838e416a3dcc1f3016a1ee42815279815649de0fb81aaa4eb060433f84c0a1331b7c84c5273817a02fc00d52718de21422937c27f233e1b0481b526d864e24fa935c4d7032949a609c864708ed211e3a18846a4cf14f41b54d3d9a7a08ec11a8e969a7b34f411b8d048ffb140c16a877b0ff942460449090a4cb134426789eaa4c70f9445f50d783d2059c26590d709fd0b5609b864905a9498624b89b6a4bf062c0c68d7aa4bb496c4bf84cb1161496e26484d7115549660a5848ca34f07bc8d3525783de057a92ac6470cbd494e09b81391255044e09b924e821f044c08781dea23b00dc0394173835644740b98264a4a3004400a8072a49f1b940f7849f234d4936268839ea49708fc2c3524983da491e1958822a48b0d340ba81dea48705d418c5241815a0dc41e1503d8d7a19e433e903d0a4d48fe8d2923da442006a91dc0ab01d948e62ef80cd07c1484e0a09212a46f067c0825235811248ce2ce8262a463098c046808901dd447e19a911ea45f05d4894522d88c618fa39cc61d0c7d162e0b384cf220d16262c4851b0b151cd6064821904fd056601980ae81a7102c24440d182ca0d140f280d3031e034406b870f0e5e0562069c7390e6a1cbc38680d302b148ae2a2863aa453010c10652158bbe48522d2c5a504c9489e3348694a44b00d403742e582860b92911d08100dd1ee61e887b90fed48860b88127034d486e26981ef243548660a09218a43f0424155521d8296122a90dc49b213313fc84c8692a43313ac1a2864b053e485e169877b0d754856066827ea427192c169521187be446c86f520f802e04aa906c3a324191cb6396818e8f7b1ca43de520d8d7a1b04905c4c32413073c82d51fb85da433435f86c123f5481e39e8194a40b1cbc38752038a5e0da2900c3d1072e130a8ffc039015d47f60e784c2a3f7083c13f81d505d147e62b7805d0725437e06690dea3ef1c843ce424d80c208142b9824ca3eb00d42a091eca3970d348e551f3806a420400d51f1a13213fa8f7c1cf01e146063399180a2d307a424d811f22d245128f6c46306e947ae084812ea3d31474292863e88eb125409c850308ea1f6c3fa51e78df2080428451e58e761e328f1d19d06d54786378918ca3bf1f643f88502a3bb0864151801aa3b71bdc87951d982e205cc32151d782e205cc00d50f983fa43e288fc175223d47560b881270351474e2819169a2d205828e8c721103d473e2e186aaa39b193436c51cb8cf20c5c310c6210db147260fc91c78dee0d7a8e2c7010e95470e3c691c18ff2140a8dfc05300dd46f626b86df0a0146ee37a8508a373167413051b78a920dd28dac6f52319) (ReplayFast.packedGroup 6 0x2e3e93188b69717115c8074b858dde43025b9c23b21292d9e0e1918496bf01241054b5581ba02625a8c649242d2cbe3bf8302964b2c9415e82bf19d12c9667582c71a0520a628b840681b710e430580fb1052205440e87cb0fd6101409c843903121a2441484e3249e1a240c484390c1603ec40a881d0f961c7c3f58405105e138c06d84fb106d2c6e36484bc962b10140048384944b14ac5128b09a38a080a57fc0d9013d2b6e03e8098958f1554021820a9583154c0228382955b0b5c1114aa78aaa48a23aac75504052a6e32a9258951f00a40118cda94f708a410147558eaa1d2a53bc03124cd29c63738a6586aa296651a865e941b0d341a5929885e32eac50682f116fe0aec55942f1975628341788a5905764ab455642f18a7a00c453291e305e1297e0808a5e85e314f4018834f0696080c11382f11559299615d853d00620d3c1a5836b0f3a1d44101822705e22dea52fc613080d29665538449173929162c885b4946b1e3c4194a218962101a506ca0d14b24b1c1a6834f0696487c156861d14420cec5848af5153610dc366834d0dae1b141a58339207e2c5423586a5076a2bfc258896c94432c9454d82c515e1286e823820a941b0a74506853d0a764bd2506ca1b141a28d49638a21086e113450e8c9894432914163834d069e2882525c36b213a16c2522c34f06960bc40188227233928d69638ac7143a2b8421a8031043e08a48ce4a21a57e2f4a50ec34d069e4afa50dca0d15660b1c14e92f4941b0d341a7921e9313426c50d48898b2220a238ac07d09620e7a1cec7510405087e52f839d165e26245d5821f0a6228d438a802304061d243a7874b0f3e1c5c3808a208e2b28341ce8bab043e14c438a8b2f111200b40148a45143a4be41db8a64948b0e74597834f06a22e9c5258adb00a24c0429182249113087c51a8bab0a62080c3a58701111128d61ce8b2f25b62912510c553008a15ec03383e9070528361ce8b2f14be28849778a0d146a16445384a35843e0e7459792db146a2912538d2f916a128861ce8b2f25b62884522d2f9170928ae85b85b094430e7410f8b2f141a28d42c792f917152836597839d13134be45c7439d9756087c2988a0d14420e7401d83b31456154c52f82030e921d343a5909b0e0226245128c4118de163c08387430d12184c6408c630a92115c1ba49899756283410f853114be080c3a58701145628841ce83b7131128ae510839d07660edc5068bab043e14c459792db186e308c60e85e90b1e16c440f87510406089c11c929114550e765068bab043e14c459792db073a297c1018a450e9a426c96085910b1e2d7c9778c1c94bf087c11b8baa948b087c2a9839d141a2eac29882030e961c0484a4a258aa617a42bd4a1b873e027426881069337041c2c7924c873b0e7459792db186e28345d5821f0a6208dc101874b0e02262663d88898aa6293a1ceca21043e1c5459792db0daa076c36281c906a20d2c1d883e101de180c1ce8a7114f629dc96e85f3078e266c1448988873b076c51083b1141a2eac10f8531165e4b6c0e88889252201445d18037044e080c3a4874f20b21c7c5ca809300362d5403d92f3257a03746118c4115821654085839f25ca0e72444c6d50e2a1b14510860303b6072407783b1141a2eac10f8531165e4b6c1a68351111208e406b82030e9e1c7c9798099143601e49824a1b941a2eac10f8531165e4b6c52f8b5f14362d9c022823901b21bfa510ca0d1756087c2988b2f25b628845f98553148a2894948822704061d2c3808bfd149f17cc2bd4a45843e2cbc96d8bf30aa62eac2988239008a080c3a4874f0e961e7c38b87010706019c2bd83e917f928865068bab043e14c48478bab043e14c48494a0d9756008c018801d057a28845068a2523da293a510cbab165e0d3c1a88051174608945d98a2117a6146c291922c843f1c54597821f17462f3210fc715165e2a3c58d821f19860edc50e421f8e2a29145478b1b043e303c827879d0ea241545d5421f8e2a2edc5478b1b165e4b6c6188a45008a2eac01183b318ea31541e38b9516e6020c10f839c972b097c597421f97562cbc1a783510f6a1eb43a887a104060e0c113854d043d2c6e5d58715163614dc1db8cc2951f1c545228a8f1966330c5ca850f23452e5638a8a8f1966330c5228b2f172a163496b8b730b2a31541d88a1ca5af2eac011834d06a2099c03c8235258b035c9628202a3471c5459792db186201142868b1b076231d462a83c700fa29a41c14b958e2a32cc6618a8f1756291401191a3172a080a8d1c715165e4b6c61887490e9e41643cd904f181e0ec463a8c55078e01f41ce504f9756008c1b44cb38e2a2a3c5d58a45004614dc5db904f18aa01f48d187490e9e1d3482c871f21360e7c04e85b509a232ca8d1cbab0a6e41560119054a09f1c545d58a8f0a6e291401192ef16e6413c82ac2350405413e03d874f0e3e2efe06b8098976f16442c78b7325de3152406c3c7209e41544064a358a56154c2f4857b234616c2517c71b20b20e72444c1db0daa0f845158a35145e17cc06e83c7111129a682a839c8e2b2cbc1a78351224608fc5768715165e0d3c1a89123047e288697c8aad05762dea506c02d25ce283238ec54108ba0dd238ac34f165e0d44891823f0482288498492d705862cbc1a783512246))) (q (q (ReplayFast.packedGroup 6 0x316425883c7080e145c1cc40b79492304c02380b909c632942308ad9005e32dc212836707921e543e087930f961e7461b813908a6324c07d8a0709ca46bc5ba83cb016e14541be8379080e003425a807f0e5207bc0f583ee816f0f2c5248c1309e20ed436986c30bf602e402384e3194a114c6498c3708c22b640178cb7084a0d9c3cc87e90f2604e407d8a0709de139427a83fb09f613744ec81e3030a02dc39444fb89e213d44df83e513490f2e5248c1309e20ed46638535235e2dd42c886d30d8617ec05c804709c632942298c93186e118456c802f196e10941b383c908e61e543e087990fd21e4c3e580fb140e139427a855707f61d0c30885ed09f60f2c35d85e713b517b627784e509e2136c4fb86870bce1aea2abc4730a2a155c1bc840709661aec27d85ed07d90f2605c804709c6329465b8453192630d41e484b1198631621e4cc350f321fa43c987cb20b230dc09c8a491826011c05c84e3194a118456c802f196e114c64980fb084a281c27284070a2e184430784790fbe1f746618c5907320e7c05b83c90102200c39484fb03c613721fdcc370172011c2718ca5196e114c6498a49182612c41fd8c59235e0ed45ba8cc70b2214d43a14c379492304c02380b909c632942308ad9005e114c64980fb084a1b4c3618c3718b20ed46638c790bf60db43c9879f0f96101428a8cdb18aa0dfa32dc65b100320b44004c5589de13cc4db83e5137130de5248c13008e02e42718ca508c22b640178cb708a6324c07d84250962100c3838bed8f320d9a271ccb70172109402384f109ea31543c987cb186e138c5f6845b0072324c2388c35196604aa5f6c48f149202e427984f11995138e61b849518aa1e643f4848f149202e421284f309e2060c26e84e317da332e56c846721d22e9463ac2bb163d2fb605c804708b6068c6498bed09621a3c62c83b5198d31565248c130172109462a8366986f13cc2778c7909f226da524c0b9008e1b4c361845708ba118c65b8c93194a2b640aa8a4924c230d42388c7507660edc62c85fb18f212c461b4c758172011c22b8c9308ba32942318ad902aa29249308c3508e232dc27981cb03a62a4c0d38189117102e602380b91826152492680470172304c2a49131194a05548078a488173011c60e8c93017210bc65b49f5a35e31621e5c3cb09f61aea447c0490aba0e0a06dcb49006a498c52440b989de13cc25289ad245226c2023cccb0d961b0c2788047182602e406d8ca5196e223c2288c9307660edc62c8cc70d4a12c434489c0911f430406dc0b9008e304c66586cb0d8613bc2798497076e27d205cc0471826332c05c80db194a125c6658047182602e406d8ca50d864b6c4478c590d9613bc27983b113eb32dc63c8cc70d4a13e434489f4911f32dc27984f10962324c87491e325c62e9206dca9309de13cc0e581d309e21294228845f196e324c56c81a70312036c62c84b11175036e27784f3094a117c56c8451192632dc03080da909f13c427a83c70962230a06dd1af07622dd4663859101b502e60238c13109e02e4898484f994a292454981dd09de13cc0e58c7901d6036444740b9949232dc54981dd0396074c22f8ad9034e062463c80eb01b2213a023cccb008e109405c4047808e31560188b1e808f332c82780468fb3451c331404795b2332c972860b07ee48b429c836b0f321fa43c987cb06c6281c36586c309de13cc27284f109ea18bc65b84b1096a31648d78b7518aa138c0c181e3025a11942478047080a27d407a86a50b7a31d409540478272191c1fe815b0e561f64386847900fe011c37e4c5589de13cc24f8c54a5cb332c27984f1192643a45d282bd163d48b666584f309e248b464990e9174a4b6c96e92e3857e2b6296ec455181d4b6e65284ef09e613c424b92e2a45b332c29c836b0f261f2c305840125b644c491652db87ee0d8c96bcbf308c94b1e02990ec8173113421a80b915b14ab62c784b10731106e20e841b00264a4628f8374a4cf115c60e526384562c7a930c4f309ea2f32926d29b15b148b627784f113ca48a62498ca4a3c7116460749eb88a2403a465c4ef09e2232c4f384cb13d546be27884f5234702442d383aea33b18741584b8f8bf62e3a8c2c015015d43068988ca48173303c64940b7816e02e437e5095905a198a849d1af0d214156182833aa09f0b1c58f4ceb89e613c48744cdb986a330e27984f109ea0e341c78521002a0eba659c019002e04248768ba50a42297c1d784b118b13206182833898f70bac1794c7580220eba62ac4ab194931066208c5498c713bc27a84f310fa26dc1f389a298ab13bc27989b6988313cc27a8c4109e626e2620c3e5134530de27784f309e213d44f689ef07ca2742611c1f50dda19a4264832b248e46bc3494bfd89de13cc5e9c49f24c1299e549852f17e62a245338bfd18462f4c1b5879d0ea2080c52d4c3180a201ca611c4250852303c5414bfd97fa2a4a535c10b0845299e52b8a6715320b1c52d4a6794ae308c53591090c3a299c15d8a5a9847295c1608a5a981f13cc2788c0e983b186c20d4c0f821610725fec23714b52fce27784f3095529d653a915d14b92f4e0188a5a979b014c1c74bb7996e2c646068bb38a5e08dc9434ba791962e8e26488c6973b163c525c535149520d627384d30c5a20d45cad1470cbd) (ReplayFast.packedGroup 6 0x11ac4d7499b89e613c44cd49f589e613c4258899b959643a4463c8c71555262627984f50aaa154c551915d1575231e15e8a9e8e832b9402387410cb22b423a0c41b159612c404a81dd039613c456285e7157649844cd8a108bcf13c427a83c71349106e27984f108a2106a1e4c3c9016e179c46391e3008e20fc4c48659191212c404a81dd039613c427a89a50e8230ac9308a3f18da266e07580d910fd262627784f11962327425889bd09e613c424989b4918f011c6308659189e20fe22f9130900713cc27a85550aa62cec8ae8c208f7b1ef41e847dd8a2e144c58a45e797e6179a3dac4f309ea15542a98611966e45745fb45e7816e011c2f38c1b0cb230222f3c0b70792011c297802b0bce0dac3c9879f0c2219645e487b50fba28fc1198043260e036463647dd806a2c4c15e8b9b19d60424232812e8f6b011c3438b45189e17b451f8ac10e830f1c636468789e613d45a2915d185518465fe8cb08bdb00d411e8c308bcf111c21d8cb08aaf13cc27a8b4f22ba30fa271c4f309e229aa1e4c0b709e613c466083c9191e43a45d082bd16310f2605b84e307920fdc96b43c9808e330422f83c889c7330402391310793196465043c1807a0dee2a3837481fb13cc27a85550aa602e65a3915d185d02de02380b9183a0f2427d80fd191e303405b8429078102de05c8047079213ec2ab80fd181a00ac2978c1d191e01f41b5879320b21f2c1bd839f14be16545d08b7107f60c1405b8b1886f73074647837b09e626b21bdc3fd0dfa0dec6178471078344c4650437b807e13cc27a838e81fb03f41bd842f084e44c4604437b983a13bc2798c050876129464440fd812a0f042ab807d183a03f42588c050a5e00ac1b5879d0e4202740c1818d09a22f9435188ca81ff16742e340fd8aae01f460e80fd180a14bc015836b0f3a1c84271809c81fb02541e085570396074c27880fd01fe06ac5ed818d118d03fe27884f313c213d44e5854500fa1a8c57c86410052148c30e8b8306fa04043ea800d007e0dec8768bf681fb13d427889cb09de279404a83c10a8a16ac2ab807d0c56072c0e984e50a5e00ac1b587930f3a1e6482c87cb0e421fa438a837d0a2e164c20380fd01fe138c46384e1012e06ac34186df016a07cc18e86910c8220fc30e89fd0381155e60e8c4918a62fec297802b085e0dac3c987cb0aae31742a285ed14be2e3430e86410d46179c0c68be08bdb314c60e8c49085e31742f6860f89de26c22f6cc53099618f42f3c0950396074c35181ab114d155e04a91a889f7152494d44e389e225b427784f106cd0f2660e80950396074c56a8abf034e2b2c25884ef09e225b4455836789aa25ea05cc047084a02e456a8abf06ce2b7c1e48457156e14bc015836b0f3a1d443f78a9e87932b5404a81cb03a6069c56584b109de13c4455897b031a496c55886a312fd0df62588a5e86cf01f421280470a56163c1b38acb08ae2adc015836b0f261e743cb90590e4226221b3c58f008e1c5482c88150b1e4b0205cc46306ce011c212846308b6118405c83c900f60df46508c8f18a630342ca852f00560dac3c9879d20ae1f2c27d83fb174204043098405001a1d0c238803f0a9a43b4617437d808e1094231845b08c202e41e4807b03a61b2c2718c49189e2fec297802b06d61e4c3ce87cb0aae145c2f3837d1719179e22d8c4908c2313c21284f309ea0404202800d08e200fc1c78c208aaf1f2c82b807b09f60fec5c681010c261014006874308e200fc2a690ed1841138e2ca84e3180a12c438a87b50f621d7c3838a5f17060fec27dc2fb2225138e2ca852f00560dac3c9879d20b21d4438a87ef16190fee30e83cb82120ac21e4c6cb03a62d745b28b6b16e214bc01584b106d61e4c3ce879720b21f2c390909b14be266c5a98b7706fb187408482b106f3442418c4367812a0f0205cc45b08c6109402380b915f22c645868b030a5e00ac1b584b100fa1e4c3ce87cb0e42297c575861d02120ac41828af3031a027205cc45b08c61094023853100522edc05c836b030b1e743a8908e817313c46028bfb0962256205bc0290a621e4c3ce90590f961c843a88203044e08b411c818500fa027404c80cf01722fac5f284b1016d06165f082b5030902de3158a5f016e061659d8bbd171a036e16b9032816f297c03e839b013a0e7c04c8517019e079405a840701fa03fc05b80b9831a290c8a08b46816f13944ff82cd0eda1d02023c3791492304c05b8a93005602e42128047163e14f40c2818306ce2b6422d8c9306d64a1c3c987cb14be2e948198109179e0b5c06d812a86cf04740c2ca4918262c7c29e80b7152600ac05c842506d602dc1b38cb715b229246098a9300561e743908185013a2dd403e89f486cf0de45248c13016e2a4c01580b9084a011c22d8461192632dc65283670f261e743cc87cb0e421fa404e84dd001612542014379996e02e41bc804709e613c42588c9321d2116c5d28c7515b10de662c8cb7016e2a4c8d78b7500f62924609802b017210941b3879d0e42061456c8379198e14d42c8809d09a2427a1bcc0b7152646bc5ba807b1492304c01584f109ea166c1d7809d0022006485c4185816e2a4c5248c130056062495e40b798f2292460980470172138c652846115b200bc65b842506ce1e4c3e5905908a6324c07d83c9016e)) (q (ReplayFast.packedGroup 6 0x154c0a780fd00fe2bbc286857306fa0aec15e80b714ae155c4238479250e1ed223cc03923d9053e2a9855514ce01fc0aa85530aaa15342b98a57029e155c81982d71661053e32c807f8aa615542a6857300fe155c0a780b714ae211c1be8039057a0b0c07e81090256068c53a8bde829f154c2aa807f1406155a07ec4f309ea2b6203fc5530aaa1a1c41f87b5004a27ec2a8850d0a2a13cc27284f516d626245d2842508a60dac07e8ac50f2603ec3e58405080e12c425a8803235e05440a784790fbe1ca402086fd00fe2caa5d2c5530aaa2dde8988686907f15cc41f854d14ea154c2aa8a030aae11742a4863f0c3a2e2415d837c94070b1c1be483f907e295a4fdc4f309ea280c8ae89fa96b3498459c8b33847a01445564b3194ea2ce2577c5530aaa2cc45778556966310f407e4aef884a154c2aa8c1d158a109c07e4ad9971245745964ac589e613d45a0915d185128b627984f5145a457450c4a7589e613d41c64a6789e613d45dc915d1661298e15e8b2c93370af45c4484789e613d453a4379816e011c27984f5108e15542a98a75008e211c2aa82090aa6155c1bc8a57021200e44cd90c90d96074c18c921f05ae298a4cdc0470aaa154c2ab859d13360224132830514c70b0c5994847808e0de42988a57021233ac10480b70da607744238a99193a00e41da8c6114c62d3c116812b025e068c2128cc10962299c13f923494cf33ac64e86cb03a62de418c85950562181c3a187330e921f4c1018005080d298e01c81090d96074c16b899b176e487a423c84714ae0b5c3618a670072298a533ca57016e1b0c5338a6f007a298e90f810905e640dc095499b85ae40d4292899b246927a68238710908f0de44f48a5702122b6402380b7158a211c5314ad994ae02dc0238a6714de00f4097845f0cb22a22423c1090d96074c01c83b50256068c18c82b10c0e0edc161853117c22f6c2ca8031108d298e53180390256068c1618b58958b295c08481cb03a6167491a826104c60c140088ad886f3295c10480b7008e1b4c0ee8a5b16520df41bc859d246a09fc4cdc08904ca0c1401c81090d86072c16b835f00360844177437d89e613d44cd4379876a2c0c57485950a5a33ac586860b0072042439f875f21922ba41da8b030d96074c18c921f05ae2b9c13580f28413295c05b8047162a08245868a5b076a0edc5818af9163214bc21783650f261f2c1be8aeb07f618745778ac50d96074c91a837896eb02241314ac5a0660b5c4f4c6d303ba09fa104ca57008e08244f483b7181a00c458a8c8f01fa14c45b58ca108520dac3ca8701149e31ca4f4c0b715190826023853114ae02dc5bb8ac5076a08245ba8bfb006210bc1b587950e020ed44018a4f188908260238531162a301401883690f26411c5e280390a8a011c36986cb0d86074c10486a303460cfc0958109063616744f44209962a1b2c0e98be5056a2e5c1fd903306320b4416b859d01122d041318555045a09a41044b7589622ddc023853109de13cc27884f5174a2dd44de89b5134a2f3c1c79261007e12546048c6d147e0f9c11c9306979f12c42f3847109f2309a2f3cc6d0bce30aa5dec0390d96074c08483fb003602245dbd0c906312dd62178b74974b2ddc52b84ef09e213d423089af137a269421784d3180227041f285c3137d2dde52b854525392dd62138c0893bb272c26989dc96d711848984b1588b6303a562ca6714dd2aae028911c94af02dc0238a5713122a7c2988aab15be0edc55b803106d21e543808ac5149f14c411b8a4e95572a7c58a80470a622aac5624b6380620da2555cb6313122b945558747213617a42d6868915a92c565b18b1496cb13c427a808b075d2d8e2c78591157e46bc5524b15808e2a7c5b18acb183a115c2128ab70a622c541b24b638b562a7c05b8a57008e1b4c36184f1030a2adc56a83b3157e12c42fd8ac50bd226fa0c2c531006206141b44aab89e613c4305860d159643a45554b5d89ea325c6338c49185217a45aac3c713512c7e0ad8a6ba2060d524f4c6030b8d02de05b91af14d627a41d88b55163e2ba25aac02b15f12c7e58383b1008e2be4901879d0e4203749794b158f2e426c85949e994d62a7c58a8a6b016e46bc02386d30d8613bc5748b19163e2be48f18b55162644bc32c8b2908c617ec58385e909f227a25aac047235e2ba458c8b1f107e2be258fc59100f614ac0158b1f16522d5458992dd161a10bc88690870f261e743cb82fb0f961c8484d83fb013a16d457584d114bd2d5658f8b290056164403d852b09de13c421d909f06d2421c3c9879d05f61f2c39083fb013a2bac26884d714be279422d8b0c96572d8c8ae8b2a963f111c444909d22192c565358b2295e700640984a93952622ba56cc1ab02552ac62e18340952713bc2788981099625f2535c029008e14c405b84f109ea1fbc3a7871f0f3629ac2cd83b1075e0da403c8b55180129ae05b91af0da61b0c2fe80470fde1d3484d874f0e3e00a42988a6b16ee4bcc06e8c7e94d713bc27885eb216616cc4c0897d0b2213245b84a49821204aa3f7c0290fdd28461e3888e940f15540218233041527fe29890a693fb30ec8ae8b4a93eb1674132499b8aaa154c3a0cae722ba2bf21e4d1f706d102de05b83c915aa2afc3a08ae515aa27d44cd8ae515aa2adc22384f107ee) (q (ReplayFast.packedGroup 6 0x14bc8724bb780f641425dac53906d504c60828130974f00d40974ba58caa48725c7c5411f9d20d62af85610db1126624c883496f319241694b778112021482e4b7388162d725b2c9bd10fe0f9c4d24b5d82ee13025acc1fb0a0d2d2e01b806e96830ebc1dc4b378cee2cda59fc05b071d2cee0e681c5034d2cde0bb8b33882a130220cc017028a1062598c59f075d2cae121807495df159c1c84ad98daa1b3c279814909162b1602b81de958308541744a839506038406e8cde9507356406b8db294eb29d46fb82b51ba529d616082b71cf9299e0fb80bf03bd297614a8942945b15541054a2994520aec1638f3e945338fc15e8df4944328847a582c71bf1288615e82bb1ca92866114821e9407188415849fd89ea030c0ef49fb83da056a4f1d2590296114c245472989261ca24f0c7e70f9d262614f82cc920f38e476182c72001175e2eb852692070e8c45cd20d0a12070c0e384c3109f1b2482d4847816a0fa42e583d2907f022413248298d821b24352481382ca0c8c37281e9099613fc3fa87f10fe620b43be87370cca05b415f8192832b059c0f481948f6b07740e580ee8e531b9492a470198c246bc5bc438589de13c44de88bb09ae270210ec6e503de477c9344209858e0afc575407f81b6072c0e9857317e601fc9338209043a2a2464480b70232069c2b980b7194206242b98c6d109e0e14627421d80fe152494e857314ae01fc38083630e52087458c472982aa290a380c0db041201fc2b98701084e11c427784f30396074c39488b9034e046423180b713c613e453f472988e213bc27984f1136a132c4db4701841201fc933827d0ae62a0c05b870100a200dc3da8bc48e03055451d420980fe499c06d820907661b4c36184f309ea15cc1db85fb0e0231cc6478c53197617a41e3847113a91c0638086d30d8615cc2fd837709e613d45ae84710962268c62a8c448e0313cc278870108e226d2380c6d30d8615cc2fd84ef09e2325c63385e909f227da2f3c42713c108265f9807f19420ecc6279267191212c406d83770766179c627414f81f6288203fcbf300fe15cc394852f029e02dc52b8209162a1c045fe8a89162632ac6448b9b0062184c84b858d0b1e2d94627480388e24a923eec1a3011247fa380c573029e295c58a8bf301b6082413e903305ae2f2436986c30ae617ec2798bc517a22f0c23885e91371053e394814f17e62ff4297802f06d61e5438087dd0be631b23efc82d0cbd1f7603f857b046e2c4a3a0cb9b05762c4a394cbf318121ca43a0815514511ed611e80728e831ca410e8af88e532fcc60480db0ae6295c58a8c0508e2303427784f3136e13e460047158c3a18ea343cba71191184637290d68aa312c44148714870b1b4c36184ef09ea0ec45c788bc84fb09f45f98b4484fb036c2b9827d166e0e142a8815514310e1627984f5016e295c52e91e307662d0459d847113460f1c59f427d81b6123c03f85730a5e184434380b714ae29741c28b41181e116c13e438588e210a41b587930f3e1f2c3ee83850e8600fc3058613169e2ef45964687968e184406d852f029e0dac3c9879f023201fc27784f30396074c2788687136a26dc1c284cb007e011445c8a19034e02b4055806e8d0f036c27984f108e22d048748b2d05762b9a308c03115cd155e000836a8aa3036c08c84f30396074c5a38659169e15242a88b8b14ba069c5a0818908e222e22a8c3b3167613cc2788549168e2e2c2a88b4084fb2d3c32c8b44843b1b5c0ee82c705820aec10e8b4f17e22f5c5d78051047a0b5c556852304f9087615d821d253e2cdc5da8b83047a0b5c17a421d97fa087223cc4f309e211e22a8c47108f312c44da421d85760b0436981dd17922d145f48b9b047a014430e82d7043a0ab4182905c829f1094898814e885b2b041bec7a70e9d053e212814f183a0df4660844519410df6225843f1961053e0a7843f086632220a7cc8f085a328206dc0db01fb13cc27a874081b7053c2ab80db145a01fc2b9847906fa0af416380fd06f2299a23cc0230a622dcc308881286fb13cc27a89fc829f036c51680230ae611e452b814f0aa2118c1be88270f3a18463a889fe8aa315cc36986c308f2036c5168239029e08242fe84f309ea15448ae8c3b0bd626ca2a8c5730da61b0c2fe8249169617ac481447997e6036c51681550d0d0df627984f50c21053e2b98a5709e613d42128c0f158a053c8ae837d17ee10bc617437d8ae602dc4238a57084a303c56284f509e6053c8ae837d007246da1bec557086230ba0a7c57314ae10946078ac5029e155c2158b76829f15cc52b8425181e2b1405b88470072053c59b842f168d053e21291b681b749846139261029e2f7c2b98b3906fa2bf406d82c114ad036e15a80fd01b6299a0a7d2610be61b0c2b986d30c062ce41be814f0a4213c457e823708f202dc52b8847162a2d945628c2f184212c4483823d14cd11e69308b3915fa01440a785230dae077415d80fd14ce0b5c11e827d855a0c1413e437da4c22bf42ab82c71672053c291857314ae0af407e8a6705ae40d20a7c14f06fa03f20a7ca67258e2bf415d8b390ae617b452b407f8ae615342aa855300fe28b49638b39029e295c2f68a6686fb2d64533414f8aaa154c03f8a2d0a9a2ce41be82bb01fa2ccc533407f80fe08e41be407f8aaa) (ReplayFast.packedGroup 6 0x1fd4729c72f0eea20b472950e38bbe1b54369839521c600549164e5396f2056c15f865e9c77394c71d52c1893e1842953cffb0bd63ff23d3c5df0f4d42862ef86d50da611fc577801501924282729c5f30be2394a71dce3d0bd638ea6ecc1f701563762167c1230c620b3a94ac1370d821724945815f02ba495c0f18123130222bc4b88337066245cc4c2893f09421b743359219a43225e2945c6490e561cc43b8883105a60a7c49f8333130a49b636e862f0cbd49ae06e8d86a4cb2e9417a5263893e260292cc051009e0baa8efcd19230b038476450b98dca07bc24f8502a11f003c8c242b392ba0acc8ef4edd833602ba640d08f050e0a4c42d4ad9807242e2159cedd0566090c2c442b39dba0acc640835715b243d628e851b21e92b662a08ad8a49b4a34415522d80b642868cf90a104f12b6643190d50bbe254c1f486c90d823b24317863112be45dc4aa47a795de0e3400a80c915b2467c18582788eaf1d5c3d38704a453123c285521b80e61b5436980152102486c73348d984d6236284ac11d1145423e42b828d11b1320676e8541056629748e18243047e1b3c4a1828b12223204054908e9dbb48a484a8edca45317ac2f98ec6a43b07d4873521b8616467a52eca5d10c5480e2ef90d4a3db23841498862a3bf3a642f88e8ea3a70b549458354a38737d447050f383fe147428d90d121e546f60709306a35307fc831519786160992886c1ed2219435686a8862a2cb022413c4077838e068403b8278a2830474897d16b0a05444e889828b05222362889c8df050e243a886c49f21cd423e36486d30d820304352908ea2071b5436981a30c0937666ec80e983aa03a287ad0d321e703c4876c0c30bc142be8ab90af0f75439e37691c30f75435e0fe90cca1ab0a3448850c99b72035c6af50c18c5e25ca85cc1a30fa142ce00c80ae9903399c06080e905e607140fb8c8105d5425e488828b1285423e19d834101420684922904105e5331e663828d05162182663c90f052a216a400c0ab06811a2e08e80d08567331c15986c110021b2484790970a821a9c345895e8fb31f6428150ad8296083c174468b8a821a2c74d509790023a5a847ce8710031b0440085411d4a425c847894f22c222bc19789850c6e25c409681251bad423e2a0908f1d49425e4008541212b17c47624e698246229a6ecc51d0a361b545b380e913fa03042f0480192ba1b2436086a71bb220042f885ef1cd243fc1af82ed03c2425c4c18933093e4254281509f81ae218a734c6c90d821a9c6ec8e690d16427a853c6490cc542563fa86492129427e36486c1013f1a9c4af409b813e000c04d4e6990023b7c1218d19047e39a4021904b044e14a44a1829518c120063608801130a23b4345832b129e0d7c0fe886f00ca01d468c48018d82200484bc68f0d163b6a6ecc6c90d821a9c6ec8ea898c300946304e8380a644926eccdd912bd20064778801052243cc4a84e7387ce259a6ecc6891d4532de65b88610522215a65bc293052a237a630c06721ce43924f4c0f50255201e03c8098900323bc14988708567331c40082b31d3120062a08edc8d1b1b24360835f22c20bb40e181fd015e465c18b46859002198a159cea71dc21b2436086a7056626143468ed88567331c75386c90d821a9c1598ee11dba090c28f89e918c208fc36a86d305160a543428cb704ea218c739832b06520b1415c88b11bb2201c7414e738d921b043538940996f147428d85e104c6216c48f80c301120cb407481f711351a1665b92430d0a226c196891e996f32dc733891f06422432733c0c104f132de438832110bd27a636486c106be0bb40e189e9062e40d41628dd898c318bc4a8480782ea07dc81a82d903bd1a1618c81cf04f10ace36486c10d4e331c7538ee105662614342832b129d1a16476835f03fa21bc03280751a2d0ace75382b305220cac47742b39dba3a9c36085c90566399c4a190ff06be07f4342822f1656345a342c8ef11d6215c342868d21ea0fac2fac7f7100e17d2159c6c90d8232dc739894306be070c18c8c610565423e1958c931309421e144891ca0e7250c195895e928341cc195831f128141ce49a832512a127a675382b9058a3a0c1e58dd891bb00940218a0713d2019a159c2b311ba0bf4741505183ee0692663ccc7209f17cc4ae503f80a60e4281ec5df15dd32de28e851b196d37e60fb80e89beb0a444a14cdb851e253a663ce9f1926331a665c82b0cbd331e76385eb130a1a3c7614cb784e6088400a82629967023c1314c6186be4584630829303fa213442f832710e132961188e5e99271b2436086aa98f3244463ac28712b93186457926d13090ace28f851b05ae2ab400b82b298bb125c97e4c5983de474a62ac6c92079126636e849895ff007c57f4c378a7a4a1a3dcc3e70f7130d60f4926a98271b7c90d4bb588822ed20cac4cb03290876249821c97f700a4101414f8866053a5f8c52f22c92e161a68b8497d700ac1b54be58a5642b25f0c4cb24c92f7e37290d496c714f45b14b8f84822e3a5edc6f721992b060a38ac093c719544f149ff804627fa553c233154d2e2e2a48b8a951f00c45474bd788aa4a9a5e8c1e9237920960fe88248f771bb43dd4bcf88b64a525e2c0c320e52d26278903e84fb09f45a44bc38386073c0774bbd86760d040ba831a9773))))) (q (q (q (ReplayFast.packedGroup 6 0x228c886831d065a027a28ac51d0a361454134828b0f7a1782516c9431437256c17690a112491ef606180f10bdf07f44a14515819e244412482270a52177c1088aef0a2a17ac7f54515a006357c7ef815f804627fc022854a81e7127c372815f20da197a03bc2b3024a01dc079895c84a7052c174420ba5723d6a0f2c2d5124d03ce11380f303ca17c410582430482480c28e85290a36178481f82691b322fec3a4904724dd082e294822701e6150c54782030e9a1d943a7879b0e92079452e92030bde17c42a1854106a6089c28e851b0bc209a414b820b01ae43bc6b0836d088e356a105c2690a8615042b985291b7633746d58bb51b66082c1228205041e094a105c5431b5615046dd87cb208e089c28f851b05da08fc6c58043041614542ae8daf224a0e3400b846f08f60abc6d88d8f086a4a8a0f2c0f303ca090c90192f51efd079629480f30a82150c547822704061d3c3cd8a1b0f7a079250dcdc71b5a0dac2238dc281e7089c29480f3143628b40148bfb0e921d3c82b90470e3e17ac2f8907f0a3a2d7c2ef82631e2a01ec5db828d01312d7e28e851b0bc240fc1348fdd176e3c541398b5f1df928b62f585f11b6d286e50d8dc510c603748014a1b94361fbc3a7879b0e92411c01485f301e6089c431828d19c600dc037803f00a228b477f4ce38a520da47eb4a1b8be636e2079ca5d06a6089c294824901e617c42f58ce30e921d3482b87651b6e43541348273052e2edc06b8d2a84a70dac832892481e703cc90192f481e7297412782530a9214a41138ce504061d24124820505da147c50d85c910c6249486a828d01ae177c69480f312a5286e6e382bd058e364481a8d7c8f7b03744314253a40614a41138ce504061d3c3cd82490a3a146c2f0827306d23c3a0f2d0c910c504fe50d87488277005c03740f3a0ae00a4101874f0e3e0d1c27680f300f6094c95e8de302ca079405a87bd027604fc37e4ce384062fec0118ce299cb008c0148ce49e1f3c3c6d68d511a5b035c6f14cdb928a0a544324077824a0acc9138cdb00ee2572694cd2d04e634a266dc6c1244641fc8b081588d1b0a7c42f406392a6218c492895f068e192409b80628b6b0b544924077a1aa3f042f585f1044e14a47f592b90a86150413482270a3e1474294851b21de3f0c01182030e921d34823909b0b6a3c2441f808904e6091466d80770d1916d629485910b6a1a247de4feb84d2089c1248d5d04e6008c78a82030e92415c0798feb07664ae47df4fc1a1aa089c29485df25ce150c7e092f592a60fa44314fc1a5723f02973c5df044e14a4973836f23ce4a242568ffd25df127c4ad52e79fae4ae601892929faf3f042f98fd68b5f16bc3a650538b2216c440a881f20ae1d4482982028eab3d5493780310ea949be7738f5f16bf15745af522794ba257290cc923052a2172092cfb3024a481c0fe90eca1c704448715207a38625728e9d11311d9453e0ff80eea1eb0f944754de3805209dc9794c358052026c13bd2b90405066e36081fd06be02840cd8276832b059c9039226824b3ecc0ca81250d8207f428441258d8206547d981fd06be0acc470822924de26048e98337115e30d48a7851d0a36178406186c103fa0d7c19b88af0daa1b2436980a922ee25c409890f5024a46446f151d3a4de0acc4708229032a3ecc4c089850dbe486445784d723a6147428d85e101861b040fe835f015243d48c89103023a378a90cc6c103fa0d7c28e851b0daa172481b80a1014e066c49f82770cd617844fe9041208648644984b25964a33f415d8d36a4df238414391d3122148b691684c2a3a73ecc0ca914f8d8207f41af80a921ae474c649c1fd21e909de0fe86c121ae030413b926e832b3ecc900819497a346844c24195856623847d9895d046a0a44889894d032a20045e880c10a361b5436981f70142029c0cd833503be05c48a741958522444c2ef894507ca324c4a880ab032a2282900c6c1220930d636486c109aa1a9431b897097a3228437486c90d8245dc8b48946832b0cbc5e887f30e6e1fc43db80950d92172461a81950372058c900894aa29f16dc8cf4219805a080a0b8c6d50da6410492281df233e05c410c801a9f6747b44ae4d7f894245ca0d8c40b24e9058633288310e6205760b081b102b935f66be85eb1afd3bce0b2914e9a9306dc0c942778d921b4c36086cf20be09da66dcfb31de63524022855d0415320664088ed10de0a1448e4cb7996e23b466d886ea5cb0e440648278a07b398402e903ca5c71574024875704154b6e0bc8642a58f411c516519b8dce466a7cccf991efe17ac7be50ed8a3a146c8ba90ed01dd466e0f6919a9dbb021c76e5223a0fe00cc76e907f0daa1b4c01987fb24454966027848ca4371b5436986cf00e60bd400b908121c649628e9c0c106ae30c490d516583020c6a730c05d044133fe67f82311a2901de2ef80770f4d2e56688822f1cc11e1606291648e07479c94443d1964a34620e0c6e703da474a0b7c355146a198a090c04318c101de892800f00ed03de3178b950a050206324849880c718bc36e80b509da07ac32f883110561cc43c281c1251a1ffc0ad815f07a203dc0408669023a0484031816f0e0548b60c08177067d11fe02d847f0725438e18382b0a14307bc24f8649026e1b9491647a78f4e4284871522d8a06) (ReplayFast.packedGroup 6 0x7bc08f916b2289066e2ea819b12b910e67c682371d25066e0cd91c2843b126c09c821d24aa10e489746658a6e080a0b0c12302c106ce11a8ed08337199436090d700ee375c3d3895b0336177c4a984ed11c217544ae86c105ea15e437181b31f6645cc4ab8efd114506ce36085c9091e12844ab8647106e198c0d981e310561ffc451903721f624dc335895e8337199447085d500ee17742c280610d621c4c08e819b11451e9e03b8665222a177436081fd06be1e9c2ef89530baa25746eb90d707ca07bc37488e105ea15e424f90c90fea20b4331864712ae103454d4fb3a0ee103488a496183de1ba42f983e5106e25826ebc5d512ba199403b85d50bba23842c2895502461ac409185790dc612740b0c63102c129ae821848a8d631b040fe835f01821ac223bc47724260fdc14e86288d63018411a823b0e2629ac6eb46658baa3eca330c6650d6219828e9c98521f622ba879c9110512218a860d0f310d913f631786e509f9332e3248cca9faf3f5c4754fdf8c62430227ec6b509f93f0e7e188968d6b1fd43f9882d100a197c35a91189de7219c14288e49ae735cc477407780ee3f7c2df8ef30afe17fa8bec08d04c53bce03b85d51de645f27f5c91f11de0a0c4a84ef380ee3fac8cc80771fd6476c18e86c90d823f7c87d833322ee39a47794fdf9fbe257a779c95512b6228c77989368d2b47c434a51c1905a201478ac62f1e2945b6255916d0959349e11b82291a4d467e228848ca0df0cb44564fdfa0de01dc2ea8fdf22fb23844a1828312213f7e7f586c103fa14247ef4efd83c620da652cca51df93f7e7ef80770bfe150c2b98feb0c5e256c36e849f03de199441887f909fe135c45180ab078545b62058a9a9dfb3b141148efca2d346448b64ca5846e3292732c23b045e08d47324c1383de126431686b51825444e4a282891225440e48f828912a143be87990ef221a250a879c94d0512246a877c32b1285332e9468ccaa1db4bac32f50e7860a0982864c49f0dca140a7f5d06f1fd5421e36e8965127a24bc2768b518cd60a7c09b8b50a0df01dc2bf906d8b8217fa41dc4d503d61b9441d80d722d120ee08e849f0dca20ec8975065a0ca41b4430828310b541b642b9065a6060a3c142890ea00b052c1755003840249c27f5c8e110c601dc2ea828512213f7e2e080769fbb0a141f389129faf21b4142891a9f872134142889a9f83401411b8ec89ae721c4142891e8f0b1e148cf4d7187a2035c6b88d81057a35ca734c11d1cd13d6e4c090a112613b7e03082489ce7127c0f790a10a0621743f988051b1e227481b90fb124224cc317866b0d21363e0f785030fe61cdc08e912f18b206dc06b818e992739cc4374b25925242844b74a219442363c6498ede945328a47648dd1057e39ea1e8cb2507a101de03b895c9e2b1a4435a865e8f4f40f43d34f0f926222bc09b928b03c63c3a0b8c2f521ad01de03b817123d93c3e08e815a9d03014c1ee4c93857e0b1c74047558c5e260a2dac8e1050e24420b8c1710d82435c0fe835f00ee147c649921b006643b203bc7550b6a05c403b853f0d821724787836104020bb486a85df20c6123c2e292f500c53c3e0308f0f21aa177c944895b02262492787c2ed048e083c86a47558d8244143aa4d35826e1b8c08992570be61cc441890a68eab1b8c0b886c121ae0bb42da806106a6256c516892503de127c2f987548b6b05c478a8f0f00ee14fc1248205049e0bb487f82010d82172443190d5124a16d40f585df026e1de497a90630e62123c0ad8063023a0cdc4514d159a2a0af469a4f159e1e01dc29f8249040a05c412782ed0dc6218c4ad892507d6357a787cc9302e13bfe0fb917c9ccf1b7c26984fe9bb3070c260417182e225726e3c4d7065a42ba0b8d1c314ba48040b84dc58d8214220b8ca5d02e2256c6c5c3e5212e177c4a941719b1601dc4a181710b8a256c0f3895f093e0cb48734171a12e256c060806b00c2228c08981f7124a03bc107878502e1362e6c5895c907706dc41d4d5d9aba08ec11b8d0c9b8707341754db9826e2de26dbc4c3097a05ec20f4d5d9d8a08d46ae4d8b9b16470a6d8c6e51abd36be09b811d0e59357e0f78d5e9b231ba42814d8f9442375a396c1e30e5a056a6c5cce500ee14fc124820f05e6093a6bec32911391ff64a681ef129a248c4a286e907ca1ff26afc2d5093e4702663ccc710de34ae843894e9a53474c889894f05062472672d09712b9338e018836a94d700e488142b3815241020f2c5030fea1fc43ba87b707a60792105d20502b501de03b895c824b07b408e832914d6057204fc11103bd01de04f8077024a082c11e8ce3051624442ef8e6712a648044ad83e50a36177c81f86cf00c2493c0898139124a0acc4ab4ce3824a027c105806112860bb449286e30c9204dc671895b145a127c92b85f320dd338e03b882512851d56324813720e10ace11e8a9b02960bac08a884b04b6190a105cf990d8201dc86b8125013e089c15985290a36150c1208943051624442ef903f0eaa17c41054cdd87ca044a04fc09f12b92ed6256840b09552d7e4a685ef8516246a04fc077024a0acc07690f30bde027c1278543044e14a495c8f548bdf256c1f289530bbe030c48880f1051617ba3dec46f095514562ae8386813f14542a090f30d921b044ad8a2d1bb2)) (q (ReplayFast.packedGroup 6 0x132c2ec419182c606443609161063a40dc87d86e509ce010436485c9093e1c5c317872905da248442485d311ce216c42e885f06922d42473c1ef01c20f9c49381370c9203ca424c1e510de24c407092948e5318bc24f81ef008201dc64085cf0ba21ca442f85270cd64264264886b107705dc85f4729808232042e9807722922124317849f03de432427e87f5099220b4394883b050a23a459b88e69077246459b89168aef070c1af419183ca01040c888af1f8621342e982ed114a15dc44e4191893e07bc372816303ca047435a8717164a0bb40c8883b063a3c3c2e988630e6f363c1f38952832307bc27f87f50fe61cbc39b815d02b606dc09b819101ae217241dc6c106be070c0f284cb10763d6c4be918119252c9602080770d921b0464085cf0ba2149c499c6351257170c352484987ce3f74471483b8d92170c880471783ca01046b98871130a0bb42e9893312d215de1f390a082c71b040b181f9219a458418e903721f6079402085c90aee260448d8fd71306174c1a482ed210d15de3728b1f05da2d7c6098d7282c7058c096819b1cd212b4704416382c6066e24e849f12dd058e49582ed00821b242bb886d123622b449781eb01660d2408e819b026e1acc36e815b13061cac3b8870d16f2058c0b2829d127a0ccc18b4577825a1b9438b88a7113a07bc2bb471790661b940f2811d16e6332c38b8849048612b443180e119ed1c5e592883b0e2d332e4b886b112612dce49989730d6304dc3584b5f9de62452495c0411fae127c6408fc300ee20cc6b988490ba2161a424c5c30bfd20ce36e8832908f0734099483383d21ad23fec39115351d8e0b28323220d1d560e6831a8b6b07dc8bf45758d921b0431a86a483cb1ff40f280410b6a148c2f185250bc207f48bf81e50aea4684424457583ca07f46e292ef0082079436081fd0ec620cc32481370dc615d4456875503c60474876483383fa15d449747638dc61a2c3b18847106607bc24f86b48b6b010449585b51996010469a8b7316bd34d66c590a09997242c1458922925724ac5b9c6c1220a0792495c6c10b6a01dc42490fb206e18ec15686c1206e43ec02085c90dc6332c0f2849f2476018469a89249243127c0f7850321421fd44998921105a18bc5b98729125524864998921125a18bc33584c9213121262da884912b5337601c812a99b7165c2e3484983ca07f466e85750d8207940fe835f063a0ccc49b8165124a127c69a8daf00c221222baccdd093e1b8c66d89331a6a15d403083e501e2030c4b44cdd893e227469a90a100c20f9407880c31149336e24f81ef0dc61ad2665c91b127a24bc4c1875506920a7c33581370c922eb490b4b1f893e07bc58f89730aee24ca58fc4e70c5e304c4948ccb1271066e4b788ad125e12740cd4577826e19242bb4ac7893e2b1c4b9860911612b1e0f78c130d6a229a52ed1470cc128b636486c10d511ad619786b4940f078c27f87f50fe61cbc39b89619a92056a35ac4d70c5e1ad427f4847912e0a1c44d483391de0a1c48f45838abe160a2dac5b50ff91ffe5778a9a8ffb010484b478f8abe16022dac1e500821b0434585b48ec723ac143891a8e630a2c44d454b8046152c4ff4713922a0a2c4a3468b85da435a304c1ef023a1ac426a9145036e45322ecd0bf10d5175e2ed85d683cb010486a406389420792020c0410baa2572020c0412402018a2c9c49d12a9066e09b864903c615da031ca5d008248a4020819b0bbe172452e895325ea218c40490ff09da249418e813700c643ec19988a30d1624da1e7c1ed079d050641681410c5649522bbc1230c6243b22bac13703de4502020c04112b50f3e08e8329163d0a5e107824883cb1034089c489090a05241c8404183de1ba40f285df0bb2044c9298bd3008217cc1f28961128a336c49380610182429c0788831106607dc3fc87310f1e22948ab815b03161eea020c11317a607bc6c887f5105a176492986e903ca469c0cd82270bbe09a42e483cf019e010414b8711243a411c2ba8d5f140e429a2bac1ef0e2624aa1e7d0a12431044e23785d903de1ba40f2819b044e177c13485c9079e033c4928d8b026e357c0898649093e432489780430fea008441680670cc64b1c38842978dd20a5c49187fd0ec634d48539047158d0f3e0f786e909ce336c90c864919ba127c1f28347026e36446af912f0fea1fc49718043004220b43db87ff108e0f3c03390a70cbe18242c987110aee15d43a145d983de1ba40f2819b0bb2177403b86cf041e250c6c5910d0a4e28b43898956945b052c17582a5063e24da3b3c6270a4d1c5e850885c83cb256c3748a2d0bbe066c6eb880906a6089c13485c91ce6033c14b87670e2e01065e981ef24a6469c897802100ce0104022804303c939ce51685df1bae2f4c0cd88090d82428437481ef24a644bc28187f5105a24ac32392550cc60b142f58e7290130bb48fd820f101128b62ef8a2d1baf256c1f28952945b256c76886cf0336375c36083530bbe28b424f86e303de140c3f887b71df909366af8113049a429a77ed0a110ba211c4934ed192b611bc134819b044e4b8c37186cf1bae357c4924a2d945a435a6ebc2ed215911de01980728283192c0a086c90d9e1f6c3ba8476906f0b1476a47a7857e39f2389d0c90fea20b424f813924aa0b1489746b18936) (ReplayFast.packedGroup 6 0x1cbc39d815b02ba06dc09c8193031e133c06b886b0a4e21a420a85c324ea0ce435540bb83c6174c2e7804100ee243c4a28861017645243188315067249c415286c900821ad448785c90d9e070c0e2831b05d609445ba82630122081411e826f1ae21d8430d873b098a162c4a543158d9201042e7807722921ad42e9894509da243c18a8e2104c224d430d8de701a209ac09c8ddf129208543ff431f816605842a585d10b9e010403b86c9063d1ac64a389150512219a2ecd10310e10c7e1a0812d1cd218f47ef8e211c22250418f82f28a970794020894f1a5622bc4b8886f093a113c5e843cf83da0ca41e78355036e1e3439d9106889f047c0f6832d09b2208c126c78b0f1a1cbc39d896082c3479c059413583261cf488c4125826e192487640b382c202cc0f280770bb204d44c0894d024a22b4394894d024a152c4564125a2921b9c22781ed06520d543c6873b023a066c4b783cf024a162c0db813900c225ec0c78977082a02545b38132826b02cc2ec8135049a1ac4394c1f70156170c1a483c31786118c0d346b18166176409a824d0a9702ac2e185ff07864a5c076424d83ca25720f0c61d225104d624f86e50bb2058405981e500ee09340f0854b026a01dc314c3490c6a452209ac6e5093e07bc02086c90d8239a409a831d1afa04dc32490ed0c561aa22a5c8af0d6224c20f0c6e5129e22848a4844f03c109360b0849f0dca17640f2804100ee1ca4126854b0c521cb6167831d0b9e1b2418a91488c531b2436086290672473a314c7bb0f161f6c24f90af22921b243678635054a18a41fb8411081a49a44ba84cb1151152e02081e50dca127c0b080770bb21ca412685d10b9e02cc3648135063a0b3c18fc3150a4d0b3e194831f113d04d6734849f03de033c3dd878b0f1a1cbc3b7882d0e76056c0ae81b7026a01840768095031e226c45382830c620b3c2a58660849b22bc19483cf215e04e426584d512f225f412689708e531b244a788a10b9e452408e86b5140e135422789468d6b0c741918315126917662ec895a8d6304dc1e745d981661764358860983ee1822358c16112be127c0f786b11b8e228a18ac2a5062a32cc18b46b18dca1ad445045d982c2176424f82f30c7a3f7c358470d825a39a4708468b82fa098a2ecc1e502c21a2c059804100ee1762358c4ad1f21176636485cf0d6207dc7ef863d0ba2127c2ec833b02ea149c1529231063517662ec8941095a3eb2358cfdf0c7a127c0968e69095a392a345c94f130a25c41958c1286931b24360892a82c305844ad421d83aa03c20b0c6c1016607f41af81e502c2087424f86e503de0d2487d85c30bfe15cc49288a3026e429c08e92ea86931b040fe835f063a0d24358895f093e129e37281ef0d6a228a1a4c6e50d8217245639037163d087624f831d03fa3c3c304821c82c31b0405981fd06be079402080770d160d242e785d1246245a40b084a70d6307f43044611a49a4952304c0ab01da03bc5e19221034e00d4939457583aa03ba253c6c90d8245241e98933067d0f4e36486cf054a1d541754161816607f402086c10d1601dc0f283490ba245a42e79231093e0d7c18e816121f618f41e984a71fbe3c6476a8f01045223621e9c5d10b9e1b3c0a582eb0ece12b424441618d9e1b0436480770b9e17441e9849f0dca07bc734812d158e229c44b863118ba22a42e1814b0bfe0bac2b9873902c208bc6f243d3893e1b940c1811d0c122b1c5038527099625b42e186a50e72186c42382ea86931b040fe835f063a08741a488af21f6336c055924101de488493943498d8207f41af831d043a24741a4849f0dca07bc27386b5023a26145038333099624fc4be8165049a25e409c815b0e5a1cac04a870d016203ba126c6c908162a6c25e85670746433a10ec49f0dca25c4609860923a502ce059886282c749243178a58828307bc8649147049902ce0208163043a43040f79065044e079403b85c91a56174c88980b507ce43243fa87f1105a1edc1e980b3028209341448922843b218c0b180b305e505060f790c90fea127c372890b2292357c0a092e283c3251c35889228167010486081e51a5601dc0f08191016608748a49103089f170c2ba421d8082079469585d322260f9c87740b38082079469585d322260f9c03b85c90c2202cc18e85d8816701040f28d2b0ba6127c37281ef0d92172486487f50fe21f5c41687b70c221c5c14480b3128e25140918631043a1ee41e98949072e0ddc54d918b07ee24ec2274717921a0c7c487461183de43243f887b70fea20b43b7849f0dca44344878947128a02cc0918631043a0b3c1e98c590cc227fc1be92aa8bb31b240ba8317054a45220f0c04103ca34ac2e9849f0dca1cdc194894283232284144889a81a30c8c068416392b6058c0c881e0849b127c372824c89fb103424441e18d820d7418e90cd03f2070c0f086e503ca01dc24f86110b9e174427e884d0a4e04742ec8a0689fb079436090cd03c2070c0fc835d063a18442e885d30b9e127c0e286e500ee1b242e486cf09fa1c5c39b8333114a227c1f387b9219242841cb87f1113a1df4173829d0ece05b426288aa8e2f22c44b483e71b1d13f618e86e50d9217243418833114a0f9c3dc84fd072e48b492d4611893e1b9443788af1b1e1ad406e8c93130a18448c0897c8bb3))) (q (q (ReplayFast.packedGroup 6 0x1f2c52f50238dea408a83dc045070140f67ee83b11831297e27484eb0806100452f80f50c0e0ac45d6501d89da139c80e502789da13ac01f8053070230f280ecb63202b39841f74fdd964e14f427684e716c63a943ca87c107de0a4c95c4fd78f861d32752c4ed09ce3a921cfc58f073d3f0e29e8a7a9e4b01ec6f1826b0a1e095a02ec05d1e493ece93d85069eb71bd42e98509038e0f82787d027044937ce78782c7057a37ca792c56f07213c7e317895e9e33194424545a5861a1692787cdcf057e39e2780c5d520ce3b46768827a9dfb148428e85869de718841564623802a031411190668c3f188c30f86d89de3193436c862309193ab62188eac9ddb10d47654ed1818a0992752cb631cc20fb2739d1250ac6174402e90669ccb15941114e618f861e5a30cc6190c2e1b6272fc23d00e9396e11f8fce9ca719d418d467d8cfa169c18c4bc9824e04a48ad4bc797922f1c0ef4e4d8a7e1602720c6f50c05379e0fb81a69baf422c78f4dc5834e02541784d9180764ad26c7c59b075d362e2b586d89aff20d42c048e786f60ebc28e859b11cd35f628e83ae86f70efc1bd83ba8cc747e413f85df0cc535ce00d915b00a209fa6b8c2291dd9240625889be90b321644804d5f8a4618fa6a4c2450aca16026a3c5230b01350e8f0863c9a77158c2c04d358a461742479c51b0a42171a455c071009a014c1f0485991f2216445588f2923b0e4c02b905a8f0f014c03842d38f161e1c3ba877d123a0b4a695c6c90d7a1802693c57d0afe19ba691c07f008d348611a87f091a3135426388d0928b16ac4a244fd8c9a13f220cc64d0831094e32a82529a3f15bc7304cff866a48ba665c05324b132ce2b4903c933f17dc4cf4c93891a12aa27fc6e509fd3176009801700e52f7e0298aee97a3446c1dd48dd80a223725b9c6c90d9e12345afc1cd09812d4626d87e70f2d2c9659288ec966f1f0440b85b28beb3e3411d8d3a8a031ba42fa8500965f375c4ae4b25a1ea238a58fd07b221e2eda563c0c101d52966223836a846709ac1194a359cca349c67f48dd8ad20882119c23311b9281e5038d471a0e08b468f4a07940e3a941198e5a940f08ac11c8ef093e726cc4d083e51361267e2af907493172a6c2554987843a15d407889fd0ba125a669d8e9304563ba24b0c49f11f9252e13985c8929314ec6f149458a6a43aa167c2cf1285129623d84a4927712b449ad19f095524ce72084351c4d24b62458bd2924f0e8c1ee42b381460aca345d14b0d1644a2491c4ad081e12aa07bc6e501ed1e0e74982bb1e3d1aee1a28649053e1aec3bd878312432de448ec1b70605198631786612491245e1f3899091cf0dd41e14661946a198246cca3524d922fe83f8248916b366406b8d389167212c54d420d80920832068c11d026e0a7c0b280d11b721adc5978772865f0a344c34135865e04d2457c5f30be24072455c62f0dba07c49238a3524a922a61608e3e8a0707d4281409f813e006a452c10919b91f66372864709261f620b7c64902dd227e29e92b88a2b012428a489d806601ba02fc38b00bd216e0858464909b350c06b8da8909317cc5ef4195865a0652423c1e702dd1ffe5e98f788fe300a433247db85e6091a34ac4d70d29027e36a86d3021a027a3ebce4d1dae0aec7a2417d82fa4b6a3dcc1ff0f6f030c077476185ce08f417540f383de03ca373c6e706a91d7679f82b51d911d5674f8f25057a3ea22ecc49f092e176239ec2fd0eb905be373816e8e6f02fc02f46ff80461bfa398d2a70be617c480a472d893a125c4d6428b851622d2394d02d04911c365d28bd28d6b15043c746b18a861e3a331c567071903a60e280e88bc3146c2f040b3823a02ca10ec1c5043917be2f789968bb317644c545ef8bde270a320c731117d0a2e14588d48c531b5436486d30d8220d43c785e18a3a1782145c28b1165184629a8c608167079c19480b323ca063a2c5c6d50d921b4c360858a8bb327cc145899e810f021c04281de860f044418382aa8ba3015c1c845c98b42098a2c5d12d044915d60e191ee8a97127c419444f88ce11b430d863a8823103425543cf838a15d20b3c49d089d049608e81e30dba18bc09241358cd213440b38134863f191c09c8315a5d6198a137c41124e9094609b86491ca5093626a8a0683cb466447541618d46190205dcd21046a397a059c1e706520d52031c2351a450106059806301761b046bf917302c201041289199032743cc4a14161891e17240f290fb0d8240dc8da8979130a24fc27586470dba18bc30840bb8166018c8da81e500821b041268971093a0d8487d89851fbe1b740919105190221bc17681eb024a24c2031c0b302c202ec360910500c5064608e83290325018e1288041032201dc314804100ee176487986dd03c617442e986cf229204743178c5d00c62522128c1e500821b04126cd2b220a21ba0c9c1e3049a0d520c8c191109902ee18f80b302c2010405d81912342213205dc31f016646840b080bb05e6078c734812d008201dc358849d12861b9c0c9863106520f3c38681251bfa133c30d833924ea24b20c9c63f0c621c3205dc6cf0166058418f812d00ee01042a591a120ca02ec35886c1229218c4386861d05ce071428440bb83c639a42a585d10b9e010403b86c90d821ac424e80bb0dce1cb41aa878b0f1a) (ReplayFast.packedGroup 6 0x13b427385f3210d204627684e9010616541d0480b8de246a23d4c6f10a091e1e2c78b27209a16b2294cb2713b627a21cec2390bd213b427383ed0f821f1c40b88110af618bc28985ac800f13b42738b2707da1f043d640018002001c2a385430bfe17cc27684e909ce26a44e18903137d0dce1ce87a8820f0f5c2e840078002179c0838543163a2a440148547198a13b427484eb09ce0dbc1b98529030632d434484df0fc61fb43cf87210ea2027457f809b0fe2001c52380cf044e0e043c38c328a532a4466284ed09d232d41df89e1192214a445b83a3117514a60c4916715ad041e00085430a8e331429485e7076632d462b8689164e416440a8106800300042f3880b182214fc60a8c0b0d1213b427385f1166e0fb2405c0011016179a452c1a31149202e4058659180d202e60584ed09d213ac273880b1806182c218840113de1f32405cc0b101632fc62f909914be2fd262fc51f169a30541da8a6d09d2139c3d287e909ba062462f8ab4997f2bdc5fc8caf89da13a427385f307da1efc3e3905910220e642898a4e9017147c6058af708962ad45eb8bf50aa6202a62fc51f17ae2fd42a98af7101742643cf880b149d2d3627684e70bd227841f68c030f7e1f143cf87e9213227a45fa844b087a2ad45eb8c068003179c5a68000983311ec58583b907460db25eac4ed09ce32ba5a6c52909da139c57d8b118f2a27be3e089ee961713a427589b495f72d8c1b28447162d297e27484eb08f60db41d189b486db13b427589a280db13b4274903c8003179c000836d0a7e01b429490e5149a285401890f080db1e643f4806d149a290422389e880db1e4c3cf851f0a5213b4275802514be01b42208447089a327c6468ad317ae41ec616406d8a5201b21b6c529148e32d4223806d81c22822000c0010bcd007627489ae8003007429484ed09d6000401f805300da0d943c987990f3e1fa41c089e9185901b60008053007e007427684eb088e01b43c9879f07020db457d406d96c62c5a000c001244a01b2571c447193d01b600e84ed09ce01b454e90790f2a1f042f883ec93d313a427389e880db00742f88ea4803b0004294801d0062297c5b187930f3a41643a8879f15c614fc64a8b0b00da0b1c56e406d89da13a401a810b003601e41cd8c5b01162a5483e822700d92c2e27684eb007e014c1c08c3895c700741638ad70a5200c452f8c91006a2d8c3cc87e909d2139c65a8ae3088e1374651818320892b8e5b187990fd213a427384410c5e136a52fc43515c5007652f8b1c8003033c000803f00a613b427584e7203a0fbc3df879f07022bea000c0cf0a3e13b427584e7169a11042268435003a40741f787bf0f821e7c3ca90f100020e0457d8a9d16162f5c588401d819e14a427684e7003a40541b44b4d819e14a45044ae386d6431454bc4e909d6182c200401d8062007452fc53f1641282627684e707de39841b2401d805e00ac00e84e514122a4456b80e701ca0414051801a93c313a4275860b0862297c4f0840094bf13a427386890862136a528c08b00351f260ff806e86db00c427484e70f920db43cc87e9185a27a634484da8f93111c61645e797aa3f7460c85e715c627a45288a5f0f7e1f2482c8721169a2a5c06c882f197d2d361db8ccd164e0ecc62f4b2789da13a42c7839894bf2c9c52f8cc8964f179c57189e914a2008427684e7164e089c11f8b4d01c2010c845c3ef0e33019c38c87c8964f27a452884ed09ce2c9c813c7a30f8630f607083ee964f3f7460c854309d6396c2c38b4d0ac61c1461e49e99fba306401b908b0f7e1e7c81389e91992090c03949e9a1161efc3cf90270f8e20447ee8c19006e179c5719099187a27a466685e90a562c9c2bd822700e52c9e2aa8b4d047a43845d682bb164d426627684eb25a9422e27684e707de033c52f8b2b199140f603e839aa04743145794dd993c2137264dc18909b92bce27484eb01f6100a4f4c4ed09d2139c2a383b706ea2a5c1d88425197e317c0c4807d09ba0e6c4edd0590fc5179e4f48ccd1fba30642f38c5f13b61efc27684e707de0edc06e8a9693d33f7460c8af31992150c2f38c5f007a0dd427684e90b1e0e643d8870713b61f8c01e84eb09ce109422c8cbf19361374201818313d132be2f483ec95e73f7460c85e718be276c3df8a5f89da139c4f7c5f307d9276e27684e920b20e641cd858f00fa33341db8a9690ff042c00d45e794be13b427385e7074621fc4d348e789da139c4d3487f9fba306401e887f091e046435c81b5037e1acc876487f8a0a2d6428386bd22ce37622f3ca5f197e3f7460c803d09d213ac84c887f195e14145ac85070d7e459c0e28c9b0912179a43fd0991fba30641d98a5f207a333401e84ed09d2412466485e910fe276c8da8af311cd21fe81e8ccd1fba30648248cc90bd242641d984e909d621fc81189ee90ff40f46668fdd1832412466485e9152e00f443f8a5121160e2c3dc806ea11713a4845509994be40f46668cbf1fba306427484e713ca42648248cc90bd217fc4fb5099807a32bc2138c9b252244ca52fd03d199a17c47ee8c1908b2297c93a845f09d2139c4de89bf212f1bd4282487f89d2139c06c89bd137e466443f508b9eb626fa52fcfdd1832116464d8425207a333427684e707662a5c52f85f1210f03741f94a5f8f7e)) (q (ReplayFast.packedGroup 6 0xc541d18633062913160e681d5109e13121ebc1cf07ae13121a4c487090a075436783e0862b139c3e484eb09d226d41a483148f7f46c41aa4315803a0c5433dc48906db07142834349803a1afc28243158fca0074000834906da141428386bf0d82071427684e909d626d44d2840d0916416c1c4831486db1f9400e85e709d2141437887be869300740e38506862b0e94293401d862a13a427389bd06da0d2433d83150f8a007421284a48f8b0db41a486328cf70f6c1ee86c923f918ce25e84bf0d9248221f7c56309190db627684e7062a179c00e83ef062a0d243398bb50979007618a834909da13ac273836d003a18cc4e989cd2312277a319c349062a00745da863320b6073c25f4633803a0c545da834916350db631785e6862b0c54585834911720db418ac5e70f8a000406c834909420c540208817135a416c1ed81c70712142437a8580862b13949388817038e0c5433d863320b519ee27684e9134919de33b867b0a4d1f1606c848f09421f124d4c5d320b51f1627689a10f8a0184070919310f50d2627584ed003a0e8c4d1801d0746036400085e709da0d2465a89a9102e26824d4c0d9084a102c4d48c908693000400e83a909ce13b41d189c907da179c272862f13be0d2431889cc869319cc2058133039a074424685630b020d2437786d8939300741d184ed094226842728001062a179c4d6c4ed0c5a26aa18ad2710de219cc0e4892b1afd00762478b0b0fca128400e80d90bce13a43df91e11176047c35c81b5037e1acc18a401d894200724d4c0d90bce278454b8cc50e0e0ec41da879918222a4429c8bea910f030c1f04817996a111c2258c1125362b5a3f3c7510fe11e3e3c785810ac60f823f2c4e909ce26f23e4c4e913791f1635c81b5037e1acc83847bf935e18b44e046338ba61e3a20ec4ed09d2139c4ec84a113950fbe31989de87db15843268526873b1bbc30040078bd2001a06cc41d07de03642f485e709da139c1ce83ed084a11446468a9713521f321f6c3ef073a03642f3852d00021efa1cec0d90bd2179c296800109da139c3e4839d07da1f143f489e9084a112c1ba803d15391f2600085e70f921094225900f14991f262f380d90bd21a244f487e9103616ca3e1c037237d0fbe2f380d907de302c2f380d907de27846018b4d0c4e2e0415e8af6883b179c06c841d15fe278432c8c86883b179c32c841c8f7f403c520839d162d107620e8a87193e179c06c83ef180e17a429686890f0e0ecc626441d883a179c06c83ef180e17a400084ed09ce1efc51e900f084a327c4f487e50f82421a3dfc5e701b227bc3e287e9193e297c4f4441d8bce03641f78c07000200f422c837487df14b45ea87c10f2a2bea06cc5e701b20fbc60a841d088e32e220ec52d182a196465483650f261e7c3e59099152e30e460c8c9487df03641f787e7083a0ed465f441d876a123c2f3852d000213b427484e7083a0d943c987990f2a1e7c3e587e90f82426454b83ed0bc61efc62884db0d06171c40b82c716011efe4ed85e6883b111c4ed8c5087df03641dd87e701b2179c29684ed09ce0fbc20e8b1106c910762f380d90fce0fbc27684e909d6139c5368c0b0f862fd420e8a2713de1efc3e287cb0fd22a5c26e8c03031211ec55a8455003a0e8c4e4441d940210746018a970faa1d443f78af6883b014c27484e509d6139c23d92d3179a148c1d183d713da108c08780130f910fbe4d68c0b0862300c2258ab5021629b421284ed09d6139c06e83ef0f7e1e7c84c8bf508f62f5c20e852307464b4c44389d303fe03ac02b8394935b14b427684e7088e11345458ad300560da43c987950f3e1f0484c89ad07de30b401a805321611f9e06c85e714121f9c32c8a3195c6301a505c43d181528261da8659180e276c62647e781b2179c2968b37180e2a1c06e8a0881b300042f384e909ce2cdc06c83b707621f9c5438c9f189a01b43d887ad0e0e1fa43e089ef147a403c21284dd152e06246438459159d1f9e00085e70fce109451887bf20b229540368a8b0896282a52ac42518a2112c94d8abc946300043f38425201e179c4d6844b141627bc5264a0ba53629524d6ca8b13de29023f3c0010bce1f9c80789ad152e1f343e787c10f5e282c4f7806d1461282e27684e7187a282a4d6d00f09da13ac2738a611502282c4d68a73204e4262530d00f09d629840368c47146227bc3df879f255626b460f4a61a01e1ec43d687e90f8227bc520900f09d2139c26e8189149b4a6c50749ef89da139c4f747e789d2139c22f84510fce1f3c54b8a81191a311c564806d03121ec43f484dc8fcf13b427484eb09ce1ebc3f38a790736204403c8a61246627d41ef917b13b212844e847e78fce1ebc27484e700da314464d8abc81b32cdc2f384e909ce32a46198caf152a32e406c845f08a22b7464a81891bb22a5a06cccaf152a30cc59b8ca90002179c27684eb09ce403c52680d907de1efc3cf87cb25562a5c61c8c95135b11ec4d64caf8766316c590ccaf1641317e01d83749867000421285e706ea32e401e844b15b92cde32c85e695ff196464f4a5f887a112c56749ef81b20fba4edc52d09da139c4ed8b1106d1276e27684e909ce000c1cd89ef0f5926a63e083ec8f5700ac03687ab06d1205e292859b188e307c6268bd715791f0e84c87a30f86) (q (ReplayFast.packedGroup 6 0x6ec7418c2f007e31cc038ca8d18a607740e583c701ba03bc27a8864807f02e45218a8d00520b2c01b84f5044e13bc2788397235e0ec45b88cbb18e601ec29b85910602178c8528815103a415c38f825901320274067816518c601c45b2803f0cda1bf425b81b9054204f41fe81030fc10c068d78b71076232ec2c88537151a01ec05c8a4300520b2c0dd8c730a8613d47418c2f044e13bc27984f10b0a4a2429085230a9a159406783af168e026400c80490e36108c62086fd0e860ffc64742cb951a0b2c606830118a60ec465d87f10e9a426c8d78b710b2214dc2d885f118e50c0605c8a43059630349308c2f09e613d4180853b1982499c94f8c73191e328418ac3c708e2268a180ca8d00fa02e452182cb181a00a4101874f0e3e0c5418082c719810c5603e9261185e2b5405b904923c6328464784710132033c6318c7286031d3c9308c2f060206e438480491a462d1c181c24115550c0656a91f5016d0b2e54680290a7a080c3a7879b06d605ae277842502d6330460e8c8f085212b4650416b8882113421a8ca115aa4b7464740b9951a02e4660853b02d6314c11a91af1a5a2dc20b5c0b9198214ec546823500fa00a496240b9951a00a411a80d702d630bc0af80470a820b2c629807d113e303404c80b90e361bf40dc929d15a90b2e8d78b711bc614f429b8c0d076232ea0b5c235017200a427984f522ba2d1c1658c53235e2dc4135816a859708d4165889f18190b2e03e84f509e645745a380d7046a02e40149267191e026438d871f20ae1bf43a78f25037204046908b71016e2e8465d859d0ac618741b640b989e613d402180450171095e1db8cba837303ec07c81b8837708dc02341b9974233ac64741b78da61b0c30141b58dc2208c3c591c10f1105b6305840682d701ec0b5850f0a1a1d6c12b416b840604fc3a4851320ae095a09fc13f040505a608e889880970a7c324866b0dba18bc0da876b105620e44c482cb24da19743498691005a10fc29583150f0205b41818301037206dc0dd816902d616445bc86bb0eee1dec2f2854f07ae08e4116849700961e943d08707083a1d12025c04b0faa1cfc20ec4030c29012e3af800d04ae012c2e6837e87af00b49748202862b0a7c3ba8db8837f1bdc2fe41b58ee21df449041819a3e033402e416786a2177436c40b399aa339c15e8cd2800f4524301400189d61acc0df81b509d213b435c80010c56001c0b3818113a2107405983d7118502ce2768181000e13a40b380b309d627442508d430001060627680070166479c4c88181098a0c520c0c0b30bb6131400086b9036a1acc378867324e2070c599863f0a8a060435545db898a12a40b344c582ce02cc00384ed09d612844d1449d8ac60e32245c7a90a92141c0e1848b07ab186c22b863882cf001c27684e9134a02cc285800709da1ea424e84c50386122c1ea840b134226ac0b38990898b141c059449d800e13b40598b59116d0f5605987a90a16001c000862b0d6e13b40da86b309d626644eb832d0a0a1bd41ea89d48917130435e850482ff05fc45c43d9806629421ebc11f093a43b2059c8e7000f02cc906800687ab17c484986e6869307f41ad40b389d2139c05989bc81b315042c040b389d213ac4da80070dea13a44df80070de2036400080b3094218e42a285410be217cc66240b3800e1be400084e903761acc4ca83490a8a15245ac83c3117602540594349800e03643608fb30a0e0e940e383490a4d0e260ff850681b3001c1c486f100020f54315861d01b21be424783d7094218f21ebc6b909d206d435984eb13e226741eb8a6487ab03641ea8b0a87af13a4275831d065a0c844669029131d0f5600383890002186c35f867a87131f9406cc0010c36001c36086bd07460f6c1eb905a800f03643f2838901b2001c27383a30c66102c4d843ad8746482a1c4c7c901b3036428284a1000e13a448189ae81b3240c5854007800e036421284a90a090606315831d0dce14143c5848f0fbd036621280010c7a001c00084e909ce13ac4f68673084a0e8c6db861b0c6500760c0867f062d001e06c84e909ce26f400381c720c6123c06c801c862b18f400040d981b20e8c00381cf2302240c0ed84e500021864212819b0c7212b42a485450a82301c18a8ca881b31b3c00381d507b2123424589031769001e06c903901b2001c493847b07aa18ca1b6c5490a4d0366003848f01b2007627480010c561ae40da81bf0d6600721a4c5db07120f8206cc425095a001a00ed0ed023e463445d4007800e14143f24007a07200741d18006803b000400e861b0bad001e00085490a82036418a8bf9000e304218ac315164e315c58085e91d490c5682c87930f5a1f045ea8b631639036600085410a8a316c5908cc4803b1b3c1a4848907aa1312000c01d075a1414000801d062a0eb44e586bf06da27242f384ed109e2682000c01d062a0eb44e586bf06da272406c80010bce13b41ba800f007a141c0e2848b224a26b44d0436d86da034a4e5c4ed09d6268c4e4c3ad12060c524d6cca3088a2b5a45cc17b0035213e518844114150eb627684e7075a269a3e2c677102e1f142934817882a193408947c5875212f21d6c315003a00043e287c9082a175c40b83890cee149c1d6920a902f175c1ed83e1075a075478c85268f9313ac27389b68f8b) (ReplayFast.packedGroup 6 0x46744258111026506063e08181061a17fa190c863051e250a186c32103020c342b787e0861b06049308789064240fc90a903b0f6e437c2ce86fb24a209940a583510fca0c1418682e70db20d6417c47e5864240fc86f921520761bec0c09251101a40fc86f859d24a21f94132480d8b3a099484482a50b811f9681f921521c2014c72f84771786315418b47e1a2aa01d237dd1f9242a2f320c0c5890642014c3f0807523f240ec190805308ee0604870882a861f387c75382c71f610a4614882c30cb90a461488ddb05723722148c2b7058a3a120c0c05d00a60c840c091f9196640ec86f87b708ee1ee40a5856f0522422482d85a7061e12243b3896104a90c3e659818100ba47e481d814b06420d443f289fd20b607f4844805324c2437c3db84770f7201cc01b803518ba15bc23d880d061e1bec501430f86a20c3c37d86d8901b4224256880d054a20e489b47e580a611dc5e143d7a42a2bbc13f42918522014c23b8073006e0f0a148c29106421f940c0856f23f240ec0a587b710461224427805d00ea014c23b87b900e600dc01a846d07ad219636c84b908410f5e0cd83d713650a4619087e5030215bc8fc903b02961edc4118489109e01d4029847700e600dc01a846d052201743dc819b07ae45d44c9484f8c3615143ba48238fca47e423d805d00ea014c23b87b900e600dc01a903b0f6e0c8486f8cb30ade0d4493084ad104609748ba84b7054a0c3c29386d90df620e631b846a90471f948fc807500a611dc81d8321104620ae8ba84b690471f9402e807500a611dc3dc84ad23f211ec0398037006a3174406d19d08d5201e73083f08fcb0c8402987e1a42a2bbc13f80c100e90c8619080748843187c21047818ac64542190c8e100821f0468f83210f0206fc63c47818bfe1e02190cd1f0f821b9c020832105f11ede2b5865525a10c86029847706960c842b5871725a10c860fe92610fc20c8428d87b68fc307f429087b78f6e40fa190c3212366171a190c6f3064243e23efc2f90dcd1f267dd8fff089a38da3e0c05321b2158c8a887ad88ee0f0a3cac05322391e262e98bde859b37cc16645978b2e166436c47818f0234a2382c70506bd1e0665b877d80821b322e0c5c10a4d1dee7258dd3057a37da3bbd26b1d811dd688a85270b3a41723b5d1d703ee077c07780a120810f5e723823707ae374a3afc8eb11be225c477849f1b8d1d6e28e90c28b4b16941ac86d88e8b045483b473f8e96144c97847178caa0bd2387ce2b087a389a384ca4f238a1fba03bc27f20ce01dc66d408d8b3a0232382c1c704fd1b9e3738e5904623a5a37cc6ef0c051b9e11b8d70854314bc06e82a08dab1afc3678602811b27d4130808d04fd1b36060827e8d77030c4d446b98b86180235bc59d107d1ace470806510c51a4e32a9004859b0b3475a46918a46147c2c0467b8446448c02a905c8cd70af416182c71be1197632e82bb05823caa32ece21056a37ea31fc20f04fd18ce09b870f1b7118562e9838b07c11776459908884733fec1218f7882bf08e40af45db8bb6329c58785dd150a4abc5b6821f18d2179e29b822904d617c482945dd8bb6329c58780290c2a087c1a6835104521fc43a4874f20ae1c7c2f38b6d25da4b3c62545db961e17745f3834d06964a642ed8cac8c2b17745f3834d0696060c19c45e784d62eda2eecb0f0bba0ad45cc45e5888e2faa2eec34d069e287465682c7243e2b322edc34d069e0b1c15e8acd243e2e622e6c4f32399153e291851f0b0d13160608efe896f052c32a908905d6083c17c417b82f6104c25f441d820a04ba1ffc03510fd0ff610f822f14250f5e1eb844b087e3b521ebcedb088a3b3a1e4c2f905d10d7637b835c872f23cc83a436d8dee435a190c69b0db1012e192804a860347dc04b42fd8776363c1e142cd9be63cc415d8e2a813747dc04d42cb8a7a14c47ac42a18792026a12cc5210a3a160212bc32b0c5e0b320dcc53714561fc209ec1b9069a04f488d92af077904f60dc8b5b027a095c5ec834f06a2242c1a6890d04b20a7c5bf42598d9a0d34362834b143a1a9419d425786a20d34486834b121e1b34362831d06420bf448f8b7f143a1a9a0dcc34d06a20d2c0dc92c3027a1c5a0ddc019002204aa0dccbd915ea283460b81b9058e2aca0dcc34d069e487c97d416b8daa076c82d413d843e09ac5ad409d81de4a2201fc03f163101c62388704807f31cc04e804700e2303409e8c2f24c2290c4ff874d213600fc1d98c5317ca095a09ec09d0376011c01f8071181a0ecc62983b7197631cc081c80d1449027604e803f00e230341d98c5309ea31cc05c8c2f078e0edc65d85f112cd02e627984f5093902760388c0d007e0edc36986c30c0101c60388a4300f714f411a92b880e314f4018807103764a4a038c4f51d0630bc29e803118e601ec067809d18a60f1c1b492b90f2a089c11487c117962d1c1f880510aca178c55690c700e1027629e8031013a00fa03dcc730a7a00c401f807b18a602768d783b516e232ec1b48797213617c4852407b98e613d47418c2f007e00cc29e8031078e0da495c8793044e1e7c4479135168d01c666082bd174100fe54680b9148600fc606816b0a7a13d401482cb03763a0c6178c0d151a13c427a8c7300e20dac1e1879d1b1e03743908806807f13d405c8a430596)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a9220dc6c30d961a9427784f308362b9465891e306ca327423882d385a6124626489b6883713c43448365168a2b442ae91e31912182c4e08a7d235e2dbc1fcc5910e150d962798365092626ea1b2c4ef138909f611886c30d961a9404e81ab09e613c45948ae716462a7c299827d0d120fe4248841b0e661e6c05c8afd06ca2be48f1845f161a2a1c589847113e10d960d5842506c912465948b230d1209f4299849119862bf2248c3f90aba1c2a20dc4f309ea15342ae838d15f90fe62c78591160646bc5744231823208c41b3cceb041108c608c823086ab13cc2788b8d21d23122147c4f309e22ea48748c9684fb181c30584e3161908c60d581b789de13cc2558468813b011c539827d03560d5404e81b704620a3c52d80b702320afc2358ceb15d50a3e14783f914dd06de0db827d06aa0274023823109de13d41b38c01113e2c1a04ec0470d961b0c0db809d076e1a9420d8c7f0bd61a244c2441b89de13d41b3d2890be60d9a04ec1b708360fe40ee84ef039613d404e8b068837077427781cb09ea027453f43f9858e02da1aac04714e62ca411b8355183606dc1fc8a99016e062461a80dd19090fe627784f5076e321494488af06cf02ac5494355846e0a3e0d58425250d0a2642a88510992214a0d5d131051206ac691804704620a3c19bcbfd052b302444f8b12835744c414485410e7206ac27784f3025a2f4c3a08ad0851f44c414782890a922ff456887390e810a3e27d82898d861b2c14782890d490a3e0d58295051e232a14ac4ef09e2136414a84c7099a235a14ac4f109de136446984d3119d0a260d584ef09e20a54144833706aa136426a85c313ed0d5627888ba866f131c26684cf11ae170c46a4289852a13bc2788289099e0d9a144c295051206ac277833707ca22f219bc4ef09e213d446284c711850a2619b8c67181e32142258288866f10c464242958356229c278860f099625b2147c1ab09de13c41478ba311910a3e27784f109ae13444f2428985122b9421884471596106c55b4289887a2b420d5c49105120d54266828f03561b4c36586c309de072c0e981a7015a02ac436898307f20cdc4a682951302170c3528c1d159610fc2248c89180a1c7437c4491851e0a2460783f909de13cc4bb84910c6232245b58c9c86ab0a3c44542d389e613c44ba428f8512131c278895885130a2414741f583ea124c32388d8851f13c44d7428986aa25cc27781ab12de0c740ee84f30396074c19a8337127225ac4a3866d03ea1bb416989290dd6069c0558867052a0a244b88915051e18fc47246eb83560c7419b894709de25bc08c84f312d61eec3c5872f0dd50d56264860e835713c40d583550c9625cc264896c8c97134c263897e86ab0d541fcc4ef09e613c44bb897b07f225ba1aac3550396074c0d48c0f18cd0d560d581d324f213bc1aa888b0c9625ba445c4ef09e225ea325c4ef099a27121aac4f506aa131c26489cf07ce22321aac4f109ea0d541f389dc86ab222c26988928357072c0e981a9181e06ac93c86cb0d8613bc27a86ab076a170c1db928909e231146008c67096210bc4b642d38c960a7c1698354950f2c0c2588b0c950b327415e8b96918f231c6584a8197d22c4c1618cb094fb313c2588c88918f0af45cd488f8272223a104c209118e2b92104c209175e0aec5944a7988da138c2324a738a5a14c4594416f83da07040b78137040a15cc76f919a93f705dc8b8837113f517062dd85c094db08e46ac4a6586961bdc30f4a618a821c5252fc2c71bdd295634982f2872b1a4c1ca4a5183a207246e241618a8a0582526c53f0b8d290e02d8ac4946f475c0d34a318122169c1314a2b840a44b42b28d22943b3aa415f8e769433032c00d4383a2160e0a509c737003528363e9881c94173abc68880251da62e7475e4a098a4e19c42c04757807a042c22c812e841b1d5c1064a018c36115c20f45678ace362a4fdc17722e20e8c05683ba91b3236492349ef8d1216ca180c02b06020daa4f6c4c105f920e60e888388d2b07a434a476383d21d8a215c43d08550a4618e8290902f148c40b49df80623f0a3fec40d0ff9140e376850287fb28641fe46158196185231fc5d50c7d179629c85e493b7000456149d980022ffa4ebc001146d27560008c7693a3000463849cb80022cf24e4c001172126ce0008bc0936300045b449ad80022c124d1c00114f926860008c7c933b00046214999800231924cac0011905264e0008c2493230004635498f8dba3c52068c32301a11a5636f869482c71b840b147fd8a461ff2421c64f108516b629a85ac92cf030c82d49278dde1ae2490c00117c5243e729833882bb0474032815c92173ebc75182bd1e511bae24a86ea91cf271445e84d1137910ae220842b1f8d233621e843b084e3f2a26cc4cf09b213544fc48b99b4e3e9c0c48e168ec713543b148b38d8e1aa2447c1ef225d21fe37990d68dd704e44fd45cb818218fa0cac1e70dd60652280c3e50b961402427c2350452346a41cc1d30db1102627584e9081120ae16182c11c952036011880c9047163c406c5371456080a3f2c89f1d9d018e5ca822900c519ae3a9836a841b1574106465d8cd619723f0c2df044515de37983330aee44a23e0c1cd038a06a23dbd0091f9a10d480947898ba60f6a357c0cd0d5d1bee1618e7c861b) (ReplayFast.packedGroup 6 0xdc31845838ba6160a30ccf190c311b0e00f8bbe8ce3141c28281c524fd050e0a181168cdb0bb4122465d83ee0fc232dc65d143a3732318c8871155188635f86cf0ac24c2a30fc38d102e468a126c49b02461bb4194824c8c33150c2c3460f860a212a140d15b0501181602c805503bd04c609885ed832e077a2d6cbef057a2df22d2c5a50b5a390c2238e228b5b10bc2188e2a8b4b24cc72844ef8cea0ccc35442dd86960b7c16e84ef011e077a2cbcd470c7100fe01f8a648acf00fc5214551807e159a27dc03f141113d601f8ef289e700fc2cb44f1807e2192210c03f084113be01f85a489cb00fc3b5441d807e10720b3c03f02cd138e01f8ef089ab00fc50144cf807e35fa043c03f010d12ce01f861e892700fc30c4491807e3c3a098c03f026111e601f8a6688e700fc41a4467807e2e1220dc03f0c410fe601f923687e300fc9224385807e4242087c03f021d0de601f91f286cf00fc8e54365807e42021aac03f10890cde01f8670860300fc89642d3807e4232082c03f02090a5601f86d883bf00fc0ef428f807e065c302427d878e011438c83f084db00fc5218390846317c404e42098016001404c4047807e1a5c34e85bd227100fe023803e83bb42dc85541d98b7618020e9c37d00e1072e3cf8070836f15140db41ab885230da0a8c305067d03f6007920e81b741643e58550808f2fcc02381dd03b213bc27981cb03a62f4c5e340b98156331a04ec235101901fe44084c91109011e03f809d040a036c1368046816f00d4095407f89de13cc03f80fd17a6046405b809d041202e45f986cb0d86231c5408a8906f2068c352829481fb06ac04e82d700fe159411f921f04122fcc07e858502a21b0c14a903705dd06ae03f81ab23c602741048565047e2fcc07e858502a202e427784f309e2231c542836508e212444da41ab813a08245f9807f0bda02e40d5846519d60a3c118823504f908c615e823504610a3e52982bd143d03f60d5851f01f909b604e823f04122fcc0d58fcf0a9e03f62a18a7880ff2fcc04e81ab00fe011c07e809d03560dbc72d41518d961b0c495407f97e602e404e8205035613bc279807f08d22f4c67588c681fb11b42a08e5a8173027410286d70d961b0c0a880b90c5628ac691904b249502e60a88bf303562be405c836708d102e65f98b13013a081407e91e3017105460d5809d06c62fcc0a88a7916262ca432c8047047e153a0a8c36302a22fcc04e82050dae1b2c3618a2b1a462c5430d8541047e2a7c58985270c76450c3c8858d0b761a0c2f187971646426c2d6415197e6027410281ab0dae1b2c361815108c9082610286d70d961b0c0a8ca2b1a4608fc88b40b9961a11c427784f3136e13e4583409d813a2fcc5fe8b12813b2fcc1368bfd051e082402380b9013a06ac27784f309e22d146048c2b147e118c9338ad106020b4c53e8151136a1f644de4301a35e0ec41d98b6f19562a24636826b163d09b65fe828f0412011c05c809d0c561b4c0ee84ef09e61394278824317e62d146048a051856499c644827f045223e447d88f108e612cc136865b0dca23f2147c4ef09e62f4c1b18bf3035610945a28c090a7a338c018879d0ea229ea104c09d03560c0422e8209023213bc27981cb03a613c427a828f137a26d408e84951176069c0558b6518d90a3e93381ab08ba00b403f822d09de13cc1478bd3066d0a3e9308cc314fa05541474337985629f41d88cab144a31b2180c209023206ac5f9846719d62ff43a04209813a06ac2b98a5708c6118403f822d066d06de2ce86a30b8d02760db8209013a06ac5f9846502161ed401c80ab02550a5627784f111ce0e1426584c9118109f644f8c1a8463227c5c1409d852a06dc13e809d0356109427784f525122fcc5958c85160e11946758230852b06dc27784f317e60c041138bd305290c0604e81ab036e08245f9846519d6042c13e8b2b03ba1b4c13f81cb09e213d483291c715b20bf4008812b03060c043598a52860313d427882fd00f206ac212823115f22c1c52d853901ba0c02118c53b057a2e0c5968b93143e213c02491bc841306dc0d58bf308d906de13e8231035613cc27883b106aa082487481b686ab06ac8f1845f05a631b46338c4508e211e2169c4ef09e60b4c1e38c4f189213e423889b685a713bc27884f5134e269427c8a7c851f28ec2588a3284fb0274118827d01720edc1d88c3f15fa2ce46108c2717e630ac27c82290172309c0ee84ef039613c427a82c71576478c61484b1120a2d9412180ea84fb13bc279827d15fa12ac61f81ab08ca33ac4cd427d81720272118c09d09e613d41478231093a30fa118c28f04621b0c36586a5013a06ac13e82d301722aec61d845f0d120d94615416d873e002c0b642d389e613d424e8bf684fb09f40d58363051e027415e92d709e613d4675849d17110a3e13e823105a60fe45f981ab08ca29e41fb8ceb0c0e0a3c2ae8a62851f14ec0d58425051e338c15e8b82851f14ec3c98743057a0a3c2c7859106aa46bc5a943f9846209f416981ab084a2d3c6678c1b0aba2514671879317e629e430387430b1e164438042d38d861b2c35281ab09de13cc1fc8adf23c6117c64b8cab08e20b4c1b243f983561b0c36586a509e214dc20d845f08a22b945518acb0d12157430589c1159612c455f91af07f2)) (q (ReplayFast.packedGroup 6 0x8413e43cd83fa03ba1cfc30104490e6e029889c870f042400d4147869e0ba40ea8147043a0f3c01984e48707013474043738a920f5218ac1f702ea069a11cc66f0d49083633b86ec83a74524300407180e2218a0e5c1c903b603ba0a9c8f30b0103ee2be85c081f30db42c440db8cee12f2013d04105d2009c04bc6bf0d9e1802037c10d0299009e013804f00dd009e17485610b0100060008243004e01d2038c07112a5009e0008243223a013401380ef03fa0be2013c001048616240008243076e150c2c3855f10420be2000ce830002089c88e804f0c32009c2e78074804f0004113911d0e663a0c027861906062f4c3a1400d8c421232000d297001a072c00083b3004e1824431862b02320b1c94280dd1b0501c61f3895a804f046445182c70d95003600081cb2506000418181cb252e3a0c0068027058e3a32013c027058e3962013c027076e0f1c2ae82c71d2a01c424787ba80e3109474c8e951d2605b42288e90804f0f1c08c82c71cb2360c36580490aba009c03e80dd012e1c6c3cf90590dfa0e1c1cd80fb01f211bc2578e9121d239d2006c2c71d15000618181cb252e3a0c2a1803700020ecc1d8800d0e3a115c470807101b6160429381d90dde18ea06dc6170c3a1604242909717a61e0a038c3b1252e115c01b871d06063a0c2b985210ac2121403891a3075e005406d8bd31d263ba47c78f070bce08e206dc38900dd01c601b871d252e115c7418561090a15f42918543091601c40bf81330c7501c603492890ffd003674d8f811f2e36947cd80dd031214dc61a400183964a5c2128e83006e00047c0871d08ae3b9c7af8e8f1ed63dec7bc8f77009200b4258847101f6100c3ea8751001a01f46cc83b70cca3dfa000c00103964a5c2128e83006e036c7ba8f5d1dca2eec7b8871d08ae3dbc7b684710f7603ec038820d079a1e943838403100612d40a9863281b7072c94b84251d0600dc0e983730e3a115c18a8e8b1ec23d946ca802d01f601f406e809901b61c6a18ac3c7062a205c74a87bb1d250c566ce8d9b062a367a1b9cf691d36214c6d241d383963a0c94b83b707060f1c1b981d308ba114474d8f9b1f1217c429b885083a70f1c3dd81d317163e421b9ce9506e63e521c1ce8b1ece0dce01685f11045074e1e387bb1f063e3c95685f120b23a4c29b88152155072e7419297006e1d1c11382430482074c1b981cb0706380c7058e110e3a21ca1c1c45f08c611647c88f691f123dd418a8f9683970dcc1d983b10396117c2318f911d363e6c6d288651f2d072e6ee8e011b9635d47078e110fe21c7422b87491c12072c70343739c0a118c7c041d38e8e09041218227252e1094741857300c2074c1b98f6b1c0a3b9c7af8e8f08be11642ae853b14da3dec7bb84710c1612c40b684011efe1f541db875117f636621b9c227084a0ecc1d88d991c0a3b9c7af8e8f1efe00a43f8845f08b201242ae853b027e1d245368f7704d61f2c238860b1e0a100425791a283a71d1c1208243044e3a0c94b838306e63dc41d983b11d2a21547058f651dd6367c7ca845f0fe2074c7c5437386e6380c6e583b3076235d44278e0e86e7117c22c8867073e13e444583731eda0ecc1d88d9b07ea3e1a445cf5d07660ec46ca884f1ecd0e7e7b783b3076236744278f8e86e70dcc1db83b31ee60e7c77243738a76222c1d88ee506e6365a445c53b1116368c777837380520dcc038488b89f217c41fa89ef1b12072c40a48679cb23a347458e931d220ec474c839f80e217c43d1909b13dd0e0e3a382431d064a5c1c18e8b1b96117c22c8e931d2a0c5474843838e8e090412182271d064a5c29d8277073e21543058f651b3e3bac1e383b7009215747ca858f0705215670584591f090e7e3a3824104863a0c94b839f10aa21cc22c8f6110ce3e0a3ddc4f90f7521ce7048e0110cf13e41e387bb934e0e243dd4855a0921144703439f8e8e089c29d82770482090c94b84251d060e7c8248ddd1c0235d42ae83b702da383a1cfc747044e14ec13b824104864a5c2128e83073e0edc6ca83151b390e7e258839f062a3ba442a8f8e873f14ec7b18f6709f217c434490ab09b61fac40e4003a0b21d441cf80030405219627c83f58be203743f88fd707e921562ae816c862b0f1c18a4853878e205e13b850f102d2146855904d2559213e2f887f1108b42dc4f748358a6e14ec72b44078a2e163420384af075d19c682c87cb073e002c201427781ba00a413b876a862b0c5427c8671134d205e06e807d145e1daa3ddc3610a0e14140e386c10dea09fc66347b580821bd43004791a086121a3b5c02915b51d1e03a911d252e182407e874707124474741804f0c3201445e98dd31bc208a44704747a23a3a0c02786190b9f16248cc84aa83b3173c0ec47439d2608a47744619a52e150c30c858708a2158424647419d823ffc15e8f388e670e2403a4719a5da49d48d1470b858e385a380c41b055d1bb62d183ae897712ec41c46eb922e21ca28cc88513560f9c4e244c38cee130a211c58f0a66182c85a90aa87573bf4131416d8a66163c258860b0e8e14643d7870702d9024e939801b0846028c0bf83ab01251b661a586f708e51b5e3bd82c705763d0a0fac95f12ae250c0fa895a8da7381415d8f1c8d97360c74a81891b9518c671b8ec105763ce22c1c5430b06) (ReplayFast.packedGroup 6 0xc7487d89a701da025449288a310a224da0ecc1e5062a0bcc2db82430afe15f410e81d91a4e0f4c36785f722920bac30e86a687a70d3c37789750c01076607686ef0afe455491d83390b8607643008b7507a516de0f28315134e15cc2db82ed12be19844a145b783ca0c5417981fd23b61bdc2bf857d0486455407680f124760cfc0ec80a916ea210226ac3270d290d4e4d383aa83cb17fc2e1835303ca0bb48cc89a70bfe16ac26a894d130607b40da44d5928607bc4d385ff0b56257c0dac32b036907960b888ef05f2476c18e81e502e2152c6098897094f182447243c9924a42844ad43ab9146257c4ad8dc712850d4e02091b305e50c560b888e085070a0c682822f1cb10b3e1a785f90b761704327841b05d50a0e11482351a39088618482ac82ff181411041718082249c0208171044e0a0c1a980ed0aea087405580a9062a3bf40bf8d2b059e43dc8aa883f0682239a167c17105060d4c113821d01da466418a89a702fe34ac1e48efd014602ac2ba85730756129c68f8bc506820c64167916d16810b3e5d282cf108d129e141822706a646640b88315134e1864031417f844e3bf429f8fcf02fd0c5607686f723b6435c18a88208793089c2a190d91f9e26940314355922a34941148d1286a70a0c1a98051044e0d543d6828306a61594113915086a705c411384a7012e20841a982b307910d4e2538821012e089c1a98170894f089c1418efd18ba05c41a7853f0bf245443278473094e476c86b8315079e0bac42784d4894f05c41138efd0a7e193c92884a70066261a253c171044e3bf43278353879e0f2218ac0ab0db10bde11d82371a210a0e4d382831c8246cc076895f12b6250c6e380ab11450a0e11386d505060bdc01984771862014c2b842f7844e05c472086d523660a0c9288521079e0bdc2b78bc5062a23148b683ae862b3c640fa42f7844e46cc3ef4283a366089c72089a70506464461880c1006603bc0fb84a68507089c3ef41c18682197419d4171844e07040b8894283830704103c6ef00821ae20e0d199044e0d4c17b820703824bbc141915520760c545e284ab125e3bf42b28fcf22a2188c2db8543012e12341dc8bb5075d24be25684ab044e455481d8bc521ee17fc69e9251186227d4054803703620bf2141c28306a6089c7f58dc71135070610389ab03810c5611382551f9e10e2103c353040e3bfc055833b205d081e1138eff015602fc18a912701d9070649781c1040a081c8aa891a86530ca445149b589264aca4d7c673052926ae837898291630cac19488b0908f211c3238956934f123c93e92ee894f257c253895a921f243c1a049a58956195449d48479286211c451488ba4ea44ec4454301843e0c024cdc943243a256a4bdc6931a3e2a6a48bc4cd12f5239e18b825b23b9231e92e88e682ff193c1e440eb82fe12fa074c0ab03ee436c0748b6701d611e44634639892618e20b8c6f702e11aee1d386ba91a744142554145828a245a403c34d03bd0f4e1e99148898f131c4694595900e43c2090c53d04560482041c59501060f1c5348a10930f41041e4497f808608ac308461985f2186232bc5610cad25de31182608d4f1bbc35349758b7216fc3378802800f1bbc2df8006920b039c482496b8caa12aa4a9c11303aa416a16ac137259a0b524a2c5f908e6454201fc34b007e124c235493983aa418413f4935811e465a12ec25d060a24ce32782ea8fab124c3ea492b83f22f6a2d4c5a90a4d24a600791249197232c1224917881e121a420c527108249ca48ac235045e398a36cc2f50152028c2e1833f0a7e45447e786d92082213a482c0e5020a190a47dc5390a7a251477048f18a821a6426748d98a82124c31d48d58f4a3942465c5650921232629f8e4d11e61a8434d84ce918f02f491f47458e8a422233cc5631e310b4e1a6829505a619e2461c6c71185231625689350775230e2d4864e91830d3c17948ab8146410a445c67f22c921e6255814b03bd21ce37785fc90cf15143ad85c690cb17142de864e863705e40ef810d06352156249922a826b047409a441f8966107a429c3a720b521460b28dae909f1b1c18482ea90930c04248482384be071c8be85210921200e327829485cf1b1c18482e688e3005423842bf9d3639d415f8dca85bb0d5c16e470d891e1c32111c301044511362268eb108963ad2226c449089a3b6a3ffc4490b491f862d2844d227d1e9e2cc86798cf2149a238c00f08e119462e686510a4d1dee79782bb1c511b5e3bd86d70f4e3b523eac4b308d51eee226844b1f991e962218445087e3f52327c6530c9e149a2d1c5a305291e0e046827a8e8f167429340b381ba0384059473386a209948218732829b0fe40cf819902990c2e185808f13e91cce18581de8e3b21246d8470b8d361a8414a46659a4e1aaa0edc1c903b603c2310c0f103b6261a30cc2530955173e4918c928b4f2d9c828455d9b4e037406b8d4089cb15b43f0448b8dde01042fe4471802e35ca0d4c1cf038e06a2053c0e110f101be0608351014e05d467f83f123ba1814821806e80b3022402c91fe870b02242d3911b24ea0eba181c0010606485204fc6c90066039c034817d013e0c5a1aac0010302160a02cc08906aa067402c8384829b05340ef43f59ea60b1c6fe43e78e163ea21eac69d092509f612c8b748043))) (q (q (ReplayFast.packedGroup 6 0x1b3c36881e48137026c157447188623f121f3c3e708e23b241628dd08acf1f7c2d8426d8ace077c13680c7003515762ae80dd01c23362332c6ef0cc9210600990b2904742146ce47ff8ffe1802410cd27217913c623e84f082932bb415a8b7a80bf052402f48078b1e0272401c08110c51ffe8358b3080bf032c02f47fd848a0a0c47047e18b22292a375c6eb132d1f7e84e83688f7f049c0cb85670035020e7458e6b1d1e39640418e8c8f2b18d431b85268b1719e429383ed0b151d7e2a1929a8e8714dc42282028b5f247424e45a58b5e080a126c24d0b121d7a126c5a5049a0104720424d8b4a1bd404087430a7e3f3c1b09063038e09323a1c7430ebf34f447047438b121ed42d246bb80ba1aea150c2a1055d1c061f080708dcf335c45a46cb88e6149a35dc253071a2cfc2b582e88cf7159433d465b8a7e3f3a2fac735003517361618f4e8b8f18148c745b789a222422d2c8e125de09542fa8fcf12d1168e060917c8223044418c43f587ea3a1a2c2ce931ea20b0c7c8452f85420ac2292d2750eb20072269c7010eb2042423444c789b2134c26344e585763c8a220c4410cb911e629285c688e30b0c45443e787ce3a7a148c2910cb50cb64a3832d114d10e634e86970f4901ce03a808100e600cc62e9251008235cc36c43d381021df4694432981fe1c2c89442e5869e0a8417242cb8d9e230a150c10d07a5093665b906720c907660ec85a5089617320b4c6f10c7903e633a8472813704440868807055901ce03a8bc30396026c01b8823013600dc35d847100e5026e1e1809b0d7601d407c8589111d03e64218169065245d4067809b01f23efc7558dab0a6208dc6f18a311e1103e65e1834b03fa0d948ba80cf01f23b146c2852f00560da43ce872125e628c473740f98696227c652928f2322237427280f90a36148c3ff863a83031ff476041699086026c17c888e81f3227c65282371f820b5c15e8f3c8137026c01b807503962f0c07c80751786072c04d803710460ca404d83b10ebe026c3ca85830b4616da07cc1ff1041026e35d8589013616141e180f9013601d41e680bd0b46435c35e832917860d846c78bb513d9026e03a83cf1786072c2d186bb08f234a4060914f019e06046f387430596026c2f9823702d22264484824d11e9026e7ac8da11f26383404d836882d317cc11b8169186e37fa0c0ce971b063a2436582a08137062404d40f98b461b9c07c81810dce142c2d18075079e435c35f84a7087116162c280748dcf01d41e781cb0d760e240c085890fc21b9c02887be8e1f1bcc4d745a380ea0be435d91750db1167e2cf85a28b0b030c1e643bd808245e46944329865201d462e870f006e0eea194c6bb03020ca403a8583077a14fc4cf85850aca2102194c3bf0d76200c24783bb006e151c8078073186201d4304804d0706453c3ef832888e3010423847df8fbe2c9223ccc5d08f201d2447cf551efa0614747485185720b0c73d48478a622c22421c6bb0b1111e68938479016d200e03a8389100521063668d28900701d45e181cb077600dc401882383fa20861b28072900706042c182f90b6d1ffe38590f88ffb227c7dd46e792c21c3437347e185f210e23dfc4a70e1a1afc36382228dcf0bd437347bb892e255a3a1c0310e851eb645889428f4b0d3c40141879f4e36d40c38e388ecf36f40c38e448ebf01d435d8c5d03020f3c1e1803700e649cc8a7893b0d9e11c207cc0f900e911c62388d288e8700a40168d76811f05d404740f38c9204dc079470fa4e60f32384c42f2015171e28f85c68db3244463a88e08dab445413f45b78f2a2aac37389611f1a3d8c2a985b68c1b183484146bb810201d221cce931eae10e444f461f9cf2373c15b8e9c84bf148c30f405984be0162023c5c5008d125624a888e888b11143dd46a784e2208a150c02b0541088631282208c6707a480f45838b060002277c6f309dd0c061028300868f0d1c319419589a2065234ac453259119b616082c31c210aa61548316888310ec220465d8cba1e94387465d9f9a3f4c2258e248bcf179c7e84441888223522f3ceaf1dea3eec2f38f0a8ca31d0c18a46239846256209ac1e30269186616182b91cfd06ce0d98d648b9b10cc3ff8fca8b7f34e411a8e8e8b6f3de47c68d9d0e123a4a2d4c4ab0ffa12b22c5c4b3091113167498c371ead129e247892c87a704440ef41e783ce1b843df43ab94ea386c75082bb1e4d0db696c824886a7410c2444267a29216a20fac06b0c86410c087848c811f023c13341d9a27e1f848a985a48103020437781d9008218020ecc5c3010105c62df86ef22be19bc2e640818102466426281d906da0d4a040d199134e02040ec836d03ea0eac4d381d902e202ac0768001062a182425643159eae227c74941f5934e07641b685b50755051e8928e83232905060a089248103076418a824f233217fc0a38081062a085c2e085bb20da085436a81d906da01ac42186bb01460e441e787610ece12340fa408183b20c541278147062a01a42c58e41134e07641b6894303da02020a3c1d9048e051a040c1d906da257c492895b075602043048954828f1b540ec836d02e2237c47781ed00823904475875f028e236c04084a68653250c194899a83cb194414a41d983b20c5411f81e483b3079418a82430b6e076433691db0666) (ReplayFast.packedGroup 6 0x2a48d082ed03fa20a489e8575043a42a44fe86a524e6051c2a18c5f1276051215cc11701022324076819106b20bb408b80ab067e020412c80ab015207f441282b90aea087485490d313fa49cc8be8629028e05146c8888a828b134c0a28bd30dad0ae6412808104b202a405181fd095a12ac82181b10aea42a44fe9273028e0ebc20783b90a8600320c8c117010223240768117100208740c8848f234202040cd8bd308da19e42a185808323045c10e8575100202ac05480a3063a08fc0c8822108da033c41483b90d9a28c473485e719ee37846e9897f1c9108868d084ad095611ac207847b1425064605591a10766444417b4143844233b46e681211bbd045e07680ab0286064408b422191ae3a720c8c24921f222e20afc2b305d5050e08b82490aea0b7c0c8880b02be0ce4179902d1ca6085410780890152006c110814282bf202c10e824921a6057c15c836d0ada129c36b42df8aea0924350869b06020ae419c82f3205a394c1079234857315d40fe90d31161064624782490aea0c7408b808105f60bb416b8215041e0b7c19c890f0cea02244a58a31052a444436d86f101520ee400d814308a228a438982b903210bee10e85750492045c17981fd06b2434c45889fd010e0db4424856d0ce61bb48d0893b0771088604086d70bb2103c0cd4117822e088417d81fd05da0d7c86990a9049215d435e92f7098e0c6217dc729022d088608b83410492057e16b81fd21a6088208bc291022e0d0417690a90a16030c1454117822e0a44040834111e607f417690d310ed045e148811705da0d0208bc33f06820bec0fe835921a603c41248575043a0db442480bd0186131c33f86ed015249cc08b83b908a2441404080cf1452057c15c89f285ef14ac4ad82f7114514ae4ad90af12850ae615c8e3b089622ba110c3590441057e510852b02bd2286040892512b61c744ae46418c822282297c52f05d5222e043833f07720ebc445841724e922a64af8925009624da145c081165e0f220c8c191051642bc4504191823a064471d894e8d4b07f41ac808713fa1a941dc416d9c32387c710816d1c290c5e18b86c718f51a9685d86ed0d4921de2ba88a88177230c05d47d790ee17ac3eb43bd81020ef2465c8cb049d1c4e389897091a323ec87548ad876a28b482d45718d9215c2399c51b1abd1b4e3ef848c857323444c042b585720ad41618d368c1b37d44ae45538cda03fa296c6d31d1d0bde265895883670bdc0d9452b8a6214b42958ee082bf057c45642a19a2a35b20afc7330542154c0af8e7f1ce23b6c3068ebe915b3b5c80c82bd1e890a867998eb9057a3f92088c2a122fa044243bced91c9e0aec7a341ed83da07ac43b48a791de135c475481983aa045c063446785b6119a00ec81905b60072153c2a70a4d226e47488eb099223ba193c8ad13060c9c49e48978032103c1a948378082331c1a88294889b11346e7470986761c22147c01b051e02ba03fc07f10d5135648f889b121a135448d41678ca6059a415c5450c711cce6898d6b057a34ca387cd691a620af468846a989ce13ac27689d28d4f358406b8dba8d1707ac0714571852a15c433b468781ae35e22d0c68b112d0b061608fa4851f475c08b41d183a20a3a220c48f0881134637886a8899b0d2c38744c7839e1a9a13ac5a104e90286399826280df028403744318d3e23c201fc6f7007d05b6218816c813f039404f4131807204c2147c1c3051d001e00385fe865b1a1c26384cc83cf25cc453896d128e0cb426881e6831728b466d41299a2634642238d08824f04a4093801a82230abc08882ac830f062c0c3468b81c20374670466d8b3a1a2c8dc43f584f6331a13ac27522f90b161fa866d1d360b146e547df8d7e1f7a2e6cf810b9a3a3a183c307105620dc6e942c19c6e0b0476049159c3a3a8c1638fae91bb0d3c16d84f2860f237470d422184420c1c424490b818e175c82d48b9a05a0a420c5c18b11711e4608587909213090c03948f588aa262a473c19f03320d9246ecfad058e3a8209dc01302750c2616d830905290f8606383e091af384c1638fa291ab205c71948538036031c429483d84920be21c7c38f25b1198e11f9142871f437c41e40cd8cc60324066838e907b20f402e851b25c9233e6a982bd1a5d1efe0ce87be919b19e472648c3845e08a4686418b831606346bc48b58d2e1a74267485b90b611b2459c13d186e2eaa152c64f054a370c894439581fa0f2c1ca48b186960bb4454c491049122668ad827886db0bb41b648979b6a035c6ad465f8dca197a2f9c5f3110500be012802f19d110b621689fe907b437c02e883d1a6a09e2097c88f025e410408482ea86230b6416d83111072077a063c0c71431015602a83e091230f9c1e587548ebb1afc45945ad8b5a2bc23aac75d0ea9223e00892ba90a3487c81a8625248521167ce8c371d3d0c460ef83110a5d210e82082ea8e130ab414844718e12210c422442b88e210aa422cead1d691c2676d8eed1d6111c64668709088e11c2384c8cd0e123f4a3dbc6bf108910ae3db842b1faa10a480644bf82ee12fa266c8d7099a233a422c6c70d9e079230cc6191215210e223842f1d990ae668c82b91a051d76428875c8c33186476d82b51e911bee421884505721bea422cf43056a3b52421cfad1e4e0af475047df8d8e)) (q (ReplayFast.packedGroup 6 0x2ce29f817f032a0d2c37b804110aa01cc0598fcf01cd026e29f86f706960204020841b05ae237404d80bb0a4e08042b187008167228c0bf808100e606cc08c80fd0376463c8ff80bb0d2602cc43488710272125c32386dd0c5e078c87641b382fe01cc04086b307a106560bf8041032a46cc2ce86f7008214fc49c87a51cb61e0c4278704832b01040bf807321be09ec10d865b00821cd48f392ef0b8216a40d9417f82fe320465b819521be0e5c03981db0e0635720edc17f19020654039885711da437c47183e911de219c31786b31ac10656039859d149a0acc479859d149a05fc4708c8104e20d4465b8d3d1aba417c0a390ff04020c2c0ef417f8b560ebc03988a301da02541da817f0b3a48d441f90d322f6183447788ed11be0654474417f80e603b40ed857511e60ef40bf8233072e28d20bfc041077a45e40fe817e875f02ac05f423380e601048bc81fd019e23cc47685ab01560ed41db88a322d2259c8f388a703c6238c4758b250a023bec7de8f130466356a1b6c48917a50d6685c849f14b90c6e0408fcf00ea1ff218cc5370b4908e6290851d23d208e218ac6d30951091e123807286231aec54d430f91c20bde11380731a790b9695e91d114890b7e13584d485b7024c17c42b9a3b201ca159ca3511c10956977825481370c4404d4253849e09320fcc1ad0572228a0e5c6ef0a821a5c2dc85f707aa1b2a0bec541052a349c31c40e781ce094c0be8283044e0bd4073869306b2072a073c17d0506089c17a833106b228d416d82d91096039c86c848d03f2072e8b981ca81cf05f4198884b146a43ec53080e684a7089c51a828305ea1a4c0fcc589236a12aa073c0e704a611aa073c17d0506089c17a833106b207e451a83fd056619540a5869310962a6c2b185890a9e4544073906b0ba10ace39684a900c5094e0be833123ce0a0c11382f5146a153c1e586930956072e5e9806282fb28d411391c90b11039e1f8852e81cb081490a40bf80e603b2041c0e5010223fc37480830232039c05e80bf018649cc1c388f702160f9424a82f511f203044bd40e783fa028a072c82511f9028e03980f0810700e401a80ec801b01cc18780830486089c006819b095a0c52006c073061e020c1218227084a003497784c4801b003405181cb079e01cc040830f0106090c25580e50566114c22a808111920b12072c0a307850036187808300e601a4035801b05ee12ac82182e5001a03941e1400d81060204039806b00d2006c18782f70956410c17282410486094c49184ad0d220c6474183c3001a173c07386bf0d8e1b4486b917703be24140be82de863301cc0418081061e01ac034801b05ee12b4255904305ca1e3c1e18541084a248c11388b3120a11aa187c0810002150c061878e85ef0bdc03982fb8482090c32842f7810201cc03580690036020c5e9819b208619e42c085410a86216a172c0811c9a0acc49186788567096429f8e4d07da0fba0fac42b12a9020e172914f017a1ee4741800103ea01cc121824100d201ac113801b05f6020412c914f017a0f3c3dc91a1078639342b082f7119a12342508417022a0acc6c782cd113e020a17bd14f017a1ee45e181ff05ee0eec0ff83af0a0e104c25442fb85ca453c05e807300d21ee40008bc303fe0ffc17bc5090d7a27b2172c0a300e6190c8d081ff00e6090c12080e505ca07d41b080810a121af4362831b020a1a4416fd16f0e110ace2a0859684fb096452641f583fe01cc12082210566039400c806904fa0d4436683d70d9e1b040fa88d3235109f6159808104f90ace0398221056607fc87e801924650ace3dc829780020f0a110c06b24e6190c044914e843b0cc42924191885e29da0b6c62d14ba399a0afc29505b613d20a4c5f70bf203ec249861d02922ec202cc27100b103e629380f9107d015696c80550449051e4ae886307d6256a0a2c1cf103104464c0921d129d024e0498081028a03b410e80ab028e14fc1da83b7025a03f466e885b02be062c4b391250222020412c84ab07da173a0afc147028a02044644147828a03b40558093007208742ba8cdd1492057c0b681fd104a0d7c4fe86bf25de051c2e786fa82db00e40558a49047e0bcc17586930d7e44145e984ab0df5057e0a2821d0aea08fc0768093015600e4524815f03fa27f4176816d0515057e055834105e644f40af416da342479c1a04145828a0bb414b8153810233920a2c2f3104a050e1768249022f08144504093828a045c04980ed047e028c05483b7022208740408259149a088446681908223020429f91a102a5024e0768117028a050c11f822701021a4412c816d012607f4176835f0d7a1b0436681110521024e1798093056602ac21286ad25de0b7a159c19b060d024e159808104b2150c049893282db02ac05480a3044e020424784ad0956109435690430aea05b416f81fd06be42a44fe86bf24e6051c2e742df81021eb402088450d9a0c3c2f786410be220cc4c240938102096434880a90a861ac462f821d0b021b3423485630cf22dd408a8737012505b62a184510b02158c0064143847e468487f80ab0f5a050c0b683888287033c84a814282db020405587ad0a860ecc6c884510b02153448a909502d90ae615c925f0ecd0ae670d8da903123eaa0c8cbd3060d0516076811703220ae404083591192) (q (ReplayFast.packedGroup 6 0x12ac2be853f0bee17e41f682d302930ce419f834b0e1505162be853f0a4e04b42fb85f900ea051433b814909460fb420a88390981052629f85f90bee15f4293812d00ea086c3ef84aa828b15f429f85270bee17e403a8171028a118422e8493029200fc460414582e215f4096853f0bf2170c04085270bee01d40e4904908a20dc41d888a3030e01c40b5905b083605120e4c0810a4e12ac1f6840d08d60b4c0e4841b0c323c6c92e8b2b064e157443641c9869e487c1144171825a12b403a412d8afa14fc2fb85f900ea16ac28491b523ce07240e584a902e220ac106859b0a4e079425986670cee0ec40f3812d03b108368da85f90a1207140e381c900ea072c254857d0bee020482d820d211e03ec1c884e2841b17dc2fc8509038e416c29f81c30afa130c0e281c900ea072c2548171041a14fc2cc87a70d02138c494837a841b16ec0f241cb8bf214240e485f7041a1b1c11981cb11b217e428481c9041a08cc8f3853f0bee16ec07d864f08360bcc78d41cb83961342119d1e7236a2ac2118c3b703a21f52106c5f90a1207248f391b50afa14fc2fb84f305a60a542938d27041a0cf42fc8509039217dc24986250521083629f80810afa17e428481c90bee0a5403a84a1236a412407e81bb07263d6c10681d10775086e33b8839217d042663785f70bf2086c0e58108843731bc2fb85f911b204268008907043631bc76182bd05863cec7bd8fa702120f2c18482ae843731bc249841b20023cec15e8ec283af11842568d430259074601c87d100bf118422a80e70072068c05287bf03ae017c35685bd0b8a086a02fc1d701ce06740cb80a5024e181401c87bf034647541bc81d100bd086e2558151a0861b4a02fc1d701ce06740cb80a5024e181401c87bf034647541bc815108f2118425588f500be0abc944875482a3117c1dc81d701ce06740cb80a5024e181401c87bf034647541bc846108aa12ac47a805f20860e14944848d02a2193444841d781ce06740cb80a5024e181401c87bf034647541bc845f08aa123c25091e7231a47848da86bd0d822d741f081d704b209f45a041d7a0e6281c124885883a31ff447a91c905e5064626b85b6827b073c0e840e781ce064465e81d7046204f401c88b3084a10d410d419183ae04f41188bab01ce087c4ef874f0f3600e44598191084a111c9508c988463089c03983fc83af08cc0eb845f0959075e36281c920c6176c0cd85db03ae08c2119c6c503921422118c6d108b20db2114c34d069625042d640e78452087c10283510696039a114d2b7027a089c44f8baa84374a8464541f58c96245c4c141cb8a8a072c45a41db88ba36420c2c13b113a12b4812804f009a07ec2f641758d6a150430d914882af0304051415182ea2144189412387b609d41ee41218496093208dc093049d03660a882c481ab126c8ac876280ab47e491c805480eb425c08d807501b217e42fb853f01f616ec25981210f6e03542424121823601d42be85f70b5e1e242fc80d901f6124c20d808117a601c43a0411b8a7e01d406c85f70bf215f42cd85270966124c1d8811a80eb020403a87810a9e17042b28123049a4994090412380c62382090d09717a5046e23281f481b30d4410f82050696039c2fc81c920c6176c0eb80fb17a613f40cd40d58ac616bc4a9858a80fb0bdc2b2828280cf152422e8c5e8093158c06c40299d0a019c01880291e62364c02483b71e9901260338e8500923d2c29881851dc615541168f3f0bd215ec407909b1d0a00a46c980311e6201247a58f3f17ca076a033c1851dc601247a585551d0a08b479f8847149d012602480cf010201f4798854300ce34ec79a404980ce012479a407d9d0a0614771807d024234da033c1851dc601f469b80431d0a08ac0118f3f01aa3cc408d80670e220b843cf874b14223cdc1d883b31e9a1fc46c9411b80fa0e5c69b40d580fa08ca024c1851dc601f469b80431d0a08ac79f80491e6214f40708c608093158c0c2807d1a6e012479f8bad0a86412494d8f4308b23d047a484f90236127434987c50b02425c4408b65131a055c06a84b5068d046e7a18f3f1e9213e403e8d37030a3b8c0218e850456008c1e280e1211501f60068b2b1e41012602481231bf501260c28ee31d0a08a40248c371e6101260248dfb00fa00343e1407d830a3b8c7428f3f1a6e0384021821b1e6e01f46c983b71e9a163c118407d805a01f43b5871b02361bf210dc1851dc634dc79f80e11d0a08a41d98d9307623d3429b811d186901267428dfb005a3cfc0c28ee31e6a01241148c371e620ebc29b8f4d07ae34dc07080670e221e7c508821a87af06147718e8504523cfc00083b707620f146c988171e6d0ebe7428f3f1e6a06147718229186e3cc4024830b1a6e160c1218f208617038437f42a1878a4ab20c2c2a11e96061479f85ff209d061674282a11e9608dc29881851e620edc79f8d93076209dc79b418585423d2c0c28e8485430a84185439781c23cfa150ce85046a0a84470430b9a6e0ace1208072854308fc79042339a6e01ec742421b87623cda100c5350acd076e1d98f36836708f4039419581022572073c3d320c902ce17a809b82fe1bdc1a58081008201cc42a809b146a0b5c35982a1046e3c7c68c409b82fe01cc37b834b008202cc16b809b01ce071c8e38309067d) (ReplayFast.packedGroup 6 0x41491a90e7079e0bcc327876080ef16742d1806f011e027c77f85c506820f3403b9234813f005412a408f80de023c1a481fd0b3a168c1e680a3036648d404f86b6811f00542a3806f04aa01cc11e808f01d648d404fc089013e1b32047cbc300e60f3c11e854705e603ac1dd831701220a8c321406f811e02a42ce85a3215203c40e281c10b8a07dc19c806f021e09cc12e406f802a16742d190a9008e4b0c03740a9821243e408b859d0b4602a49618015008e01be08d806f0499046e04982ee822f167413180190b4602a400a81090cda43e415782f30d22094a054c10901e2070c05480ec821f005413f820f05f20932054c8650b8a4b0c02392350d6e02240548a2d06520a8c2fa41098b3a4b0c0238116820b01cc11e877c8133167487c833304c21adc8ba4015823604240ff801501820d4402380ff0a8e453c86880a304421adc0548179021e04140ef846b013212a208dd1a10213042400a8351008e434c16d80150182010413f811b20d20c3a08dc015021201ba08bca4d023605fa03bc1b300ed042600a80730182010413f820f022d01be1a88047012601ba028c67506a2177c028870b05521dd2075c6b717a1005691a801501fe28c42a383ba80df093c29f8d49049d00562ce92c304c646e400a8675011e00348d084ab00de042435090e7211203aa084c06f011e17142ce826324a200348dc8019002a19b412380fba056149c10b82ae80df023c2e291a1095616741319251008e46e4277806f047a03ec05bc59d04c6494411e8019002228c48dc80b705e60a94485807907cd03ee8738a54811f48d4076406f811e01bc89091b880df03ec060808f258647840fb859d00de24d443c40fb811e43ec961804701f601bc34d86a1066a27d400a822307a501be060808f03ee011c2ce8173145a1adc037827e81f703ec0fb86b700de0cd451686cc81f743ec06092c303ee167456381730572003403481df1bce0534240870b05e609cc123408f8b3a023c07d893511e603040558df901820d440558de707f207dc0ef836506f211fc893825b01221abc8a7833b10120a2a07dc1f70b3a02ac0b9408f8b3a023c91a927723720cc467240478a8a03fc2a2859d008e149c961804107a9011e2a285230d3a1a5c18080fb246a011c00681b70b3a4b0c2a891a10aa6098c8dc8a3100324484123903110ca10e416c870d037623142eb80790581040e42182f2808f151407f81b7008e03b491a86b70aea078488a40478a8a03fc96183d5008e167421c81b70d9a154c1318019055d03ee06086d481d70e7c12340cb82de24c204cc8ab079d01ee24484870ad60e4203cc081165d014690a856f2471007e028801f1bb501466ed8235046e042200fc01f029100de87c83bc803f38fc708803701f633f42a1801f0cc616246f28581044e010c2b18ddb1c5a0c2c41a83b100f6032a01bc0991b020edc72b807919fa00dc72a801f1c7e17a472880511c9613e408189c3071246fa028c07919fa0144807851b1caa02646c083b71cae38fc2f4812d028a39447198037003e040c9698e4301d62402081c07919fa395404c8d81076e395c71f812d00e6089c7198ddb020638b20a2ce331c7e007c029838316aa38b2028c0991b0238fc728812d1c6639541db8e570bd201e467e8037003e2b841b784511c8612c44df80eb097a014c02886c70d7a15c2096c0990766360204cc07919fa376c01b8e550132089c1168c311bc9026671f80991c6639546ed853104ed02661d88e571caa376c11b8e551c7e17a46ed85310fe21cfc0dc407b878e38ca03cc07901c238fa03cce5500f236041db8e570bd6065400f888280f3395404a80d700c2007c71f80ed0be5007e0968cfd00f6360406b801f028a395c2f18ddb046a20d4690874f0e9a1c7c3b2829904d202746f180990b1a37b403c826280f7376c0968cfd046a051441a802304061d3484d8e570bc601ec8558e3280f701ec1d98e2a80f704b403d8cfc828b0514113812d19fa08bc11d8de50cb639520a2c1451b02376c1db8149913e38aa0a2c12d19fa020484f412d825a05240a28d811c5603ec72a8ddb0a6238fc2ff8277076238ca0a4c0fb028a38ac1db85fe828b04b444f8dda825b03ec72a82371bb5042667e8e5501f701cc1218e1081970edc1d888d51b01017e04080750bee04b402f80150022006442980fb0b5201c41e4405f825a01d425680fb0b86017c0968075091e17dc2fc85ab0196042401f87d506821eb41a8834d043e4b0c16f8b56821315f4096805f01f6032c03a84ab00ea118404081d10b8616ec29f85f70bf20fb4169821b02920722065c5c30b76017c096857d0a7e17dc03a808108a20ec406d88c7021201c43c4905b08fe032c0a2405f8afa03ec0b885f90bee01d4096883b00be07641d8816b076e2cec1b8845d0b7614fc25583ed081a0b4c0a8805d08320b3c0968081055601c4514405f8102412402f812705fa1854255416b8bee17e403a878902d6416c2d7847b0716124c0e781c7024e4b2c2354145810215f429f8527025a17dc2fc8075028a02541db818723fe0bc43ea84ac830f0edc04a80810a4e12b4118812705e105160968075095a05142be853f0a4e17dc2fc8127030e103436983910396076652887d483970dc41d8927b146d061e09684ab00e905160a2812d00ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1e84004802b09da06341db89a113a20ecc956899c831b426411b8c10830b002403a8af3049e276a0a2caa71541002627684e909d605142148185080610040028008830b13b427587cd0e0e1e843cc837f070214342ab4145828a10bc64f8145085e10dc212818d02021f343d08184831b0634116879f0f262ee403a8cb5173e150439c418d94822b4c015803323d627220a2c1450f261e7c3e5822d041a4264579818c828b13a427582350f9a1e84116820d028a42640c6c18d030b4264106802b00ea09544ea8b8f001a2a84230818484ab08b4507823383ae01d20a2c7cd0f4208341168075028a08cc5238a170a82396c5114233828a1f343d0820d00ea08a64e58b8f13a9063651e8b430566328a004c0090a2219ac1c04161886e2bca036c05d153500ae01589db00da01d427484eb04aa2684114818d124205844d6899914ee1e4c3e584010c0e44220c6c22913a201b44d184e909ce063411984dc82c3116c30d816084532744036842f133210ec4c8802b13b601d430d8bd71326109408589ad0a7a08a45d389d684ab01b41b191868057268c036802b09d2139c4e88449031213743f48bec84974b244cc423b88662bca036c253134627644ed806d13a2062427684e909ce22dc45e8903117501b60c189a313b6092c4c889d100ea4a7c4eb823b0fc61fb43cf90590ea208b40368993134226b44ff87f113aa089c86c423b80ea13a427384df09ba1a0c219823a849727440c189db087e09544eb82590fc6092a12cc0750f962bcc5c5899884ab05544ed425380ea093e95b89d8849701d427484e709ba137c213868304770dcc4cc4237841a08b459a82b3144d08d620084030a2200141b541018c2604042044145846a2fc203ac99500ea26844e88237028a27644f482338fd21e641194145828a268c4e8823700ea26844ca83b30a52267211bc075134226543448533028a268c223843d089627644c889db209227541d9899d0bd61e1a0a2c075132a26844e889ad028a0b1c4ed4145849e2644344823713b208ec4cc8459049605144c9424f8476266421e89e90fd2206c1618889057a24844d8860f1391092e11d89990d1208dc4ec84590496264432c875f13a9092e22c84ed20924ac44ea842d13ad08ee4f089d0845f13b427386a908162732106c4ed09d61452036c3b100da267203ac20d13b201d44ca85390f5608bc4d1407580ea2672106c075045e26542a389a3133a274427484e700da1ec438387e9041a276c2258c9a841b4a6c22c8425152e266203ac22f132a268c03a83b113b101d603a89d513a217943ce87510fde26b203ac59b09d2139c11d8a4d00ea017c4e8820d0bca111c3c987990f961fa454b84dd1332062425c89db08aa25b211dc68313a208de27484e70bca111c5a842358ea64262117c995045e0ed41db89b1133a27644e88811088e41643c9823394ee26b2118c3b5133908be91a84ed09d20ed41ef896322f61ada116c4ed09d641ea114c03109da13ac11a804504060df41c04223808a0c2a110c04100a1024e040800d012616220a9c58902a5087e37781f28437010482e8cc682d3084c0b44029857e086c00f82bb0051086e15e8a5e826320f417440f1826203c2082c131020906160988184842f04c4473420d826225120bec13102f9024e098809281f304c407c415f8262057a0ffc131119502660988098811f04c404741f3826226d20f6c13104d9079e09885c683cb04c420f41e18262167a0efc1310861076609888d8839704c430241c9826215420e0c13109f506ee0988420836f04c420e41958262133a043c131010d063e0988492831704c42484187826211ca0bfc13106c905ee098833682f304c486e417782620a520b9c13103bd034e069840b16bd05c61968be109b2279c26b89e482a311240a8416f88ba46da0b5c91110c60a344ae41699da21b52091c11d053e36e414f832302ca1de43b9873b0eda1dfc0c789890592252417f40cd819a117407fd09725dd0336098805f012e15f42a180ff019a117402f8d2b256e187431a81f9177a1bdc0b440cd80be025c22e8457077e033493a911a819b0dc41df8091234628c41a980cd024505a6040906b0a0a01c4977863082a7089c0398a34824748e4518812282a3111c00f414d8ba602343c4414982d214220a2d29b0a3e2f5a098c351069601a2096ce131c3a38642178c368237038435341178cba111422084492025043e8dd84aa806f0054040803702fd042619088e0820b18742a080ff89f618ea078c5270cde13cc35540e781ce04c2075c013112d02de02f8664815f1bd483540a983de07b200ac0810029027e01c80af033a039c2f64027801a009a04cc0390f7d023e278841e811b158c2d740778a8a10e2037c177235a46ac1d1890313f6271c36484bf02f6270c04686df00de0fdc2058077110626e41f181f306ee11d2046c1770c124a248d583a30d9205ec81c8077838e4694063406f8746259a034c15303250146301804780be180200ac047002a0e22023c051002a011c04692ef00d20104048896700f23de2034c9f5060a375a028c06f00e601dc023806f011a03fc035806903161d7402880790b9901462ce85a3115a259c4298bc31462014488d408d80ee03fc0378047011e43e4039823d03161b340469121016d023e039859d0132) (ReplayFast.packedGroup 6 0x228c040811d1c0a383c2f883bd0196253a00bc017000e0f0a00bc61d002e0ac4009816f0c3a005c156806b01de1a7c34c815f00960b8c073406b8c3a005c1588019061a01aa025c04b0a921a7c34c81948097187400b85490d3e1a648a480ef055a194c171914902be0ac42fe85870276091200bc04b002646dc02582a300ea18742a4914901de04540868017060a1a7c34c845d10e6061c015865700f6099a03ac04b002615241ba807501de012c08a810d002e0ccc2a480070d3e1a6418e845d0f520efc0ca80c5028e2f4c05c40c58fbe01ee1d2807a81731cc408840758c3a438c025811502660064035c549000e175c59883be809718742a480070d3e1a641df806b2292012c0c381f3019a161a035c0410c3a0abc19983050a921a7c34c80ef0f4a08e417183710502331a003c06b000e1a7c30e863703a5001e035861d2566001a035c06b06660c1403a90df198d01d603a806700d6210430e82af06661a7c34c80b905c620da05cc8410c3a0abc199830507ea150442086cf0bc2226413c803303aa04c203ac7390c3a019c0358841055e0ccc182869f0d3218dc03a83b3059620da03ac06700d621048478333077232dc1ec86370c3a0abc34f807505c6083c0f080fa80eb077c124406b80ce187442082b080cf43ec035807505f203940338cb7091601de2a0831a80eb01d403b80ed21f6170c05c407580d603b42a286a30d2e1a7403390fb00ea031406481a9024e170c0d7883680eb01dc07c911f00d603b4351806720ba0484940807480ef019c03580ed0d4640bc03b90fb0b86086a03bc06b01da1a8c0d685450d2e1a74033859d026e1874819874700ee157c2b48167117e172209bc0ed0b3a01ac35186970d3a33fc3368265026e05dc940888e826f16742a286cf0c2e05a43a341218a8a1f040d4905d0f0a445410880a5015a186c30e828e81f301ac07685450d2e1a7487d92350d6e167467f861d0e8e03e410981670fb5045e255865501dd002600486848203002410540ef8d3e1a640bb40eda1f603b4033922681db01041ce40e7848e0482061c17f113901e60cf8199042e2b040ff406b80d6030c03c80e58b86030e03390fb244d014637785d500a102f6208846a80f320842ff404f809e489203ac039033a06da035c06721f60422033c1f701562f0c0d381f7015603bc05e80bf01da01ac5e1817f00ce030c91e92a116920bf2033c1f7015603bc05e80c3017e03b40358bc302fe379c3ab8b49024e0f041ba8d7d077d015e2da807880a7110432e811702a23912025c3b10bf50126372849f03de04dc324804900a61fd4025887121f6228c08e815b21da1cac315877109de1a346dc404b89fe0b4431984c9114621ac10e804b10bd014e372849f03de0942024c86100a621c4372849f03de09443fa8503040e0122029c649093e058a024c4f710de331c94480e50e39000e2c78537013a16c46a58815103e12c4001402b8a82063c293400980ea00ac004804901ce076c4ec404993a226b400480570ac601d488b82270a8216041108c370dde1094217824a801300244c9804901ce27640c6802a8093014c0248075132226b44ea806713b604044cc845308f644ec15d89c880cf0124119899080a7012403a84e909ce019c4d98053147a28540eb8a41141e112453b87930f321f2c3f4816109b628e434184530c79014e024807500a6015c4c8899908a611ec25440538012264c015804900ea014c4c889ad08ee075c11e89db1396058496f89de80cf01d40738067253e2762033c0e7005601d40338a26820310dc811882681cf2644024c9ad00ae04f40808145148e158c03a85410092039c221822d0b0d05160aa8048827b040402480e7088605545d98a14820326b4080804901ce110c5d989d4820300ac019800d237e015a073c9d9009200ac4e884ed076e0ecc0c289a1133a4ab43d9823a8093276c024825280af00244c94049801200ac03a80490c36276c01c845b2256015c0428101010e039c2418bdd0346459a080c02b007201d422d810b25fe006a073c02b00ea116c30d912b00720024276808b011247ac0438483170e2d8439e8c1e810b07ec8b34057805601d422d810b00ae039c0ce902480af00ac03a810b179e00e40048085018e006c1178057087630b2073c02b00ea116c08081cd01cd040603a845b0c3644ac00484e702e6120c616843b12dd0126004802b027a2ae4024839b027a2b240048ab900ea040456b85410ac6161c54e82270355040609e8a0f159210a4557807509d213ac4138793208e1f2c201810101ea2aa481882d105ae0512024c13d159210a40048ab900ea02040248ad717662a7209ec9ad045229dc3c987cb20b201d41158541005600e400484ed09d213ac4cc8993080610040808563001603d428b8607139204f486583a10a4e0fec33e899c845708ac4ea422d844e30da02dc05b002e00e40cb819d03d908ae4d6899908522eca114c42908763232106c0230456080a004c00913b208344eb802504590836106879f0f2608c2106c075041a42641144231801227645b189ac845b08b43d1879f0f5e1e4c01584ed09d20da42878535073208c44d040098012061603a85490056317c22b8998801306144c8802b0012063601d816f00e9002600489d8830b061421389d0830b06143e787af0f9a)) (q (ReplayFast.packedGroup 6 0x2401088d1004e089c2f18033103e1d443b4803f1a1239b475580e100760a641358e5c80770024113802700be008446885e30066207c3a8803f0afe396c7444033a14a16cc78886891e190086004805f078600cc31e84610012178c113857f004e00ec01080470012031474440478a6e00fc3a6909b214a16cc6f486830e2a0aec781403b8012009c2bf857d044e178c05b86950c7a118401d8537007e1d3484d85b30b621634293861d008e015479682b71f3d015634784e4808f04b43478e26807f080c10c802319dd00ee38a861e80430084019c6ef04410086020875b003f18f42bf869501021f74044800900be15f42938b75007e0d041dc8077248206841c2820f04e2028402a40138dea023a008c5e30d061e542c68318800f298400380b6801f1a243478fa28013004c01d8009076626a406380f5029a11bc2bf8c5f08a210940ed805f001e4124013801f1c9e004480d401f8bc600cc0238ebf1d963b6c2c7860b080a14cc50685b08027002402f80c28013004c0079049004e123c2bf805f0afa15cc00f81db18be0ecc410845101b60ecc11385e30066024404280e10012011c02e8dd51d7e008475c40098066178c04882210dee0022048cec3100e3fa2004c0810a322d9437586690dc20d0c2f180471d7e3b2c7318edb0846156c2ac8008808f02742c78ff5058e38c2019cd1319f20b1c6b5401f801e009c040801f1ab60214038401f804e003c02f8013209216841df82270102178c04280711b6a38e47618537013a1fc46f18c350e921d3c78987cb0e3e468c0488209023e101c5da8ff6803715fc0be86ef2591004e007904900be006c0098e4e8037003c02f801b010a12b200dc45d2035004e007805f00230b1c76c400f80be200c009801b001e004407082c71d8d004600d868900be18ac410895e801f004c4019049001e11446c88010801f017c00d862b1042004c40190490afe15f42f18573001e109400f83b301b6038406f82211c6a38f471786f50d1227bc25889f9102a1f64338401f8026200c824801181c21a1a007c57f00be36441ba800f002200cc023401b8026200c2bf801b1b220dd40078011003e02bc0734047808e180200fc0270235006e01388030026117400f801b2309007e1d9811a80371174009880300be006c07090068037117400988030bc6038404e858f1fd9004e82480270afe017c11385e30026208400d8c5f0766114407780f1003e34646ab853703ba0862078c0f119ea0b1c68740f18c161a2404085e3044227bc37a881520b21f2c07882c7029e342a078ccf319e20a8428c401b80264124013805f003603be67d8d6f058e345a00dc5e3004e004c07788032092089c07889ef0036207c3f38ce881e303746b0401b8bc6009c00980ef03124124810844b0d1214cc4f782e5103a1c7c3f592cf09c20b1c68584af1a02006c8d140efa092089c6688ce70a6627bc40f87510432334a073c03300d5004e22e801281cb01ec14440c3877e006e1d3801a8027004c023c6f50959004e0098d910afe0dd40078011008e00ce02f85d315de0efc5988b730951004e2bf805f0afa11446c88375002602bc41080330186010404740c38afe017c2be86f5077e128c0b883a9082a149a047c08f03ca06ec261847d097502be2bf845106ea004c2be8a0102ea4b2430d847d0dde03bc078407f81020ecc11080db0dea01fa03dc1911126132c44a4075810246d4438886b09924302019d1b5095900a6020806a8037017c83586f7015e025c013857f0afa020443186e7047e0bcc03d84ad09560efc1b88615074a0a9c00d402780be025c03a8241048615fc040907f01ca00cc0138085095a12ac06184550eb200a2072c05f0102025c2bf80e5095602e44f58ccb1695039602f80af052d03662c68a4a814b24946d8895a810f036401440858dea088200cc0850032412405c4085803215fc72d805f0072123c08c82050102218c0e881eb05aa12b42548925015e08540a5908906220e1c042808680b321048124019803215fc72d82410102218c07f88228033016400c80a481930ecc06540a5810247fa00cc01919ba01662bf8e5b0afa01640ce81970396029409380e480b3065c0ce80390102032402c8745029607b202cc38f00b24b62064c19d032e072c5d280c90baa062a072c75f0482017c113872d23f2032e065889f1a9a3f447da8537008a0c2c0c040cb9a223abc7698eb7008a18440708180819300e45d2822516ee1e4400d40c5847e15f402f8097020a01ec17980ad8dee088203dc2eb0d260714087407780be025c03a87fd0afa150408283c3077201dc0bd875a80ef022c04b85270c3601dc056810280ef0d0419c86ef24ea1ffa03ac08112122e3c03a846100f60d7403b907f02b206a483381928187332c44e40b980be0f0a03dc08100ee00cc83f8edd0ff6030a03bc07700be4a7c1e14077921201da03ac0750e66445a03ac63d00be12b40578e83012e15f42a081c102f6186c0a481c5062901ae10f863c809714e452c40178fca3f32003c69f000e005c88281170d3e005c8828081000e1a6430e86b50096175c25584ad13c6072481f86210d7601741ab883c809718dc25640178d46005a003c6a3002e001c351804b08ba0f0a025c69f220a12b2003d2bf06660c1419a90330d460c7400382f3091e) (ReplayFast.packedGroup 6 0x25f48c18978801f01cc869800b821202049034009802a45e2003c001049100160f88a70800725dc13240018006425c977805f000a0f0c00080030ebe0204231803d000a218c11086bf150604ec48492250606161403c812a800b0004040857f0afa000c02f85e3044e0014020808500121d7c005800700b203b40cb84c303ea005a005c0810072022c06491ff00b6041c0ce81790725002604085e3084a0024003808b019202648ff4009810200e42f1845908c60ecc04b800b00360e34038801f1d823564011800e800b41fc0279225009a027a000c08525de0024008837104421bdc3778085008215fc2be800300be02041138013000a000400c8a8302761f0c1f040198026006429b805f0006089c2be857f0082021400482210dde1bdc0088005000207e418e83c50bc600847fc8e4504321d3c3a687c70eca0fcc857829a8043004c00c85370afe15f4040822700be000c02080850012088437780110dee00140008d2b075a178c03d8c351af600b43a180cd1b8100662bf857d044e017c0018041010a002411086ef0022004c37b80051ffa36fc724901101ba062461a853b019a405a000c0810002408400c80711ff900660008a830bc614dc101874f0e9a1c7c84d85b10b1a149c00c83bf0bc614dc101874d0eca0a64134909b214a1d3c38f808100421d0c012882f186a37ac03d826f25d900966e08d8d08ae1c62010cff91e2e088c12f8fe0803333dc66f882f1ac500161b880970102178c1d9801b000200641c6801f0a6e0014855858f103e20343a8821919ed007e7fe8ff11fc6359c1e380a6803300041d98371012e34ac2f1800b01a6115c206852704ce16340448a6b1ce6007c00c80211ffa03846b34021901a0f443078306803f40444068d628033020403a80e480270024008837100be025c020800300260ecc00c801ba0b6053407580c68033000c00880131d9e017c7698ec104421bbc00480850afe15f404080010a32344434480e11daa115c03f40138006374c6c3877700be3b4c00880090bc63b3c4178721103e27bc0668ed48023088437780090afe000c227400f901a163c7f987431fdd00264aa857f001e317c00482210dde017c042801307720e8c0b880108027002411086ef00be34ac04291ab03ea00462bf800f18be017c04b8085033601040018e451f9a014c21b801b2011003e00482210dee02140cd8003001e2a0c120921500d1003e11086f70dde02140cd85730102003c446866110e9003e11086f70dde02140408573033602a4440816d11090026042808104421bdc05486ef033615f40018009071a003c0088001150621f443d8881110a191c24c40118afa00241c680850336000c02f8227019602140cd800305f5003e042819b0afe000c02f822718be0bec065400980be025c042819b008215fc2be80030102089c089801b0012317c0388fbb1d821f2461b4009812e044c0cd80090c4e1b5a004c0810bc6149c2c680710011002e0898353074e044c24481d5135100267fe8ec1037236ca003ca0b186e3edc7e888071a9900167f3814d011a00047ed82231aa9000e00480b9000e001400182270016006431e400b8006001c0188021000a15f41138041002201aa003c0210016001400180270afa178c017804100d6109401280050afe002c009804100d610940138003005e008429a82270bc6076438a875b0dee14b4007836b0fc21e743cb8769213616cc347801f01c2001a012c0d90f29007e00280271a02007c68340218042000c02f82270026006474c40218052001200cc425186d004e0628004801f009c68980030a6a178c042800e8017075c002c05f004e0024001800b003223440028ee11a2e111c012836b0f3a1da411385e31d8e088407086f7000f0a641348068800b178c02f80270012000c0058019000e02144688081000a00940098797213627bc8ef886280270dac025842508e2129475d4005810a178c02f80270012000c0058019008223442bf857d0009001e04285e300be009c00480030016006402088d10afe15f40108013000b346409489ef102a20743e5879b06d641e40028ce9000e12ac687846f25c1008602f80270012000c005801911a2089c7708d17088e01148de8ec6803302140018009004e002c689805f1db223442f1800f801e3ae4009c02506d208043c985130f3e1ef4954400f8016000c0138d13004a017c76c85e304423b0c37b80e10b2a01a41e28e728017089c44f8002800f115408580130959000e001805f0012002c759800f000e1dea007c00900be000c0058e291d660b1c7ec400b80be00240018eb3004e35440118085044e12b425581d7084a115423788d11fb23f24101860b0e921d3c3e5871f254a10141618f2f00163e8445286c31b59000e004802700be089c2f1808500422084468800f003212b4255842508aa11bc019803b1faa354c77c8003004620340218fb90a26164409f8f1104d228c201dc5e3058600ec6a78f9f1f8e3bdc106874f0fa64a9479688a5078500ee3a18023151e233c4528d3e80673ac475a868912bd003e019805f001200844688027044e178c1dc803b007e1d3484d800f22360c14166400f8b66003c7ea90a31f3d00ee019857f0afa002402f83b9226e02040108821010a009c7588d09089a3ad4755868901c202f4446403380be))) (q (q (ReplayFast.packedGroup 5 0x24c8b781df21f1002e412800b02862382005c22700072384001800f00220a4c43685790dc6002c02081ef093e012442e801310e2019c37988a3023a0c7c434865502ee133433a886b1026217a009c00f0022000c149886d0bc615e4317814706b1003e00880030016004c43f800f002a0a1c48d891f0af2152c31788a300ae0d6200ac00b002621fc477801111d601cc126848f03fa0d6c18e88331826228c07488e48027002c0fe81570016004c0088017002a23ac041849f001643e447780731066228c05585a6802f000c00581fd00260d7c35e803721f200442f18205002e23ac04188ef093e1c7446d82d705220eac419863d22c6114c45187d716ba226a00bc00300220a1c00b891a8027000c2f1800b0082004c36c401780060a1c68f8073001607f40208575110e079c48983e51ab9005600185e302a5004e366917901820b7417a4011801623840018293104a218a001c8e100062574005804100220d7417a80150166004c0df401588ce15da009c0110082002c37b91c703860d9c1ae82f5003a004c81b8073118e45bc30c82d706a9004600586f7206e01cc020833300220bd414182f71cca19ec0ec80fd010d0046009800b00e61bdc0208011219a09340e282e712d605da008c00b0dee0104008401380161bdc020836121fe004617a83330021000e00188a312ba002c37b804112560bd4033801181361802001c011000600540098183211e01046408b7723fe05646409211251216fc6ae80bb2286159455685411451005600591e700164bbc359801925de1bdc0c18095050a007c038801712ca02d400a4017802a06f492740158d161c8c397815c8007004400a80130006002c00b86f70306006c142801fa0d648442d585c309a9006e00b80188007004400a8013002e000c00cc86d00161bdc02088330d7221c2001c01300ca000c0058013002e1bdc03982f500323bf400f84ab0e2e0a14020801b099a008478083551236132c48c4021895a3bf417a80730082159402e82d7005623d41e8401f8082018c2b282d700561c3a00dc54f05ea01cc0c18041067e45bc00d8063109a0b5c15a401b8a9e3bf417a818309561c5c0bb8681176a45b46a2806d0ac60e5200cc00b008246ca001c00b00e6060c141835d049a0174255833f001601cc14180410b8617740df807d0cf63bf400140178016123c28592ee8027060c009800a802b0044437800b1902019490891e71302498c94486e5023a3162009d0ff20060cfa008c08100222604412800a8023020449f800b00e607f405f8095014615d4058849f0dca078c0b283451066047406a8323130a04044b892c10272) (ReplayFast.packedGroup 4 0x2202006c205000605ac10780a4800f0204431895f000e07ac0088943001a1ed437a85ab036a123c8b9400d8022250c0038f1f12be256c977800d0c450046003800312560bb48e48331115100364ad895f0102178c8398c13133625540378070800f228c4af80030a9602144ad4005801a0024001804100220bcc107863f04f607540098007130621b44a6862f065649243c5876f000a0a7482a8257002a4252002c4b705d62f4c3228004802b001c001801105e6004c4c1894d24921e34393800910da003431f80b1041e02a400b902e800f001c41887f92171001e00880150a96228c020800305e6083c13d8013001202a4006863f03aa006482a80070351006625b82eb17a6191407b4007800618fc1078bc91fbe066c32f8645025e00d400340158dca000c00882f30026003431f80b1041e0024054895110e2443424f90b9063a1eb43fb8725002a005e04a80e300c2001a00ac00910e2071c0e781a502322f2462c863d1fbe035c2568dc08027000c028800c8023286c001400d8012000c00682ed028e0f22006d2270013000c02086cd040a172c45090d100821b340048081001a06cc7cc895c801f0d24005c825001e002c0308073044e0bb4008895b1e3e033c03390f90666228c0f48925024624da008c95b01e62492007c0810d22)) (q (ReplayFast.packedGroup 2 0x160568011000a004c4ad90ff06660cc449288a312be049409a87bb0b2606c44ac4013802224dc00988a310c60344492401380ce22a2008c00510120bb41b08010801b42e43f988050fea20b424f83250c5e263c2f58358800b003427b928902d600144048140801b05ac90a91e7028e0032008c9c3065e) (q (ReplayFast.packedGroup 1 0x25744af895b0006228c198893700ae0032001c00100160d844ad887f0a96257a000c0050002000a002d227000a000a000c00500d200042ea86f9000d) (ReplayFast.packedGroup 0 0x4001800f0009000e0008003000b0024034400380020204005887f06c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30837 : (runProg 6 (evenMask 217) (s30837,get4 s30837 0) p30837).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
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
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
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
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [27, 36] [30] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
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
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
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
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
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
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h26 h36 h76 h82 h86 h88 h90 h100 h102 h104 h110 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4273 u22 22) u36 36) u86 86) u100 100)
  have u81 := (R (R (R (R Z4274 u22 22) u36 36) u86 86) u100 100)
  have u33 := (R (R (R (R Z4275 u22 22) u36 36) u86 86) u100 100)
  have u97 := (R (R (R (R Z4276 u22 22) u36 36) u86 86) u100 100)
  have u12 := (R (R (R (R (R Z4942 u22 22) u36 36) u76 76) u86 86) u100 100)
  have u60 := (R (R (R (R (R Z5380 u22 22) u36 36) u86 86) u100 100) u124 124)
  have u28 := (R u60 (R u26 (R u12 Z1410 12) 26) 60)
  have good : Claims4 f s30837 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3767,(R (R Z7829 u104 104) u110 110),(R u1 Z3 1)⟩,⟨(R u79 Z794 79),Z5915,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2104 u33 33),(R Z6544 u104 104),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7109 u28 28),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4864 u36 36) u100 100),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1181,Z6079,Z1181,Z1181⟩,⟨Z2225,(R Z6650 u104 104),Z2225,Z2225⟩,⟨Z3175,(R Z7224 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5276 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1469,(R Z6203 u82 82),Z1469,Z1469⟩,⟨Z2478,(R Z6749 u82 82),Z2478,Z2478⟩,⟨Z3320,Z7391,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5412 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1787 u33 33) u36 36),Z6411,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6900,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3593,(R (R Z7672 u28 28) u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z966 u81 81),(R Z5982 u28 28),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z2134 u97 97),Z6572,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u113 Z2953 113),Z7127,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z275,(R (R Z5077 u22 22) u86 86),Z275,Z275⟩,⟨(R u26 Z1241 26),Z6107,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2269,(R Z6676 u110 110),Z2269,Z2269⟩,⟨Z3218,(R Z7243 u82 82),Z3218,Z3218⟩⟩,⟨⟨(R u26 (R u12 Z473 12) 26),(R (R Z5340 u22 22) u86 86),(R u26 (R u12 Z473 12) 26),(R u26 (R u12 Z473 12) 26)⟩,⟨Z1504,(R Z6227 u82 82),Z1504,Z1504⟩,⟨(R u113 Z2530 113),(R Z6772 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,(R Z7577 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z711,(R (R Z5761 u36 36) u100 100),Z711,Z711⟩,⟨(R Z1897 u33 33),(R Z6436 u110 110),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u113 Z2739 113),(R Z6979 u28 28),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3644,Z7695,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3879,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1006,(R Z6015 u110 110),Z1006,Z1006⟩,⟨Z2150,(R Z6602 u104 104),Z2150,Z2150⟩,⟨(R Z3016 u90 90),(R Z7159 u110 110),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z5156 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1305 26),(R Z6142 u104 104),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R Z2344 u110 110),(R Z6700 u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3250 127),(R (R Z7273 u82 82) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5362 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1552 u86 86) u90 90),Z6272,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2569 113),(R Z6832 u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3462,Z7622,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5782 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z6467 u28 28) u104 104),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u102 Z2791 102),Z7030,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3690,(R Z7752 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4788 u22 22) u86 86),Z141,Z141⟩,⟨(R (R Z1071 u81 81) u86 86),Z6043,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2178,Z6628,Z2178,Z2178⟩,⟨(R u60 (R Z3095 u28 28) 60),(R Z7183 u82 82),(R u60 (R Z3095 u28 28) 60),(R u60 (R Z3095 u28 28) 60)⟩⟩,⟨⟨(R u24 Z372 24),(R (R (R (R Z5198 u22 22) u36 36) u86 86) u100 100),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1381,Z6166,Z1381,Z1381⟩,⟨(R Z2373 u38 38),(R Z6727 u110 110),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3268 63),(R Z7292 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R u12 Z591 12) u28 28),(R (R Z5391 u22 22) u86 86),(R (R u12 Z591 12) u28 28),(R (R u12 Z591 12) u28 28)⟩,⟨(R Z1657 u88 88),Z6315,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2622 113),(R Z6868 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3542,(R Z7654 u28 28),Z3542,Z3542⟩⟩,⟨⟨Z758,Z5838,Z758,Z758⟩,⟨(R Z2028 u104 104),Z6504,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2855,Z7063,Z2855,Z2855⟩,⟨Z3737,(R Z7787 u110 110),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3774,(R Z7833 u110 110),(R u1 Z9 1)⟩,⟨(R Z939 u17 17),Z5943,(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R Z2109 u33 33),Z6552,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u49 Z2917 49),(R Z7113 u28 28),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4880,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1190 24),Z6084,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2238,Z6656,Z2238,Z2238⟩,⟨Z3194,(R (R Z7228 u28 28) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z440 65),Z5307,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1480,(R Z6210 u82 82),Z1480,Z1480⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z6754 u82 82),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3325,(R Z7446 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z689,Z5485,Z689,Z689⟩,⟨Z1808,Z6416,Z1808,Z1808⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z6920 u28 28),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3615,(R Z7677 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z971 24),Z5992,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2138,Z6580,Z2138,Z2138⟩,⟨Z2961,Z7135,Z2961,Z2961⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z5082 u22 22) u86 86),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1280,Z6119,Z1280,Z1280⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z6683,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨(R Z3226 u110 110),(R Z7247 u82 82),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z503,(R (R Z5345 u22 22) u86 86),Z503,Z503⟩,⟨(R u26 Z1512 26),(R Z6232 u82 82),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2541,Z6777,Z2541,Z2541⟩,⟨Z3405,(R Z7584 u110 110),Z3405,Z3405⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z5765 u36 36) u100 100),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u102 Z1905 102),Z6444,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2750,Z6987,Z2750,Z2750⟩,⟨Z3651,(R Z7717 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z6020,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2154,Z6608,Z2154,Z2154⟩,⟨(R u63 (R u60 Z3025 60) 63),Z7165,(R u63 (R u60 Z3025 60) 63),(R u63 (R u60 Z3025 60) 63)⟩⟩,⟨⟨(R u79 Z343 79),Z5174,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R u26 Z1309 26) u28 28),Z6147,(R (R u26 Z1309 26) u28 28),(R (R u26 Z1309 26) u28 28)⟩,⟨Z2351,Z6707,Z2351,Z2351⟩,⟨(R u127 Z3254 127),(R (R Z7277 u82 82) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5367 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6284,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2575 113),(R Z6841 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3488,(R Z7629 u110 110),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z745 79),Z5817,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1980,(R Z6476 u28 28),Z1980,Z1980⟩,⟨Z2806,(R Z7040 u82 82),Z2806,Z2806⟩,⟨Z3696,Z7757,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z173,(R (R Z4793 u22 22) u86 86),Z173,Z173⟩,⟨Z1129,(R Z6054 u28 28),Z1129,Z1129⟩,⟨(R Z2185 u110 110),(R Z6634 u104 104),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u63 Z3127 63),(R Z7187 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z5203 u22 22) u86 86),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1392,(R Z6176 u82 82),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6731 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3272 63),(R Z7338 u28 28),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z5396 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R Z6323 u104 104),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2633 113),Z6877,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3551,(R Z7659 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R u15 Z762 15),Z5847,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2040,Z6516,Z2040,Z2040⟩,⟨Z2871,Z7072,Z2871,Z2871⟩,⟨Z3746,(R (R Z7799 u104 104) u110 110),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,(R Z7844 u110 110),(R u65 Z20 65)⟩,⟨Z949,Z5960,Z949,Z949⟩,⟨Z2115,Z6559,Z2115,Z2115⟩,⟨(R u49 Z2929 49),(R Z7117 u28 28),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4894,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1200 24),Z6091,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u60 Z2245 60),Z6663,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3199,(R (R Z7232 u28 28) u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R (R Z5317 u22 22) u36 36) u86 86) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1492,(R Z6215 u82 82),Z1492,Z1492⟩,⟨(R u49 Z2511 49),(R Z6759 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3351,Z7452,Z3351,Z3351⟩⟩,⟨⟨Z693,(R (R Z5709 u36 36) u100 100),Z693,Z693⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z6423 u104 104),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u49 Z2707 49),Z6969,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3620,(R Z7681 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z977 24),Z5999,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2142,Z6590,Z2142,Z2142⟩,⟨(R u60 (R u26 Z2981 26) 60),(R Z7148 u110 110),(R u60 (R u26 Z2981 26) 60),(R u60 (R u26 Z2981 26) 60)⟩⟩,⟨⟨Z300,(R (R Z5087 u22 22) u86 86),Z300,Z300⟩,⟨(R (R Z1286 u81 81) u90 90),Z6128,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2300,Z6688,Z2300,Z2300⟩,⟨(R u63 Z3233 63),(R (R Z7253 u82 82) u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z5349 u22 22) u86 86),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1529,(R Z6248 u28 28),Z1529,Z1529⟩,⟨(R u49 Z2545 49),Z6813,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3437,Z7596,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5770 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1956 102),(R Z6450 u28 28),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7016 u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3666,Z7732,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4763,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1023,Z6027,Z1023,Z1023⟩,⟨Z2164,(R Z6615 u110 110),Z2164,Z2164⟩,⟨(R u127 Z3061 127),(R Z7169 u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u24 Z356 24),Z5184,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1341,Z6152,Z1341,Z1341⟩,⟨Z2358,Z6713,Z2358,Z2358⟩,⟨(R u127 Z3259 127),(R Z7284 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u12 Z576 12),(R (R Z5372 u22 22) u86 86),(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6298,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2596 49),Z6846,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3496,(R Z7638 u28 28),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z749 79),Z5823,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2001,(R Z6488 u28 28),Z2001,Z2001⟩,⟨(R u127 Z2837 127),(R (R Z7046 u82 82) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3703,Z7761,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4798 u22 22) u86 86),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1167,Z6066,Z1167,Z1167⟩,⟨Z2191,(R (R Z6639 u104 104) u110 110),Z2191,Z2191⟩,⟨(R u127 Z3152 127),(R (R Z7198 u82 82) u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z5212 u36 36) u100 100),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z6190 u82 82),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6740,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3293 127),Z7350,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5400 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u102 Z1756 102),(R Z6336 u110 110),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2645,(R Z6884 u82 82),Z2645,Z2645⟩,⟨Z3572,(R (R Z7663 u28 28) u110 110),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z766 15),Z5856,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6532,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u24 Z2875 24),Z7096,(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3758,Z7810,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3813,(R Z7850 u110 110),(R u65 Z28 65)⟩,⟨Z960,Z5968,Z960,Z960⟩,⟨Z2125,Z6567,Z2125,Z2125⟩,⟨(R u113 Z2943 113),Z7122,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z5070,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u24 (R Z1205 u22 22) 24),Z6100,(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨(R u60 Z2254 60),Z6670,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3210,(R (R Z7236 u28 28) u82 82),Z3210,Z3210⟩⟩,⟨⟨Z459,(R (R Z5322 u22 22) u86 86),Z459,Z459⟩,⟨Z1497,(R (R Z6220 u82 82) u110 110),Z1497,Z1497⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z6763 u82 82),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨Z3359,Z7482,Z3359,Z3359⟩⟩,⟨⟨Z703,Z5726,Z703,Z703⟩,⟨(R (R Z1892 u33 33) u38 38),Z6430,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u113 Z2731 113),(R (R Z6975 u28 28) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3637,(R Z7685 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z986,Z6007,Z986,Z986⟩,⟨Z2146,Z6595,Z2146,Z2146⟩,⟨(R Z3012 u124 124),(R (R Z7154 u104 104) u110 110),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z5151 u36 36) u100 100),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u26 Z1295 26),Z6135,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2338,(R Z6695 u110 110),Z2338,Z2338⟩,⟨(R u63 Z3242 63),(R (R Z7261 u82 82) u110 110),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z5356 u22 22) u86 86),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R Z1547 u86 86) u90 90),Z6260,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2549 49),(R (R Z6822 u28 28) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3454,(R Z7613 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5776 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R Z6460 u28 28),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨Z2781,(R Z7020 u104 104),Z2781,Z2781⟩,⟨Z3684,Z7747,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4774 u36 36) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z6034 u82 82),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2171,Z6620,Z2171,Z2171⟩,⟨(R u60 Z3085 60),(R (R Z7176 u28 28) u82 82),(R u60 Z3085 60),(R u60 Z3085 60)⟩⟩,⟨⟨Z366,(R (R Z5193 u22 22) u86 86),Z366,Z366⟩,⟨Z1370,Z6160,Z1370,Z1370⟩,⟨Z2367,Z6720,Z2367,Z2367⟩,⟨(R u127 Z3263 127),(R (R Z7288 u82 82) u110 110),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R u12 Z586 12) u28 28),(R (R (R (R Z5377 u22 22) u36 36) u86 86) u100 100),(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,⟨Z1645,Z6308,Z1645,Z1645⟩,⟨(R u49 Z2607 49),(R Z6864 u104 104),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3517,(R Z7649 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z753 79),Z5828,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2022,Z6494,Z2022,Z2022⟩,⟨(R u127 Z2847 127),(R Z7051 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3716,Z7768,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4860 u36 36) u100 100),Z194,Z194⟩,⟨(R Z1176 u88 88),Z6071,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2214,(R Z6644 u104 104),Z2214,Z2214⟩,⟨(R u127 Z3163 127),(R Z7217 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5271 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z6196 u82 82),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨Z2465,(R Z6744 u110 110),Z2465,Z2465⟩,⟨(R u127 Z3300 127),Z7361,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5405 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1782,Z6348,Z1782,Z1782⟩,⟨(R u60 Z2665 60),(R Z6894 u104 104),(R u60 Z2665 60),(R u60 Z2665 60)⟩,⟨Z3578,(R (R Z7668 u28 28) u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z787 79),Z5865,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2084,Z6539,Z2084,Z2084⟩,⟨Z2896,Z7104,Z2896,Z2896⟩,⟨Z3762,(R (R Z7823 u104 104) u110 110),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3769,(R Z7830 u104 104),(R u1 Z4 1)⟩,⟨(R (R Z887 u17 17) u22 22),Z5918,(R (R Z887 u17 17) u22 22),(R (R Z887 u17 17) u22 22)⟩,⟨(R Z2105 u33 33),Z6547,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7110 u28 28),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4865 u36 36) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1187 24),Z6080,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2230,(R Z6651 u104 104),Z2230,Z2230⟩,⟨Z3177,(R Z7225 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z429,Z5295,Z429,Z429⟩,⟨Z1470,(R Z6204 u82 82),Z1470,Z1470⟩,⟨Z2479,(R Z6751 u82 82),Z2479,Z2479⟩,⟨Z3321,Z7413,Z3321,Z3321⟩⟩,⟨⟨Z671,(R (R Z5414 u22 22) u86 86),Z671,Z671⟩,⟨(R (R Z1788 u33 33) u36 36),Z6412,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R Z2695 u124 124),(R (R Z6905 u28 28) u82 82),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3596,(R Z7673 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3829,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z967 u81 81),(R Z5983 u28 28),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z2135 u97 97),(R Z6574 u104 104),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u113 Z2955 113),Z7131,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u102 Z277 102),(R (R (R (R Z5078 u22 22) u36 36) u86 86) u100 100),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1273,Z6108,Z1273,Z1273⟩,⟨(R (R Z2289 u100 100) u124 124),Z6679,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3221,(R (R Z7244 u82 82) u110 110),Z3221,Z3221⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),(R (R Z5341 u22 22) u86 86),(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨(R u26 Z1506 26),(R Z6228 u82 82),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2531 113),Z6774,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3394,Z7578,Z3394,Z3394⟩⟩,⟨⟨Z714,(R (R Z5762 u36 36) u100 100),Z714,Z714⟩,⟨(R u102 Z1899 102),Z6438,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2743 113),(R Z6980 u28 28),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3645,Z7696,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1016,(R Z6016 u110 110),Z1016,Z1016⟩,⟨Z2151,(R Z6603 u104 104),Z2151,Z2151⟩,⟨(R (R Z3017 u90 90) u124 124),Z7162,(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z335 79),Z5167,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1306 26),(R Z6143 u104 104),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R Z2345 u110 110),Z6702,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3251 127),(R (R (R Z7274 u82 82) u104 104) u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R (R Z5363 u22 22) u36 36) u86 86) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6275,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2570 113),Z6834,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3463,Z7626,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5783 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R Z6468 u28 28) u104 104),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u102 Z2793 102),(R Z7032 u110 110),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3691,(R Z7753 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R (R (R Z4789 u22 22) u36 36) u86 86) u100 100),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R (R Z1072 u81 81) u86 86),Z6044,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2182,(R Z6630 u104 104),Z2182,Z2182⟩,⟨(R u60 (R Z3096 u28 28) 60),(R (R Z7184 u82 82) u110 110),(R u60 (R Z3096 u28 28) 60),(R u60 (R Z3096 u28 28) 60)⟩⟩,⟨⟨Z375,(R (R Z5200 u22 22) u86 86),Z375,Z375⟩,⟨Z1382,Z6167,Z1382,Z1382⟩,⟨(R Z2374 u38 38),Z6728,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 (R u60 Z3269 60) 63),Z7331,(R u63 (R u60 Z3269 60) 63),(R u63 (R u60 Z3269 60) 63)⟩⟩,⟨⟨Z618,(R (R Z5392 u22 22) u86 86),Z618,Z618⟩,⟨Z1712,Z6316,Z1712,Z1712⟩,⟨(R u113 Z2623 113),(R Z6874 u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3545,(R Z7655 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z5839,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z2029,(R Z6507 u104 104),Z2029,Z2029⟩,⟨Z2859,(R Z7064 u110 110),Z2859,Z2859⟩,⟨Z3742,Z7789,Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3793,Z7836,(R u1 Z12 1)⟩,⟨(R Z940 u17 17),Z5955,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2110,(R Z6555 u110 110),Z2110,Z2110⟩,⟨(R u49 Z2920 49),(R (R Z7114 u28 28) u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4884,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1191 24),(R Z6087 u110 110),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2240,(R Z6658 u110 110),Z2240,Z2240⟩,⟨Z3195,(R (R Z7229 u28 28) u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5314 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1481,(R Z6211 u82 82),Z1481,Z1481⟩,⟨(R Z2505 u104 104),(R Z6756 u82 82),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3326,Z7448,Z3326,Z3326⟩⟩,⟨⟨Z690,Z5495,Z690,Z690⟩,⟨Z1809,Z6418,Z1809,Z1809⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z6925 u104 104),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3616,(R (R Z7678 u28 28) u110 110),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z973,Z5994,Z973,Z973⟩,⟨Z2139,Z6584,Z2139,Z2139⟩,⟨Z2965,Z7136,Z2965,Z2965⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z5083 u22 22) u86 86),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6120,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z6684,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨(R Z3227 u110 110),(R (R Z7250 u82 82) u104 104),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5346 u22 22) u86 86),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1513 26),Z6236,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2542 49),Z6790,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3432,Z7587,Z3432,Z3432⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z5767 u36 36) u100 100),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u102 Z1906 102),Z6446,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2753,(R Z6994 u104 104),Z2753,Z2753⟩,⟨Z3661,(R Z7723 u110 110),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z113,Z3886,Z113,Z113⟩,⟨(R Z1020 u82 82),Z6022,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2155,Z6610,Z2155,Z2155⟩,⟨(R u63 Z3037 63),Z7166,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z344 79),Z5177,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R u26 Z1310 26) u28 28),Z6148,(R (R u26 Z1310 26) u28 28),(R (R u26 Z1310 26) u28 28)⟩,⟨Z2352,Z6708,Z2352,Z2352⟩,⟨(R u127 Z3255 127),(R (R Z7279 u82 82) u110 110),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5368 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6288,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2593 u82 82),Z6842,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3489,Z7631,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z746 79),Z5818,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1983,(R (R Z6480 u28 28) u110 110),Z1983,Z1983⟩,⟨(R u63 Z2814 63),(R (R Z7041 u28 28) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3697,Z7758,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z179,(R (R Z4794 u22 22) u86 86),Z179,Z179⟩,⟨(R u24 Z1130 24),Z6060,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2187 u110 110),(R Z6635 u104 104),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u63 Z3128 63),(R (R Z7190 u28 28) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z5204 u22 22) u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1393,(R Z6184 u82 82),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6735,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3273 63),(R (R Z7339 u28 28) u110 110),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z5397 u22 22) u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z1736 u33 33) u36 36),Z6328,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R u113 Z2634 113),(R Z6880 u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3563,(R (R Z7660 u28 28) u104 104),Z3563,Z3563⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z5849,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z2050,(R Z6520 u110 110),Z2050,Z2050⟩,⟨(R u24 Z2872 24),Z7077,(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3747,(R Z7800 u104 104),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,(R Z7845 u110 110),(R u65 Z21 65)⟩,⟨Z950,(R Z5962 u82 82),Z950,Z950⟩,⟨Z2116,Z6560,Z2116,Z2116⟩,⟨(R u49 Z2932 49),Z7118,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z244,Z4897,Z244,Z244⟩,⟨(R u24 Z1201 24),Z6092,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u60 Z2248 60),Z6664,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3200,(R (R Z7233 u28 28) u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5319 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1494,(R Z6216 u82 82),Z1494,Z1494⟩,⟨(R u49 Z2514 49),(R (R Z6760 u82 82) u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3352,(R (R Z7470 u104 104) u110 110),Z3352,Z3352⟩⟩,⟨⟨Z694,(R (R Z5710 u36 36) u100 100),Z694,Z694⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z6424 u104 104),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u49 Z2717 49),Z6970,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3632,(R (R Z7682 u28 28) u110 110),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z980,Z6000,Z980,Z980⟩,⟨Z2143,Z6591,Z2143,Z2143⟩,⟨(R u26 Z2984 26),Z7151,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u15 Z308 15),Z5098,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1287 u81 81),Z6130,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2301,(R Z6690 u110 110),Z2301,Z2301⟩,⟨(R u63 Z3235 63),(R Z7255 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5351 u22 22) u86 86),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1530,Z6252,Z1530,Z1530⟩,⟨(R u49 Z2546 49),(R Z6814 u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3445,(R Z7601 u110 110),Z3445,Z3445⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z5771 u36 36) u100 100),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u102 Z1957 102),(R Z6454 u28 28),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7017 u104 104),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3668,(R Z7734 u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4764,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1044 u17 17) u22 22),Z6028,(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2165,(R Z6616 u110 110),Z2165,Z2165⟩,⟨(R u127 Z3062 127),Z7170,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u24 Z359 24),Z5186,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1364 u28 28),(R Z6155 u110 110),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2360,(R Z6714 u82 82),Z2360,Z2360⟩,⟨(R u127 Z3260 127),(R Z7285 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u12 Z578 12),(R (R (R (R Z5374 u22 22) u36 36) u86 86) u100 100),(R u12 Z578 12),(R u12 Z578 12)⟩,⟨Z1606,Z6300,Z1606,Z1606⟩,⟨(R u49 Z2597 49),Z6847,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,(R Z7642 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z750 79),Z5824,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2002,(R Z6490 u28 28),Z2002,Z2002⟩,⟨(R u127 Z2840 127),(R Z7048 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3704,Z7762,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4849 u36 36) u100 100),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1168,Z6067,Z1168,Z1168⟩,⟨Z2203,(R (R Z6640 u104 104) u110 110),Z2203,Z2203⟩,⟨(R u127 Z3153 127),(R Z7200 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z5258 u36 36) u100 100),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z6192 u82 82),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6741 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3294 127),(R Z7355 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5402 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u102 Z1757 102),Z6338,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2647,Z6888,Z2647,Z2647⟩,⟨Z3574,(R Z7665 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u15 Z767 15),Z5857,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2054 u38 38),Z6534,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u24 Z2878 24),Z7097,(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3759,Z7811,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3814,(R Z7851 u110 110),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z961,Z5970,Z961,Z961⟩,⟨(R Z2130 u97 97),Z6568,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u113 Z2946 113),Z7123,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z5073 u22 22) u86 86),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u24 (R Z1208 u22 22) 24),(R Z6102 u82 82),(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨(R u12 Z2255 12),Z6671,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3212,(R (R Z7237 u28 28) u82 82),Z3212,Z3212⟩⟩,⟨⟨(R u26 (R u12 Z462 12) 26),(R (R Z5323 u22 22) u86 86),(R u26 (R u12 Z462 12) 26),(R u26 (R u12 Z462 12) 26)⟩,⟨Z1499,(R Z6222 u82 82),Z1499,Z1499⟩,⟨(R u113 Z2525 113),Z6766,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3372,(R Z7567 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z705,Z5729,Z705,Z705⟩,⟨(R (R Z1893 u33 33) u38 38),Z6432,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u113 Z2732 113),(R Z6976 u28 28),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3639,(R Z7687 u28 28),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z989 24),Z6008,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2147,Z6596,Z2147,Z2147⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z7155 u104 104),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z5152 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1296 26),Z6136,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2340,(R Z6696 u110 110),Z2340,Z2340⟩,⟨(R u63 Z3247 63),(R Z7264 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z5358 u22 22) u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1548 u86 86) u90 90),Z6264,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2550 49),(R Z6824 u28 28),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3456,(R (R Z7614 u104 104) u110 110),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5778 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R Z6461 u28 28),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u102 Z2782 102),(R Z7021 u104 104),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3686,(R Z7749 u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4784 u22 22) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1063,(R Z6036 u82 82),Z1063,Z1063⟩,⟨Z2172,Z6623,Z2172,Z2172⟩,⟨(R u60 Z3092 60),(R Z7177 u82 82),(R u60 Z3092 60),(R u60 Z3092 60)⟩⟩,⟨⟨Z368,(R (R Z5195 u22 22) u86 86),Z368,Z368⟩,⟨Z1371,Z6162,Z1371,Z1371⟩,⟨(R Z2369 u38 38),Z6721,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3264,(R (R Z7289 u82 82) u110 110),Z3264,Z3264⟩⟩,⟨⟨(R (R u12 Z588 12) u28 28),(R (R (R (R Z5378 u22 22) u36 36) u86 86) u100 100),(R (R u12 Z588 12) u28 28),(R (R u12 Z588 12) u28 28)⟩,⟨(R Z1653 u88 88),Z6310,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2609 49),(R (R Z6865 u104 104) u110 110),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3519,(R Z7650 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z754 79),Z5829,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2024 u104 104),Z6496,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2849 127),(R Z7052 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3719,Z7771,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4861 u36 36) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1177 u88 88),(R Z6074 u104 104),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2217,(R Z6646 u104 104),Z2217,Z2217⟩,⟨(R u127 Z3164 127),(R (R Z7220 u82 82) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5272 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1447,(R Z6199 u82 82),Z1447,Z1447⟩,⟨Z2468,Z6746,Z2468,Z2468⟩,⟨(R Z3316 u124 124),(R (R Z7379 u104 104) u110 110),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5408 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1783,(R Z6402 u28 28),Z1783,Z1783⟩,⟨(R Z2670 u36 36),Z6896,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3579,(R (R (R Z7669 u28 28) u104 104) u110 110),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z788 79),Z5890,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2095,Z6540,Z2095,Z2095⟩,⟨(R Z2906 u104 104),Z7106,(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨Z3763,(R Z7824 u104 104),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3771,(R Z7831 u104 104),(R u1 Z5 1)⟩,⟨Z917,Z5934,Z917,Z917⟩,⟨(R Z2107 u33 33),Z6548,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7111 u28 28) u104 104),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4867 u36 36) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1188 24),Z6082,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2236,(R Z6652 u104 104),Z2236,Z2236⟩,⟨Z3190,(R Z7226 u82 82),Z3190,Z3190⟩⟩,⟨⟨(R u65 Z434 65),Z5303,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1478,(R (R Z6207 u82 82) u104 104),Z1478,Z1478⟩,⟨(R (R Z2501 u104 104) u110 110),(R (R Z6752 u28 28) u82 82),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3322,(R (R Z7427 u28 28) u104 104),Z3322,Z3322⟩⟩,⟨⟨Z678,(R (R Z5416 u22 22) u86 86),Z678,Z678⟩,⟨(R (R Z1789 u33 33) u36 36),Z6414,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R Z2696 u100 100),(R (R Z6910 u82 82) u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3613,(R (R Z7674 u28 28) u110 110),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z969 u81 81),Z5990,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2136,(R Z6575 u104 104),Z2136,Z2136⟩,⟨(R u113 Z2956 113),Z7132,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z5080 u22 22) u86 86),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1274,Z6112,Z1274,Z1274⟩,⟨(R (R Z2290 u76 76) u100 100),Z6680,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R Z3224 u110 110),(R Z7245 u82 82),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u26 Z478 26),(R (R (R (R Z5342 u22 22) u36 36) u86 86) u100 100),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1507 26),(R Z6230 u82 82),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2534 113),(R Z6775 u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3395,(R Z7581 u104 104),Z3395,Z3395⟩⟩,⟨⟨Z718,(R (R Z5763 u36 36) u100 100),Z718,Z718⟩,⟨(R u102 Z1900 102),Z6440,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2744 113),(R Z6981 u28 28),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3647,(R Z7713 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z6018,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2152,(R Z6604 u104 104),Z2152,Z2152⟩,⟨Z3018,(R Z7163 u110 110),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z340 79),Z5168,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1307 26),(R Z6144 u104 104),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2347,Z6703,Z2347,Z2347⟩,⟨(R u127 Z3252 127),(R (R Z7275 u82 82) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5365 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6276,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2572 113),(R Z6835 u110 110),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3465,(R Z7627 u110 110),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5785 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1977,(R Z6472 u28 28),Z1977,Z1977⟩,⟨(R u102 Z2796 102),Z7034,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3692,Z7754,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4791 u22 22) u86 86),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R Z1074 u81 81) u86 86),Z6050,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z2183 u110 110),(R Z6631 u104 104),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u60 (R Z3097 u28 28) 60),(R Z7185 u82 82),(R u60 (R Z3097 u28 28) 60),(R u60 (R Z3097 u28 28) 60)⟩⟩,⟨⟨Z380,(R (R Z5201 u22 22) u86 86),Z380,Z380⟩,⟨Z1388,Z6168,Z1388,Z1388⟩,⟨Z2401,Z6729,Z2401,Z2401⟩,⟨(R u63 (R u60 Z3270 60) 63),(R Z7335 u28 28),(R u63 (R u60 Z3270 60) 63),(R u63 (R u60 Z3270 60) 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5393 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),Z6320,(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2624 113),Z6875,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3547,(R (R Z7656 u28 28) u110 110),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z760 15),Z5843,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2038,Z6512,Z2038,Z2038⟩,⟨Z2860,Z7067,Z2860,Z2860⟩,⟨Z3743,(R Z7793 u110 110),Z3743,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3794,(R Z7839 u110 110),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z941 u17 17),Z5958,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2112,(R Z6556 u110 110),Z2112,Z2112⟩,⟨(R u49 Z2921 49),(R Z7115 u28 28),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4888,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1192 24),(R Z6088 u110 110),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2241,(R Z6659 u110 110),Z2241,Z2241⟩,⟨Z3196,(R (R Z7230 u28 28) u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5315 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1482,(R Z6212 u82 82),Z1482,Z1482⟩,⟨(R u49 Z2509 49),(R (R Z6757 u82 82) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3327,(R Z7449 u110 110),Z3327,Z3327⟩⟩,⟨⟨Z691,(R (R Z5613 u36 36) u100 100),Z691,Z691⟩,⟨(R (R Z1812 u97 97) u100 100),Z6420,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2700,Z6941,Z2700,Z2700⟩,⟨Z3618,(R Z7679 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z974,Z5996,Z974,Z974⟩,⟨Z2140,(R Z6587 u110 110),Z2140,Z2140⟩,⟨(R u60 Z2977 60),Z7144,(R u60 Z2977 60),(R u60 Z2977 60)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z5084 u22 22) u86 86),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z6122 u28 28),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),Z6686,(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨(R Z3228 u110 110),(R Z7251 u82 82),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5347 u22 22) u86 86),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1516,Z6244,Z1516,Z1516⟩,⟨(R u49 Z2543 49),Z6791,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3433,(R Z7593 u110 110),Z3433,Z3433⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z5768 u36 36) u100 100),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1911,Z6447,Z1911,Z1911⟩,⟨(R Z2774 u38 38),Z6999,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3663,Z7726,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4752 u22 22) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1021 u88 88),Z6023,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2156,Z6611,Z2156,Z2156⟩,⟨(R u127 Z3056 127),(R Z7167 u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z346 79),Z5178,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R u26 Z1311 26) u28 28),Z6150,(R (R u26 Z1311 26) u28 28),(R (R u26 Z1311 26) u28 28)⟩,⟨Z2354,Z6711,Z2354,Z2354⟩,⟨(R u127 Z3256 127),(R Z7282 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5369 u22 22) u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6291,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2594,Z6843,Z2594,Z2594⟩,⟨Z3491,Z7632,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z747 79),Z5819,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1984,(R Z6482 u28 28),Z1984,Z1984⟩,⟨(R u63 Z2826 63),(R Z7042 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3699,(R Z7759 u110 110),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4795 u22 22) u86 86),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 Z1136 24),Z6063,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R Z2188 u110 110),(R Z6636 u104 104),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u63 Z3140 63),(R Z7192 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5205 u22 22) u86 86),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1425,(R (R Z6186 u28 28) u82 82),Z1425,Z1425⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6737,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3274 63),(R Z7340 u28 28),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5398 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1737 u33 33) u38 38),Z6330,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u113 Z2635 113),Z6882,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3564,(R Z7661 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z5853,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6524,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2873,Z7081,Z2873,Z2873⟩,⟨Z3749,(R Z7802 u104 104),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3810,Z7846,(R u65 Z24 65)⟩,⟨Z951,(R Z5963 u82 82),Z951,Z951⟩,⟨Z2121,Z6563,Z2121,Z2121⟩,⟨Z2935,Z7120,Z2935,Z2935⟩⟩,⟨⟨Z247,Z4900,Z247,Z247⟩,⟨(R u24 Z1202 24),Z6095,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u12 Z2249 12),Z6667,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3201,(R (R (R Z7234 u28 28) u82 82) u110 110),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5320 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1495,(R (R Z6218 u82 82) u110 110),Z1495,Z1495⟩,⟨(R u49 Z2515 49),(R Z6761 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3353,(R Z7471 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z695,(R (R Z5712 u36 36) u100 100),Z695,Z695⟩,⟨(R Z1817 u97 97),Z6426,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u49 Z2719 49),(R Z6973 u28 28),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3633,(R (R Z7683 u28 28) u110 110),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z982 24),(R Z6002 u104 104),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2144,Z6592,Z2144,Z2144⟩,⟨Z2997,(R Z7152 u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z309 15),Z5144,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1293 26),Z6131,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2302,(R Z6691 u110 110),Z2302,Z2302⟩,⟨(R u63 Z3237 63),(R Z7256 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z5352 u22 22) u86 86),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1536,Z6255,Z1536,Z1536⟩,⟨(R u49 Z2547 49),Z6815,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3451,Z7604,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5774 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1960 102),(R Z6456 u28 28),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7018 u104 104) u110 110),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3670,Z7736,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4767,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1045 u17 17) u22 22),Z6031,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2166,Z6618,Z2166,Z2166⟩,⟨(R u127 Z3063 127),Z7171,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z360,Z5187,Z360,Z360⟩,⟨(R Z1366 u28 28),(R Z6156 u110 110),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2361,Z6718,Z2361,Z2361⟩,⟨(R u127 Z3261 127),(R Z7286 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u12 Z580 12),(R (R (R (R Z5375 u22 22) u36 36) u86 86) u100 100),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R Z1629 u28 28),(R Z6302 u28 28),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u49 Z2598 49),Z6858,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3500,(R (R Z7645 u28 28) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z751 79),Z5825,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2015,(R Z6491 u28 28),Z2015,Z2015⟩,⟨(R u127 Z2841 127),(R (R Z7049 u82 82) u110 110),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3706,(R Z7765 u110 110),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4852,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1171,Z6068,Z1171,Z1171⟩,⟨Z2211,(R Z6642 u104 104),Z2211,Z2211⟩,⟨(R u127 Z3154 127),(R (R Z7215 u28 28) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z406,Z5265,Z406,Z406⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z6194 u82 82),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6742,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3298 127),Z7357,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5403 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1762 u97 97) u100 100),Z6340,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u60 Z2652 60),(R Z6889 u28 28),(R u60 Z2652 60),(R u60 Z2652 60)⟩,⟨Z3575,(R Z7666 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z768 15),Z5859,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6535,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2880,(R Z7100 u104 104),Z2880,Z2880⟩,⟨Z3760,(R Z7814 u110 110),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3816,Z7852,Z35⟩,⟨(R Z964 u81 81),Z5978,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R Z2131 u97 97),Z6570,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u113 Z2947 113),(R Z7124 u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5075 u22 22) u86 86),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1235,(R Z6103 u82 82),Z1235,Z1235⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6672,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3214,(R Z7238 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u26 (R u12 Z471 12) 26),(R (R Z5324 u22 22) u86 86),(R u26 (R u12 Z471 12) 26),(R u26 (R u12 Z471 12) 26)⟩,⟨Z1500,(R Z6223 u82 82),Z1500,Z1500⟩,⟨(R u113 Z2526 113),(R Z6767 u28 28),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3375,(R (R Z7571 u28 28) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z708,Z5738,Z708,Z708⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z6434 u110 110),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u113 Z2733 113),(R Z6977 u28 28),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3641,(R Z7690 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1004,Z6011,Z1004,Z1004⟩,⟨Z2148,Z6599,Z2148,Z2148⟩,⟨(R (R Z3014 u90 90) u124 124),(R Z7156 u104 104),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z5153 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1297 26),Z6139,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R Z2342 u110 110),(R Z6698 u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3248 127),(R Z7267 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z5359 u22 22) u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1550 u86 86),(R Z6267 u104 104),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2551 49),(R Z6826 u28 28),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3458,(R Z7615 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5779 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6464 u28 28),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u102 Z2787 102),(R Z7027 u110 110),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3688,(R (R Z7750 u104 104) u110 110),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4786 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1064,Z6040,Z1064,Z1064⟩,⟨Z2176,Z6624,Z2176,Z2176⟩,⟨(R u60 (R Z3093 u28 28) 60),(R Z7178 u82 82),(R u60 (R Z3093 u28 28) 60),(R u60 (R Z3093 u28 28) 60)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z5196 u22 22) u86 86),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1375,Z6163,Z1375,Z1375⟩,⟨(R Z2370 u38 38),(R Z6724 u104 104),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 (R u60 Z3265 60) 63),(R Z7290 u82 82),(R u63 (R u60 Z3265 60) 63),(R u63 (R u60 Z3265 60) 63)⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),(R (R (R (R Z5379 u22 22) u36 36) u86 86) u100 100),(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨(R Z1654 u88 88),Z6312,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2610 49),(R Z6866 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3524,(R Z7652 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z755 79),Z5831,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2025 u104 104),Z6499,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2850 127),(R Z7056 u28 28),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3722,(R Z7779 u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4862 u36 36) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1179 u88 88),(R Z6075 u104 104),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2218,(R Z6647 u104 104),Z2218,Z2218⟩,⟨(R u127 Z3165 127),(R Z7222 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z5273 u36 36) u100 100),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1452,(R Z6200 u82 82),Z1452,Z1452⟩,⟨Z2475,Z6747,Z2475,Z2475⟩,⟨Z3317,(R Z7380 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5409 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1785,Z6406,Z1785,Z1785⟩,⟨Z2680,Z6898,Z2680,Z2680⟩,⟨Z3589,(R (R Z7670 u28 28) u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z792 79),Z5902,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2096,(R Z6542 u104 104),Z2096,Z2096⟩,⟨(R Z2907 u88 88),(R Z7107 u28 28),(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3764,(R Z7825 u104 104),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3773,(R Z7832 u104 104),(R u1 Z8 1)⟩,⟨Z922,Z5942,Z922,Z922⟩,⟨(R Z2108 u33 33),Z6551,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2912,(R Z7112 u28 28),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z225 65),Z4877,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1189 24),Z6083,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2237,Z6655,Z2237,Z2237⟩,⟨Z3191,(R (R Z7227 u28 28) u82 82),Z3191,Z3191⟩⟩,⟨⟨(R u65 Z437 65),Z5304,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1479,(R (R Z6208 u82 82) u104 104),Z1479,Z1479⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z6753 u82 82),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3324,(R Z7429 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z688,(R (R Z5469 u36 36) u100 100),Z688,Z688⟩,⟨(R Z1791 u33 33),Z6415,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z6912 u82 82),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3614,(R Z7676 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3841,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z970,Z5991,Z970,Z970⟩,⟨Z2137,(R Z6576 u104 104),Z2137,Z2137⟩,⟨(R u113 Z2958 113),(R Z7133 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z284,(R (R Z5081 u22 22) u86 86),Z284,Z284⟩,⟨Z1277,Z6118,Z1277,Z1277⟩,⟨(R (R Z2291 u76 76) u124 124),Z6682,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3225,(R Z7246 u82 82),Z3225,Z3225⟩⟩,⟨⟨Z492,(R (R Z5344 u22 22) u86 86),Z492,Z492⟩,⟨Z1510,(R Z6231 u82 82),Z1510,Z1510⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6776,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨Z3397,Z7583,Z3397,Z3397⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z5764 u36 36) u100 100),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u102 Z1901 102),Z6442,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2745 113),(R Z6985 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3649,(R (R Z7714 u104 104) u110 110),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3883,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z6019,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2153,Z6607,Z2153,Z2153⟩,⟨(R u63 (R u60 Z3024 60) 63),Z7164,(R u63 (R u60 Z3024 60) 63),(R u63 (R u60 Z3024 60) 63)⟩⟩,⟨⟨(R u79 Z341 79),Z5173,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1308 26),Z6146,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2349,Z6704,Z2349,Z2349⟩,⟨(R u127 Z3253 127),(R (R Z7276 u82 82) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5366 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6280 u110 110),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2573 113),Z6836,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3467,(R Z7628 u110 110),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5787 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1978,(R Z6474 u28 28),Z1978,Z1978⟩,⟨(R Z2801 u86 86),Z7036,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3694,(R Z7755 u110 110),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4792 u22 22) u86 86),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1075 u81 81),Z6052,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2184 u110 110),(R Z6632 u104 104),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3124,(R Z7186 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z390,(R (R Z5202 u22 22) u86 86),Z390,Z390⟩,⟨Z1390,(R Z6172 u82 82),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6730,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 (R u60 Z3271 60) 63),(R (R Z7336 u28 28) u104 104),(R u63 (R u60 Z3271 60) 63),(R u63 (R u60 Z3271 60) 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5394 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),(R Z6322 u104 104),(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2632 113),Z6876,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3550,(R Z7658 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u15 Z761 15),Z5846,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2039,Z6514,Z2039,Z2039⟩,⟨Z2862,Z7071,Z2862,Z2862⟩,⟨Z3745,(R Z7798 u104 104),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3795,(R Z7843 u110 110),(R u65 Z19 65)⟩,⟨Z948,Z5959,Z948,Z948⟩,⟨Z2113,Z6558,Z2113,Z2113⟩,⟨(R u49 Z2926 49),(R Z7116 u28 28),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4890,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1199 24),Z6090,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2242,(R Z6660 u110 110),Z2242,Z2242⟩,⟨Z3197,(R (R (R Z7231 u28 28) u82 82) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5316 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1491,(R Z6214 u82 82),Z1491,Z1491⟩,⟨(R u49 Z2510 49),(R Z6758 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3345,Z7451,Z3345,Z3345⟩⟩,⟨⟨Z692,Z5693,Z692,Z692⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z6422 u104 104),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u49 Z2706 49),(R Z6964 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3619,(R Z7680 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z976 24),Z5998,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2141,(R Z6588 u110 110),Z2141,Z2141⟩,⟨(R u60 (R u26 Z2978 26) 60),(R Z7145 u104 104),(R u60 (R u26 Z2978 26) 60),(R u60 (R u26 Z2978 26) 60)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z5085 u22 22) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z6123 u28 28),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2295,Z6687,Z2295,Z2295⟩,⟨(R Z3229 u110 110),(R Z7252 u82 82),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5348 u22 22) u86 86),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1519 26),(R Z6246 u28 28),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2544 49),Z6808,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3434,Z7595,Z3434,Z3434⟩⟩,⟨⟨(R Z723 u110 110),(R (R Z5769 u36 36) u100 100),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R Z1923 u97 97),Z6448,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z2775 u22 22),(R Z7002 u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3665,(R Z7729 u110 110),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4758 u36 36) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z6026,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2159,Z6612,Z2159,Z2159⟩,⟨(R u127 Z3057 127),(R Z7168 u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z353,Z5183,Z353,Z353⟩,⟨(R (R u26 Z1314 26) u28 28),Z6151,(R (R u26 Z1314 26) u28 28),(R (R u26 Z1314 26) u28 28)⟩,⟨Z2355,Z6712,Z2355,Z2355⟩,⟨(R u127 Z3257 127),(R (R Z7283 u82 82) u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z5370 u22 22) u86 86),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6292,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2595 49),(R Z6844 u110 110),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3495,(R (R Z7636 u28 28) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z748 79),Z5822,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1998,(R Z6484 u28 28),Z1998,Z1998⟩,⟨(R u127 Z2834 127),(R Z7043 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3701,Z7760,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4796 u22 22) u86 86),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1155,Z6064,Z1155,Z1155⟩,⟨Z2189,(R (R Z6638 u104 104) u110 110),Z2189,Z2189⟩,⟨(R u127 Z3151 127),(R (R Z7195 u82 82) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z5207 u22 22) u86 86),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z6188 u28 28) u82 82),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6738,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3292 127),(R Z7341 u28 28),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z643,(R (R Z5399 u22 22) u86 86),Z643,Z643⟩,⟨(R u102 Z1755 102),Z6332,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2636 113),Z6883,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3566,(R Z7662 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z5854,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6530,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u24 Z2874 24),(R Z7095 u28 28),(R u24 Z2874 24),(R u24 Z2874 24)⟩,⟨Z3756,(R Z7808 u110 110),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,Z7848,(R u65 Z25 65)⟩,⟨Z952,Z5967,Z952,Z952⟩,⟨Z2122,Z6566,Z2122,Z2122⟩,⟨(R u113 Z2940 113),(R Z7121 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z5057 u22 22) u86 86),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u24 (R Z1203 u22 22) 24),Z6099,(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6668,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3208,(R (R Z7235 u28 28) u82 82),Z3208,Z3208⟩⟩,⟨⟨Z455,(R (R Z5321 u22 22) u86 86),Z455,Z455⟩,⟨Z1496,(R (R Z6219 u82 82) u110 110),Z1496,Z1496⟩,⟨(R u49 Z2518 49),(R Z6762 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3357,(R Z7479 u110 110),Z3357,Z3357⟩⟩,⟨⟨Z702,(R (R Z5713 u36 36) u100 100),Z702,Z702⟩,⟨Z1871,Z6428,Z1871,Z1871⟩,⟨(R u113 Z2727 113),(R Z6974 u28 28),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3635,(R (R Z7684 u28 28) u110 110),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z983 24),(R Z6003 u104 104),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2145,Z6594,Z2145,Z2145⟩,⟨Z3008,(R Z7153 u104 104),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z5149 u36 36) u100 100),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u26 Z1294 26),Z6132,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2319,(R Z6692 u110 110),Z2319,Z2319⟩,⟨(R u63 Z3239 63),(R Z7260 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R (R (R Z5353 u22 22) u36 36) u86 86) u100 100),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1542,Z6256,Z1542,Z1542⟩,⟨(R u49 Z2548 49),Z6817,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3452,Z7611,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5775 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1969 102),(R Z6458 u28 28),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7019 u104 104),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3680,Z7743,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4768 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1046 u17 17) u22 22),Z6032,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2170,Z6619,Z2170,Z2170⟩,⟨(R Z3068 u124 124),Z7172,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u24 Z365 24),Z5189,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1369,Z6159,Z1369,Z1369⟩,⟨Z2364,(R Z6719 u28 28),Z2364,Z2364⟩,⟨(R u127 Z3262 127),(R (R Z7287 u82 82) u110 110),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u12 Z583 12),(R (R (R (R Z5376 u22 22) u36 36) u86 86) u100 100),(R u12 Z583 12),(R u12 Z583 12)⟩,⟨Z1644,Z6306,Z1644,Z1644⟩,⟨(R u49 Z2606 49),Z6862,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3505,(R Z7647 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z752 79),Z5827,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2016,(R Z6492 u28 28),Z2016,Z2016⟩,⟨(R u127 Z2846 127),(R Z7050 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3710,Z7766,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4855,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1174,Z6070,Z1174,Z1174⟩,⟨Z2212,(R Z6643 u104 104),Z2212,Z2212⟩,⟨(R u127 Z3162 127),(R Z7216 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z5269 u36 36) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1445 u76 76) u124 124),(R Z6195 u82 82),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨Z2454,Z6743,Z2454,Z2454⟩,⟨(R u127 Z3299 127),(R Z7358 u110 110),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5404 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1765,Z6344,Z1765,Z1765⟩,⟨(R u60 Z2658 60),Z6891,(R u60 Z2658 60),(R u60 Z2658 60)⟩,⟨Z3577,(R (R Z7667 u28 28) u104 104),Z3577,Z3577⟩⟩,⟨⟨(R u79 Z786 79),Z5863,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2083,Z6536,Z2083,Z2083⟩,⟨Z2886,Z7102,Z2886,Z2886⟩,⟨Z3761,(R (R Z7819 u104 104) u110 110),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3817,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z965 u81 81),Z5980,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R Z2133 u97 97),Z6571,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u113 Z2952 113),Z7126,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z5076 u22 22) u86 86),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u26 Z1236 26),(R Z6104 u82 82),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z6675 u110 110),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3216,(R (R Z7241 u82 82) u104 104),Z3216,Z3216⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z5326 u22 22) u86 86),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u26 Z1501 26),(R Z6224 u82 82),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2527 113),Z6768,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3378,(R Z7573 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z709,Z5739,Z709,Z709⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z6435 u110 110),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u113 Z2738 113),(R (R Z6978 u28 28) u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3642,(R Z7693 u110 110),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z88,Z3878,Z88,Z88⟩,⟨Z1005,Z6012,Z1005,Z1005⟩,⟨Z2149,Z6600,Z2149,Z2149⟩,⟨(R (R Z3015 u90 90) u124 124),(R Z7157 u104 104),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z5154 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1298 26),Z6140,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2343 u110 110),(R Z6699 u110 110),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3249 127),(R (R Z7268 u82 82) u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z5360 u22 22) u86 86),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z6268 u104 104),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2568 113),Z6829,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3460,(R Z7617 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5780 u36 36) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R Z6466 u28 28) u104 104),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨Z2790,Z7029,Z2790,Z2790⟩,⟨Z3689,(R Z7751 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4787 u22 22) u86 86),Z139,Z139⟩,⟨(R (R Z1070 u81 81) u86 86),Z6042,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2177,Z6627,Z2177,Z2177⟩,⟨(R u60 (R Z3094 u28 28) 60),(R (R Z7181 u82 82) u104 104),(R u60 (R Z3094 u28 28) 60),(R u60 (R Z3094 u28 28) 60)⟩⟩,⟨⟨(R u24 Z370 24),(R (R Z5197 u22 22) u86 86),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1376,Z6164,Z1376,Z1376⟩,⟨(R Z2372 u38 38),Z6726,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3267 63),(R Z7291 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R u12 Z590 12) u28 28),(R (R (R (R Z5381 u22 22) u36 36) u86 86) u100 100),(R (R u12 Z590 12) u28 28),(R (R u12 Z590 12) u28 28)⟩,⟨(R Z1656 u88 88),Z6314,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2621 113),(R Z6867 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3525,(R (R Z7653 u28 28) u104 104),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z757 79),Z5834,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2027 u104 104),Z6500,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2852 127),Z7057,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3724,(R Z7780 u104 104),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4863 u36 36) u100 100),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1180 u88 88),(R Z6076 u104 104),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2224,(R Z6648 u104 104),Z2224,Z2224⟩,⟨(R u127 Z3166 127),(R (R Z7223 u82 82) u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z5274 u36 36) u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1468,(R Z6202 u82 82),Z1468,Z1468⟩,⟨Z2477,(R Z6748 u82 82),Z2477,Z2477⟩,⟨Z3318,(R Z7381 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5411 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6410,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2686,Z6899,Z2686,Z2686⟩,⟨Z3591,(R (R Z7671 u28 28) u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z793 79),Z5910,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2099,(R Z6543 u104 104),Z2099,Z2099⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7108 u28 28),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,⟨Z3765,(R Z7826 u104 104),Z3765,Z3765⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30837 ok30837)
