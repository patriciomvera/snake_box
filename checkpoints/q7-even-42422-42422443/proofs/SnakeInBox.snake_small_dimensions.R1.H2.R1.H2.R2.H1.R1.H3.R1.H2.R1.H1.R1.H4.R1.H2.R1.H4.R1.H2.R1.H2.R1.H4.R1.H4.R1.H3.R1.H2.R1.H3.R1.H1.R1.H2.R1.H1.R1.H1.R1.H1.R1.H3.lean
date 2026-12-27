import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s38985 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375389) (lf 972885277557686308) (lf 57349)) (node (lf 1826967) (lf 15033720928) (lf 8117540285406610391122) (lf 1826967)) (node (lf 99739700883462732043010058) (lf 136351522422836) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1908841) (lf 7748299118475156291592) (lf 1908841) (lf 1908841))) (node (node (lf 9740061023700435124228) (lf 3342663) (lf 120957419880486) (lf 9740061023700435124228)) (node (lf 131403384971407) (lf 1008918479804039244) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133264076883) (lf 7527091336166825705524) (lf 51133264076883) (lf 51133264076883)) (node (lf 70926084186217) (lf 118756383326216) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1224996691971784716) (lf 3178861) (lf 1044932977333436466) (lf 1224996691971784716)) (node (lf 101717107859607) (lf 1116971880478736400) (lf 101717107859607) (lf 101717107859607)) (node (lf 50033349713947) (lf 1008926169741606996) (lf 50033349713947) (lf 50033349713947)) (node (lf 66528306077785) (lf 118756651761676) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 101165137297544) (lf 878297595318222876) (lf 891820486144081988) (lf 101165137297544)) (node (lf 12685058205) (lf 98960878764072) (lf 12685058205) (lf 12685058205)) (node (lf 1843297) (lf 14966784056) (lf 1843297) (lf 1843297)) (node (lf 1007735) (lf 118757188632596) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1335431) (lf 3162407) (lf 15570108452) (lf 1335431)) (node (lf 10773348921001831055364) (lf 107214061338670) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59928551710789) (lf 13690830920) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905372803303) (lf 74774575611912) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624254603) (lf 3539279) (lf 828755797709619242) (lf 13624254603)) (node (lf 133602945179827) (lf 136352529055828) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327672045637) (lf 927840484922605620) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880275) (lf 7748299120674179547148) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013707411) (lf 3195253) (lf 8560172056890246201400) (lf 12013707411)) (node (lf 1405189058262892584) (lf 98966515908636) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 9224371956933029675162) (lf 1004411577682149384) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136904835801273) (lf 846758097832935444) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14698127515) (lf 1597480) (lf 8117540277710028996676) (lf 14698127515)) (node (lf 1614019) (lf 5637734440) (lf 1614019) (lf 1614019)) (node (lf 942187) (lf 122608700784708) (lf 942187) (lf 942187)) (node (lf 8658067553) (lf 801731996492808228) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2483200005) (lf 3227955) (lf 6789203551122010554406) (lf 2483200005)) (node (lf 22542605918217) (lf 927848737836482614) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713499443340) (lf 138552156323916) (lf 112713499443340) (lf 112713499443340)) (node (lf 16846250187) (lf 6789203534629336137736) (lf 16846250187) (lf 16846250187))) (node (node (lf 112709673787531) (lf 3293529) (lf 101167015591986) (lf 112709673787531)) (node (lf 64324987412501) (lf 1135043458626453624) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804250415303) (lf 918836584202731578) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329169461) (lf 7231871351402665394188) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10182981059645083369476) (lf 3441021) (lf 8117513249515194957880) (lf 10182981059645083369476)) (node (lf 94905178124558541550665770) (lf 85767544700956) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725987057741) (lf 122606686879780) (lf 68725987057741) (lf 68725987057741)) (node (lf 16980599019) (lf 6936777493816350752788) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663781805736280084) (lf 119857706909736) (lf 13288505414) (lf 85837127663781805736280084)) (node (lf 1026932878448541828) (lf 123151745450024) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990819) (lf 15571083368) (lf 1990819) (lf 1990819)) (node (lf 3195139) (lf 846774590507466788) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4765048839) (lf 3244349) (lf 8560136018197622521894) (lf 4765048839)) (node (lf 837765199679471754) (lf 1135014320964337722) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1728595) (lf 138552827412566) (lf 1728595) (lf 1728595)) (node (lf 7584211047) (lf 7231970428395444469768) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301985295) (lf 3473761) (lf 111062620389426) (lf 5301985295)) (node (lf 103916265447573) (lf 9664364560) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287332425) (lf 1080987063388209224) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712130791) (lf 7453367388276404027404) (lf 16712130791) (lf 16712130791))) (node (node (lf 1761431) (lf 810727102260609040) (lf 115461338054716) (lf 1761431)) (node (lf 1126003273486385306) (lf 12214255656) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 139103322218653) (lf 1004403883382341674) (lf 139103322218653) (lf 139103322218653)) (node (lf 68726792364093) (lf 7969840197942238478356) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 990895282651873428) (lf 13087719478) (lf 1044946172009840714) (lf 990895282651873428)) (node (lf 48933166964805) (lf 113261375242286) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 7305541231908302716936) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 945857082320945188) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 90119) (lf 3522845) (lf 107759924707364) (lf 90119)) (node (lf 6509830173) (lf 16107462768) (lf 115456506429522) (lf 6509830173)) (node (lf 129206509478091) (lf 112162400469046) (lf 129206509478091) (lf 129206509478091)) (node (lf 66527500754985) (lf 666607519426314248) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9740205152083120300036) (lf 3490121) (lf 945847188998209574) (lf 9740205152083120300036)) (node (lf 16174669969) (lf 113262784577614) (lf 16174669969) (lf 16174669969)) (node (lf 51132995625029) (lf 927840484519903284) (lf 51132995625029) (lf 51132995625029)) (node (lf 1657395039200706664) (lf 9127755784) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9731956877) (lf 3309933) (lf 7453331383668640809016) (lf 9731956877)) (node (lf 828762948696850582) (lf 819740897712603164) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 121510733439179) (lf 1117024657037197396) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955258445950943320) (lf 9396191244) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 118759605043336) (lf 918841536836894748) (lf 8117477227315245695044) (lf 118759605043336)) (node (lf 516155) (lf 963869282075574312) (lf 516155) (lf 516155)) (node (lf 12987084341976450695200) (lf 101162854899768) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105595) (lf 9933062164) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1597579) (lf 3424553) (lf 115456506216484) (lf 1597579)) (node (lf 30239724216359) (lf 1080971124630487086) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928551710733) (lf 14630469704) (lf 59928551710733) (lf 59928551710733)) (node (lf 131957033582820) (lf 6936723444023752441864) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 13624369291) (lf 3293523) (lf 108863060230186) (lf 13624369291)) (node (lf 8929061900174174208146) (lf 1080981571400237142) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 102762089264516544363790356) (lf 1135006070466052148) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16309182643) (lf 765688905285795852) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013756563) (lf 3252619) (lf 8560181064089500958776) (lf 12013756563)) (node (lf 1515703) (lf 112160655638556) (lf 1515703) (lf 1515703)) (node (lf 53332555817045) (lf 122604674252808) (lf 53332555817045) (lf 53332555817045)) (node (lf 1121531562716496056) (lf 945837291111481364) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14698111115) (lf 100066497314856) (lf 8560280149878373056580) (lf 14698111115)) (node (lf 1613893) (lf 131948912115752) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 122608835002438) (lf 1925349) (lf 1925349)) (node (lf 17249050873) (lf 891803990382395428) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 10000343173) (lf 3359031) (lf 801732000922091558) (lf 10000343173)) (node (lf 57727112241161) (lf 1008913531129298998) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 131955220676686) (lf 1695823) (lf 1695823)) (node (lf 62129722712141) (lf 7748434226463977652232) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 112710479126669) (lf 3473755) (lf 8117414167024857743410) (lf 112710479126669)) (node (lf 31339638464533) (lf 9664004112) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571270) (lf 981896874993221704) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 112434528969722038816768052) (lf 6789167508031340363788) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12147925139) (lf 3383707) (lf 990893080339775544) (lf 12147925139)) (node (lf 103916399648923) (lf 8043699236229295472668) (lf 103916399648923) (lf 103916399648923)) (node (lf 51132995575837) (lf 122608163455012) (lf 51132995575837) (lf 51132995575837)) (node (lf 16846315707) (lf 7969795161945964691476) (lf 16846315707) (lf 16846315707))) (node (node (lf 86322065875085) (lf 131952334995496) (lf 1044943972449714246) (lf 86322065875085)) (node (lf 98531217821735768226848834) (lf 1008923970718318632) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315726437) (lf 950335) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 11945787428) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 7748515307749944885286) (lf 11208302727)) (node (lf 8633913991695749628042) (lf 13086916680) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020456222141603906) (lf 131956428636256) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7449731119) (lf 846751504521461768) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892722831) (lf 3162467) (lf 115460666966066) (lf 13892722831)) (node (lf 103366241173652) (lf 136349106503696) (lf 103366241173652) (lf 103366241173652)) (node (lf 103972048137830297584173128) (lf 963882476215369804) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16577880247) (lf 8117450174931155845132) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642887) (lf 918841536031588368) (lf 12617351228) (lf 14429642887)) (node (lf 68723570860085) (lf 13825065000) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135030266232520860) (lf 122606955954218) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672121417788) (lf 107762072190996) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270359) (lf 13691543628) (lf 14093746258) (lf 270359)) (node (lf 48933166964745) (lf 131953073193006) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274535) (lf 630578721870413832) (lf 7047274535) (lf 7047274535)) (node (lf 3375377) (lf 101162317971492) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490079) (lf 1044943972181000228) (lf 77978150488493595035746308)) (node (lf 352291) (lf 16644595832) (lf 1044956067077619804) (lf 352291)) (node (lf 120410416439435) (lf 136351656640566) (lf 120410416439435) (lf 120410416439435)) (node (lf 66528037642281) (lf 846751500763168776) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1138699) (lf 3293515) (lf 990883185271996454) (lf 1138699)) (node (lf 32439284441139) (lf 1080977173353726030) (lf 32439284441139) (lf 32439284441139)) (node (lf 46734814781461) (lf 1080962874132201524) (lf 46734814781461) (lf 46734814781461)) (node (lf 1990771) (lf 8560280116893024223240) (lf 1990771) (lf 1990771))) (node (node (lf 1204243) (lf 3408241) (lf 8117414170323392626744) (lf 1204243)) (node (lf 1107986125593821334) (lf 85767544438812) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 121510733373595) (lf 9298276025712291807322) (lf 121510733373595) (lf 121510733373595)) (node (lf 113643749955258445145505848) (lf 8560280119092047478796) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3959660571) (lf 981874339434151964) (lf 120959433146436) (lf 3959660571)) (node (lf 2105533) (lf 1135006070465789992) (lf 2105533) (lf 2105533)) (node (lf 123709958095064) (lf 14966816828) (lf 123709958095064) (lf 123709958095064)) (node (lf 2056439) (lf 945837293393559572) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1089541) (lf 3309867) (lf 120953527566372) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 918841538447507508) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59929625468941) (lf 16912449608) (lf 59929625468941) (lf 59929625468941)) (node (lf 1925227) (lf 7969741112153366380552) (lf 1925227) (lf 1925227))) (node (node (lf 15944059559947) (lf 3359063) (lf 118758665027626) (lf 15944059559947)) (node (lf 31339638579237) (lf 1008926176385433690) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 100061195862070) (lf 1761367) (lf 1761367)) (node (lf 66528306159669) (lf 882782497342259212) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1220629) (lf 3449251) (lf 909828287046959160) (lf 1220629)) (node (lf 16711622837) (lf 119857237147676) (lf 16711622837) (lf 16711622837)) (node (lf 51133398294605) (lf 14966423564) (lf 51133398294605) (lf 51133398294605)) (node (lf 8389615731) (lf 81371108507668) (lf 8389615731) (lf 8389615731))) (node (node (lf 15944730714125) (lf 13086818344) (lf 1044942873474957380) (lf 15944730714125)) (node (lf 97926681079912863791333380) (lf 112155823800360) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 14966997074) (lf 1925351) (lf 1925351)) (node (lf 17249018097) (lf 990883183660941348) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13221666949) (lf 3178809) (lf 101166210285606) (lf 13221666949)) (node (lf 57728185999369) (lf 107214866546746) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532717255) (lf 14630469716) (lf 131405532717255) (lf 131405532717255)) (node (lf 110016824881924623630630988) (lf 801715508247674888) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 918813498284261508) (lf 3244381) (lf 8560172053591711318066) (lf 918813498284261508)) (node (lf 64325524299813) (lf 1008885487810969616) (lf 64325524299813) (lf 64325524299813)) (node (lf 9076798001593970114710) (lf 1135019264605519944) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147507) (lf 7231952416195958210572) (lf 8121147507) (lf 8121147507))) (node (node (lf 810733704834072708) (lf 3506559) (lf 101162855268408) (lf 810733704834072708)) (node (lf 138001394393243) (lf 1008892084881096732) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709890977997) (lf 778276) (lf 123709890977997) (lf 123709890977997)) (node (lf 9298289549712696230074) (lf 7231952420594004721684) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506572230797) (lf 138551552344104) (lf 120959835799626) (lf 121506572230797)) (node (lf 127008023109831) (lf 1080987063388209192) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852630117) (lf 122609640308818) (lf 7852630117) (lf 7852630117)) (node (lf 3383707) (lf 1044932977064558628) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208417415) (lf 3227973) (lf 882796794214907942) (lf 11208417415)) (node (lf 11142328850567594852366) (lf 131954482479176) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438020456222074355730) (lf 138554572243056) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16175194287) (lf 8117450172732132589576) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892706439) (lf 3309923) (lf 11946262578) (lf 13892706439)) (node (lf 31339772698647) (lf 810727102596153360) (lf 31339772698647) (lf 31339772698647)) (node (lf 136904298930391) (lf 1117004865827668044) (lf 136904298930391) (lf 136904298930391)) (node (lf 9150697582724241866934) (lf 108861046964236) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14563860629) (lf 981891930814890000) (lf 8560262131081817030716) (lf 14563860629)) (node (lf 11658900734477227950108) (lf 15033172008) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 794719) (lf 14966734898) (lf 794719) (lf 794719)) (node (lf 140754468946140) (lf 8560172037099036901396) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 778267) (lf 688163) (lf 14496399448) (lf 778267)) (node (lf 57729259970569) (lf 12080185396) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 6272559592575707807752) (lf 16577798375) (lf 16577798375)) (node (lf 3490065) (lf 972880879511109668) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 111057922768932) (lf 1335429)) (node (lf 1466531) (lf 878301994572759086) (lf 1466531) (lf 1466531)) (node (lf 8634058123378647646346) (lf 113262180548666) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 108807456308923179341512744) (lf 972852292208590856) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5033517067) (lf 3408207) (lf 8560090984400371990570) (lf 5033517067)) (node (lf 92487031301390908245950482) (lf 119859854393428) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51133264076821) (lf 7896125296833490157620) (lf 51133264076821) (lf 51133264076821)) (node (lf 7852679219) (lf 1044909888126124040) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570207763) (lf 3506545) (lf 7453367412465659838520) (lf 5570207763)) (node (lf 66524279136297) (lf 1080949679992406044) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003407855771) (lf 1004393985495842824) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905775325369) (lf 1044912087149379596) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6107389979) (lf 1135014318951071772) (lf 7969939303522319876164) (lf 6107389979)) (node (lf 565315) (lf 102259413696552) (lf 565315) (lf 565315)) (node (lf 876645) (lf 13153894463) (lf 876645) (lf 876645)) (node (lf 2023647) (lf 990873289667346452) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4630585349) (lf 3506479) (lf 7785512996) (lf 4630585349)) (node (lf 1035923583015338118) (lf 1135014320561684532) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793849485) (lf 119860458373196) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315742763) (lf 747672312719130632) (lf 7315742763) (lf 7315742763))) (node (node (lf 42333143965709) (lf 3490135) (lf 11409457194) (lf 42333143965709)) (node (lf 33538661834773) (lf 1117015865977405536) (lf 33538661834773) (lf 33538661834773)) (node (lf 103367511432038939215052822) (lf 1116992771199762486) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727597867093) (lf 1044912086343516172) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46732801187861) (lf 3219847) (lf 120958627840056) (lf 46732801187861)) (node (lf 33539064487979) (lf 138548935098396) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605853) (lf 9932890132) (lf 68725718605853) (lf 68725718605853)) (node (lf 8255332443) (lf 7748380189865518874644) (lf 8255332443) (lf 8255332443))) (node (node (lf 51129237020685) (lf 113262784528424) (lf 118760544075846) (lf 51129237020685)) (node (lf 125358017388738) (lf 113255335444520) (lf 125358017388738) (lf 125358017388738)) (node (lf 1990891) (lf 14764728412) (lf 1990891) (lf 1990891)) (node (lf 2105585) (lf 891806189405683748) (lf 2105585) (lf 2105585)))) (node (node (node (lf 2617319431) (lf 3440955) (lf 828753598686363686) (lf 2617319431)) (node (lf 10994736881380318601250) (lf 963877535123947578) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 999912930287337614) (lf 16912449620) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13429788191944845590604) (lf 7969822176946659196936) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1171471) (lf 3318163) (lf 7969885250431186681906) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 102264245534736) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526426882133) (lf 131948912214088) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986896951) (lf 828739305035202572) (lf 7986896951) (lf 7986896951))) (node (node (lf 5838921751) (lf 107212047712272) (lf 108864268189756) (lf 5838921751)) (node (lf 138001260044443) (lf 9298167905236374257692) (lf 138001260044443) (lf 138001260044443)) (node (lf 121510733389981) (lf 14966226980) (lf 121510733389981) (lf 121510733389981)) (node (lf 70926889558125) (lf 8560117993903508357140) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 121508719730837) (lf 12080144436) (lf 945866980207509578) (lf 121508719730837)) (node (lf 963883583311200390) (lf 1135043453861691432) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7852564517) (lf 630578717038575624) (lf 7852564517) (lf 7852564517)) (node (lf 3227913) (lf 882806686598234148) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122313) (lf 3162439) (lf 111061815083046) (lf 1122313)) (node (lf 16040452267) (lf 112155823800355) (lf 16040452267) (lf 16040452267)) (node (lf 981902380672499858) (lf 810743596075876398) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16040714415) (lf 891787500258377736) (lf 16040714415) (lf 16040714415))) (node (node (lf 9346855575561) (lf 3228009) (lf 8117540267814424346674) (lf 9346855575561)) (node (lf 93696104730989123407757334) (lf 8264952072126085890064) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136354476007638) (lf 9298167931624653324364) (lf 136354476007638) (lf 136354476007638)) (node (lf 66528440393785) (lf 7969903243938975268876) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12416360585) (lf 10469269532) (lf 1044938475428446268) (lf 12416360585)) (node (lf 16980091067) (lf 810743593928343592) (lf 16980091067) (lf 16980091067)) (node (lf 1843423) (lf 1004410481391730744) (lf 1843423) (lf 1843423)) (node (lf 140754468700348) (lf 8560181044298291658772) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 1269911) (lf 14362632278) (lf 14764900444) (lf 1269911)) (node (lf 1663051) (lf 117659824472116) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 7231790284410349322248) (lf 16040911015) (lf 16040911015)) (node (lf 3227925) (lf 891820483057057828) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 90117) (lf 3391773) (lf 990899676335603748) (lf 90117)) (node (lf 1826959) (lf 15033172035) (lf 972892976018292818) (lf 1826959)) (node (lf 99740291179273090748661770) (lf 138550545711156) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642343) (lf 8117233999950018412552) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9740205138888510980100) (lf 3375433) (lf 127554489745446) (lf 9740205138888510980100)) (node (lf 1071952929991475342) (lf 1080976073842098252) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48933972369477) (lf 819754093865517108) (lf 48933972369477) (lf 48933972369477)) (node (lf 1657386792662171752) (lf 120955406614536) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1224996691971784712) (lf 3195245) (lf 1044932977870307378) (lf 1224996691971784712)) (node (lf 135802102669479) (lf 918813494458548240) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357961290) (lf 1117012562409111636) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66528306077753) (lf 120955675049996) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 118757323341960) (lf 878300893853155356) (lf 111063828348996) (lf 118757323341960)) (node (lf 16980091061) (lf 918833285130780712) (lf 16980091061) (lf 16980091061)) (node (lf 12987084341976450695256) (lf 1004418177973239864) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1007727) (lf 120956211920916) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1597575) (lf 3211559) (lf 884772) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 963877534318641198) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 42336231399437) (lf 13825065032) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803301) (lf 6272640657369000624136) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11476787339) (lf 3162451) (lf 103365502009386) (lf 11476787339)) (node (lf 6863008549520194945170) (lf 138551552344148) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51132995510293) (lf 963869282075836468) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880243) (lf 8559955859918876213260) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161191059) (lf 3277173) (lf 882806689282687032) (lf 14161191059)) (node (lf 12416639157) (lf 100066027552796) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029609626) (lf 9127583752) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153058410315186392) (lf 882786895388770324) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12550627475) (lf 107214061027368) (lf 8560262135479863541828) (lf 12550627475)) (node (lf 1630403) (lf 117653516124200) (lf 1630403) (lf 1630403)) (node (lf 876611) (lf 13288333382) (lf 876611) (lf 876611)) (node (lf 8658034801) (lf 828753594659684388) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630683653) (lf 3309875) (lf 6936777503711955402790) (lf 4630683653)) (node (lf 57727112241189) (lf 107214598209590) (lf 57727112241189) (lf 57727112241189)) (node (lf 120960038027404) (lf 13825114190) (lf 120960038027404) (lf 120960038027404)) (node (lf 16846250155) (lf 7305712368694143107080) (lf 16846250155) (lf 16846250155))) (node (node (lf 112710479093899) (lf 3359067) (lf 8560118010396182773810) (lf 112710479093899)) (node (lf 33538930286629) (lf 702640709391581200) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441649815) (lf 927853678659469384) (lf 119311441649815) (lf 119311441649815)) (node (lf 112434676557187077582389332) (lf 91268860657676) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 83418980840616371454885892) (lf 3506557) (lf 945857084602859576) (lf 83418980840616371454885892)) (node (lf 94905178124558541550665754) (lf 1080949679992668188) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555702301) (lf 122606955348004) (lf 53332555702301) (lf 53332555702301)) (node (lf 16980599003) (lf 7231925398996240449556) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736280076) (lf 119859854393384) (lf 945864781184254022) (lf 85837127663781805736280076)) (node (lf 1630279) (lf 131948912214056) (lf 1630279) (lf 1630279)) (node (lf 1597603) (lf 884799) (lf 1597603) (lf 1597603)) (node (lf 3219847) (lf 882803388063301668) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79187223900077411688054791) (lf 3277117) (lf 846767997195878438) (lf 79187223900077411688054791)) (node (lf 1053944579064422562) (lf 112163272884296) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 50033618231379) (lf 123159932829786) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584211023) (lf 7305757404690416893960) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956875) (lf 3490145) (lf 7969903264829696196658) (lf 9731956875)) (node (lf 846777897163571348) (lf 117657408552976) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 66526963769429) (lf 1117015860944044104) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130775) (lf 107761535320076) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159251) (lf 878300893047848976) (lf 118759872987196) (lf 12282159251)) (node (lf 1126002723126591642) (lf 12482723880) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 139103053652125) (lf 1004410480452206634) (lf 139103053652125) (lf 139103053652125)) (node (lf 114852675792889672658419804) (lf 8560136008302017871892) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 990895282651873420) (lf 12483584058) (lf 118761349382226) (lf 990895282651873420)) (node (lf 57729259987013) (lf 11677630510) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 76974940848136) (lf 7449944167) (lf 7449944167)) (node (lf 3244301) (lf 972878680487821348) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155655) (lf 3359007) (lf 909835981346619428) (lf 155655)) (node (lf 6509830161) (lf 16107044931) (lf 990910673062690904) (lf 6509830161)) (node (lf 113813212455051) (lf 12214501430) (lf 113813212455051) (lf 113813212455051)) (node (lf 66528037642341) (lf 747672307484622856) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9731907719) (lf 3162443) (lf 8560262118987189125158) (lf 9731907719)) (node (lf 1974417) (lf 963883583041880142) (lf 1974417) (lf 1974417)) (node (lf 64327672045651) (lf 98961684234292) (lf 64327672045651) (lf 64327672045651)) (node (lf 16175194345) (lf 945830696323792904) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956873) (lf 3342701) (lf 103366441533496) (lf 9731956873)) (node (lf 1107986675685277862) (lf 85766739132444) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 138003542139091) (lf 9150666042126304673878) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643749955258445950943288) (lf 945832895347048460) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1269787) (lf 89620667334684) (lf 909834884116725828) (lf 1269787)) (node (lf 516151) (lf 981883680853491752) (lf 516151) (lf 516151)) (node (lf 12987084341976450662432) (lf 122607895478328) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105591) (lf 7969939277134040809492) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1335443) (lf 3162411) (lf 1044953867785797668) (lf 1335443)) (node (lf 56628540137479) (lf 1135014320159031342) (lf 56628540137479) (lf 56628540137479)) (node (lf 59929625468997) (lf 15033172040) (lf 59929625468997) (lf 59929625468997)) (node (lf 136355080093924) (lf 7231871349203642138632) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 13624500363) (lf 3342675) (lf 891806192492920874) (lf 13624500363)) (node (lf 8929061901273685835922) (lf 1117010368419266646) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762974726248130400632852) (lf 8265105214304626065460) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1126035163082014898) (lf 801717702841630732) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 14161240211) (lf 3375481) (lf 891813889074315320) (lf 14161240211)) (node (lf 16711622839) (lf 113260167282716) (lf 16711622839) (lf 16711622839)) (node (lf 53332555817037) (lf 122604942032908) (lf 53332555817037) (lf 53332555817037)) (node (lf 9445854497302006923448) (lf 972858889278357524) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14698373275) (lf 107214597963816) (lf 990899677409542212) (lf 14698373275)) (node (lf 46734412161093) (lf 136347495497768) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 13556768842) (lf 1990885) (lf 1990885)) (node (lf 17249050865) (lf 909818389160312868) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 6936804525309719674918) (lf 13221568645)) (node (lf 31338833158153) (lf 1080971125167358006) (lf 31338833158153) (lf 31338833158153)) (node (lf 61028197556295) (lf 136353267253326) (lf 61028197556295) (lf 61028197556295)) (node (lf 68726792478797) (lf 7969795155348894924808) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112710479093893) (lf 3490139) (lf 8560136024794692288562) (lf 112710479093893)) (node (lf 64325255864357) (lf 810727101253877776) (lf 64325255864357) (lf 64325255864357)) (node (lf 8191327264458147414166) (lf 1008918473160097864) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 112434676543674628493180980) (lf 93467883945996) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10537312389) (lf 3408255) (lf 990893080876646456) (lf 10537312389)) (node (lf 138001394393267) (lf 8265060165114212745244) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718556701) (lf 122608700391460) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846250203) (lf 8560090972305744085012) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914386186389) (lf 131954482479144) (lf 1044943972986585158) (lf 103914386186389)) (node (lf 98531217785703672605851654) (lf 1117010363385823272) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852597349) (lf 950367) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 945853783786012708) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 8117450189224807006246) (lf 13355786375)) (node (lf 1433647) (lf 117660831105096) (lf 1433647) (lf 1433647)) (node (lf 102157552558725185994768402) (lf 136354475212896) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194347) (lf 7305793433487435923464) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222795) (lf 3195235) (lf 118759201898546) (lf 11745222795)) (node (lf 103366442524820) (lf 138548129792016) (lf 103366442524820) (lf 103366442524820)) (node (lf 12691792317210438565960) (lf 981896874993287244) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16577781975) (lf 8560172032700990390284) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429905047) (lf 927848735286345744) (lf 12617416764) (lf 14429905047)) (node (lf 68723570860061) (lf 688168) (lf 68723570860061) (lf 68723570860061)) (node (lf 9298167940976811278492) (lf 1004403883919212594) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 114852675792886373586534460) (lf 7748515297854340235284) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270351) (lf 13691805772) (lf 14093811794) (lf 270351)) (node (lf 57729259986953) (lf 138550143057966) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798631) (lf 630578722407284744) (lf 7986798631) (lf 7986798631)) (node (lf 3408145) (lf 101162854842404) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1106053) (lf 3522847) (lf 108858899480612) (lf 1106053)) (node (lf 417827) (lf 16912769148) (lf 1044956067614490716) (lf 417827)) (node (lf 8634058124478226456770) (lf 138550679928886) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 62129453998121) (lf 882780298319003656) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2885787659) (lf 3342667) (lf 1044926380263669798) (lf 2885787659)) (node (lf 63225878470707) (lf 1135020368882270286) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327135158293) (lf 1135006070465953844) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986913395) (lf 990866692060708872) (lf 7986913395) (lf 7986913395))) (node (node (lf 1543675923) (lf 3441009) (lf 8560136028093227171896) (lf 1543675923)) (node (lf 1515577) (lf 963856087935942684) (lf 1515577) (lf 1515577)) (node (lf 138003542139035) (lf 9298240000213807661152) (lf 138003542139035) (lf 138003542139035)) (node (lf 113643749955257345633878072) (lf 990868891083964428) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 6107144219) (lf 1008895937198424092) (lf 127556503011396) (lf 6107144219)) (node (lf 2105529) (lf 100060390408232) (lf 2105529) (lf 2105529)) (node (lf 140752589668572) (lf 122608163913788) (lf 140752589668572) (lf 140752589668572)) (node (lf 2056431) (lf 8117540251321749930004) (lf 2056431) (lf 2056431)))) (node (node (node (lf 872488965) (lf 3326251) (lf 120954064437284) (lf 872488965)) (node (lf 100617059360903) (lf 107214463991860) (lf 100617059360903) (lf 100617059360903)) (node (lf 12249052438445024641036) (lf 113263388508236) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7449976939) (lf 8117315064743311228936) (lf 7449976939) (lf 7449976939))) (node (node (lf 42332338626571) (lf 3408215) (lf 120957688315946) (lf 42332338626571)) (node (lf 31339638579221) (lf 1080983770423492698) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106587207) (lf 918834385179476022) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727329415253) (lf 891789696731217932) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 29139004465171) (lf 3473785) (lf 909828287583830072) (lf 29139004465171)) (node (lf 16711622837) (lf 123155772080156) (lf 16711622837) (lf 16711622837)) (node (lf 68725718605909) (lf 122605478903828) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615723) (lf 81371645378580) (lf 8389615723) (lf 8389615723))) (node (node (lf 18143888187405) (lf 112161125400616) (lf 107759925035076) (lf 18143888187405)) (node (lf 97926681115941660810297348) (lf 1008918473160097832) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 14496292952) (lf 1990887) (lf 1990887)) (node (lf 17249018081) (lf 91266713174052) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 882786900221427845) (lf 3211577) (lf 7969822193439333613606) (lf 882786900221427845)) (node (lf 10920940888539839889416) (lf 918841538850160698) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 113813078204559) (lf 15033172052) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788193594314408036) (lf 6936804508817045258248) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 918820095555379338) (lf 3277149) (lf 882803391284674610) (lf 918820095555379338)) (node (lf 64325524299797) (lf 95667175669776) (lf 64325524299797) (lf 64325524299797)) (node (lf 1777753) (lf 1117005965339246664) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 7305739392490930634764) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 3539327) (lf 7305793462074738245692) (lf 1237015)) (node (lf 102816351084699) (lf 1134992876326518812) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218715) (lf 1826852) (lf 139103322218715) (lf 139103322218715)) (node (lf 2072701) (lf 101165002326036) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730843) (lf 11678277678) (lf 127556905664586) (lf 121508719730843)) (node (lf 118211393151111) (lf 1117015860944044072) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315693637) (lf 122610042962008) (lf 7315693637) (lf 7315693637)) (node (lf 3457287) (lf 97863783039012) (lf 3457287) (lf 3457287)))) (node (node (node (lf 13355901063) (lf 3260741) (lf 108862791794726) (lf 13355901063)) (node (lf 11142328850567594819598) (lf 136352529055816) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 120410953375891) (lf 138555109113976) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040943823) (lf 882780301003620360) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892968591) (lf 3342691) (lf 11946328114) (lf 13892968591)) (node (lf 30239992635415) (lf 7527082309176361648144) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272279) (lf 1135019264605585484) (lf 15101272279) (lf 15101272279)) (node (lf 2039929) (lf 8560181039900245147660) (lf 2039929) (lf 2039929))) (node (node (lf 12416376969) (lf 1008913528579162128) (lf 972880881390387260) (lf 12416376969)) (node (lf 1423205656064065564) (lf 16107044904) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 778331) (lf 1004418177570586674) (lf 778331) (lf 778331)) (node (lf 140754468946108) (lf 882786898610257940) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 188431) (lf 1335380) (lf 14496464984) (lf 188431)) (node (lf 57730333745161) (lf 112162266251316) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257863) (lf 6567707497755597504520) (lf 15638257863) (lf 15638257863)) (node (lf 3522833) (lf 990895278289027108) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597573) (lf 3260709) (lf 14093533220) (lf 1597573)) (node (lf 55528894308389) (lf 107214061240366) (lf 55528894308389) (lf 55528894308389)) (node (lf 8634058124478159274122) (lf 12482936890) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 108807751456828358694338600) (lf 990866690986508296) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9597722763) (lf 3440975) (lf 7231952432688632627242) (lf 9597722763)) (node (lf 92487031319405306755432466) (lf 123156241842260) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327403610181) (lf 8265060178308352278580) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986896979) (lf 666609713080860684) (lf 7986896979) (lf 7986896979))) (node (node (lf 5570453523) (lf 3539313) (lf 107764488110136) (lf 5570453523)) (node (lf 66524279119913) (lf 1116978477548240924) (lf 66524279119913) (lf 66524279119913)) (node (lf 138003407790235) (lf 1004403881100640264) (lf 138003407790235) (lf 138003407790235)) (node (lf 141303956185305) (lf 747678904554389524) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10537361555) (lf 327715) (lf 8117513256112264724548) (lf 10537361555)) (node (lf 581699) (lf 1008908577555300392) (lf 581699) (lf 581699)) (node (lf 942181) (lf 13154115652) (lf 942181) (lf 942181)) (node (lf 1153058960071049438) (lf 1044916484659019796) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 1409392645) (lf 3522863) (lf 7231889380094826070054) (lf 1409392645)) (node (lf 1035927981061849222) (lf 878304194132918326) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793800333) (lf 123158993305676) (lf 121509793800333) (lf 121509793800333)) (node (lf 7181262891) (lf 7231889363602151653384) (lf 7181262891) (lf 7181262891))) (node (node (lf 9887797105876965343236) (lf 3539287) (lf 990885384295252010) (lf 9887797105876965343236)) (node (lf 64325524299827) (lf 1135030264486920288) (lf 64325524299827) (lf 64325524299827)) (node (lf 119311441748167) (lf 8855401025763917086774) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727597867061) (lf 76973061996556) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10182836931262867980292) (lf 3375485) (lf 127555697705016) (lf 10182836931262867980292)) (node (lf 67624059232299) (lf 810733699665920028) (lf 67624059232299) (lf 67624059232299)) (node (lf 53332555767885) (lf 14966489108) (lf 53332555767885) (lf 53332555767885)) (node (lf 8255332411) (lf 8560036929110215540756) (lf 8255332411) (lf 8255332411))) (node (node (lf 51131384569877) (lf 10939433000) (lf 120959567364166) (lf 51131384569877)) (node (lf 112163408068740) (lf 1135020364117164072) (lf 112163408068740) (lf 112163408068740)) (node (lf 1925315) (lf 14967079004) (lf 1925315) (lf 1925315)) (node (lf 2105569) (lf 909820588183601188) (lf 2105569) (lf 2105569)))) (node (node (node (lf 4764803079) (lf 3506491) (lf 103365233573926) (lf 4764803079)) (node (lf 10994736874783047434250) (lf 981891933633462330) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1071978770998050958) (lf 123159664394326) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13429788193594314358860) (lf 8560117987306438590472) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 3154255887) (lf 3375457) (lf 8117459203021131530290) (lf 3154255887)) (node (lf 103916265447603) (lf 9664266256) (lf 103916265447603) (lf 103916265447603)) (node (lf 53332287348809) (lf 136347495596104) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986798647) (lf 103363488743436) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237139) (lf 10939924496) (lf 8560181066288524214332) (lf 1237139)) (node (lf 846779546229620890) (lf 9150666010240467468316) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 139103053766813) (lf 11140587558) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727329366109) (lf 828743703081713684) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121508719730829) (lf 13087703092) (lf 972888577434910794) (lf 121508719730829)) (node (lf 1035941177349128326) (lf 98967723868206) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6778560549) (lf 6124949611188743929864) (lf 6778560549) (lf 6778560549)) (node (lf 3260681) (lf 891813885987192868) (lf 3260681) (lf 3260681)))) (node (node (node (lf 22541129293831) (lf 3211591) (lf 909818391979180070) (lf 22541129293831)) (node (lf 11745419407) (lf 112163272949836) (lf 11745419407) (lf 11745419407)) (node (lf 1089988771729391762) (lf 918829986596061230) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8855513644349823500462) (lf 891787500795248648) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 18143082815497) (lf 3260777) (lf 8560262125584258891826) (lf 18143082815497)) (node (lf 101717107957927) (lf 9297969740255699828752) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 9298276018015710412876) (lf 1794139) (lf 1794139)) (node (lf 70926621122665) (lf 8117477196528920117260) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14563844233) (lf 10940022812) (lf 7453376426261984362564) (lf 14563844233)) (node (lf 103916399665309) (lf 95662343831592) (lf 103916399665309) (lf 103916399665309)) (node (lf 1827035) (lf 1004411580903374904) (lf 1827035) (lf 1827035)) (node (lf 1056891) (lf 891794097865015316) (lf 1056891) (lf 1056891))) (node (node (lf 1269903) (lf 14362894422) (lf 15570141288) (lf 1269903)) (node (lf 50033081294923) (lf 119858847760436) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577781959) (lf 7305577260705321746440) (lf 16577781959) (lf 16577781959)) (node (lf 3277077) (lf 909834881834975268) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155653) (lf 3473693) (lf 1044942872669356068) (lf 155653)) (node (lf 122056126677134) (lf 15033983072) (lf 990907374527807570) (lf 122056126677134)) (node (lf 99740291233316286277107722) (lf 102266795671606) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129454243913) (lf 8559955857719852957704) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 79791760605864921497911300) (lf 3424585) (lf 11140956198) (lf 79791760605864921497911300)) (node (lf 1433745) (lf 1117004870861127756) (lf 1433745) (lf 1433745)) (node (lf 64327403610195) (lf 7896026217641687826484) (lf 64327403610195) (lf 64327403610195)) (node (lf 1657395039200723052) (lf 127552476479496) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1224996691971768328) (lf 3244397) (lf 7231970454783723536440) (lf 1224996691971768328)) (node (lf 100617327796375) (lf 10469310492) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961242) (lf 1135026961187029076) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528305946681) (lf 127552744914956) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 118759605059732) (lf 878301993364799516) (lf 7748542345840383574084) (lf 118759605059732)) (node (lf 16980091037) (lf 927840484519739432) (lf 16980091037) (lf 16980091037)) (node (lf 12986944728738600517664) (lf 1004421476508172344) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 974959) (lf 127553281785876) (lf 974959) (lf 974959)))) (node (node (node (lf 1204363) (lf 3309863) (lf 950308) (lf 1204363)) (node (lf 10773348927598900822020) (lf 981891932828155950) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59929625469003) (lf 688200) (lf 59929625469003) (lf 59929625469003)) (node (lf 1117024664621465828) (lf 6567788562548890320904) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13624270987) (lf 3227987) (lf 107763548586026) (lf 13624270987)) (node (lf 8929061901273753084066) (lf 981902379597906006) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327672045589) (lf 1008905279020630068) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315731) (lf 666609718449569804) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013723795) (lf 3309941) (lf 882806689819557944) (lf 12013723795)) (node (lf 12416639157) (lf 102265050841116) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956382669815962) (lf 14966390792) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410315186360) (lf 891794094777729044) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14698111123) (lf 98966985670696) (lf 972885278900027460) (lf 14698111123)) (node (lf 1663171) (lf 119852807815208) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 14966898758) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034785) (lf 846767993437601828) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630814725) (lf 3326259) (lf 97867675353126) (lf 4630814725)) (node (lf 31338833174537) (lf 963877534855512118) (lf 31338833174537) (lf 31338833174537)) (node (lf 990904631520952460) (lf 117661569302606) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15772246187) (lf 7453286321284087955464) (lf 15772246187) (lf 15772246187))) (node (node (lf 86321394720901) (lf 3391835) (lf 103366038880306) (lf 86321394720901)) (node (lf 33538930286613) (lf 85771570872336) (lf 33538930286613) (lf 33538930286613)) (node (lf 118211661586583) (lf 112155823800392) (lf 118211661586583) (lf 118211661586583)) (node (lf 112434676557187077582389300) (lf 8560036924712169029644) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10182981059645553156100) (lf 3539325) (lf 8560262128882793775160) (lf 10182981059645553156100)) (node (lf 94905178124558541550600218) (lf 1116978477548503068) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057693) (lf 122607492284452) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980598971) (lf 7305712375291212873748) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663780156267462668) (lf 123156241842216) (lf 972886378948526150) (lf 85837127663780156267462668)) (node (lf 47834058006599) (lf 136347495596072) (lf 47834058006599) (lf 47834058006599)) (node (lf 8929278100447367282850) (lf 884831) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227907) (lf 891810587452260388) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9597689991) (lf 3309885) (lf 7305793449980110340134) (lf 9597689991)) (node (lf 1053937981793255562) (lf 113262784528456) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 47834460741651) (lf 131956025983066) (lf 47834460741651) (lf 47834460741651)) (node (lf 7584210991) (lf 103363220307976) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956871) (lf 3514795) (lf 8560199075189475590194) (lf 9731956871)) (node (lf 103366442524850) (lf 123154966773776) (lf 103366442524850) (lf 103366442524850)) (node (lf 66526426865737) (lf 1135043453861691464) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712130743) (lf 7748515293456293724172) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642899) (lf 878301992559493136) (lf 120958896275516) (lf 14429642899)) (node (lf 1548349) (lf 589864) (lf 1548349) (lf 1548349)) (node (lf 1135030266232520908) (lf 11409285162) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 114852675792889672658419772) (lf 846758101591228436) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 990895282651824268) (lf 13087752250) (lf 120960372670546) (lf 990895282651824268)) (node (lf 40136939708425) (lf 117659421818926) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986815079) (lf 8117197971152999383048) (lf 7986815079) (lf 7986815079)) (node (lf 3293453) (lf 990893079265738788) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 155659) (lf 3440927) (lf 13288128548) (lf 155659)) (node (lf 303139) (lf 16107724912) (lf 1044953868054364248) (lf 303139)) (node (lf 129207314784459) (lf 123157516910646) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129454227497) (lf 801715503818375176) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 9731907717) (lf 3244363) (lf 972868786762481702) (lf 9731907717)) (node (lf 16107552912) (lf 981897981551394894) (lf 16107552912) (lf 16107552912)) (node (lf 51132995624981) (lf 963869282075738164) (lf 51132995624981) (lf 51132995624981)) (node (lf 17248952553) (lf 8560262102494514708488) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731940489) (lf 3285391) (lf 7748479288848530505784) (lf 9731940489)) (node (lf 1107986675685277846) (lf 918820090991149084) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 121510733439131) (lf 9298276023513268551766) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643749955258445950812216) (lf 8560262104693537964044) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1946378259) (lf 107212853379100) (lf 115461874925636) (lf 1946378259)) (node (lf 516143) (lf 1008905279020367912) (lf 516143) (lf 516143)) (node (lf 141302345474265) (lf 12616982588) (lf 141302345474265) (lf 141302345474265)) (node (lf 2105583) (lf 8117513229723985657876) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1597587) (lf 3195179) (lf 118755041148964) (lf 1597587)) (node (lf 88859811120685952419553314) (lf 878301994975412276) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 51132458639373) (lf 16107044936) (lf 51132458639373) (lf 51132458639373)) (node (lf 136355549880550) (lf 7305658325498614562824) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 7453250302387237781643) (lf 3391829) (lf 111062083518506) (lf 7453250302387237781643)) (node (lf 1482805) (lf 1135024766928781398) (lf 1482805) (lf 1482805)) (node (lf 102762974726246480931749908) (lf 9298239976024551850036) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727597867123) (lf 828739301008506892) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161436819) (lf 3408249) (lf 111063023042616) (lf 14161436819)) (node (lf 16711622839) (lf 10469670940) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057755) (lf 1004403881369075724) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058409375531192) (lf 990873288056274964) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 8043618171440365453450) (lf 107214866432040) (lf 990899677946413124) (lf 8043618171440365453450)) (node (lf 97926681115943860034904130) (lf 138546787188776) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876163) (lf 14966931530) (lf 1876163) (lf 1876163)) (node (lf 17249050849) (lf 11140382756) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 10000375941) (lf 3473719) (lf 7231952430489609371686) (lf 10000375941)) (node (lf 57728185999397) (lf 1116999922186387510) (lf 57728185999397) (lf 57728185999397)) (node (lf 12322920488879339945998) (lf 138552290541646) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727060930661) (lf 8117369107938839773192) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 702640716170477700) (lf 3539291) (lf 846774594265645106) (lf 702640716170477700)) (node (lf 64325255864341) (lf 918813493921382416) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061571222) (lf 1080976068271767624) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 112434676557187076642734132) (lf 97865930522636) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12147990677) (lf 3441023) (lf 1044936275868319800) (lf 12147990677)) (node (lf 103916399583387) (lf 9298077833243826683932) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718491165) (lf 122608834625572) (lf 68725718491165) (lf 68725718491165)) (node (lf 16846250171) (lf 801722105317441556) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572230805) (lf 136352529055784) (lf 115462277578826) (lf 121506572230805)) (node (lf 98531217821732469624815622) (lf 1135024762163740712) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 1826932) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 972875381952888868) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3178821) (lf 8560172046994641551398) (lf 11208351879)) (node (lf 61026049810471) (lf 119859854393416) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438002440724053245970) (lf 138553498501216) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194343) (lf 107761266884616) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706443) (lf 3228003) (lf 120958225186866) (lf 13892706443)) (node (lf 1499191) (lf 6715425569931664982032) (lf 1499191) (lf 1499191)) (node (lf 12691900407449987498068) (lf 1008918473160163404) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16577781943) (lf 882782500026875916) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659209) (lf 107212048072720) (lf 8117513251714218213436) (lf 10134659209)) (node (lf 68723570810909) (lf 14362001448) (lf 68723570810909) (lf 68723570810909)) (node (lf 1135028616763637916) (lf 1004410480989077554) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 139105067049149) (lf 7969876226739257507860) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 221207) (lf 13825761358) (lf 120960775323736) (lf 221207)) (node (lf 57730333745221) (lf 100067638165556) (lf 57730333745221) (lf 57730333745221)) (node (lf 6912794663) (lf 666607514057605128) (lf 6912794663) (lf 6912794663)) (node (lf 3440913) (lf 891816085010481188) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 108859436351524) (lf 1138821)) (node (lf 1368227) (lf 16913031292) (lf 120954064568412) (lf 1368227)) (node (lf 8043708269824413548682) (lf 12482838586) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66527500509225) (lf 891787497707962376) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5033271307) (lf 3391821) (lf 1044926380800540710) (lf 5033271307)) (node (lf 63225878437907) (lf 117660831105108) (lf 63225878437907) (lf 63225878437907)) (node (lf 51133264076869) (lf 7600977391653600460852) (lf 51133264076869) (lf 51133264076869)) (node (lf 8255348851) (lf 990866692597579784) (lf 8255348851) (lf 8255348851))) (node (node (lf 1812111379) (lf 3457393) (lf 846777892263657528) (lf 1812111379)) (node (lf 31339772813353) (lf 981870486713860124) (lf 31339772813353) (lf 31339772813353)) (node (lf 138003407855819) (lf 9298276037806919712880) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775456473) (lf 990868891620835340) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3959644179) (lf 1008913529384468508) (lf 13154222148) (lf 3959644179)) (node (lf 17181409464) (lf 1008906378532012072) (lf 17181409464) (lf 17181409464)) (node (lf 140752589668568) (lf 1004411581708681284) (lf 140752589668568) (lf 140752589668568)) (node (lf 2056415) (lf 972858891157831700) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1409359877) (lf 3359023) (lf 127550597431332) (lf 1409359877)) (node (lf 819750800901554310) (lf 963877534721294388) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793849541) (lf 13690896460) (lf 121509793849541) (lf 121509793849541)) (node (lf 8255283307) (lf 8560036922513145774088) (lf 8255283307) (lf 8255283307))) (node (node (lf 42333143932939) (lf 3424599) (lf 127554758180906) (lf 42333143932939)) (node (lf 64325255864371) (lf 1135026965952036954) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038939215151174) (lf 927841584434233398) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727329415221) (lf 909804095509135372) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 46731190509587) (lf 3506553) (lf 115461069619256) (lf 46731190509587)) (node (lf 2039993) (lf 131951865233436) (lf 2039993) (lf 2039993)) (node (lf 51133398294557) (lf 1004403881905946644) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615707) (lf 7231871355800711905300) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129505521677) (lf 112163272884264) (lf 111063962566726) (lf 51129505521677)) (node (lf 97926681115943859833552900) (lf 1080976068271767592) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 14967046232) (lf 1892547) (lf 1892547)) (node (lf 2105593) (lf 91267250044964) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1105927) (lf 3277113) (lf 8560118003799113007142) (lf 1105927)) (node (lf 1400875) (lf 927848738104918074) (lf 1400875) (lf 1400875)) (node (lf 131405532717199) (lf 16107044948) (lf 131405532717199) (lf 131405532717199)) (node (lf 13429734148749317144652) (lf 7231952413996934955016) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 918820095354028164) (lf 3293533) (lf 7453376416366379712562) (lf 918820095354028164)) (node (lf 64324987297813) (lf 98965710602256) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287348821) (lf 117653516222536) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147479) (lf 101164465455116) (lf 8121147479) (lf 8121147479))) (node (node (lf 3691175955) (lf 1597475) (lf 107764756545596) (lf 3691175955)) (node (lf 138001260109995) (lf 8265123215508996046876) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709890977949) (lf 122609640030244) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727732084845) (lf 7748461254658811691028) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 103914386137229) (lf 12080021539) (lf 13556875338) (lf 103914386137229)) (node (lf 127007486173319) (lf 1135030259721961512) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315693605) (lf 14966227052) (lf 7315693605) (lf 7315693605)) (node (lf 3178761) (lf 97864319909924) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 8560181054193896308774) (lf 13356032135)) (node (lf 11745452199) (lf 138551552344136) (lf 11745452199) (lf 11745452199)) (node (lf 133605361344659) (lf 810743595270570030) (lf 133605361344659) (lf 133605361344659)) (node (lf 16040943791) (lf 882780301540491272) (lf 16040943791) (lf 16040943791))) (node (node (lf 7600842263877932630150) (lf 3178857) (lf 7969939293626715226162) (lf 7600842263877932630150)) (node (lf 93696104730989123407855654) (lf 810727103401459728) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711885015) (lf 8265123241897275113548) (lf 16711885015) (lf 16711885015)) (node (lf 66528440393833) (lf 891789699818504204) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14563860617) (lf 1135014318145765392) (lf 8560280145480326545468) (lf 14563860617)) (node (lf 12685107381) (lf 16643981352) (lf 12685107381) (lf 12685107381)) (node (lf 778327) (lf 122607492825138) (lf 778327) (lf 778327)) (node (lf 1153060609606779068) (lf 108861583835156) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 778263) (lf 688195) (lf 127558113624156) (lf 778263)) (node (lf 12101532535098123534344) (lf 113261777895476) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15638257831) (lf 6789068426640514777096) (lf 15638257831) (lf 15638257831)) (node (lf 3178773) (lf 1044938474622779428) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138823) (lf 3309861) (lf 14496235556) (lf 1138823)) (node (lf 10773132748219717271556) (lf 918841538044854318) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1679437) (lf 123157785346106) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205487591464) (lf 1044909887320260616) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10403029131) (lf 3457359) (lf 101166478721066) (lf 10403029131)) (node (lf 102816619602099) (lf 123158389325908) (lf 102816619602099) (lf 102816619602099)) (node (lf 48933972254741) (lf 8855355988668131672116) (lf 48933972254741) (lf 48933972254741)) (node (lf 7718199347) (lf 7231790286609372577804) (lf 7718199347) (lf 7718199347))) (node (node (lf 10134659219) (lf 3539315) (lf 7748515317645549535288) (lf 10134659219)) (node (lf 1405154423445291048) (lf 1134992876326158364) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 9224371956933029675210) (lf 1004406080123928584) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956185273) (lf 801722100888141844) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537361547) (lf 1335336) (lf 8560235113882099269700) (lf 10537361547)) (node (lf 614467) (lf 112155286896680) (lf 614467) (lf 614467)) (node (lf 876647) (lf 14966882372) (lf 876647) (lf 876647)) (node (lf 8658067577) (lf 1044916485195890708) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2483134469) (lf 3162419) (lf 93469628776486) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 107214598111286) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120960038027460) (lf 131955086458956) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040943819) (lf 93467615510536) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887797112474035109892) (lf 3211609) (lf 1044928579823796266) (lf 9887797112474035109892)) (node (lf 29140480991253) (lf 1117024662070427760) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415315) (lf 9150666024534118629430) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528306045013) (lf 76973598867468) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10182981046450943836164) (lf 3391869) (lf 12348915768) (lf 10182981046450943836164)) (node (lf 32439015923739) (lf 810733700471226396) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057749) (lf 1004418175557320724) (lf 68725987057749) (lf 68725987057749)) (node (lf 8255135803) (lf 747678909788897300) (lf 8255135803) (lf 8255135803))) (node (node (lf 51131384569869) (lf 117658683621416) (lf 127556637229126) (lf 51131384569869)) (node (lf 1026932878448541828) (lf 117653516222504) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925283) (lf 15570108479) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 11408850980) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617368583) (lf 3522875) (lf 7969840207837843128358) (lf 2617368583)) (node (lf 10994736881380117200906) (lf 1008913531397734458) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1071978770998018190) (lf 131955757547606) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1957999) (lf 828737105475076104) (lf 1957999) (lf 1957999))) (node (node (lf 5301739535) (lf 3408225) (lf 8560181060790966075442) (lf 5301739535)) (node (lf 101716973740181) (lf 112159850332176) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526963769431) (lf 138546787287112) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986667575) (lf 7969840193544191967244) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237127) (lf 13087408144) (lf 891816088097570876) (lf 1237127)) (node (lf 1126003273486450858) (lf 11677319208) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 139103322218701) (lf 14966636582) (lf 139103322218701) (lf 139103322218701)) (node (lf 68727329366077) (lf 103364025614356) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 846763051944411276) (lf 12215148598) (lf 8560280153176907939914) (lf 846763051944411276)) (node (lf 1035945575395639430) (lf 11677532206) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241477) (lf 6789032397843495747592) (lf 15638241477) (lf 15638241477)) (node (lf 3293449) (lf 909828284765110308) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40133315338247) (lf 3260743) (lf 115459861659686) (lf 40133315338247)) (node (lf 16040452263) (lf 963882483530252364) (lf 16040452263) (lf 16040452263)) (node (lf 1089990970752647314) (lf 95663149350958) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1974385) (lf 111059801817096) (lf 1974385) (lf 1974385))) (node (node (lf 10035172900632860393480) (lf 3309929) (lf 972875383832248370) (lf 10035172900632860393480)) (node (lf 101717107957911) (lf 819734302656217104) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398278219) (lf 981902372551442516) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926621122649) (lf 909804097791148044) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 14564139157) (lf 10469531676) (lf 108864805060676) (lf 14564139157)) (node (lf 139100906021045) (lf 819754091852234792) (lf 139100906021045) (lf 139100906021045)) (node (lf 1827031) (lf 12348547128) (lf 1827031) (lf 1827031)) (node (lf 1056887) (lf 111060607123476) (lf 1056887) (lf 1056887))) (node (node (lf 1826971) (lf 14631067738) (lf 15570206824) (lf 1826971)) (node (lf 58829979639883) (lf 123157382692916) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781927) (lf 7453151213295266594824) (lf 16577781927) (lf 16577781927)) (node (lf 3293461) (lf 13153894436) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 286725) (lf 3490077) (lf 107759387836452) (lf 286725)) (node (lf 2214830097) (lf 16107044899) (lf 1044950570056351826) (lf 2214830097)) (node (lf 120410416455883) (lf 12214403126) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129454243881) (lf 666607518889443336) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9740205152082650513412) (lf 3457353) (lf 11141021734) (lf 9740205152082650513412)) (node (lf 1974447) (lf 1135019269370642508) (lf 1974447) (lf 1974447)) (node (lf 48933972369429) (lf 918833285130944564) (lf 48933972369429) (lf 48933972369429)) (node (lf 1657395039200723048) (lf 9127690248) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 79724190736521) (lf 3260781) (lf 7305757431078695960632) (lf 79724190736521)) (node (lf 135801968418983) (lf 783712100156768284) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357895706) (lf 1135030259721961556) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66527500640313) (lf 9396125708) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 118759605059720) (lf 107212853280796) (lf 7969903274725300846660) (lf 118759605059720)) (node (lf 1135011022429913244) (lf 98961684070440) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 106390194929471084095537184) (lf 122607895412792) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 115457138689183988937637950) (lf 9932996628) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1335435) (lf 3326247) (lf 990907372917112868) (lf 1335435)) (node (lf 1368103) (lf 1008913530592428078) (lf 1368103) (lf 1368103)) (node (lf 51132458688525) (lf 14362001480) (lf 51132458688525) (lf 51132458688525)) (node (lf 1117024664621465828) (lf 6789149491433807593480) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11476885643) (lf 3277139) (lf 8560172049193664806954) (lf 11476885643)) (node (lf 8929043885775664726162) (lf 1008923977362178134) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 1080962874132299828) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 747674506507878412) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161207443) (lf 3342709) (lf 108863999754296) (lf 14161207443)) (node (lf 136901614297269) (lf 10469572636) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810525) (lf 1004418174752014344) (lf 1810525) (lf 1810525)) (node (lf 1153058410315055288) (lf 9932406804) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12550627467) (lf 107214463729704) (lf 972885279436898372) (lf 12550627467)) (node (lf 1728707) (lf 123151745351720) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 1004418178912763974) (lf 1892581) (lf 1892581)) (node (lf 8657969249) (lf 882796790993436708) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 9463472261) (lf 3375413) (lf 8560090982201348735014) (lf 9463472261)) (node (lf 57728185999399) (lf 981891933365026870) (lf 57728185999399) (lf 57728185999399)) (node (lf 120960037978252) (lf 123159127523406) (lf 120960037978252) (lf 120960037978252)) (node (lf 68727060930667) (lf 97865662087176) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 112709673787525) (lf 3440987) (lf 7969840214434912895026) (lf 112709673787525)) (node (lf 64325524332597) (lf 6641530507245635469328) (lf 64325524332597) (lf 64325524332597)) (node (lf 135804116066455) (lf 963882476215304264) (lf 135804116066455) (lf 135804116066455)) (node (lf 112434676557187077582258228) (lf 747674511742386188) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10537312403) (lf 3359103) (lf 972878682367131704) (lf 10537312403)) (node (lf 103916399648939) (lf 918820091528314908) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718556749) (lf 122607894986788) (lf 68725718556749) (lf 68725718556749)) (node (lf 16846315739) (lf 97866467393556) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736230924) (lf 123158389325864) (lf 990900777458040902) (lf 85837127663781805736230924)) (node (lf 56630687948871) (lf 138546787287080) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876069) (lf 1826924) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 909824986230177828) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134560903) (lf 3326269) (lf 107763280150566) (lf 10134560903)) (node (lf 1053944578863022218) (lf 5637734435) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 63228026200147) (lf 138553095848026) (lf 63228026200147) (lf 63228026200147)) (node (lf 7449927727) (lf 8560136001704948105224) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745239183) (lf 3539297) (lf 909824989048946738) (lf 11745239183)) (node (lf 101167217918100) (lf 131951059927056) (lf 101167217918100) (lf 101167217918100)) (node (lf 66526963769417) (lf 927853679062138956) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577880279) (lf 7969876222341210996748) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159239) (lf 107212047974416) (lf 127555966140476) (lf 12282159239)) (node (lf 33539064504349) (lf 13690830888) (lf 33539064504349) (lf 33539064504349)) (node (lf 1008927827197264028) (lf 14966669354) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 114852675792889672658288700) (lf 7305793440084505690132) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270363) (lf 1597512) (lf 127557442535506) (lf 270363)) (node (lf 57730333745223) (lf 123156980039726) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 8559919828922833928200) (lf 7047274567) (lf 7047274567)) (node (lf 3326221) (lf 1044936275599491108) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 548875) (lf 3473695) (lf 972886377069330468) (lf 548875)) (node (lf 319523) (lf 16644333688) (lf 1044953868591235160) (lf 319523)) (node (lf 120410282221707) (lf 131953610063926) (lf 120410282221707) (lf 120410282221707)) (node (lf 66528037642313) (lf 828737101985251336) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 79174032212100) (lf 3260747) (lf 8560280133385698639910) (lf 79174032212100)) (node (lf 1466419) (lf 1008919579315667022) (lf 1466419) (lf 1466419)) (node (lf 64327135158341) (lf 1008905279020531764) (lf 64327135158341) (lf 64327135158341)) (node (lf 140753663541480) (lf 972852294088065032) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 79724123619464) (lf 3375473) (lf 7969840217733447778360) (lf 79724123619464)) (node (lf 1107986675685179542) (lf 927827290380107804) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 138003542139083) (lf 9298167939321234718810) (lf 138003542139083) (lf 138003542139083)) (node (lf 113643491687329514818043960) (lf 972854492574449676) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1946378251) (lf 963877533110681628) (lf 118760409858116) (lf 1946378251)) (node (lf 1548473) (lf 1080962874132037672) (lf 1548473) (lf 1548473)) (node (lf 1153045214564942040) (lf 12617244732) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2105567) (lf 8560235087493820203028) (lf 2105567) (lf 2105567)))) (node (node (node (lf 7158066364012550996100) (lf 3244331) (lf 1044956066809085988) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 107214463893556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551661581) (lf 16643981384) (lf 59928551661581) (lf 59928551661581)) (node (lf 136355549880548) (lf 91268592222216) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 1155085) (lf 3424597) (lf 909820591002435626) (lf 1155085)) (node (lf 33538930286643) (lf 1008926174237950042) (lf 33538930286643) (lf 33538930286643)) (node (lf 102762974726248130400518164) (lf 918834384642572342) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528306159701) (lf 846753699786424332) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 7748434236364146507923) (lf 3424633) (lf 8117477220718175928376) (lf 7748434236364146507923)) (node (lf 1515701) (lf 117658213859356) (lf 1515701) (lf 1515701)) (node (lf 53332555816989) (lf 9396019212) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056315) (lf 1044916484390027284) (lf 2056315) (lf 2056315))) (node (node (lf 1286173) (lf 10939334696) (lf 1044942872938086468) (lf 1286173)) (node (lf 97926090784102505085681668) (lf 927853678659469352) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876131) (lf 14093639762) (lf 1876131) (lf 1876131)) (node (lf 2105597) (lf 972868784883023908) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13221601413) (lf 3522871) (lf 7305739406784581795878) (lf 13221601413)) (node (lf 57727112224777) (lf 1135014320695902262) (lf 57727112224777) (lf 57727112224777)) (node (lf 12322920488879339913230) (lf 14362001492) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727060930637) (lf 8560090965708674318344) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7526974222789667537028) (lf 3178845) (lf 107764085456946) (lf 7526974222789667537028)) (node (lf 33538661720085) (lf 79170474672144) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061472918) (lf 1117004865827602504) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 8560090967907697573900) (lf 2023543) (lf 2023543))) (node (node (lf 12147925125) (lf 3473791) (lf 1044936276405190712) (lf 12147925125)) (node (lf 138001394393259) (lf 981870486714220572) (lf 138001394393259) (lf 138001394393259)) (node (lf 105181121531399715726983244) (lf 516132) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16846119099) (lf 6936804515414115024916) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914386186381) (lf 138549404860456) (lf 118760812511306) (lf 103914386186381)) (node (lf 98531217821735768159698950) (lf 1008926169741606952) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047258149) (lf 1004421478253002834) (lf 7047258149) (lf 7047258149)) (node (lf 3482023) (lf 990889780730806308) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355835527) (lf 3195205) (lf 882796793678037030) (lf 13355835527)) (node (lf 11142328850567594852390) (lf 123158389325896) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102158438020455122562727954) (lf 136355548954736) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194319) (lf 7748515291257270468616) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222791) (lf 3260771) (lf 127555295051826) (lf 11745222791)) (node (lf 31339772796967) (lf 6862999522521609830416) (lf 31339772796967) (lf 31339772796967)) (node (lf 12691900403601495457864) (lf 1080976068271833164) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16577650871) (lf 882782500563746828) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416376981) (lf 963877532305375248) (lf 8117540273311982485564) (lf 12416376981)) (node (lf 1423205656064114740) (lf 14630469672) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1135030266232406172) (lf 11946156082) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 141304224522429) (lf 8117450179329202356244) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 221199) (lf 13826023502) (lf 127557845188696) (lf 221199)) (node (lf 48933166948361) (lf 102266661453876) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040927463) (lf 6124985639985762959368) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 12616957988) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 13556596772) (lf 1204357)) (node (lf 1400995) (lf 878300895061114926) (lf 127551134335080) (lf 1400995)) (node (lf 8634004080183119200394) (lf 112162668904506) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807751488355205487820840) (lf 9127100424) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 2885902347) (lf 3359055) (lf 97867943788586) (lf 2885902347)) (node (lf 92487031319406406334308386) (lf 119857706909780) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 64327672078421) (lf 918833285667848244) (lf 64327672078421) (lf 64327672078421)) (node (lf 7852679251) (lf 1044909887589253128) (lf 7852679251) (lf 7852679251))) (node (node (lf 3422724115) (lf 3482023) (lf 846777892800528440) (lf 3422724115)) (node (lf 66524279136309) (lf 1008892084880736284) (lf 66524279136309) (lf 66524279136309)) (node (lf 120410684874907) (lf 122604673597448) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775456441) (lf 1044912086612508684) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3959644171) (lf 1080971123422527516) (lf 13154287684) (lf 3959644171)) (node (lf 1597507) (lf 1135007169977434152) (lf 1597507) (lf 1597507)) (node (lf 843877) (lf 1004413780731969604) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 8560280123490093989908) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2483101701) (lf 3457327) (lf 127551134302244) (lf 2483101701)) (node (lf 1035927981531652258) (lf 1080971125033140276) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 112713566560397) (lf 117661435084876) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742795) (lf 747672312182259720) (lf 7315742795) (lf 7315742795))) (node (node (lf 15944059559941) (lf 3473751) (lf 11409391658) (lf 15944059559941)) (node (lf 33538661834789) (lf 1080987068958376032) (lf 33538661834789) (lf 33538661834789)) (node (lf 103367511432038939215151126) (lf 1008906378532257846) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727597867109) (lf 9395535884) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 46731190509573) (lf 3187075) (lf 118759604551736) (lf 46731190509573)) (node (lf 1531963) (lf 136349911810076) (lf 1531963) (lf 1531963)) (node (lf 51133398229021) (lf 1004410478975811604) (lf 51133398229021) (lf 51133398229021)) (node (lf 8389615675) (lf 91269397528596) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537050976269) (lf 113260637044776) (lf 115462009143366) (lf 33537050976269)) (node (lf 125907840311429) (lf 1135019264605519912) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892515) (lf 14764703807) (lf 1892515) (lf 1892515)) (node (lf 17248952545) (lf 828755793682972708) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1543577607) (lf 3359035) (lf 828753598149492774) (lf 1543577607)) (node (lf 58827831894059) (lf 107214866645050) (lf 58827831894059) (lf 58827831894059)) (node (lf 1071978770998051014) (lf 16643981396) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13429788193594314408012) (lf 101164197019656) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 918820095555379332) (lf 3342685) (lf 108863597101106) (lf 918820095555379332)) (node (lf 93091568025198314593337380) (lf 100065222246416) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106603593) (lf 123151745450056) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121147447) (lf 8560117989505461846028) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838659603) (lf 117660831105059) (lf 8560172059089269456956) (lf 5838659603)) (node (lf 138001260109979) (lf 9298140883638609985564) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103053766861) (lf 14966161444) (lf 139103053766861) (lf 139103053766861)) (node (lf 68727732084829) (lf 8117396136133673811988) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 121506572181645) (lf 12080930868) (lf 13556940874) (lf 121506572181645)) (node (lf 1035945575865442498) (lf 1135039055815114792) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852564549) (lf 5460866824533992112136) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 846777889042399268) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7305658333200028598407) (lf 3342661) (lf 891803993469665318) (lf 7305658333200028598407)) (node (lf 11745452175) (lf 927853686511222860) (lf 11745452175) (lf 11745452175)) (node (lf 1089990970954113218) (lf 7527082325669036064814) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16040911055) (lf 108860778528776) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 3211625) (lf 8560235103986494619698) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 7896017190651223769104) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711950553) (lf 9298140910026889052236) (lf 16711950553) (lf 16711950553)) (node (lf 66528440393817) (lf 111060070252556) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 14564139159) (lf 107212853018652) (lf 990895279899902012) (lf 14564139159)) (node (lf 12685107357) (lf 16912449576) (lf 12685107357) (lf 12685107357)) (node (lf 778319) (lf 1004406083345154104) (lf 778319) (lf 778319)) (node (lf 139104999932092) (lf 8117459186528457113620) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 86441664369572614215221262) (lf 1597524) (lf 14764834908) (lf 86441664369572614215221262)) (node (lf 12101532535098123517960) (lf 12080283700) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16040911047) (lf 6936642379230459625480) (lf 16040911047) (lf 16040911047)) (node (lf 3195157) (lf 103361878130724) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204359) (lf 3326245) (lf 14764703780) (lf 1204359)) (node (lf 10773348927599102173218) (lf 927848737299611694) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 51132458688581) (lf 131953878499386) (lf 51132458688581) (lf 51132458688581)) (node (lf 108807751488355205353373736) (lf 74774038741000) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11476770955) (lf 3490127) (lf 8560118005998136262698) (lf 11476770955)) (node (lf 100617462112403) (lf 131954482479188) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327403610133) (lf 9298077846437966217268) (lf 64327403610133) (lf 64327403610133)) (node (lf 111830139851395719213236274) (lf 81373255860236) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10403094675) (lf 3178869) (lf 8117450199120411656248) (lf 10403094675)) (node (lf 11511308765289750364200) (lf 95667980976156) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 8191345281055680184474) (lf 1004410478170505224) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956054201) (lf 828743699055018004) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12550643867) (lf 548904) (lf 945863681672626244) (lf 12550643867)) (node (lf 680003) (lf 113254932742184) (lf 680003) (lf 680003)) (node (lf 942183) (lf 1004418178778546244) (lf 942183) (lf 942183)) (node (lf 8658067569) (lf 765703198936973348) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630618117) (lf 3195187) (lf 765703203903062054) (lf 4630618117)) (node (lf 31338833174565) (lf 918841538581725238) (lf 31338833174565) (lf 31338833174565)) (node (lf 990904631520952460) (lf 136353133035596) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040943787) (lf 8560054936911655288840) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321394720907) (lf 3277145) (lf 7231952437086679138354) (lf 86321394720907)) (node (lf 64324987412517) (lf 1135039060579942512) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748119) (lf 918836583665827898) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528305913909) (lf 6789149493632830849036) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10182981059645553156114) (lf 3416479) (lf 12348981304) (lf 10182981059645553156114)) (node (lf 67623924949035) (lf 918820090991411228) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555767837) (lf 122605479559188) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599027) (lf 93468420816916) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127537679366701088780) (lf 117660831105064) (lf 13288439878) (lf 85837127537679366701088780)) (node (lf 125357547602052) (lf 119852807913512) (lf 125357547602052) (lf 125357547602052)) (node (lf 1990851) (lf 15570108511) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 828760191729549348) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764852231) (lf 3178813) (lf 8117414160427787976742) (lf 4764852231)) (node (lf 102816082649227) (lf 1080971125435793466) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092016033906830) (lf 136353804124246) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211051) (lf 828737106011947016) (lf 7584211051) (lf 7584211051))) (node (node (lf 3154239499) (lf 3440993) (lf 891810590539431986) (lf 3154239499)) (node (lf 103915996995733) (lf 113259361976336) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526426882121) (lf 1008923970718318664) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130803) (lf 7305793435686459179020) (lf 16712130803) (lf 16712130803))) (node (node (lf 1499287) (lf 878297594512916496) (lf 111063291478076) (lf 1499287)) (node (lf 1126003273486450842) (lf 12080021544) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123709890863261) (lf 122606687518758) (lf 123709890863261) (lf 123709890863261)) (node (lf 68727329235005) (lf 7748479269057321205780) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 990878240020267148) (lf 12214362166) (lf 990902975944425546) (lf 990878240020267148)) (node (lf 8486466157489704943750) (lf 112161863598126) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15571132612) (lf 7231754255613330292744) (lf 15571132612) (lf 15571132612)) (node (lf 3326217) (lf 12348489764) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40134926016521) (lf 3293511) (lf 118758396592166) (lf 40134926016521)) (node (lf 16040452239) (lf 981896882039767116) (lf 16040452239) (lf 16040452239)) (node (lf 8929206034056095482002) (lf 819754093060210740) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 62129856946281) (lf 115457848393736) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1224988445433233416) (lf 3342697) (lf 990889782341763122) (lf 1224988445433233416)) (node (lf 135802102669491) (lf 918813493921644560) (lf 135802102669491) (lf 135802102669491)) (node (lf 67626072694859) (lf 1117010363385823316) (lf 67626072694859) (lf 67626072694859)) (node (lf 70926621122617) (lf 115458116829196) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 14564139145) (lf 13087506460) (lf 891820485607211076) (lf 14564139145)) (node (lf 139100906021021) (lf 837768490630152232) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827023) (lf 12348809272) (lf 1827023) (lf 1827023)) (node (lf 1056879) (lf 115458653700116) (lf 1056879) (lf 1056879))) (node (node (lf 1237135) (lf 14631329882) (lf 950380) (lf 1237135)) (node (lf 99740291233317385855918146) (lf 131953475846196) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15503777959) (lf 81372987424776) (lf 15503777959) (lf 15503777959)) (node (lf 3326229) (lf 945863679390810148) (lf 3326229) (lf 3326229)))))))
set_option maxRecDepth 524288 in
private def p38985 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13645e443bf80960efa9bfc57d0af213e29bec5f50c554dee336866b0b894de60af8308a6ef237c497c931125d4dd62b882090a7e161a9b9ce671bce06dc70253718bea189a9b7c27504c54db67b991a7090e467a9b5cf99235a124490250898f161e443b850718732010c0a09319076511ee354847a9e7b3cf4844849120e111ee096847aa6d30e9432285c4a6cf013493153658b6a008c11d536383f206029b0c6390126169412d88f3106721a4419535f9c5237bc0db8ddaa6bb08040c0535b83024d660fc81e0a6af048c23e5355a69e4d4a12fc2ab005e097c0d38360a6a701a411d53518af615f423b534f8bfa17e43cd429984260a629a6c3a7024611ea9a5c74506bd4d269a48f2909123cb29a4c4a30922409a9a3c7af07294d161d3847aa687179c02d861b2683021c99fc8fd0fbb23643ee533d82be0c3a99dc3a30be60f6a99cc2150bea08da928c383072920d69288834a66f036c13953358b4a08c43e688f2a6671d141b05331833e078a789c6450156099a77ec79d0d761d9a77dc5cd0c353bb625984ee875f0e641d74ee98422024c12e45958f6e1652770cee11dda3ba42108f129ddb3b8477d841f1dd93bee2128ee19dfa3bec2158ee0a65f1e443c4872aa65b1e7c3b351ab82c21332213c427084646aa995c03f26494ca60fc8182a64f084404c825ca64b174c1da482b885e174c31c83990422024c01f825d10560ed243ac8d910e94c8e0fc8186a643046402082d5092649c498fd26702814c7646c87fca6371a34345879aa63321dc3ffc8690ffd37a6215842d1bd14c5e2d885b30ea14c562d485ab0ea148be2ff922ea62704e40e0531189c6161a22dc57901d2116a987c7bb07294c363dd8592a6171ebc3ba53098cca0e3406d8270a60f15c43d38588a60b174401b9292a60717443ae8658a603175431c821101264a6c12d92ffa49e205297ed2d90f521e6a97dc7bb24b94be638b871d0f354bde04c825a907b24dc41e52f581d2043a979d2f3049609147d352f3a09a09047ec52f1a5e246542eb91fea5e317442e99196a5df04b423f42f787160bda976c7d710dd4bae01c83b0a5d30bec91752e7a31e10bc78052e581421052971c1a1033a1052970c949106906fe2b88589037e4b7e46e92dd927e200a96dc161030d4b663a0873f0b89035e2978c3881a7034c00a80d68473085411c52d78142105a917c215245d4b5696991952596460a969d2d30846108478352d3a3aa10bc77b52d18482408a967c7430ab61dd25f2cae3050a2f92966c1930a0d4b2e21484211dc54b263328686a58f19941148272a4b315fc0799258a58b028420c52c39cda3a1c2178de2a5834b048ca842d1e0d4b0621584311dc54afe78191f7085e4642471c8e511c54af6026811d005d4aee0af8329030d4ae639e819906854ade2bd874f0f354ad6354812d054d4a7e2d2929f0cb14ace16084a7022e050a958c5cf04454abe2f6806107994ab640b87d792721f5a955c04d03aa0542954c05b010d1cb60d784fb0ea615b2394c72d0f161ca2953c7ab0ee14a964828818a547093c11052a18eb610c432c529f920224dc474529d8eb61294365529b841a00f411252998c6e195294bc047021a034294ac1af02854a4e106929185a20892947c6390ca94a363ae8598a51703340e48204a5130ec432c928790e224164948904a50b19f4146528385a249fe3ae86ca905749fc41547c78f8e248c36552818dde05ac186488b911649fe49b886ca4fb007400a808ea4f7222c49b8814a4f305b410252778bae010c25383b4a4eb1a9c3a782a8a4e7124c08c8142a4e3176416a8224a4df1bbc0b584cca4db08240fb85871016252446d526b873e1a5c08c846ea4d3050c933c81b0ff724343fd43bd809e0ef2932c711109225244955263813e033292ec5790b29196e38a871b0f35195e1d2925c8b33196c2cc8656a4c305bc102525f8c6e109432c525d8c8a02ac20b52578e9a0d72003c007000a495a08fc09f04ea099208ec11f023a081292dc83d126e247a92cc67908b51de62bf867908bd0eee1d083ba8eef1ddc3c48778a4af1a6414c525582be0c940c048278afe116a3e6c7cd104d21fe46c887ea487490c41552538f0e1a1c4a392519292243a43cc93711150f061d083c08f7f1efc43c4fbb8c7218dc7dd524f926e20aa926c1610409492e428831e914f1f1c45352498bce0f2a47bc61b0f871f0c47b487b8f8621ea41fc3a1077d208e4118939107d1f2e3e58830a48f1964922c88b248724dc48052418f3e1a1a91fc03700663ada448c12102a11f2e3e58890a47b1e8c3864821926e2082420c841105f24a4417523b8bd2186a91cc12302a148de47087ef922e1fba91ac16502d200ba0b1c16702c600ba919c15d02b600ba918c74303421482917c075047548b62bd840708b51f4642b894912751f3e33287a70ae6036c105858911b623843e887cf11861fbc48a8507020210a4342522b85ba0484153522988563a0a911c15f030d48860ce81a1083108861068220855f488415792231fee0ac486642af858e0abc1618fd4a44f118c53e52258f12067c1af5223856a0b2c7e05221a1823f7c15b910aa43f01b40388204a433013c90c521d809a054290dd21b243a00cc01b8e9aa43b486c6f6803d1bad486e01a803b0082376290cc4370781) (q (ReplayFast.packedGroup 6 0x4f569aa808ea7a7064c39a93d188c614129e7c55108ed4f362c493cb91c624629e4c8970fd14f1e3348272a78b17d49a953c38bba4f062f9862aa77f040c48d8686a77b070c08287ef10094eee4538872a7731cd428253b783fe061a9d2c769271b248c46e538ba7664e1691b8102a6df20cc408536d888e11042038568a6c323b446d535580ca019c102534383ee23c299bc1010d0a246e3f9891aa65719bc22e53258bae4e92990c66f0d1d4c4606e8102a61b1e842a28586a5ef245434252eb90ba239a966c12d0d520aa2960c013003e054295fc7670ba21da212fc21904bd4a2e026928aa56708449b0526d8ae249b2944c39925111f3e29587cea5631b549c552a187d64d0a94ec21526a906fe10481bea52741a49b652838f4a4c42938c5d1253949262ec928292a717449504951a5824afa4a7c57b271925362b99384884f10a4213494b885e4caa4a4c21526dd251e1c69336927f15e4986493d841a4c8249cc399264924de1cc92ea926318ec97b49298ae64b3248bc39b24912396020927091b3176494948cb841a4ac2435c0432565047e10b811e843b083410e4271871a09c212cc21104b10976108825c84b7084412d45898ae216221e4c39b07910f361cd83cc85f30e2c17c4231841e08c2116c20f045908be107822e84e70e341394403873a100a17ac38b05e90d061c4834084df0e341374223841a088a10fc20d043d089610682248537084c14d429784260a5a1d8c39907610eb61cc83ac876b0e641da446d873e11b21e5c39b07950f3e1cd83ce88d30e7c2344471873e11c2235c39f08d5141e2b98506889b15dc22645038ae6140a405c86b10152176435885c909f21ac427483b90d620ea3f9c86b0fe507de47281f6900f2394403489f91ca227a444c8e511951fc647287f090d32394444486790d2219a40fc869103d1f9e43487e68fbf21a43ef484590d22112008c8d90021235646c88d49183236446047e591b21f92454c8d91151018e48b8062922b245c48a489d922e2272443c917110d20de48b8836915f24c445748b5926222d2442c9311109248e49f893c918b24fc46248ad927e22b244ac93f112923b64a488ec8f9325243e448c39292230a458c9491161225e4a4889690af252442b484992922122486c90d1245234e48688d2917f243445f4863921a218a42ac90d10a9234649488d0911b24a44464861925221823f1c9290fc522f649c88bc90a724e44294813926e204a3dec9370f79228e49b88a28f0f253c3c3491d92a61e1a479c94b0f0d23c64a8878691df25343c348ed928e1e1a34fc91d0d3d169647785a491d723b42d248e991d61692409c8e90b49204647985a4901f23c42d241f7902207da406c80f03ed202e40981f68fa720340fb47c9901607da031c7d300c500463e480108f8b1f1400847c18f8200423dec7bd0021200e10485710b12237449f88030322070449e87370ece236c4a4885705820d0a948c20d0ba24a421a1c38906850d161c483448a0b15cc28244b58aea12d225bc575096d12e62ba84b8889f15dc2274401873a1002202c39d08090ffe1ce83fe88df0e7c23745878ae2161a2c1c5710b0516162b88584a73f085c9cf43bf87420efa2cac5790b294d4e10a9352a35715f48d55369842e4da29abc3a726ad4ed61979250a5d317fc97453b384164c1a993c63b264d4b8e1d292e2a5cb0e9497252ef8d524bba962c3a5258949de1cc9276a537175494d5275843249d295cc38925714b5e1d292d6a55f0e6c95743bd87420ef29ccc5dd107d48c62ad923088bf15fc22f4261842e0982132c21704c9098e10b8262a4330e9490c451d8af614721dcc3a10771106e1d2841a882b0e9420a4413874a104a915c219245511662bf845888af15fc22b445d8afe117223bc3a708ed08ee10a823a846f085411b423d842a08f2133c21704cd0a8e10c82a2854f0864153447f874e11fa23cc3a708f108d610a823487bb0e8c1ee44d18afa1342267c57d099d13362be84cc8557086415542a584320a92154c219055109a610b826887bf0e8c1ef43db87460f6a1ebc3a307ad0f661d183d8882f0e9420b4419874a106223ec3a708f913262be84c8899715f426545258af61492290c57b0a41147e2bd851e8a4715ec2915221874a48822c8c5790b21163e2bc858e8b2715e42c9539587464e629b2c32d27294d461d393509e27085c78945c38b864d92937c57d24dd4ad610c92b4a76317fc11c53af839608129d6c04307654c6698c83b2a757046483847fd91b21ff40a04829926220a245cc8e51171212e498884aa7534e8436453a7833e07729d2c6c927470ecc9d0c87512493cf608b90709e733ce479e539f84ee028c132539da63a24929cdc5fd0bea1c929ccc0750bfe0f7a077c2190e8a1cfc15540eb81de03ac01743b387320eca9cbc5b5004608e29cac6e52727057c1865069a0d2121424f849b1ed541a68348493091e3db2834cf8b094e466223dc3a708f53ce69c98f39094e41a29c9c493091e3cd29c8c19103814e3e249919aa33b129c249919ca71b06a40718204a7171e942ba938508c6230c4628949127e236c459931103d212da9c4c7a509c614fc9ba93878412239c0e0880990d620229c2c1990e7a118c28253838e8a0d729a4d3491ffe3c8c24690028b1715c42c5538189c6) (ReplayFast.packedGroup 6 0x185aa9dc8170f8654eaad1c64b10255686a328222ab3f027c134559d812602eaacdc7c30c31566602d92acab2f19140558268ab2b00dc15f88caab2754bc938548ba916186aac8c63b080556162e582c12b09563e236958d914e21f2ac5c5cf289e232a956d2ad010d56269568220ab0f15dc07081f6a4cf045c15e9266ab0b1a64ab4558380222072ac0c0410592499aabfc5d5044a4a9492f557d803a033aabdc04d03ae4f72abcc051077555de04a9575903a1f9405e43c98bce0f22ab9c509258955c625d956f80d60f72ab6c0990c761012ab5c095017955a6380849f0d91559e40d890d0d8955960208140aac717741dc5561825a1aa4155555f80960f02aaec5dd0779556e4828652aab30874aabd54701752106001800504ba210414d55558a1215b2137c66504de554e41d891caaa31a6408b88430632553e0a0939d0d915536a2c80bcaa97024c05e554986723ba631c8ee8aa8f1f8c40c521d83ae4872aa2c7011801550e04f8260a4cf050493388caaa830fac2f3805b079954fe020953d8282499c111553b87c6179c77d553989764d32a9bc4bb2a6b17cc1ee5533844a54c6364952f921a206a421c2990ffa210aa96c6990d9154ae2ee952980a220faa93c5dd077d549691b94f0aa4705f4391552180d208d2a8fc6650d0954761c4873711d9546ea118220a8a31a9ca2855198e6e1da2a8bcf53227e0b547ef551580820872a89c6d509be1c22a88c7f50281514e0709452aa1f05840c1550d83de040aa85c0a501361102a5cc20b01ba52e42c5550981ba22dc458889d11b6113c3bf94f0aa0f00dc12585d9059654160439503a55a088aa80d2ed075d53fe0d5874f0a4152a63d094a8a9fb1ecc39354fb81c6039401754f9833a066ca7bc08d011600baa7ac19129e71cdc1a154678416519aa78c20b0b1553be36e815905f153b62a281c2a9d7212c42c54e9903e2042a73c545178d53962ed83b2a71b4e343b5416382c600bc14f830ca9c7245440252bd813e085c95e54e18a7214d468353e5a7ca161aa6fd4dd18ce14bc59c54dd8a5a151459854db8c1e2f628efc16b09a1476e36a870ca3133b842139189085e477a8d2c12b024e0812787d1db1e1e108c8d254d98c260fd2a6bc5410a8614ec5a954d5865e0602a69c19f06f60772a68c19f0409533e0cf8360a8f70994339947aa99b19e4079845ca997175c1d893a10d85527e0ac949ea6670dfc999534b833e4d2aa64c1930a6a4c4a97bc1fb273e0d82487c54d0c9e1e7c104943b25ee500a317c8ed121d18b631685a70c5d531605c94c4a98f0374a62c2072876530e91b8100a8bb517408054c1808e0332a5dd4bb034a0a8aa5fc059046152ee95a94bb054952f63218266a927524c0e054bb8d4e148293ac79124ea0c32a56c53d295952e622694b7913a2382a5ac3090dd20aa2a59c291257152c609082a2a95f05ac26754ada65a4e349d954ab82c2133aa54c587294f4e343b354a5909e2472a01c7a12805528e1d383a50a3d52860cf81e0a93f1b7417b549d881e06a42915497880e525aa16d42d1135526e0d28204a933057c0c080790205525e3c4878d0a4607ec4135495928a070aa49c80710b54bde470878325ed524602680cc90071514401548f9112216aa46c1930a09522e3e188e8a91306541a15487817652163f38876a82b097402c8011106104ce09994148f8b22343e254838f8621baa40c04926aa00baa3fd38d0b0d51f602583baa8f7191441354798bf60f72a3bc15f030951d645a88de8e831d0413354739d0a385c1218e2ea8e3149c3d68592a8df231446e546d8abe50caa35c4630a0551a6194930ea8cf03740805465a8460eca9f3c7ad27cd518e0b084d0a86b0644a1a546183360674017543586d650d2a2fc205060a0a0aa2ec7ef101922664628898921f243c342545b8c2601fc9df5333833e4cca3e7c1990e7a1f3aa2cc7e71215515e373879aa8ab0feca29c66908995146351879aa89f186ca26c7c3102d512e34c8812a89300fc05e54478c8609a2a22c7bd2887205411253c9a7920402a20c3c311be50fe44283f4a87b081ca1d866786d6199aa1dc54528731e842c4543791c224543f788db25c2036c33292c9128e092408154358e6e0d12a19c7b70b2550c61d59182a49b15f4926542f910e2382a06c14b281950b645a84b8a85713cc96d53d7a7ae1a129d2c7a7274a4ecaa14c7c31205509e02783baa84b1eb42ae8592a847207c43b5421a46e162aa0fc1ff0301507639e83fb0a0d506e0b1830ea833038422754178e9e1492a0ac18d0381504e26d83c528231b740ac84b88ccf1cdc0c883890a8a1e84104857111b6237442b92dd12460d141a181c103861da43b392bf012618e434c811701721954480924f107a204c12d82990db6199c47653e18cc64f82a07c04d019d25164048944a81b051c017540b83fe060aa04c5f5280f01a411c540583fe0612a01d3a50b115006338868ea7ff17d411c53fd8342148a9fdc66308994fe6249918ca7ef17fc1ee53f583f6043a9f9c1930a724fc639a8506a7df093c74353ed8baa4a6c9f5d2a50cb14fa620392588d1306ac3a785228d071a243bf8682a7cf15842c953e5a5be070a9f1c8e310714f8606e844ca7bf1fbc08153dd814203529edc1c325be16229ecc663078a113a9ebd3cb0b15))) (q (ReplayFast.packedGroup 6 0x37c26f9c095085202ea6f8c0131be64a6c40a88a31042083408c8031002a0e7c6f8909500b21ef40498095217a478420c84fb1bee09ac117859f0bda11c48e584b107b937de00a82649be3004c6f84df3848242546f8c23904d609d498090bc8c0b3e143028dfe922f05dc10246058b8e3a7c3028f890b52171c2d38f27122e3df26ebc565034215ba533c1a10a49245e20c8417049e088440a87bf0892210c24584851eea15ec1ee84531f063e0428888ab89860812302cf871e4e10a431b8095049e088440a881d103221e43f28905080a02f432c84fb0a6606bc3a9856d1f0502d60058086810b00c400b80150026584c04280b51d3e3e1c2d485c70b4e3c9c7c4824f044220644828815041a0e7c34b88ab1efa18dc21488130caa181466248ab8d2e093c110881511461efc20c841709f611242378469001612c41ee961b1ee9211615f8f469067025431b90aa816b16ac2d485c7073e381c6f68e091bae1a5c05a929b102a207440d924f11461f9448686cb0d9249243a9875b0e0637dc7018df5106637ccafd84fb083215b46fe81af012a10a405e483385b60aa419b83471dd237c205ac20d0b56171c15682bf05a20b2c6f98df71bea0a9c15482fb066e0d1c6f78df10bd218e49b78ee8810b00c400b80150026021405a893d1c2d1f3610688ab103e239205ac1190b56171c2d388450f9a3aa434b81190b52171c2d3839f1f92084c1608833263a22a4939931f07d6016c66280b50021210e2f383eb00b60f2a419c92510661a5c1cf86cb0d92570c3fa88a320f6182430a8a672b463312419c69702323f4c16090e704923ecc11d82ed10851f362e385a71d5e1f34128824910663fa47598fb2906709241288697023216ac2d485c70b4e29e47cf88330552245c17d8fde9f3f16ac2d382a70476245e7d182db1f4920ce1248251122e20ca53cc2d324fe06dc492931d24e520ce1cf8a79106222a4236846f096213ec1ee8419106529e619b8ee91f3e0bec11c82751f6d245e1f5805b198a10a453c8419082e13ec224846f2b1a245a53ccfdd05f63eaa3e6c5a70b8e3abc34b81190b5616a41cf9133055a0b4c16682a705521f3444088ab11fe11b423784b109f60f7420c88330bce0fac02d83cb0c32299c66283fb1022192480c4833866e3f6c7f6901320160bec1a384291f523ee453c85e92b6d1f3619b82ed10661f347558f9f05f63fa47eb8ee9068e3eda7cfc3371f663ba47d283471f3d4c7e23684b107ba4032899c5a70b8e3abc08c85a921cf585c83dc697023211b423784b109f60f7420c81410fee1f5c83d95c9202541ee83d83eb201941ee66292a90852402a757c1191d530b5483d48458d2e04641cf88451d523abc83dc24f2a793abe1cf86971d523aec83d8eae9d670bec11d4eaf8d2e0464455892708da1b2493f84b10e063abc1ee8ead05b63acc1f58c8aa0f70e7c34b8ea90232579283bc7450ee53aae2f494be9d530ab416a82d3059a0a9c1548ebb1d5e3ab417682fb068e3a9c754820f0bd2092402c86392669211642282c105aa3aaa422c69702320e7c83b8249049e3a9c7558ebb047608e410982ed04ea0a64754883d108a18e448f88110c121b2283bc69702322e841f5907708da12c41ee8ef0a0ef22ac40f88cb1d6d02160428f0888d7179c1f5861a810b47fc74485ab0b52171c2d39025023200c400b80150026083412782212b02205440e887911461f7498f82ad057a0b3c042800900b2016c83b83db07ba1124258846d08d6168427d841920f642ae2148402a0ef44ac86f80b320ed41ee89990e720f602ce17d82a6810b228c41087bf0062005c00a8013073e1ef404980952c3a0a9c15482ed010a0fac05983dd096211b4235859f09f608c420c907b05f644ca059d0ab068e4572042ccc501660212b0ec0150026439c20c841709f6112423584b107ba437cb0dc3eb122d584e2d585c7073e3e1408c9619242e40dc78c8e992c36560e1068031002e0ab415e82cf0592584c8819179229e0bec1549095068e090402c90bd2b060882b0dc11900625852b0cc93d2041585eaf288aaac2b4c7c94d5613855a0af41539102ac230584265560f885e0ec2b06c7910f161dca8efc6ef23bd491e04a86370852491c2014861844a0dc44308818ac1700f401b8ddeabfb046c15b829b2bfa0892b04c04d02a2581e01280d4ac0b14249ab56038bb658060228224abff176434c8223053257f641e8814abf7046c34e846eabf3024413455f7822e04eaafac2ef063d57ce006829aaae710e4ab955f185362114408486590fe2192af7c5092bb611f2af6c8770ffe04f2af5c4fd08dd57a608b80431085579e43b95e58ffe0502af1c821045d578600b802501a1577e00e80d0abbb16cc2d5862aabb7005c01280ceabb30ed49438654abaf124c08c931ea4ff124c34b927eabab03dc04053378c9e4cdaae9c7030d91574631c8952ab9f207c10f55cd843e572e9528654ab930fac954484186722102ae3c5e70c315716009883eab8704640a055c18ec255faadfc22328460ec2adec5b904d156ee1658222ab7312c49a255b78c764dbc99355b590ee1f7c04355b38fba4aa2ad8c7c30c2d56be08d87bcab5b048415555ab8a1211da79ec4a71e7954ee022953b044556a63818c00ab4f01041259504ab07024cac155a5a89a) (q (ReplayFast.packedGroup 6 0x904ac48080ad4f4d3c90f823aad4b07f4b51d45105515a862bf80e904095a2e26e968a914b234445242d985220b62b4fcf83203e0b548fc54978aa2525c2c9569d81b6530c9d9569b81ba198c22756998152144420c5601808a5802b4bc09f04cd526e3c687930ee1253e4a794f70af6526ab4ac6632b055a4e9198180ad230ccc0c2568f893e12746d0568d89aa2534a378584ad171e948ed56898d320a62b43c3e3275957ae08c95eaad0b045c15e9070ad070ca40c25269808249a4111568183aa4d9a941d28316a159fe13a8347280e16c4131567daa360ecab3dc2c9044559a602380692cd159e61a38386a5ff15f42bd935108f216ac00b883e90ff083447292ff1261210e421887f103958de16996369a8315f42bf8d40a72b15fc2be8d5d272a3692b3bd5c507b159d61129673903a4c7409d567183aa5242b37c119090e0502b36c4930d9159ae0239669821a023a759c2fb054e007c75956678232124c0a0563783761d7cb1b5665849e088ab31c17d1a7554bea978222acc321c4b2fc9050ca159760eb8566ab4301141f695a0acb7123c6d3565982624d72b2bc24d044559562f385e11b4a59462be857f07ad56561279594ac7f00dc9565639808a5682b12c09f04c9541602c9504a9bb013c41f53f78bce4a7a116c2ef045915ae2b58d529df714e4754c5451a01359ea418efa9a3b1d6c3614d1980664a82681c6970d9115ae6e38d3b1a3a340c68c8dc10ad610c42178dbb2c2636722b5c639007a173c2bc857b1d52207440c87e5120a552c32c81af1ace1d4c2b594dd1b213aa601e85cf1d51346668e803d1b82173c20e8d19035e552c3f2881d1d530884951824d1a4a05e46c04d19883a347401e8dc10b9e3aa468c954b0fca2074110824d27ee364268ccd031a323472a6ec03d0b9e36ecb12890b103e537411056258c7215e42bd86590a7215142a58d00a9bb09349fbc38f1b013466754841d0c72024c01e8dc10b9e36449fb84352c4a1d4c32c9651121208849518875049a58e468c53f7883a18e42e794dd0cb24fdc6dd54dd8f2a1e3c480890b249e207c774929b066e0ab43b88386a7ef15e42bd853929ba318a754c41d012600f46e08d671d5237326b3c6390b9e15e42bd81bd1ace1964b0e8dba9acf2404485924f103e3ba41b3929a9a3b340cb108d669a33347c0bc8d789a07340c69d8dc71b5a10a431b8095073a58fc6e085c92ad259446a98221049a090c68c93f71b9a34740bc8d829a3b083434b92911a394fde2f3962d02f235ea68ec5c90af215ec94f875327ee364268cd2a3041a1724ab485790afa15ec2bf8d271a52346434b9291272a347469081d90bce15a43a9929eaca315e42bd881d10321f94b28565387e224dab28c905017a1964b27c1af2c3959360d78568ac9717a402c8249045d4a8e2e792a2ac93173c110564785963002b20c6d711d958fe01e8d52ac730ec4b17c3f107c63694b168d249a8335049ca8d4ca90b0f8c1d94dd3a90a0ec2681cd3b1b7636b4b1c8d031b9f1e3c3cc962e9a0755a43c787990af61c8c6e78db109fa12046814dcf8af6374c6e7848b2c7d58e66dd8dad2ad2591c2bc857d0af658e46e98dd109025902b1ccdc10e02373c2459638ac8f1bcc9bf564581ba082ca10d4210205590eab48d9eac8313f468084dd19f9357e2be857f1abe4e546d4563f89fa340a23fc57d0af611fab1ec121055158ee2228c34ac7313f42bd857d19fa37042bf8db5096636949ca962d1aba34941248bbe91df1c2449788eeac6f1a5c9ce9272ac6b4ddc3885633884218dc45288a7111a21cc2028003127158c63ca878f0af215ec21d85650ace076c3b9562f82fa1c949bf562d8afa15fc98f47c78f8e21cab15c423076958a600b8478ac4f16cc1535601876a508cb004b538af215ec5a98d050a5e341ab12c5790af615a2b11c1d90acd58862bd857f2c3f02ac322841aac2710d4b09561d8ea615a2b0dc01d0199584e2bd857f082a104c00a85a9078157962be857b25dd5766022951b0769570e21683b4a73b4e7436555b78f2a1e3c0ec8772ab470824ac08588ab1b22f443755838f4e4eccac0d3cb0d0d0226ac4808888ff048c23f55698afa15eca9ec12308f14bbe1d392eea7ef07642b4533585aa088a98fc06b07b11dae3d0876aa5072d4c899c52d169d439e3a781ab06c142f62e995d8a15701d49fb507b8ae214f435c928320274ddc386500b8f621caa7f6d4830c313f7638382470c353f6e2e595689fa701841174fb98b72099a7d4c04b1d12012c7d48e869f574c7409e4fa99f52012c70b8493023200c416a96149f53012c0288dfe9f3f0edc1dc4f198f621c8c757c7970d1d3aa62ec82d12aea0892703c7430a3937f62d9823a9be316c411c48ab8c8a1062302d44d04410ede027804b00a200c400a8013076e1774042860509263a240098015006218144558df09bef09d411c4df189263c22455c013002a00c43028493204a004c00a80310c0a124c8ff8013002a00c430284931be2093c2e385a7044220743ee88ab2b92093c0188221102a21e400991d71066470422483da9157093c01885c7044220543df85a9002a105c22488430b52005420b84190af6124c243848d0b4e004c8fc91f3238214441ee8453115537c608c85ab0b52171c2d3839f242e40dc78c8e992b06) (ReplayFast.packedGroup 6 0x161abe8d51d0e6e0dacbe7c93b0ecd5f362ba93d30e6a23ce46288f2af9717bc31257c98f3a1ae438657c7803600a406a57c5af62309c61784d918495f0e35f813901723a92be0c4cd099205a41ed57bf874e0e8c26457bd941e28442e24a05940228142e257bb82be0cb40c357b985424e4abdbc2d320595ed61608fccaf671cf40cc8504af635ec426f84d718ad5ec662784e518bd50b680883e520091df606e942c8e27183c30a8b728e1f1c4c3be870eaf5f24f48f357ad834211f2bd5c6b90ecd5ea607a8204a0271e9435f853b20255e9e2ab8522af4b1b0409c84aaaf471b5cb7782912c6a24ac0f488492d915e8635f86bb178d5e7e1148f38af3b2fc430a8b5eaf37237c46e892f12461c343c08efc99f711842924ce58146099266ed3450a49324e6728cdd0d7e324a64fccfb0d7e327abccd1ef231e0f8c8dc5455a83a2264a2a579781c250b60ac942caf2b1d9cbc9c94503815e463608c00af1f1aec35c8b86a8ff51fca8c542d878a1b74a16578da0ea41b2bc5d13b224e0f8c88d5013a026160abc4c61507ed5e1e23191eaaf0b156c9fe57838f4a162abc0c0b9164d5dfe012801f01e95df614e9280aef742d41f890a4aef305ac188577786da5cc23b5d47f0ed55dd60ac84b6a71b1514a1d836d27194e1e9c38588aee70cac3924845908a409479382c11f915dc61ba976f85560b9abb6cf050e063c22bb5cde31e0a0fc477154ef86f20e0c15454a587161b74a5294eeaed3387415f8e4eaecf1e8429e8586a85b50b422747d78fae4082bb2c3fb23995d8e35d9178aec342a41f190a4ad5f5abc8cb47d7ad623ff23e0c7d70f815d7e291851d034a4d12496c92312595d763d3858a9e8b1e9c2c14f259e8a3c92badc1f3089d3fe61f883eb1ff15d6670b8ffd07e24082babc1690479540ea818080aeab179cac55753808a0ed2ba0d7411d0d022601b8088aea303a404e80a12d425c5422c574f8ec21d748a5574d8eaa23b2ba5c5af0b5a5a4aba4c1ab034611f2ba3c16b061d5d160228222abc7578c40a57439d0e47ec1f591bea3933a5c8d783e52391546e022951aaab7556c40c5741a32a0f948df40fda46e03f27e9c5ed1fa5499693294eeae7f446c72b83e5224d5c4e85290a907ca38f217cc84905f1468e09497129e1b4834786842f23455cf68d2847c8d671acc409551baa365b52b9dc03d2b3a551eaa3822083cf1c8431641c7a4f610120e2c1c503ce071ab9cc7930f1a1dcab9bc13927115cd616a972eae67212cb6457318a8a50ec96f81c6ae5f129cb0048038f42200ab7ad6f523f55cb6038823aae570cd43164fc588760eea792d0151e4a0b047e2570b813a5c2ab94c43d01a140668038ebb08464062b93c37729815c963d29634ae47155c3b8572183560d8ab8fc07504715c260389708ae07385cb818ffcae3b1aec809858aae371b5c83d57199cf63a641f18e74ae2f06ac0d08386ae2b01cc26183dcae270d2415457119ee25aac7ce570f8f3a1aec386561b8026586ab86d025056a3f22b85c1cf01995c26180823aae0f0f84806570589e652aaa1fd43f11355c0e1f2900cadfb2da4b7e8b64a85f50bc2c55701806a384ab7fc34d04cd5bf61e28b6cadf70f1425c56f982420a9ab7bc1db01a545fe1f583f122fd5bd689e870323fd5bce5fb8c590d76315ab78c025019958d627396350b155bbe36b8710addb01ac99d4ffba6ee162a75aceb51ff610a47584eb5885e108475a56eb813e0342b04c1d72c115ba636096e78d7e31cab72c04701a15b8e34c811705353fb67f683b08287050cb70c00d01795b7e08b9688adbb24ac38656db803a0992b54c0372d5157362ea95ccabfb1a74afe5615807a5852aa8c2cd2aa14a262e99288aba7172cae9568d8a525a32b1bc48d2c6d34762e88d1cab431734ad0527f85a649faaffc2bf2bfd41ee3ce907a94f3174453c52678082499aa9dc5cd2a75569e16495a6a9db0824a7652b189ba4ac2401c36910055b4624d96d0ad4b04a4b52569d84165a72b00c5db2c0159962e79664adb30434a6056d7807a0882b3dc0412cf558ae01f962aabd71234af556878b9a5a1aae1c03f2b85561e1c69586a9c314bca70545581c25152a0ec19928394f4e29a93d2a58f0e3496356d58bb65b52951c03725453aae1248eaaac170114b0554f586d653d2a1dc2092875252e1cc894a9263084449848e5841a2392995c0e926554ed63d793b4a46315ec91856d5808a0ec2b29c5cd2ca55b4e2ed84a32c01096e049863904b55b462eb83ef07655b3e2848418ad9b04740a856578b9a0114b2b54af8dde52bab65c5ef0be21e6aafac23f056257d26fbc5f51bed557e2ee955ea74b15149d2507b89c641eab64c6d705ed5b1e2aa9432ad8b1624a5b844ead870b241668e208d571e5c3c986ab26f55b062da85ad0c495afe03983d8ad7b07e40ef56bb8c7a106ab5cc55908f95ade2fb83daad6b01bc10256b3ad663d2415b8f2aad670b3c15c8fccad5b039410256ab8942129c7cb4e6b9cd65aacb5683eb23255aaeb558e6c9cd75accb558e6aad675ab48be56b187c64032b57d1c107c647f286fce3d1bc63a1c9808e169ef717a41174845908a0af416a90f2908b21147c44f459e8a0afc15e8f7a9e8b3d1416a90dead5b0fc41f291bcad573a141f18e76a0eb0fc41f29074ad53)))) (q (q (ReplayFast.packedGroup 6 0x44f476a842f22350eb632892870759633e24d9464af6341641218fea99bf10b476a4cd7af6233566178cd509c6337a2f7c5ef0bba18a266accd719b6137466a58cd981608a45f153dd88724f72c65caa91566118c54f58c98c7a104ac63c2431e096316c62917d07ce464ac62c3ed07c246f2c61c0a706a604a40d658c184863e72b5bc06b2d6d62fe80e907f048647bac5ec173040919ee2f7867ab1774a4c834849d09063e4282ed17120ba090c7f858b9892e12548cb58b780d26272468c54f11a221c2c5ac5370a863402c59c0a90a2e06b2adfc5db008a56fa772c4931dc93e7690384911f393ca624784a71e52090c7c74f359e6a090c8ce91b0b1333ca4c4c8f329e53123c2538f289e6b3c8c79a82431ee14e8e02180451e4d4dbe7fe90670486464a847c5d70086129c9d186cc9f63479c8db83eb1cfd38ce7198fb1049e090484745f98bf208da31dc63b26de24c29e6c7a7279a1a126edcde7048e376a72ece5d1d2e091c71b4e5d84a209148494e1f9cba3fa4c598e1e9cbb3974c59823f1c6d397672e824120ad62ce12582451f6562c67468e3104863862968d08525a23a1a7aacf55212640d41208e969eab3d5470f82431c6d3d561278f54b15f039c08758ad89420ed26f0cde107c6379ac55c3f107ca472a684c6150c263422ac8c0992b213e36243849924093a4624f8497090a3e32719ce331c36090c7484b158a522c52c54c24b04824162c53c2451f693ec681782491f61624e79c824131255196b0185db008a51929d5c5d727553d567d9824920693d467a88f5b091e3d52838c119092241c2c52d60328465b52c41c48f2649485e2e792169d17620c72d8e1d1c16091c7074e5b9cb6093411f8e349cb73a2c72d58a3849e090482a58a18ba6173481a589f8b9e17542ed91aeb13b17e411c589ba046108480b51438bf209f411c4e8b8486389a73ac2432b1539be01c93249c1338242538491228538268928493223938067378df91c02123c7044e6f9cde129c2488e8a9cdf39d42498e6eb133124481458978d321b2ab03c0172c0d625634b86ca9c5362547338e11048638a2c4ad8951fea09247d258958482093c83058939e72092481b919d1e5d62467ff8f230926402266fc4d919bd5aa602c96a8a0a739647f1824120a5623ea3184f8b11b509c735588b9d02093c80e588986661c9ac43ce81203a090483f4bcb9796137c2738bc8b10b51cc5b2538197564e045d05881b0f26202c41d88304a209148415883a27609248285879b10661e470b5883848a092c7d65881a0a23f7c1208e56b0ff44ec82882491cad61f633992c5303161ee27b862cb0f308fc7175877a236395c1f8913ab0eb2eac5d084e3174d51cec3a9472af3f32bc662979f18f561d6c3a8249049e3eb2c3ad0210482420abbdd77b1c7961ce732916707e24552c38c5d50b9240aac37c78d0f2e1c9ac36d233030d61ae02184a7264961a634b86c4b0671aa4c19555981265562c33c0411bf161962ea8222a0e7016c02c9072b0c71e9cac0586183020624c2fc16109f161768d28478b0b7006401380d4b0b35d743079580b0af183c34357c18f2e17dcbe09810b0ab3e342478f6eb0a7173cb9d551b8bb6546a9e5d3cb0d053bce1f28ef2a7af1e9c9eb58518f1a1e5c392584f880e1162c26c1ff021d568624d95a0b0971b5425a57938e6e0644bc98768a5d750ec9759434b0931e34279925cae3b1e94b8e4cfb831633ea7fdc7a509ba3fecb455847854e16fc919584583f207fc0569232a7b70e2436b831705222474427885d23175b240f68342a313082c9ed4ee18d72138c29e94a8884f3b848c48427086210b48c553db8172150c9ed584380c208c2c20c64f2a3160fe2aa93fca213441488a842122111ffe3ff88feb07b011c067494586da2512479c53111e560ee2798184b0730b3c7c45837a2761c0489f5835a26e47cc38191ee81fb03f42c45833825a11f2c18ce5f07ca4492c17d703059660b68cb91c107ca3a22c15c14d030160a60a682eaafdf0a74bf7835eb04f082cb9243d387a601daac4d589010d609631b929eb047463c8f88421239d55f6009957ca8ff1514a3f542fa85e0fd2c10d0f3303f0adc812581d9fde431415f916aa42b193c90a581b8bee0f7ac0cc0e908b1605e0728076a3733a048dc83eb23dd32ee36a86d719756056740918f07ca46e2c09ce81231e0fc48f758118bee0f5ac05c5a73015603e7be8f8708423da2c06c5d501115cc61049730b01716a433d4c858daa3212c04c63d082d601e04e809b0409601602780ccb007004c00a80f4b003004c0a857ff82520d2415157fd80de0f6abadc6d5078a5d6c25c57fb8c7e0992bfcc291293d5fde2a18bb097972f4c26d8bcaafeb029c10257dfa4665f7c017577784125dda809c4e320255fce0e480d4afe3170423e579b89ce5e6abf7c1f906195fb6009801d01a9251639a853903262512bf5c20b2e355fa631f8262afcf0fec8ea57e58a8606fabf1c5ef0c515f8601083daafbf05240c057b9864a5ee25f0c0db17c15f762d985b90cf523ce2bb941d0e7a23ca4a2c1c1128a3bf2b99c30d0616059c11c47d3ae661f4abcac54b2f295e6e3ce82092f355f6e0c8836726255f660cf837b053a0d7abebc21504320c2abeac63f2c495f4e9bb870eaf370db42a286bb2f36) (q (ReplayFast.packedGroup 6 0x5fc4a3050d39c3a434c15e8f729f5710bc8114bd1a3e2473c2148f00940716dc2d786269257169c1ee48bd8b6216a43124859842e643a426c6e506192126a3081dc908f0bbc5be47ff807606dc05e47f98baa572cc3147f78bd218623fac0492d9a073493c476b8cd25e5a17cc4e70f4a185418c82292dde58d449581e905f11d9631c86588d3f2d1c679854519d9178ea2c954a89d7084404987bc88df15f42bf998888d717d43144341aa4e370217ad487126d0b662ec952f31290b5e3d0876a83e3046424981978d2e11ba0cac5cf049e4a8ca26846a82ab578c1104063862e0a4436b87370f3a1aec4248847125624ec16c82d72e1e1c2c3b387650082083426984990b92149c0aa885929ea0d0c1a081ef03da07c40ca81970c725b249ed884d109e19fc2f182f50c2a093c121813d0fea1fe43fb8905117a19542a084eb0ffe204c3de869f0966018a3ffc59114050bd602082211f5620720aac6bb0e6e1e741488317109224ec3b287670a4e1b5c495870b0b92180442382d92e1e134c16b804110960bd4b6482430bd207d40aa93db0cba19fc3ff859117a11ffe24c854509ce04f43ff861897a32f448c5c7b90d1d21264248857231552a62a2820929516666299894ca91b14d4a46545d81b65172462c8c5116549461989250a7cb08249f259898be60f5a0d4c1a933116576023995ca92b52543b3597fb2fe1172ccbc323261d66561e092d4b32706ac3a7835eb3230cd41ca598f8be655bacc6c901251d662e33b83d108b966260d2802eb1131ea4c4459878cde5f8acc2c62b0d1d660e3d6925cb303115c22c879732ff07fc268597d8e861492a0bc1ab282d1d2e3a3874b0b8965ee3378826b2f31764245875f05a26252cbbc0e908b934062798d00b2eb12ec28496cf0b7211dacb9c2752e3d1ece3d9858eb2e322a4492596f859a574acb6d3570d125a5a467d955119e2292cb5c437284d65a605092969f8b013c7e25967883a509acb2c7b70d1d5ff622997fcab770934add5963a48e1b0494d596181420342200c5770ae61002cafc1d729210a5e34c82bf052d6566135828c914b15cc2b8995888d315cc2ba869708d1153e2b985750d2e122c2a788a508d1153e2b985710eb6122c2a7595d814200bacadc01f268922fe2b98575091e1a5c45f8938b2b31d6c2a748bfa77611a243ec8bf10f9655e04d80a1104d65562bb85730c6e0ffa1e4c5770aea0f22ca9c04b011d6546126967a8803025420048cf90f2233aca7c123005d56d63db93208d3b56d41d842998d3a0a62ca6c70707e6187aca5c50d08fa11e437394aab293022c0c359478c6e1012440c881103e4a8aca2c6630a7e568aca1c4f5273951d6bae9475097120e63ae85d10ca51f4e07088388c77084431d4115822a044c08b87d2b283154c49f593f8dca1e6a455c0ab115517fe03a85fea85b188c31085c4a43f1b8c3924ff98032009c0684f43a43e08f270ed93f05aa0afc7a14e139c263fe4a1645ff8bfe0f6a709ce1d1c260f8c70a54bd869e52f2c9fcf2305823f0ac9ec5b10b5218aaa99d4510549324e649979119161aec66d54938bb254ca560c191292650d251cd93d15462b0435f8a38b27b5e4455086bb14655e4635c97908d431a94350879ab2771b9c3cd86a509a164e62458ffea04f123c8134cf199e6325c35d8cf0b26f331467383c519d164d62fa823a8fa31e7439b94350fa21d9ac99c7a10a7a1b0439b94a7a94e160a9e3c0e1278d36166c28204b2631b8436f85c4b25f0f0ca66592d8f6a0cc4c9354fd8dca0cb4a7e592b866618b2c94c32d2679649e1c08394a9e31e9ca7859258f521dc2c91c7a329e2237c470892f122a1c24c90c7850d0d647e262807307b94e7637184ce88eb11d4292486b8bae21ac34c939cb23b199406d945ab237013c9cc58ebb1d62e82c8cc3d7302264462fd879aaf435e84c8858318b52106a895d8312255645e26f9902b22b1ecc27b858eb2273e748ce9710b22330045e286c117b12e3e3078b8eb21f0854141590d80320084047590b9e260a0ac84c5a7107d615e03783d8a40f1994a2948358cca09cc41a9452a3c3478490984fd240d514e3d19856907319a4a29883904e5641e29984632409554e2bb838d0cd2554c13959038cc61e8c30786871226246445a9902b20b057c0c058dbb1b63e12b39c0412ce6088ac81c89f2eb564061d283a1087963fe2d398fdb1de115ac7dc60f0e213e767ce91b0afc316dcbf058f98daa137cb7d58f7811e0194035845cb1eb157c49f58f38cc61df2c23c21902b6057cc2358f180fe2beac77c3dd00de209ac76c06b011d63ae5e2860f178563a63208412b1cf0e041978394b1cb1e4c3c4868eb1c7180434758598f466162c70c6230c424b6241cc89f1071637e27b98dd8f6649720a2c5db09220464a9f413f828a001409f55a38f4e568a8e2d20f07d64712c6dcf6907c63dd25e7cbcf17aa14e458b4b158a7e2c52c6cc4a728c9635e3098682a4ff174493f4a79807629e2958c529256162862ed98a0a83319a4a0c56d180725b42b32c0372cc9618e2ea96d6af731ba4bdc57858e865e12ba3c6ef2e8d5c7e2ff971ea6970dfc9a555f1842657c23fec1190ff909be1c6826ea703618cbae4bcb97964e02c6ad8d5049a091c7d758d5a05608fc84558d3a27641441218fdeb1a3) (ReplayFast.packedGroup 6 0x2a161d083a726923824c8999ef059609344d349cdb3d20e041bb94a307420e8c1d396c114722a140ea89f726923824c8999ef049a477c4d389d1139a26acbfa89acb3df0e841d393491c12644c12689d11386641c4df4a8587420e941d38a84b3d75ca42df802d004616d41ca878b0f1267ac13a823b299e4e4cc1482a8b3d71e2c99e99eb029a16fc01682a7055e276acf6c19f055567a61c29346ae530a1c1c79729066a008c2da96c133d200a42dd99ed03c207ec0cf82672e720a0acf6c3a1074605e4735947313615ca61c78287074a0e8400d802933da5ca40f14a85888a109c54259eda9460e841d283a733d607242228427066a2a16b608a84b3d700a41d0801b074a5ca40f259e9865208eacf3c42123a14fee014801b019a4fea7fdcab7157a3fec554498f930a477c4c74e07874a0e9c70353d78cc64f5a9fdc3a1074a111421389ea925324a42a58545153924a64c6853d132922669fd889912516796014801b01a1678e01483a100360e94066843eb3c31554a51585989ce6162a84c6112d29117e33c845ea8270f14a0984db2a11117e1d183a501e6117acefd2012342123c90559dd874e138427284d71572585455359db8b7e16b42dd85b51409528e0d094a2b3b3151c2988ab4b3af19bc22b59d187460e9406d80dd33a11de60798778b3ab05340f059d39486477c54a59d195121de45104fcd85a23f328a1c32b0dca0c34185820102ce450c3cd59cf8dca0c2c9cd9732af9f1cd49e9879d0d72230cbe759cda84e55e40ef5019865a51da75aceb52031672e2a58b4aa7e306649f85875b0ea672c5e984e51781672e27384e11789672689f9025058645aab48c16109ea5a427ead009224a0b247b94f1d802e00540e981ac979f0ae41688f4c85730ae479982bb1e390ae615c82d31fa92c5658a8bceb38f1e6c28a8e48b38b139c6525717ae2e0d4498b59c38bf61bbcab7543fa87e5062ce0c22920a966fe194937885f31b5c17c542f8f4e183c273942e97332e64bfa8bacb37b463c8f984a71f0166ee27992fab37308242979386b36f3e2424891eab36b139c30a942e969f14ac2a1853b169d66ce2a28209280566c6054841ab35f17ec371956eb35b150429d8bc6a1b719bcb5b4e1d9c3a436abd4d8072f5159f62ed967c9e933e5479582bf1e9166ae16582c322e566a62848568b34f108489659a585921274b1c589f8f2e1e343955007b13e628480385c9200959f6022967cab37205c2ce959aa0ef1ebc83b59a39ee6125c7b759a18c860d7accfc7c30fed66460ec8150b25354bc78244cd8dc61332c7dc0950175606e79782b91fa15e8e02183b085371a6414d5783807e5e062e685e91fd91ff624387fcabe70ce4af9825caef33ae40dc8f2eac73176cb1c56538cde606a7cfcf9f077558560b086e309ea1332a5bc0dd09b64f64a5b94f0a9d717d487a54d99fde092c73253198ac6111a87cd75d11be2214a6c50f784165e0a87ac15f2e59439698c813ea1c71bbcbbc4d6787e2359cb2950dba1a6402286ac50930653f7630797a291d30da414894b329d6527a43dc5e91fb9119602d85e7073e00cc2e48211012618e4474880f10f600442329540810b10bc04290cea19b5e0456d4fcb8c82143c20c4fc78c4664c2726c0ab0c8a0992724c6a108f918962d985ab0c49220628798e8810b02147a3841d2af10ede34b9492827b0b54b0a4085883a021400b83ba810b39241db8079083a04c42148431015e393409e84d32ac622041dc83bb010a43a209ece4d1f8e0edc03c841d026202bcab183b90776021487a8fcb027a43da7e3cfc71c9210a4866413d87e604f27e3c43121d9393672483b7085210c486a888121e6124c8744881883a4d1472684bb110243b4722956321c939368718e4521f122069a284b1110239147268fce910322047e350d59c9210a4218848721d243b4866ce4521c1220644090d49c9b436c440c8812a81392620e85ab077104f62e4803b2546093c40e8089263a1f7405c8087001604f21dbc41d085210c41db4e458a1211f21dbc3b928fa0eec2d48e4d1c8a00541db96cf1c913d0615f82d105aa3d027a6cf4d057a0b3c8664f4d9eca0adc7a657a1855a5e82af3c6e53251570e36a84df31f555260c8836b038553b63da9990a8af0824297930728de1412a1ac4a12b855076aa482b7249e205494d422b907a083c34c811710261ef41159688a66f010caf352bf8afa515a464d45105551b6e3cf933683d70fec39e8199283a141c46481eb113a113236cc8570a8a1cdc0c8943506d65474a8c92bf29da1b6436d92b2aa9f1a5c08c954eb29f09ec11c53af823a05440b893aeaea30d24155445b8142116c3c686772ea249726f8c049329d041613a8df1023d03fe07f81eb02095e8e27387a72f4522b62c384af115a2372ccec52b07f6141e2c4946f0a0d666e293893eb0831e7cc20590f846e08d42d896daa7974f2c9d957f586d2018ab9ec0f30d425cf2bf8c26101465fd2bcfc6651ea31e9cac094f08a17142c23b4e099c123d42bc7d79f1739578ebc78b9099e3578c7844c9f99e25e4464f570fb066477ab64c3a125a90a6608d8298ac6b173c10f55e3a32e10bc8ff552fa32610bc8fd51e18f2e62dc1874a85936a2a1453d8a83150e29fc30886b923c1521e35c9212a89b60cc17253db8256))) (q (ReplayFast.packedGroup 6 0x13641d183a50a56160c47187cf2b1a23c23e7c6d50dae28643e7896e88cb0e24d1e84d907420e8c1d283a715322ac45128a4712e214ec2b8858301b65e7c332820b2d3a236c47093cd25c223b43f78429085e09c439d810322f611948c241eb939a13641d082b91452198c0f58a99156228944b8853b041652e4b4e93cd015e4b2a514cab71566530c51448f3a8ae6904d2182b911e669163318669145123ce4e688f2948f0e8c1d386d50dae291ad21c577139a0e24d1e84d907460e9c53d8a81150667b453f92b10a521cf453e8f452c83477c46d9641147d23ce4ff81eb91e614ac0f548f3871268f4cf888f3153969064e68389347a13645448a8f15222a342b892b10a521cf452085830dae238c4789a3f8cca0ae450f56c988be5b22d1ec5bf0b5a16ec2da97bcb47702bc2205a33829a68cad1cc3a1074e463425391eab46f075c2205a359f12123c7b45a33874e3dfad18c3c5236d68be05c8ee2b45b123c7845a2b891e47a2d14c6150632609aceec6652b45260615c8980ae530e8c1d386d52e5154761d283a711da547439a99dc946b0e8c1d386d50dae28d2d13c5ad0b6a18aa522c6d7148923becf89a1909b229cc30788eeb44b1ee4c9359f187460e9c36a86d733e152861bd94a0954b15d42b98aa4b44710744c2539186d64e42520c3a3074e29048ef8a8a92df0e8c1d3896ead171e9426c83a3074e1c34b4597298dae5ca250cc3a3074e28648ef8a22b4430e8c1d389bf23be26aa4c7c3a3074e1b5436b898eb42f1e241ca5a0f89b23be2523caa523be291a555d4ef268d1366d078aab342e1362550c3a10746043473544d989b22a82d0fc1dd343b07e40c2558d8cba115a1d7d58d075d686e308925295432a845375a19871a289e15c8a26b42f136c26a8a68a8330f14a0c59dd9562505c52e4aa1b3ba2a72539c6630cca2a3c22f8a2689b3685c26c84d709be2a8226cca6909b2637c5395a1789a66814555da17154e2a5453584e531be2aaad0bca9509c229aad0ac9950ac62a02d09c45f14412a86c6f8aa0876f00f41db5a1181725a72d07c4d3340968363328a90b4171b943935a0986520ae49cb9378b40f2964a0b8aa4b40b0e8c1d39610b40707f43cd4a35945a477c51a57458bb65d12185c6e50615663615c8a20abb3493ccc64ef9b3f6008c1d0801b074a023c08684411df227aaa22c20d007a0254a2254e9841a175431b94e90449461e04799fa9ff7176caec4f95803610747fd4f0f85a20b3c7ca4ef99e1e3be48c384291dcd680697d85689df3108477c59ff806e1754ae582209df310bc77c59fd8c6e108432a59fb87420e8cc0a89e6b3f3422c120902ab3ef093c1248faeb3eb0afc99259f38bb60882cf6c6650cc6287422f8a76af7f1b3c36a97bf14f967ae2e98655250e24dacf2c7910f121c9ac21c5ed308565f61d083a720d2469cc5dcf950922480ab94ca4f23be2ab2b64c0290b76099499954c38a565152a37c5571c0d515e1d183a530314f7e1d283a732f94f4e26998baa77f036c7a6c20b02013d0606d8abd8416530c2c44a518abe6402502c16114a1161e2a282090f4213549e9946f0b0d26161d083a52f8e4b52306c3a3074a675a2e1c5531c0d0ae614282b8888b0e841d280c90ac6111215cc5c30c1a261455e828712fe276c4d0802900360ae42af80d12e510ae64ae852708be281415c4eb59e823d32502c5bf0b5a16ec2da89ef141a281406e866304164eccac188e1049e4f7a15cc2ed0b7e00b41538eb503ae076ccf2856305720abc19a8a391fed3fee01480d09d6b0e841d28ffb1d6a27aa7fdc3a1074a110255ec2ed12fe0e042df802d065e053455e82e333da0772526c7a3142303743318611277d26162e1860d14222574293845f1ff62614520992d07020cbc1438a4d261e292c524866313561844ac14ffb8c1a25fc191838130512af60eb82ea9423515c4bf8a1106522782508c95d0a4e117c2df85ad0b7616d414396c9072a4c3c3da8abd13de2844502950913412af61d183a7157e28dc55b8abd1396292c10586bb0636477c7fd582584164f32b64c5bf005a074c1bb82a913c2057c9c993790f3209ec102545792fe00a41d0801b074a158ccf480d125aa0ca451f46db870a53b2306c60d0db529b61d183a70ae215d42bb8a8f151613ccb084a5187460e9c27984ca8db725740d78029003603341d083a50db602e44aa46db88be27bc06e8a15040e0e841d28287141a198c36d8955888227aa44cc3a5074e2944a0b8a6c8d370cbc987460d8b86257429399eb050e183422f85bf0b5a16ec2da89ef141a28144d096950c220cd4508460d850e67ac3d7895d08be0e540d78029003603343a9852707420e941bc99db0c1a155cb64460d941a15c410383970f4e4ecc4aa89ef13fe27944d088db01ba198cb4a81930e7a0e2447693cd03d61834303889928ae1a6cc1259f19492477c55359efa3be28facf5c1af0052006c2ae80cf0aba5ca61d083a52d934b544f55581874a5b229fdc37929d925be4b291df12dd450e30895a295731e942c184e712cd2a16ac085828b87170c9fd49cd939a2ae43d38abc939b1e8c3d28ab68b87528c2df802d0b5a16ec2da82872e5267a4cf5837707020e443a882a9139a450c2e189f70c52528c90f8729150a0e841d281d502f611142138e8b1369) (q (ReplayFast.packedGroup 6 0x151c0cc899881fb03f420e83a1074a109c3bb837f2f8d03f603189e481071ae490a406393ee68f404180630d720e848cb83a523ae10848ff4063b47a020c3ce8737071213641d183a701fa018ccf081c314f629fc35c857303ea477c53e86d5320e118cccc9203118e22242c6892f03d623c43848a830cba638a0fac1c314f6020c07e8063347a1364cf08a7f147e1b5c35b8a0514f9070e07e8a5100c503f607e806380c625fa07ed9db01fa27ac4fb94a3347a020c2df8337005a00a42dd83a1074a0e9c35c853d26d607d415c82ab04d243fc85d833922ee075421f40fd874a0e9c07e81c30aca299c3c4802d04ae057cc73832924e9095e1d283a701fa070c2b28a670f1268f40418a3f2fea639c51841c38a4e68f4041879d0e6e0e2426c81c30c162a742b882568387149c2ac81c3347a020c1d183a733b61194367946288cb149c28e85710f3a1cdc1c484d908c9147615c83a3074a0e9c28e9981348a683450f451d8a4e1cdc28e870f06d2276a387c6b90f3a1364a53451d8f72639a0e1c1f5010668f426c851d03862a9ccf88ab114921ade23388c53331070e0e1851d954a68f4041879d0e6e0e2426c851c83eb68f4041879d0e6e0e2426c83a3074e477c55281f50a3b182c54e825784ae2a2428e88f10d0b19a4cc6451d91c6160a12bc4d908be515c3068a2112da2a7ca78866526c107d61d183a723be2a94d1e80830f3a1cdc1c483a50d7207d455399f115626664231888923b2470c478844b14e62a3c3068ab683eb0e8c1d391df038727ecd1e92b113fd066629394a333b1020e07e8a1480c703f450a81af074a0e9c0318527125214e42a58a990a3a1e242c9406386d668f419b85bf005a020c0cc82a91466018cd048a428333020cd1e84d9055a07d454481990412081c54e896d140a0a2c54a8a6932062a7a0ccc1f514da020c544860b347a1e740cc998d06d61cdc0c8838907420e94334891d101268ec0e141f58106182c1b59a3d0f3a1cdc0cc819107120e5c22f94570c1a28844b68a9f040e036c332868503ea2474be888091076217435b81c327224c2413994f5012600ec089825704565442342c4d907460e941d3926d153a525ccc08457154a19749a140838e6e68f43ce836b0d721d9c49d885729ea250449780830d0a0ae438783a1074e3824147939726f23ce40df82ef063626aa387c2b909b265f41d083a7062605fc386870f23b638049cb86d70c02624cd104685865e0dac35c879d0e6e1d9c49d84ab90ae53d414782e6810706440cc8737347a1e741b586b90fa21d9c49d885729ea250c4038941115e13640d7802d003604c40a89795095e12ac0e282ad040e046c15c832f09b2020c0bd8ef8810700fc0498211083a0e5c1d186852ab2388480a83e500b61f040414685a72e689c74545c38b8615342a48aa28b872a1c2a58a7a833327ac0d79a2281fb2684d1e81990b8651bc703852701fa1a141459457074e48c4be383a1074a0a1496a8a8114ee2874541866922851a1607e81991c0e149c1d392310b8668f44ca89770f4a13642c188e1122a1a1414589968f9f124cd1c46858c224b244c040fd83320e9c918946f0b8668f407e899513121a144c647878f82021a342c98f276a260c809831b12ed03f60cc946f1c0e149c2e19a3d09b203f43428a810f4a08249ba88dd25ba5f6c9da8a308d0b03f4014819928de006c1d39231019e4f7c0c585c3347a00b49da81510d0a25cc4b183672e6d1a169da97c313b506fe50b8a2d0452269a07ec1991c0e149c9ef81fb03f2062ca3785c3347a2a7453d896d33a21e941049189017203f41b381bf00f228cc09894d483330664a1289eb033250949f389848c1768f41d183a70c15141e7719a2d1dfd07ae3d183a3074e67b447886d50dae67bc53e419993fe07ac14599db347a07ac28381990e7a1e944f5895d0416667430689ee8a5714a42958a7a8a0f07ac1d283a1087a158c220802900360a2c066446591da236c2c141eb941a07ac4ff83890e7a11942b989cd347a2a742838a9d139a68f41d096c114de183c477848f2325141e2b98a7333e223c4444948d083a6854c80446788c65dd2232c9cd08ca119ca2b85070cc668fa283c50713ed182e36a86d733a5141e4e6873d0ae60e24d1e84d9256214a42c188db11da1b5c28386113441141e26c8a8488cf1cf42b98389347a25b4958852912de1b5c23388ed11b62ae2233c6630cca25ac22f895e88cb066439e8573071268f426c820b29e2236c23286d52d1a119a232c4d929e2236c2b99a3d07460e9c2328a9523be290c36b846791da198c3329a131511119626c94f111b6230c1058573083a1d4c29485070a0a119c23289570c161b5c47686630cca2a2c22f8a228c171364a7888e1122a236c1cb87cf11da1a14ac186d30c6e182c94f446589b253c447388db04160e8c1d384650f9e23b436784d102a6202c06d80dd0f0d1f3e33186650f0f290422f8a1888cb1364a7888db0dae23b4331866505720e8c1d283a73302287a0f5c9cd071268f41d183a711e607ac53d8a81150667b453f8969256215c4294873d2766590453e41ebb47a0e8c1d283a703d669042328a9f156e2acc9589981155111960f59a4108be27341c49a3d08ca15cc39e87cf33e229cc3c3891528a629ba3e7c73d0ae6117c4e68389347a) (ReplayFast.packedGroup 6 0x419221fc2f71cad0ff601495e705724e5a1fdc4f729f90f1e36e8466874b14fcbed42f78b5a0e942da89e70c52008c00d83c7011e2a8417b43c78b5a0e942da89e70c520e841d18e6a874b0ae4011801b0516023c9cb83a530f225621d2c4d9003600a4145802313ce023ccfd82b9272e0e9cb0a84f72bce61e44df89c713560e5ea09860d13710dfe314872a85ef0e841d292d512a9070e3d48724837f0374a10419990a6205a0abc6e5061d03f61bb839481070ca4031c7af06f20e52014c1bf0106018c1d183a5074e00a407e8a5315020dfca0b852b0ace0e5c0b084d10f16055a07ec02901fa070c4c382f7033229c217bd45714ca198cd1e81bf14de018c44c8a690a6a450c4d841c381fa0664b6083a1074a2a84220415782ae1d143b84199837e0e8c1d381990f2e623cd07419982ae1eac0e1402981fa055c22280fd037e055c0418063347a136401485bb14a62a041bf8a632666067cb64852b14ee095c46f88b504ca039c92684f914fa0664bdf83c5096903f60df8083347a13641d183a705ee3be427c988f23be1b3c07e8a8114c625a451f9a29136903f60ab80630ac603f44f242f785ee020c4f54397837e13641d384f90332480217bc1bf09b2008c00d82f709f2461a17bda0533c6149c17b96c1037e68f401183a100360e8c0478e6b07f629bc4b38a712a1226c217bc3a3074e058426887970f16070e2d685b5330906fe502815701060e8c1d3942514fa06640df8a773462298a0dfc157284a020c0cc860d1506298cd1e83a70c1e5b048f34199810629ec913837e82af06fc1d383a500c62984a0b8ab5087e055c556846305ee0e8cd18819882af06fc0ab8a05157506fe1d283a1037e149c21f8533087a0dfa0dfc1bf087e68f435c83971b92070c17b83c708961e742bb8a0508be1cd43b383fd127623b436a8a4488bf0bdc031845f078a066222fc3a5074e681a1fec397087e68f435c8dc903860bdc1e3844b0f3a15dc3b3893b11da0ca4502843f0106018cd1e802d00361b3c36a939314b229f414e98f5146a05444c781391f110f1e1d191c0872f10fcd1e86b90f3a055c17b857700c60e941d38a5d343267c4a0b8ab10e6a1d9c49d951d0cd2289a0dfc1bf02ae676a0dfc5bf087e683c1cb8365005a008c1d085b5074e0ae411e930f065e05f41538f39179e06fa1cbc39706ca51a21cbc3a3074e477c21f9a3d0d72055c03183a514ba2a9ca0b97871561055e1d183a702ae477c2c084f9341d07d6123908682af1364d1e843f02ae14f412b88df125e018c0fa8a3b0dae5f2418c89ac83eb1364d1e843f02ae14f412b88df125e238c3d282f70aee0e941d3941713c20e2c36b97c906320ae40fa88f10e6a270a0fac6691345055e0ab9a3d09b210fc1d383a500c62984a0b8ab50a52095c46f892f2d160e8c0fa8a4f23be5e1c55641f5863227420abda3d0f4a160417b8577087e018c26c83a107460e941d386b90d7e1af43578a3914c25ca4a0b8ab50a52095c46f88e3116a07d41fe8157149e0e2c1cb848f09fe45f422588f0872f0e9c1d2806314c2505c21f91e5347268cc2b44157874e0e945309417156a13641cb83a323be0a745568463236e12dc87483c702ae57c21bfc08300c60e941d38a53282e29fa0f6c4b703da4ee217bc2f7087e018c1d083a5074e0dfc22f919723d6122424891f9346a147452a941708c914761bf83a107460e941d3845908ae07ec3c9852508cb68dc2b4445f85ee10fc0319a3d07460e941d386b90d7a07d45308a931576505c22f94570c1a115c55a8a2b12ea2afc32e85292d3a082c92393cc86ff10fc0418063347a0e941d38a53150e2a04a0b86b90a7a15948fc42f786fe10fc26c83a107460bdc30696c11cd65abcbcc817b0f9e636a17bc43f00c668f41d283a71526295435c941705ee47aa1bfca05033310fc0319a3d074e29d41bf8198887f018cd1e83a5074e182c52b8aa3282e1e7454c85730e6a10fc2328a8908be18345108a9f0cca494c3078a6888cb29a455184650d0a10fc1d383a500c6295ca0b8a990e6a15ccd1e879d0c16136447888b9113e5d6c5028a9488cb2a7426c9a3d15460e9c1d2806314ae505c54c852d04ae15cc3ce88db0e6a182c21f868511d910fe1c6998c87f70e8c1d283a709f26604532437f94d6118c44c42f7951a118c5028a8a84af1e942c14083810627dc1d291d703eb0e841d283a72306123c8e641c3874a475a041c08300c60e9c1d2941713c9020e041860d13de0fec4ff40fd833e16fc016837f26966754153408393ee018c1d283a70106297ca0b8ab30386632c1d083a3074a0e9ccc08a9107f603f20e1c083074e0e940318a5f282e2acc1d181c315526604bb28a90838768f44fb808300c6297cd1181c30daa0e9c1d294171566136435c86bf157e28dc3a2837f26965f641478a4b02b2119c45d884f05ee07ae189934683870e9c8f541998d7247aa07ed43114e1020eac0841d0052006c06a84d900c627dc04181991f2a0434cfd83a3074a60641d397850ac2076c0eb80fd0e8a1dcc3c5988e81fb296c07e8a54833327dcd1e81990d72193c8ff4199810627dc20e80630052006c1d183a5074e2984a0b856d156a56040eb80fd1526606406840fd874a0e9c1fd91d71efa124c8e6408393ee68f407e8199010628520ccc41d0b86))))) (q (q (q (ReplayFast.packedGroup 6 0x28243cf81bf0cca25ec2e0802b004e16f44fe8751035a264c4fc857d0dc6058429784f50f36061cb5096b6932706fc1c686dd2f9a27ca4abc28b1326262c00c8383142628243cf88ef131a26544f18737037e19944ab89f9071e0e442d785b70c52487a4cbc551127d26561ba8018931723bc4eb8315131a006410c8215071e262c82082bf20b1264e507898d003208545048a030c220e3c82a4991848647ea4c7c6c10a7a1d9a4c6c1bf045223ba4c5c1bf042a08a418a8fa2931316bc2db8628930f3afc1218ed692bf08244af43a584120e921d3c497074d261636b9a2893070d945e749818f46570a4bfc5cf2b7522ee45d8e5a8ed7136c3b542e3865e0b8a4bbc04533e5142e352850a92eb04a4ba849738e865e9a4b8c03d11b125be2eb943492db0ca4c82496b8b9e65424b4c15d329111d63da9250834b069423a4967813e52f2075c01b04d606fc075496586d65e4a4b1c209270d257e3d0947e92bb61f4cbb49598f424e324abc575294922ee12598a291331524c5a484f893e3e32395d03d048238f2313c5d30ca100664778899003206fc10c8215133a08a48218291109e275a00cc8bb0e56189c2d7801912ae03242b1883f088d255e4f48219042e189c9c189e3117603dc013821512ae0ce482290f11f9217540428ecd252e5aa4723495793d216bc10b8019216e255c765842f078242924abc2171f7a085481e8027252e38f4120899c92ab03a441348bb933a1cac31389550f56226447781bf0452086410a98e713ae0a447d082d12091226610c82170c4e4e0c4f1472b8e56226410a905a913306fc45d889913b92556cac81be8e57086410b862727064ed43954021804216dc1ee49298fa2105a479c03f2a952266114899c8c4f086410b899d0c4e0d743c488988c4f06fc477899d0452086410a89e3109e189c4eb8291208523be45d89dc918f086410a832b061522ee10c8215337d22660df8219042a284ca76884f072a283c4eb83290d762774114904920c60adc7da485d84d64a1242cc2451f5d214e3088686909f086419782e48e57275c4f1836712f5189e4eb8a1306d2278a297c161328506fe4ce89d3050e06fa144cec3318e3ada0dfca09037e0a2429794ed140514be10c821528e605e419783350a5e184481090ef1f0a0af44eb452f8b8216bc2de85b72f790a262e082190b5e16f410a85b729da4de431398d32f7a0c644ee41bf8a5e28241c7828913a61cac2e085af0b7a08542db988100f2256c4f68a0101ba198c3d3820b020606fc50887f109a65ef448c86870c021ca2404cfc91fbe0acc79347cfa0ae45341218fe88a5f0a144e944658a5e2abc23289928a5f14bc4c88529131514be297853f152d119629a8a9a8513274c14289d308ca0a242d785b70c521f3a3e8c55108351f3e39597e10b5e085400c883f321a39aca3989ae85131cac2d780270b7a006414487b728da03342c98551083620fc220446593a627a4232872b0b7a16bc7fc8027082e0064cca44658b7a1cac01384170512039c42c878d0f261f3cc2d810d307e4f9c92e84650fa228243278a128fa316bc10a85b71eaa387c390862688cb16f40138417136e270423297e68f9f043c3e0d47d25a91d3603f8e848e5703cc33c88588e1f23144a646b78dba1ada342d1771fe60afc86442e3843205341c082e28c1713d43054675a0c63fdc1208e688c1b19d4141460b8dc652ac0b0828b066a4b6c0c2804931d9170e00d98e1263516fe3c58375072916ee3d296ee8b6b12ec85545ad8086175caa8458386be0d6c2b0c6432c4914ae0eb85258142503a28fc59d2cc1147685599c3267913fe25184912281136633891e088cf17a42e782430c3511964d989c90c9e273a22fc043023257b41d9443fa0d24a4c9e998ba87fb605421f83fd07c239da225c01b0e921d34a164445857e524a21fce6d07fb0fa41f7917c874f126c242919a8747125c24a8481233d0e8629a854b0a7e343a1cbc4db20b90bde76d916503723d7215cc5250a3e1d0c2b74029805239841f5915680530f941f18e668037006c33e8029066a16b42da862905ee0e841d1978b13cd00b62eb83b2804708eca39401b888a00b41d3839707fa006c145896680370ae401185b5047600a426c83a100360e8c1458965011e257ccfd843f04521c847168e3507c638aa222c5b505ee00a42d683a1074629c431483352f1500b607b839700460ff400d808f005a111451e402d8036008c07b808f074e0e5c1fe85b504760bdc225802d1c4e08a415c8a1a805b006c01180f7011e16d411d80290b7e00b415c8a1b066208a41538a2f1c72382c15f8e2488970e5c00d802301ee023c222c4d933f60bdc01483a1074639ac3908e56874f0e5c01183fd0036272c4d583a7011e00a419a843e874f0a244d189b107464cac4dc8669005213641d396152f2e26fa1cbc3fd005213641d183a700f267ecb0a84f7088a272c4d889ab137e271c1cb932b051226e43b589a2872f26c41cb8958888b008c1fe85b50476111422f84650896136403c99fb00520e841d3872102fa624a232ca6900fe25b2225c2f708960ae450d822920a1112e03f844b04520ae44af445f947a01fc4b24445851601e401183fd0b6a08ec2d683a1074629c431484450482384a225c2f707420e8c82783e520991116bc6907507d6) (q (ReplayFast.packedGroup 6 0x20ae23f8d8b1a8e0b5469a82ad0f3228ec6b5820112920c3c41594b0929311fc5238d8b1a8e0b5469a8a3b1ad60ab4524882b866e11fc4a48d61147635ac6c58d4705aa34d40908a470af615f49778d83055a1dd46dd952b243a35e46c3882b1a59292609087751b7607642fa8a492c7a16ac14386289493600411c494988fe362c6a382d51a6a28ec6b582ad04021e641a394b12c7a0c3c2dc8948948f11fc6c58a3b1ad60ab43ba8dbb1a8e0b5469a856b024248746964a458242664251ec02504cd28ee6a982bf1b9920ae247882a947334a46d083e51b5111fe18982ad149228ec090847f00921dd46dd878f02a207641ca447f949228ec0908a3d06360ab43ba8dbb148a356468b82c7048a35240ec87751b7615e42bd85690ace05443a9841d0062014451c847e948b0b2c1258d2888ff55a46aa8d591a9611fc24794ca947b0ab43ba8dbb0af215ec5238a492ad228ec0908a3d1aaa35646a082c71a920764522817b0ace054468b841d0062014402d8d4b1472021c2479500948b29243ba8dbb147a35641638d4903b228ec0908313055a291251eca49147604843ba8dbb148e0c4c15682cb0586357c6c981d9147a29161008a44947b1dd46dd81d90af215ec0bd856702a234a420e80511b420f94a8d4a3b947628f46ba4a47948e29265248d59059a34ca524c2c9059634fa523c3130f320804113830f041e0ab43ba8dbb0f1e15e42bd95691476291c392846f2a56292416582c31ba235d46d48da11b260e7c09094b10bda176c0ec82a7068e15a42b38dd50d2235a43a9841d0c724a7a524ca3b0eea36ecab482ad1aaa35646a28d4b058e0484a58848f1a92487419b83471a56350c4158d56948f4dfc189820114761dd46dd82ad149235646a282c70242291c6a44a4f80920542525c87d1dd9292618982ad0eea36ec10082cb058635d46c98121148f0764522c1510092061a521c2c11e79290601b824b05b128fe1778298947b0b2c6a24a3b856a0ac46ac43df8be60f7a51ccd411a2e0f946a54a379b3a0f946924a3589664aba296cbfb17fa14b46014a33b28e00340cb4a318bb20afcc4b4a2b8d2e1a645158d54945f0b4410f881b103224344828a2d8d961684981447f8d221a5c23f8d54945757946a2486b858221aa514c60f0c262c6a513c5cd00860ed2512d33724ed1e56ba285db28465d4a3bac7750a4e1e543c787708eeb1dd45138a2516a5289e2bc857b0742289c294853316b1289e2bd857907422d5c29e8b54944b1dd42bc857b144a44cc5a84a258af215ec77d4a23808239d2510c5d727525d4a50dc6910d2e1a649a88d728eeb286c51085330eea149c3ca878f0af21dc46364a218eea15e42bd8c628eeb286c3ba857b0a7a14a41c28c66943715ec6288a1b18b20e143ba4a1b8af214b462947758af61dd450d8a1d143f31642968c50943b14f42948c669437286c2bc857d0af6316c631846318a5286e29381fd03c255a46d847758a4e1e543c7877494331b543d19a1a942f043402395df011d285650a8cf519f214cc6764a15942a14f42948cf6942b33cc2968cea81af035c5a48529168d284e02c805b2729284600995de941f1a5c34c8d9f2bca35b2506c4e326e928261dd83b90026169c1ed4a058cf215fcb9e4a038d82152c3b345bf8dba5dd2191c3230b7e685cbf74a01814e62f24ffc2cd2a9d11b608c849108d91f1e2eb84a108561d6c3e389388dcf0aac15382db21cd05963738165099527f621c96f693f706ac3a790e706be39344fcd2b5282d27de40a986493e71d0cb9149ef8dc61c9a4f6d63f254527ae18b8fdc93d31e9c34349e781b627024a2c207128926ee01389ba93cb150cd0849e38eca4914ab6499d804e26724f0c5c5030527766468c8f09aa322a4edc0732d69275e0d5874f29fe11ec1af49d3a6c607724e8cff705823f024e7c0f1005d273619294769397082c77049c983f207744e3c0bf018a17124e1d71f24b217fa4e0c20b27151b9e26494af0dce0a9a0a0c001001605024dfc5b70bea17cc03b802e921322a4484461f8e861dca30ec09d2fe5165e30f85970c3926e601a8086936b17dcc8848c590423dec3de826b2bf11c3e38783c68a07612c46285028037006c7e349b380364f6a4d8c01b1be126b600d995c8e97006c3a541a9803606a2424c01b109126ae00d9460934f006cc7049a3803664c24d0c01b2835266600d986c932b006cb494993803661124c6c01b2fbd253e00d894e8d57006c355498b803653da4adc01b29f1255e00d94fa82c7006c0b1491d80365032487c01b257923be00d94809077006c9bd425f8036097a41bc01b25f9203600d92d88b8b006c91945c1803648d2017c01b005d16f600d85c4888b183ca89437f8eb61662171c6990889009e1718027141d0b8e00c838f11de263410a831920a1009e013895b131600640df826b070225ec103837513c606441c18a1301b60e3c1c8828d11de26341c6802b13f215d40ac87c9101a236c41b89470efe16f42ca943b1401009e4c588ef131a00641b281bf071a26544f1895706260c6450782e308ea0e44145897b1426282439b86650f3e009c01589f90aea1b74476891d11b620ec9e389ed0b7a49741bf8a010f2e243c4f4840712a916f626984f713e64dd4500437f8b5e16dc1bf402b8dc613d439340279426) (ReplayFast.packedGroup 6 0x2df262dcbfd17da26145f84bcf84520c649324b5392ae043a5a4c15f04092d1e3d2820b00fe66d258dc149029e03aa55fc0e70409274675a89d11e412aeecbb98f695730c94c15432386ea0c8a55bd36908812ad61a392cc8b1f1eb42a9858e95671eb42ae858e8afb152c2be4ab182c260ea557c3750d352ab62ed9752955309d47264a3f856a28fa553c07100da0812339c1fb25c64884339845c954b172c2539484816704b435480b295470fc4127963888db1a5c2364aa1807606e49394a9f8b9648ea3edc32110aa1f6a54ec5db2d092a6e9bc8a99ae8e11ea54bc2c12dbd2a5652d8a9383920812548ca9115263e442508f6a952712242458f72952361547cc4a8f8cde209c92c8ce4951b029c1024a8b8dca5dca544c73706d652a2543c0dd0cc6516a542c19f06ee0772541cc2d1842193c6184a8185aa63624edc5d5043d07f60fe89da936b07f44da4a0183fa28022e1c1fd0b8529fe0fe953294fb07f4bd44a7b83fa671a53bc1fd1c9129d60fe93ae8cb707f432d491783fa245a539c1fd2fe123260fe88c88feb07f43fa4a7183fa6172537c1fd327529b60fe96a294d707f4c0346a183fa1a82534c1fd3231299e0fe8f4294cb07f49ea4a5d83fa64fa52dc1fd2d99295e0fe927894ab07f4b534a5183fa5ab2524c1fd2d95291e0fe931a947707f4a284a3983fa5342487c1fd121d28de0fe91a491df07f44774a2b83fa517a50dc1fd26a9284e0fe928a906f07f49a7479b83fa4a723ccc1fd25f11e3e0fe88368eeb07f4930411d83fa04722bfc1fd0f3508160fe82048afb1e74bd5457b83221cdca4a457993461c9a23fd25928f50d060fe89db07b508062f9957083fb07f42bc857f068107f61a0857d1a7615ec0fe817f1b9a129c2eb80431b0211fc100879926fe1bccaa78db12bca35c41868a1b2bd24f141778d5c8afb15ec0bd81fc8af7284c6da4579942615e42be857b09f236d22bdca1303fa15ec0bf8db48af70d041d481fd0f1e1e64393817b0af6118469d849114a915ee0fe87990f1e1c9c0bd86f30afa15ec3ba84770d2234ec1a0847f30d637323bac34108fe1dd46dd85790af6374469e85d7211e010c25387532c9a4392509ca2b142612cc6d88a2b06820f84ab495e51b9a35c45218d3a9457295c6e0939506820fb45158d53068211fc12196389427284c1a083e1147528ae1a083a914b5284e1a083e109a611fc2be8c8d0eea36ec10085790f3215ecc4483330ad205340c243419b3a284c6da834125fe36c2509cd9d03fa1e3c2bc857d0f3213e4a93817f0e490d066ce8dcd03fa58b46d284b3090a0d042698dcd0f1e15f43cc86010e021c8c67f4a0f82fe0baa4eec1db2db120ae94d803d2aad15ae2d985ab0c5111be64784dd1919080e2f6881283fb15ac2bc857d09f21bcc2378a0f040607f4189935d2ad2349c4ee952b1a52347c5288697105527760fe83130f1e1e64392457fac5e3702237c1fd062608040c381fd06261e3c2bc879908de15fc97f988f0e4a54ac9ae446f941e27746e7846f146e3482507ca130ad607f4101824b006e0c4c23f878f0af215f43cc84f90de61c949ae846f2ad254ac51c85d90446206c4868a0f0d9228ac51b8d9494570f94b2d4a0f941e1a5c1f28da6942707f418987751b7615e42bd8a130aca159cadb935c942707f4101824b08fe1074adf8d9d0afe373410181fd049600dc23f85d9044620743ee92a91b49277610081fd06260602101c1fd0626080410181868ad707f41898a48840707f41898201148e15ac3798d1708fe34cc52e82031b8211bca958d4d1ab2352c515848f07ca39ba2b5c5790f3215ac6e0846f13ba34ccab4988e93bb07f418996588ad707f418982010302080e68b81fd04a2595430087751b7604c42b58d2b2c62299c6a5841d1ace1c0c6ac41fd9aa627741018d2503fa4dfc01b847f0de61c846e09655049e0fc4ac541fd93ba080cb318a131a4a07f46988dc7083a00dc23f929b103a4c743f28a65035e02f4006813a94cb11fc20e87751b7615e42bd8a652c2615a43a993ed0c6e36b2532c41d0eea36ec2bc857b2c3a11fc94d8819120a17543b293ed1ac618dcb108d9683fb04c43ba8dbb0af207f42bd85650ace0e140ee4a139a4a27743ba8dbb2c62080c23f8a651b82284c6ce8d53008a0fc412792ad2cc9299e3ba8dbb0af215ecb2e4a659aa61dd46dd96311b3a11bc53283e51b4929962ed817d1a7611fc8388db12bca37345218d7093bb27746da4a63902e29863e195c693bb2774692482b808a20aa52fc193337129766aa95691a65296eb478a5b1b4234fc24195691ba1296eb47849b090a590c69b49dd94b6080c23f85790afa335419989dc94b70fcc1f48dc114af11bc6d242038402080c523c1310301080e6a38d1b040608042bc857d03fa291c6c28a5709f1296601b82412a09295e69a95691b0600dc23f86f314ae11bca958d8b1af635e434b83e53105295e01b847f0eea36ec6e0856b2caa093c696958b2c620fc46bc4a438bae290a52ac47f1a7637346d893ab1b39294e34c82ef2dbe496ccb74a519a52349c2478d1e949308040c34a478402134c0c3482b88fe347c9928d288aff15f42bf96510b4e59da23fc82b071e11fa51dc5790afa33524a4c42f2a3520ae6e68d9105a2354a23fc47f1b1620ac6bb82d11a8d))) (q (ReplayFast.packedGroup 6 0x28dc23e41a38346262a97cc4d325b6335a973c24b1bbd4b8e5a491a326f135762698d5ca5b34b542208b66a5af092cb8152cb969202a44c55145a5ce47c272ad2f31ca939667f19145049e396295fced90862452a95ed55b04494abe0c089c730994ab6125823f1c614a7637784f8a52720dc11b528b984a315c2738c52a50b64f434752798be21d445235275839e35c2936c9b51ecd49961ce94e8a4c31ec434587171955318e2998c62a2f333948bc525b87d6385a928c239003a35a2825d04b0486444a923cd171af5491600c81e303ca01244d5523ba9ce2c4291ac47b087d485690a8d94a4670d5c09482aa86bb0d840d18d3f06b903863ce86d501c2554a913c0c9309a60aa67ad5a511952d3e29f853d16392d2e06b8cf519da14d45a540d7969e035a90fd21f161a14ec588521f8a7e5fda90ec4d325b62f2a90ac61d27e93a6e0218e9aa09b41347ec824322413e9e123824d1f4d478611f909499bf337c89c4987930e3ab28edc671316d47663d5868f0f261dca8e4c04d14b5470e01b9502a34b4c843db84f896af14a45ab4eaf8f163aba8cdc43725ad461e02285e90486360a8c2c41b0a22111a8bfc0a90352106a8bdd1bf232a0f8c8fd517984ca029c6bd4fc79f8e26624ffc03513fd455e806901d07d2385a8a9c0c7005d0eb62e984a10eb60eb200dc01b0e4d450e2e2802f023a06128a0d7071ff944ce20e9562a1cb1a6481250bb8c8615fa847ce870496408a83acb8916fa2de45c6876b170941c65d18ba109aa2e9a6c2c1fd1b0a0812834d02b04a2386228cc1f909a2146423e45f18be21bc2832c7ab0ee5417660099c51915365e6cb90579ab20b2c7c4505594d659c270fce1f2725413e8cb93f91ed1412605396fea087111c2a8961e9f5f4d8cc828fae9ff34aec9918fae944b129c5124fed814e099a7eec17d07f93f1e02681888e231e8c3884d138f4a1e746894fc1818e03044ca4f999c0a3e627d7c5f514cd26360a7898c8c3b013430e4fa3a3e23a1c1f791949c27041c023895b017e384a6e4cdc914e53e5688d8703232d3e461a885131e3911b67a99135227e446c93b93bb08d93e369cd87250dca08f21a7c643069d3de63a797209eef29ac06a434f869e098a350c6a12689102e20588269ee701cc229820495171ed45454f6f8f6a4e6a7b3c1fd07b93d5601280f49e9f2a9c11a43118f220d2c1884e638eda398a7a4d75f08ed3d0e2e796729de71e441a5830c9dbf3fac7df82c11e3d378676f8de107e23bca79ec1fd07b13c5e2d993449e171ea452e4efb864a4e4a77cc83704752b46104820715a13b7e76f8eeb07d6377a0b2d2b502c93bd62518a909ddb2a44253936a8dd74afc37585bc9da71b5c75dc3172e39349e7a48d272f6a40b2752cef51dde0f946f54df18b6237c2750d1ff0e0647ea73cc491094e3c2a73bc6a11ceb28dc9a24e6f9d3a3a942478ea09cc71dbc2bf4e6183b6498a72dc56f33521102724c4a7094a4682702c49d093e12648d64dfb936a0f6a6fccdf91ee238141f28f789bf337e41f883e31bf537e66fc83eb1ecd38b67bb8f6f07ca380a713c70323820fac7444e259cae44ec1f591269c3f1bb437485bc9c27171410245238352148a703c2670b720aaa320c6410afd37c62dc86f09bab1e8c3d28ce09ba33bc477183e31e09373e15f8ecc9b9b28ec9154dc9869a08126e3c7190e3e15fa6e0c1ff16360602263cddd1da20f94769407380e6131a6d4cda91b8245e438291709b831c0c38391729b775d8485a4db5a39245fc73983e31cf136c64d187249b2b05c41024029805236548a94dadaeda3b526d4d11722261c0488746578cae4b520e1cda50f22070a2c1c09f0b0609826d3c09d01990ae615c85669b4b1ea43b94da183f607826cfc7910f121c926cec1d10409365e6ac8f269b2b456c1f88e629b27445c16a8f4e9b23179c6c14d439a8645aa6c5d1591cca0f948aa478f93461e3a6c3c0450b9e571cad988fc9b0b130c1ec4d838b9a3fb26c0c17314d535ee0ba82049af30b347fb4d7794d603426bac9ab040935ce090802e9ae304241024d6d9ada3aec2e48eb89adb173c2ea8f169ad720343b84d698e9634da6b1c5c50309358633494b88287050c40e4d5f835214826aed4ab19ad050e01d931d0fca050a6acc2c9059a409210ed5750439355e3b0875f23fd35562ec80412669354e5b88b6116ca35365b48b6d0ed62d726a5d2a506fd352601e954710fb00f4c7d44e990fa13a2207c40f1801071e31b81c69a8f02a40528a56979f1b5c5e74d45a03a47cc15f90ea8fc3567427587e09a870b547ae4d4185aa45ca09ed1f31f02478c78091f1027a407269fca3b054d34f699e95e70be218aa69dc68b2fc534de320841a9a6b1464d014c5b98b62b52699d023203e1d847f74d318e8606b2655c44b0afd28ce34b95ea8b4b025441544b38ba218dc1ce84fd0d2e23ac2d2888d114e28ca237c4b302321a5cac78a34881f103c237413d823204f2207c4e709be32aa056c1a9081e02b2696c3350f6a1c9a695c7b9149134a608582049a4f3d2416a82bd21f9349669082c905623d1a690cf53057a430268fd01f03723ada68dcec3047e3b5268bc1a7034600ba687c59f0d5a185a263c4c728f133fec629798936706844d94cf78de65e44271853d2415319e5c68b872fd6) (q (ReplayFast.packedGroup 6 0x4c0476a42918522414a807c1d501a517eeba383d72d7e17ec1874ebf8cf23afa72cce5920d20934a7e4e199c320fac8074ebf81e60a0a6edcebf1bb609441228ec4a6f709d4a99832304c64dec1305547aa521102a99c275321d547600e81ad154d545e6fb82752db513be1ba82852a850ebe1d784eea24353341464f5b8b9a174c8a64f59893612747ad4a439eb244848a78a4321852a6654c95609d7f3b5c6ee82491d7d544609282aa8d9b06b40fe46c7814210f22cdc6cd0b361b1aa77c12129dd5426143971eaa0b44ec72b824f1fbd540e168910aaa031ee407e54fd84963a32a7dc28f25014f26b4d80dd279153e6141828ca9ef027c956c2792ff5410689f82bf1fbd21665b58b05328a2da2148d2ad10b108a653f822905224102a74ce5f29cf62a47f54def847e37baa72caa727fd49be917972d2739132e0e58aa6899349bc91784c9099617f4b965157af82455a42cc8591c31451ecd58ff1058e40b26c9cd931fad443e3dc83949fc73f8c88782d1228d535e09282a8a9a31ed41ca4cdf99be446a5abc3a10a7a2d5a24ac4951c09532e78992589a6f111c220850f1a6d51dea3b83dc9e533ca4a53504387da4082373c6e730653cd682184409e533ce47948f349323264484254c385a260e26a1cd431fdd52a634793213011529ec4c9890a94b090c10f4f359e6a3ce25a8d1f52102090c80f489991322d42a51ca231f0d5256843824323f9523e80b8429204543968728fc89e533ca4c60548da036123c81254859e6e3e141218f26a003594c3474fff85fa0d2410249d1a01240042428ffe84bf049412f498393062742a40cf4b1fe9341e3d3879f1a0d51fe08d803d2bfd51e674e8224a8ef4c5c4da48ab9156496277ac1f903b9074e0e982049ddb08fca8d4e1d839e08125cccb9317322eaa548ceed1522129477a4d279c3a349aa37cb65185e1844616544f9eb23f9c15e90c2a6bb173ca2782209a6b5b3c2dc8e44825334d49ae4125825204941024b8f98022e3c5c0861119212e3e30a8b8ea8c718f420c53db9ffa3eac75b5213ae22484c9ed504b849a546a320c7af209518f631e8640a8c348d4693545f8a1211e2097c50b025d516e7ef9383223644fcb978f528c0b0aec1688fc888cf119c2e78604a8af4c7cab7867712a93be652e8ef89d3b011474e5213ae225aac2519212a8a3459478181b71f0551167e5857ea86b0d4cade82aa956f16c42d485b9156d50c63769406a85b16c42d486289d3700fc74d4e9d807a010474e54238f221e2439153f9a7f2565aa0dc8ab3326565aa06cf811e0206dc8b153f9b326587a5adcdf10afd1f463e8844696331224901495f92be2c12514ca2916b6185458c495f96e22ddc4af8b62a7bf463cc52901ca7b746c425291a8a7ab15442c6916fa62e20da865d1731ec212948b74f63987a2d9c3088c3e9e973d8c16782b71e953d8e86582bd1ec51f2e49887cb2ad94f4e16898a49ff350247fc4d0f8b96343a655c7b11955294e1668a5294830b2c52049ff892627fa9e6c54b2f49280e1b68a0288bf124422f53c7866600aa4c7c7a1131d4e6e217939a90930064424536b8a864daa724c49f1c912a960218aa4a77717543b249c9803227222d6c4a70b5911163d1844490d7129c43549298c8a24a29a7c6a7269d344e3d18d12a61b08249864ab982be2ae2506c7a5141948ce02294e48a5710e429547478d4e48ca0d2c74703494ee628484350b52106401293af8b5611f29d5c5fd0afd0bd601c82f4a7530e74a22539b8c7267aa9cbc4932a9d04561c58114a72b14d4be7538f8a86568a31dc39d0c754e36128994ca71704acca5436986d264ca560c36b1581058ebeb8162944717a451153878a8e2d628d0cb4d26d62d427ccc2cf05a23d6a32bc41d0cad3db6cd3913c892b12547cc4e059eda3814cd14f6da342469c2528f6c8fa31f442204a01814628027ccc49b1f3124a60558928a707365ca8b537fa2363d4c253913ea30b4614220497585ce25d41755141a28240727e7c2d105763f3a8cfc019123a077277ac48d1dea467a20ac413082a4dee2d8801d04712686beb89a0a6eb4a1c32951c7a27a446c2159138a25f46b48e383e51d29435e210912e93533f1c96d89a9037d33466f994592531006e3d8801a997f32fc80e82b121d532fe8a082b1219e0f8486b49c59f06129c8fc49bd8032255a4dbc7b10e4926a64e289af135226dc3b589bc995f321c6678cbf19a25fd4657435186a2680a9b5c5490a9a341a5cdcb9517aa2e345e997f517354da6b598f611fe20af486353618b72190c2f8857e8b4b10a42d2461f8c3e06b2776d36b1dda4e3c5484b4d8b02535c5a6535d946e29da5a6c69f0a7a14fc5a653559d0646441f891f48dd71bac2bf505ba91e4ae24afc36b12bd3c9682d8fef0482399206ac04d029a035270ecf2507c238729a8c2e706fa0aaa9a7c34b05494d2e0548414a6872a9c11c53378eba3a2299ac34b05b629b2999cbdb265708a45f6531b981a08a45f3528b8f4a1afcbe98a0ca2274a2c8898c2b09ca31aa889c4e109c630ba832c4e1164d41864d39064a0971d0c2bf4e67b16267dccfc4e538f621c9a708ce531c223fd41258e669c2309341288e109ca7444c7eb824f1ca53e968258fd71f4a091c7fa504ba096093411f9060a5ff053c0a4802ea5fb) (ReplayFast.packedGroup 6 0x49e6c82818102b656ca79ac59301a6076cc1449a3a6c6507c4d14dddb20a4e3a4a2cddd20aa1a342c98551284a51b4a15828b1e6a04c493c92c12a6a2514a15930f06ca60bc6008b2117f6300c5fc939517ed25165938c3118522fc456d8945185d49e679a905524f24de416f930e9e6b377482a942b320a06040ad95b325f13776b109055284a51b420e942b0cfa37749bc933d0dd26414b0f92c12c7a54d419b8f352aba3f7c89e909d098e1754aec8ee8ac3f3774c82937905be58b26eed62120aa5094a36841d285619f4b0f9279258254d479a955d1fbe44f484e912b2c1618e46ee951d2f225b9a79ac4411e6a53347265279a0aa1a342c98551284a50acc9e95dd155e49e2b16d30f20a9587e22090550d1a164c2a8942b0d1619f49b1941f1ff21174538961f1c123772b10d05528da1a3492e828b2bf2641482a942b0d1a164c2a8828b28da56b423c868b1c1256cc69f884517ed56ce346868b05d60b9c51d95b30555377689e909d0c7262046ee4a8d81462a32b0ecdc105053776c688fdf227a1fe46ee56138b324a944ed55f1acbe2062ad6c0172de1554631b93eca0ab0a44aad905525f2443c34682ad276a639c1ba829109a60a2c33e9550a5f34be4aabd55718020c645f64cb986360c5465c45c58196030c2e2505585224154aadd74709f14156148910f0516556c27c986102c24154c4095acaab70a44269910f0c0257c49da83852ab557c6aee8291050e443c14595f109f261840b090550882111c72681d9070e15a4b7c8f78abf305c4af655f18522134c887868d051619f415698e706ea5546c409550abdb29aca4855ebb1a2327c89f55e9824229b2af2d0cd184127fe38185cb13fd577ec72932114d239aa3e8c7b708824c847578dfb0c7a00743e855cb814252a2313c4a10eb6189aae1ce89091e39faadec47b1c1156ee8f484911f0d5576649955cab6f12f453d55b38be20d2c52355adb1a22d9aac7cb77160a2dbc9ca8b6cab1b2d845bb8b6316d62dbc35b8b6cab034d14704514983a615ba3afd74f22a21d7c8a44c6786aa319a5f0d31117c2040a1e9c7b1133a32ac536416982d20f4a85dc6392a3939c62178e708c4f189c49c43d381e20f4a764d0bb2d2d37766ee8ed11d9200e4aba46ab85461aaaabac6392179029605284189bf7639473593211bf5446633e987731a24462a33d287076135865ba8b5d16e22b246b08b68a263453c82c82491cbd4466c3f913b22364144bc18ed4a1af3d34a338be09b07360c88c842b21ad360e8919149083e44c228fc3b10a3e360aaaed1512142449472f939b1db1189e9438626aab76204aad4d618f4a3582aadcb7516be2dc45b5928b16094d469a882eaa6834d0430c5119a23e109488c555994d6033aa8ec5d52b9608926face5f05aa37d29c7c5f1148d3f0e7e182b5201141c683882cb056a3832838ce510562388226dc4db20e14dd685f8fd9057e4492991c2e52b5a0baa91fc5d326ea0eca911c01307b9352e2ea8d4b04414836c779988a28f47c4780843123d94106aad82209edb3db488d4fe3a20a546c7eb4ebbaaf20622746c01f2a3939663098c6e9a5b2dcc5bb864f16cd33de61f8b67063230220ccc3210332088a148d2fb0521319e321875097a720dc9a14bc983ae034a2fdc5ff0bf52e6e09282a6972b59f48824a559722319c56549a9a082430226ec05114b50f7e5ca8bd3062e2e32148c4dd33d206240a6922307be0a444d481d906ee1ca45cd8a5516e926a626e8189029a4edc991924d052253b45e58b5f0bdb451c7f144dd87be1ca42f689a90522062409892bb25b62dc45ba8b73160a2d845b6820909ba2b241428b5d0cca61645b244dd89ba53c446f88dd10964b745e48b77276a0de45af8b63062e5fe25e4c6d7041215149c88b6306ea3aec5af45ed8bda26a41ef829126460e549a3878906c248745ba8b0516ca2ddc5b1871306d645c22f6c019179226a41ef829125764b6c9a381872a66054c90e8b7116ea2dcc5828b6116da2d945bb871304121b5c2a28e8d2056483484595a328ea48fc02d98710bda19940aa4bc9813e3f1a4d4c9a907be2e763dc932096b717a402c8154938f0a1c88787b901fa0d3c13197e916b526a696d92bb05160a44aba43df87be061c0b09559276e4c8cc3789a39ff211721efc9a3276e043c4d1818703120f7c4b4c1d50032271a1efc9a312d2061c0b083df2ab25eec67b8601052226a4060955d07fa2e7c5d38ba916162e74331938e9347268c67b9559276e0a3495d818702ba64d4c37828293474b6c67b955905224c8c7fc89a30bba396226dc4db1792135c5e044db89b613845de49a3a85a085c4d18d2caaeb2dc45b08b6d15922d94a098b68aad318e43fc555999ee18b297ccb7516c20c5c5af4e5987fa2d9267bc68b276e0a4499192bb25b60a1c7fc845d1aa52e4e5d58b93062e2e0252acb7719ee2daa148c29126464aec3da8e59265e29547454ff98be63d9a72cc18702ba4aecc9a988085230a448898e58852318b41438ff925f20a42756cead1bb93b5e11f8e2a9d5b3b5c1278eacaaaf0c6c18a8c10a6c34d8413155538cf21de4079990aaaa3266c5b8899f15922c145bb8b63261b199c986538581b64e1242ccb7110b22dca204c4090881553e27e87caa9fb04a4102506988ba03c49ff5053a13a)))) (q (q (ReplayFast.packedGroup 6 0x406c2499024a97748048f284931f0548067c491eb091a47e28e2cf932416124c9004e8fa38a3a3aa48d02523823a240ca91fca8eb39fc80d91b7032a479aa36c53d1159519e8f691f30916478aa2ec027135d51161538982a71f072c50d5361a4ee636a25ec4bf097a53f29adc1fb08ba45fa9a0c0ed08b9102e01780ed0815336666c861119b549e634c82bf240948ee7f781bd1d6d48762fb956ea40b559c10f49ad933a576c4d651b1ad423cf258acb15113146b601b8080990b1b5c64251a99d1a08e28d3cf691f0a0fc46ff49f993f20a928d0c2a30d4e0d82037c0a300de03d28cec1bb037a3a7a8ccc6dd28e92d3e5a78898a30308242c5470d8f4a1c327aad2c114b63d540a8517385ba664a8b7c58d2889456601c80431bd929be38086c48dd716ccbab8a6e8a6324744f040d781ae14c4375513188b2115c078989ca12b12ec23d509183f60772265c23509964b027fbd8131fee0fb41f98e6c9fef464c1f78e849f433e841688fd19d32090484a4fa185a239be12782431c71271e4e38e6f057638347d082491fa13fd67fa8ff10e023fda74ad1671cca3fbc0ca91589a2b3a5481982412121273e68987a10f4e3452076c0ed139d342e8fe919707e23a2265ec125119132ee65d8cbd0dba342a4e3ce291cde410a285c50b138e49b42868a70834b069415146058c0a607288cc1cd0409440e7fe9067048239b287fc5d92ace089287ed1d307e239f2814d19323ce123c8fe486590ca0dc2813c399073e4632804c6a7299d0d5e102835729ad2d2e8b7823896332d2c58c4e6f856e0b44728824f22052d2e8148b4a97af093c7324bb786d62dfa586d4db17ad0e9e1d3854b0a922eda1d3cb1d0a8e2c321d1c3a3074d2d2ec9c9008963340cc813900287470e8c58c84a11cdd2c661d18b19234d226691d8bc08dd7035c44c8b4a89071e2c37543a7b3be0e9c8d6848324092d5630886828a632d2c298854916a92d668f291f9091e4642299cb590a662d5234fd1a10d3d04a6b8f82371e9e17e42fe81f903f604a426850e7a4560a9c0ad81829ddf60cc87392cc8d0b3bbc34250c7846e3d3c3a38836a0d7439ca5d5055825662ca821ce21206e09247da5029894212248144e0d9c420aec706502d871a51727e7cf2f05a640da1aec35d054a5f7453f435d86c20d740fd97dd17353f368218ffc9f3b4ad44c14f35807e3ada302c60530413bbe7e79033056e43fa772cee51dde0aec7e64eefa1fa0adc8164ee5a2e6431c15f8ff08dd71e443cb86ea9cf353349178ebe9cdf122c8cc4d439a86530c81282d31e4d39766ec82511d71387e48e818094fb074453e4dfba8ce1952698c237106e1d146984de98b4e16c42d9963d1c3d34c611b82351e9e20dc00e801f1a61376e6f48e730862377a6c1c1cb26c530267ce919d1f1e123c7b844139812104c3d8829109ea577c4944d6186ea53b2657d719315646041f591b0947b190c1aa8a3d119132ae31b951c9813104c14886230e2a13d426986212bce267434585c3148e32ac3a598812b19268e3458caa8fa35e84af18c0088271f44cf484128d3b302461b8c170e1e30e2209c7d1195e053434e8413052261dc4d1955b25f1337eb8a8e6a995f1a740c0815d082661843db8dfa8d3b1f442098caf0d3a0534757933d1bb51a763e88caf029a052c6b084130516337c20e8c930d39337e72e8cdf32c2360a72ecc9f0d3b44c48a89125229e416472f85c90072016434e4caf882664146578e5d1bb532be6b08e5d133a1f440c0936303be1714c8291c72a0232ba72ec7d11ac20e049ad4ddd9cde39e47728eee9ac31f4488781d912da1ee4c7384131ac2376e7458b929ac31f4488781db082644624e3c1fb24d91f463e8910f1ac2271c9da92f89ac34de499e86e929de25b267cc0590bd24d0267bd11b091e44d25d5c54b162d1b36a3b801d003e1b324c9c56915211f462098bab13261f424d1c413132750ac3db95de928b2b9405c8b328fa30a4426982870f721f444e3899308260a2c2b79321128a109c1fc8d611bb63974218842f2352091c83549459d162d9a3e8c993088e264c20989a319ee50ac2a887d1221e0d944a24cf79346264c209844107f20a2c3dc8287243a4c846b04bab93462d925d2cb4d339633e25d1c4bd09f1271e20989932231268e2098e8a93270a2c4c9804d1345264e4c987b90b2661824c9c993009a0a2c4d1cda729220a4404d8d9493270a2c88796f708264d8c145910f2c36507c1b287b9249a37ecc3094250aa23a2c4a2cb0b17562e8c5d08bad272a2e92494ce8b16c9203640687728a1f0eacd1744138d1a41542c9942b0a1e104c494868b261e0de473195dd2c7a4de42f84929928a415434685930a1e104cb0495eb28564c3c0ec92c12a6a24a49ed988119e22dac1659791172124a65f9982f1841104e4a2868d20aa164ca15868b051626740c089a31252271c9f3855301a6014c4c998e9082616e46ee49c78a1e64144a289c725f257aa4e3d0550d1a25142c9828b01a6076c98749298d161a3482a942b320a24a4143930f06f24d82494c68b20aa50ac4d1868d0b2624a40c0815b0d4264144a2828726c2505c4e3856c8a1f4ed482a942b0d1a164c93c8945029a15b41458f352bba4c3c16f93790be2291c289850f1ff24b546108c3f19ee30d462086b92255) (q (ReplayFast.packedGroup 6 0x273a1aec35d13062fc21b1ce6b1a8612ecb0f41a984aa05dc6b884f902fa0424145804f29ba3f142d385ab0b5e0cbc194838f050a0e4c11b8b9b0eee260c1b18169035214b47198b5e86c713e4c0584bd26610d4e232915301ad095612a84f7051618b412a984d06a650ac27b810f01ca038c0c083630caf26744c64363821e038cc2680e51d1e039c0c092f527ea0a2c1b18e6b0e262d946178bf1184a0c6c35f914e86c70144a948d730b4e4d0c74583090e265bf497c912884ab0d4c12a8601021e039c97a93f505165394c40885884ab0d4cc268181021e039c269836319ca39342d885a904aa043c07380d925ea4fd414595290682551c32b8e6b199631ec59f8cc5199a1994138853f27c63d125cfcb0b17522e7c5d3820927ad0d8ec26835327ca13d474783631cd652945b24363b09a13d474786f3021e039c07280e303024bd49fa80512a52518c6b985ab0b5e46c4745898d1b3e41d41b19491217e26a2a31c0512a5235cc2d3936514cd4f9697a835305164d2ea5291caa5db0a2c316511fb0165f8a7abd11f09fe3d5a971c0a9082d4a1ec82936314cd484628d8418a3bb2f8c60582f918ad472e5b58b6916e22c145b98713328946c6ba395e709f143ee6298c552b462cb286ecb71160a568c5b947db9c123ce47008059048a1f6c0404353851605f40f398af0652043c0728235071e0cbc1a94e07a5aa5e3a1a9cd431e3d029e053812506a6381a30fc63f0c3d3ee605383531f72535a387cc15184a301c613870f1851120e24184d097af459c5eb8feea1b30ca49bc933d0f161a8c9718394a0db0f947ba4e518ba2196494392769c1b49fc73f4c759c1a0adc1688e50979f30045c78c7f191a2e0463a840f179d37567fb953507f9337eb048b5e979f37545e749cf8c5a02bc7148ba716165ce44e793e4935f10ac7fd474f830205740c49363283e0a141c88f4f1d161d3c7e085b719be26ba3a7c5f71cd62d922fbc0732d7e5c5493684590bee0284a3186410e9e0e1a808ce891c2e0afc7234d4d80720ed497680809a4b35345b048099a4a2022671c10b1af533865d38ce119c5386616695a88e271c4c70c4e59847e41b2389d46f0e2639627a5cf4b30365202788c51126953a6685582831d7e6042747d3f5236136d63ae8db49c871ca47219383081d390e3948d45171e47ba70ace431c291b0e2e586c29cf7392c81a85d1206d392e2e785cb0b9240e2721ce431d320fa473d4e159d1e385487d902a9c2b385415f8e4b07d643621aec28b06520a141c9835c8b4b16947884e99aed23a6273dd01123960afc86e4e4387ce0fcc70a8e43057e39ea87dc2bf21f5169681792110b4a4772998cd430e8f2e3cb2c435da6621d1c1ae5659a3fa479c810893d1f09338630a861119c141d683a8b80a34346848734e1996ea1c4c5b24e159c320fcc1f38e148d871c043615331840a04949985655a90a4084bd791fc834f47d45a8901f1e06614c85941a3834e068a385c8df11c224bc48a99210e15594e33f974caca306749108df128c559365bb854516e1590e4e39608aa07540c5825641a56e0bfccc9531ba6362dc2b1fc7a10b1530765998c6d06d630727cdcf9b085e3a8aa57c41d0add0596a578164ac633b949158d409f3b3e74548562f9d6e3c2416a8e9ea8ab2fd45f98bdb17f651545f7562d809a35da34ec69d186958866058c5718b22fdcbfa8c1aac3f2fdc7948b5eac132d8c5bb8b612fea2dd288ec48d223942fe9c182cb056a58f47e44baba24a0afc85f40e18e6e03825a7cb4f17562f529d5c2370bf24c5c9d555eb9f2a3f5c600557d83fe2c6c0c25505848e4082a52d505294a3a141268e16a94b094412590209fc738447f154358232123493440b58fba02d27d7c855063d06568dd8e83203e06548fa4d87a8123eba259c42509650f8e1f18d86945f1d74517449589a612524d6d57d13594cd62e794a4a663029ca1a52838f124a0a83bc3772661273e2c089ce8c7f0de483b42818c7e0a026b9c2191ae527b612489ec8db31e8436c48c5841e2312945c2d5028908ae160822aa42b05ec90a4a198aea286228cc7910a31494610a92508967122c2594d87849e361a54ac04d152928be2e88a2ea5071e4c99a4b5789c64a2a1d6c42b075914ce9418b570a65578e32f86611025577e486859aabb70b1cb7c82aeabb31ae459c55b38a8a314aaaecde3049e3c1210ec03d0439556e1b68c58aa070db45bb436786ce2d8aa28d2ad0afd0bde17b94509f3304847cc50e39fbe629488d4f99adf240241514f3381722b82790c0b916cd28f651e857e915722ac75f4f1fa8e62d7a6c9d83308ee11f4871827b146d0a061408ce48dd316cc374973299ef33dc89f4d799fd6546c89242c79b263d941638d791e410b1e16382c51e65364e6c98f991fd60b4c78f4fd79fae672416382cb1fdd0ede80f91f91e060edc8f24f95b06a3e54c1b4fd7b392540c7ef4f958e0a1c1c8fe4b95972a3f5a7b2c2c905860b2c7b24f2b9f2a464a787c125054535066a08f0f2f6e3caa4e3c9c71c513ea66f18fa91cfd3d861f591ba9a833d846a08ff088b3209c22c867707b9480690084a509163dfaa80c06932a553f68b191670e0245aaa77d1f90e0247d2898d2592e3e44c28ced19d29b700ec0208eb6a33b3c9c01e8e9e85ef467417b54cf9e4e) (ReplayFast.packedGroup 6 0x1a76a0590e7024216e467291a08caf626c7fe461f8baa39ea2fcd3770e2117de0ac9198818f031c5d045a581524844d0145618b4e54a2296c3d907ae004cc8444ef81ae3d8c2d2447f812a651a0b4ca2916162d143088b42804f009c085816888cb11ec173416982d213dc27a802702f605d40bf808d01160a2c086899d1af6491c4a78a7108ca1804a93856b285a663c14294ed2812579c4ba838708fe2aec32e949b0a4e437487d84d19c1212f679c823f294d11fe27b84f509a645fc220856709791196013816909ea05d44ce894f14e20234045924702f605fc23f828508c912f6223895101ae1a72232c7b501162a2c7c684652706587a23fc02702d213d40ba899d129e29c4046808b248e35ec08684f702f605fc269828b077620fcc2885a70b520a14545956f280e65dc9ad84430a4e1c3c23f965508fe184c6348c49181e2fa43b58c5c88ff34945b84465b0a2116e65e82e682d305a4145802702ea042c4ce894f09e629c4389862d02f659621edcf1125a908561ed98ea82d30a2c013817f02ea13e410a871302f646c4046808b133a042c923828502d211944a7862d08fe116c79495571e1e12ecbc58a4288ff35ec046808b248e0a2c389817f02ea13e410a91b10c5a05ec41f85ab06b225d4aab8f0f289e1d1a232cb0516e62dc45ae853f33b9085608582150116253c232823b245e16cc2fe835909a1119610a928104aa049496589c288b70b9c9da983313250f6e6848cd886c7532c73c4359929e4bf212ad70f250106a65ba8b5f16d62c145ab8b7082d330945b591dd18a5029ebc896e9180501ce0d4853f0a7a2ce2013c2550212009c05391c906b2029c12a8027021247249bd817d00e64bb449440a780e6009c14580a702c206040f383292a666212053c255004e027c9568217014e64144ca804f050a550cb12856102d253b46b0865b0e9d05a62dc85b10de215fc3dd84f8825358942c185b91735029e12a8027013e4ab4084891702d20ca414283db1be25892039c255004e04240398171121e4724053937b302d029e12a8109004e01cc8e48d95023a05f4026809f00ea04a4ba380a709de0b92094c2550212009c03991c902520d6627794ec82530954084802700e647240be84f909de4c3a039c255004e027c9568217021204a41ac81811f8201cc73592ed0e36196c4b3839480e705840ae815b013e42acb5f971500e60d8c23f88ab0b663c4c9a294ff256e45bc27c87a90add0d6612a80270212245c094828b03ce39ac1ac84c107b7027c956828507261584d014363813e5894a3d85b107b50d6612a8027013e0424094828b03ce39ac14283930ac251ec53441698e321c7c6e383591d9104a612a802729ba16a41429624804f0a2c09484f70c5a0954084812909e6009c0b8804d1eee4724a12836314d604740b48e6b28ba00bcc0b8285127e2abc4cb93d523510d8e3dd8aaf132e1b320b4c25506c604a2013c12904aa009c232816908b639ac9b19255050a3d3c494445b8302057427981092d7e5c54039845b0cee11642db893f1f8245ba232c32f004d031e5de8bc51786645c5dc4027825213dc27982550212009cbf69427018e64140c09363050a4c3c3dd85f71e9e39ac7458b9317022114ade8ba0818f04a412a8027284e581cbf6810902ee245c5358329071e0a141c9893f046a187c2b6850d08c9009e12a80c1018e12f40c08fc1308e009c42289a4897b04a427b825509e604244cb8a7105160e3c99844659a86587a1b1cfc5127d04a612a81293236042414580f706c601340b8817d097a13d48e482ad02920a14a7692151b2a29ac16f89bf26ca18a499c85af131a0154c0b99890892620420e92f108ca14b48128e171a9a5234250953d0a1a407a296c41d0f2a5d1440a881d10f21f748d68e3d1d1256442508e7d08723a0a25ed2ed025111967fe8e6d2d52419a1b1c2550252646c084828b06c664140c0815b02ba64d423286f30ad612f428cc2e71ac20aaa25ec18102c239d407b9383097a3804a5380370fb512f6c408b8688cb617c0c04367aee20baa1b1c12906bb0a2c0f34251ac2e49aa0dfcc13063231ca03ac21500ea00ba0d4cc6d0a962cca0b1cb5f06ce2c12094c16329da058c0948255021206a40af990526ca0b7c54a41a982c613d40948255021206a40b88a95029248546ca8a6b30a2367c14287b51ac24a4c39281ad0dc248b41eb98170cad06a60b184f50de604a412a810909a606a40df93631e9e09540b4818102ba04243a790071d160ab45b28e6b2eb261dcb5f9715064211642db88550142206c4ca8031044506fe0b4828b04d639e474c81bf1cd63f045418b9f227a3a1c12891fa835305a423a874e82d3509ca6e85af1f81058e094825502120a2cc3084f9009a05c454a8149242a365453581692e8e1bbcbbe816300ea06b4c27934a82d30954084812930c236540b88a6b152a0a2c14281a900320e544c6878b051605a4b8f8237311e16ccba4932282d313e47458169239506a6c30814909f20e440d48353ae3e17e494986eb0a3106a6c30817114d613e40d481690cad06a674591ca82530cd4197838f003206a412a81771ae2062c53584f902fa042426985df06520a141c9812906c60d74cc58169101a2fc44c181251a7e00bc1a980c70add0d4e4c1828b1f3a41ac5a0955b06a6))) (q (ReplayFast.packedGroup 6 0x2374491896916423bf43c08b05063641ec5964969958a082c1b28375164a1cdc7708b2c92af255c56285410f42082c2c488e1122a193c5828b5512b753b459b49578c9e15040108ac504160d94a0187833049253e3d287a118e524ae0b9857e92532f6c9958b5e921f52f4a2848998c720972448d86f2f95212601f8dd328911f6e1c799e88e9f3a7474d4747a0b64fca30ec5d9240916be40d890d0d9254b434b90e88a6320844fb4519a32a460c2129190890310accf34411969e22621aec0d908b90d6691b80fe86a74d149a6812703090c0e16f8890850b00dcac4423185825b8a0e9c2e122e5073e00b801f011d069e03280f483470c0c11b419b8ac61dda0b9c64304c9056e3c29724821f508c6d2410b9f0a47f416a902082133c3c5cd819f0e9204a41b0410792560f02072c43b0eed038ea7791ec81af3a248fe83eb2381032690094ba818b0fac77840bf85fa3ee410240ad97e230c460397f51829022e25f8e7480eb28ec633857e804f17a41184021804e022c0628021029a14c2010c075004e022c05f80c5004202b400c8e131329008603a8027011602fc0628021051626246b140ad8116009c0e780ad020e35ea056c027011601d401080bf018a0a2c4c4899480eb022c0108027051664ac05680c902f2051c4b492ab152a006403a40c9815a009c04580bf018a0e3c00c8e1313c102b61ae8020811b12847c1408b8042009c14589890ad60324045895b01ae02b40718a57040a2d240ad808d29a65dba046c02701920084145898912b6022c06b80ad01c6295c5a4924d011a18b4c6f82850345038e01381ff01c624740c240ad804e0a2c01089890192256c046862d02f205ccc95832d03ba077c1028abf2d42255c88f96ed0f3214bc05640d7804e0a2c01089890192256c67140c9851600844c48027309a043c9fa8a5101c601d40f38e1e80eb009c07180e5123a502a010c021021a0084046808b004e01d40b681470a3249140e5810b14ad01d6010808d0116009c42483810042009c03a828b01920efca3e85ab0b5e63d44ad810b1af62d249268b9b1c850326010810b0116009c046884900ea0a2c064818525f6056c0b0815f150a0a8c72140c980420234045802702ea35ec0e9895b13662a444dd40758042009c0b98075020e384c70e801880eb0084045802702f202341c788488043009c010814d00ea60ac064922709026234c264075865e00860138353004203240a58147082201d2064c1810312035c2db971480430d4c01380210296051c0b7835900eb4bd4bf08b528043187401381a7018a0d4c05f802102ee04246b88d9d066a009c06280bf033601d406494270516350c5c7921328e62e1a30ec027034e03141a980bf0e9e00821a9c0270e8e031406494271cd60d4c2408531828e1042240d45d01ad0d4e0138747017e03240628353028e25a430e92ab02fa294400c853086a7120419a87db0032009c3a38177018a04246b88d9d033626acc0b8329050a24fc1c9835309f11f6e01387470e9f05dc93a4747804e043cc2680e301ca1d1ca0f8e1f029616bc41f8e6b28b91d1e013810f01c64fd4072838f233d00864f0950f00411c7e19482368dc31394600451983b226f488c44ef8b4e4a1a240c0270312060c1c789c8882325a41acca95255626f20d3c027021e04be1c7909081af4abc01340c18902125c8f540ada69e04ba013c285015a009c14580d7011a549c2b589890c5a6374060816d021604344a7835914b64ed42b48951088e0e8c61a40c1815a035c0608027030a0584145808d02b607fca04862d2bce63742b585190347663c2b58e750c5a549c5cd986f087e2aec0d18d271946320c63c8ca50ed632820d1c8091915035e0138291018302b4145972a815b0a14060808d004e1c7c056816d0292035ca3e83bf0b5e255c4c5894f14ae02740548443276a680206bc1a3004e1ca438f80c1004e4ed497d80ad0216295c086814902da0ab414580f7133a262c4a780a90ad2110c21384ee815b1c7c0d180c1004e06144e6815b015a0efc2d58366815b030438f8027139a54840d1818502c2056c0ff808d011603dc3708cff021a0f74a2b931f243a4bec9da85b71c9a102c8a180ad0822254406b81a68dc3030438f802703460a2c39489cd2a4206140b086e1246a0b9a370cba119b632c418c86e08e3f030404687470182068c013828b030a07fc0b0815f121e068c013818502be05840ff871f0182022c1458cff07ba16cc3ed471f8182068c013828b0e9e061438f81ff02c2057c487c3bf0b561f6e5cd92fb1c851d3e060808d0e8f042c52d471f8182068c0138729004e06140af952102c20a2c97d8bcf19aa51845d08cb90dc102b62b480ad0add1b865d08c7d042a6704658469d861250c49c941a3865e068a0d4cfed0505068e1428335018205cc0bc8313004e0a2c0858205071e0ca497d80192a42068c7878713222606a49b49333211503060138291065e009c1c780190dc21a74027942701821d3a34ec38f004e043c9fa8329050a1a747a7871e8dc30e3c013828b1fee1f6c194833525f60a143a386e08fb7043c194828501ca08d4c42474f93c2042426e47478212472238fc6051e3d1c6667299a114e51c3e2ea93eb30c51bae3d687728dc3543c5e78cd51a811b364da83dc82d308540b48139171d) (q (ReplayFast.packedGroup 6 0x205443c803d0c6e025420293ed017a13ecb27498d83fe58b46bb80472815262e5088a7d01a52626005967292fb00840b8955892f749dc16695df10e5051612582c9028925e6189829092d318b49be841292b70b345124957807a0b2c12685bb0b424fb24a6c5d9006e0b2c1258222926700d416a824f05b1244e01098ec9223177431548e38b9e093c95183eb14c522e62e7824f07d622c602d828491430e3c173489b804257e2444c0210519221e193884c811f00840474883b0c61fe440b859d2b611f8e049882f0fc6241477480bd06d61d9241ac5c90c3250a494747f58c7218dc85747ed808e5c2c5324781808e1dfeb8596710efb026c52b4779954e64d23b4d1190eed1d8e70094a704823ce239ac05904820a12397c5d520811c2e1dc83bb0b4e488a384c4c124d91b762ee846a8cd319a43be46b19b3e1dc2320c03d2aee5b5a2ddc5d90596559c111458faa9651643b2454195aa2fc403f8b5e8a073ccc61a44b98092061225ac37503590fee9a283a2835307ec0cf81a8868716ac2d38eb28453064c9e841e9965a08a459986b1165a08a459983fb166a2c9c3db8343097213942818b2b03d22ca42ca859309e615445978b310daa0f1423184b5116e1a3c443860107e9140e28181e91651140e596822916660fec59a859509e62cbc36a87b70b26149c59384e50972525ca128b311672118c3ce86b90d1e18043848935117222240f641e9965a08a459983fb166a16542798b2f0daa1edc59384e50686008456284b9083a0eac2818287163e2c1406d97890206220c0f488b1096e11847cf8e6d02f6413a281c3ab0fda2214c7183f687f7140c5948b2d0c821dfc3c183fb1672151c32785411222248c3b4876306ca1ae44ad45418a062ca41fd8b390c9e2c9cc6b8b0487f72cb42818b2904522ccc320866316562c9c1d58665163e1e143bf867d06864ed459083fb166e183c27285bb0d7e221c499870887f74ed407987bb09ee0cd4c8a854107f6163c14895270ad62e6c50289d10fea434a320cb2d04522ccc32086b1b1be2cda320c9890f462cb42818b2906861a1c4898885164e16ee1d584e507ed140e59385030c822cdc3d1860f0b75140e596822916661e0c331866516562c7ca4b94cd24b2637c97d893f33762cc41e183f9166e134c2938b2f08c6140a2ddcb2d04522ccc593834300422b14343891312322214444889f0c822cdc27283f507861ac459580dd27b22cbc27985bb15665762358cb2d04522ccc25c9425127e66ec22b8b390a4e1c2a320cb2d0452264a2ddc885125e0fd438483c30d9e5c122a0c4f70e510d0e010898d158908a68328021158a082c1148b392c7e23843f7834300421e04562434386860a1c59a422986862cd40108ac5041612e44bd8b0504524ed40418329050e2c7c06d87f3166e43dc47087ef020601e44b692c11bd208e4c404229a76a2c8c5828343166a1eac0108ac509722c8418a8229166e43dc46f892f31c616ea114cb0516462c8418a87ab09720cd4a76828706f22c7c698822916490d0e320875306862cdc0108ac504165d74470891512fa25e45828b550c224e04c918541276a197c33085d1253e1ac4590464196720d0c59b8021158a2c1430899230d722cb21a1c021158a082cbae88db10ae230c47087ef06862c8c46f884b097253b41b286dd276a0de45908b2529662cc432086e3165e5fe418a8b048dbb0084562820b2eba236c42b88c311c21fbc1a18b2311ba248c46f88b516721cbc3718b2f0b7e118439a8b250e6e1b7239ac02112ae2ca4a768365112e2b146b08b210ef21cd4598941707f2101c9f08b2a8e5f2ce4a7683650f6a0084562820b2eba236c42b88c311c21fbc1a18b2311ba248c46f88b5097215fc39786dd1ac22c843bcc98f16591b760108b3912ae2ca43da94ed0716230c3d38571164a0e1c9e38b2f0dba504447683c30cca198c58f8b2b0ef20fe42038b3129be4fc21a1c021158a082c25c815f065a4d94147883529da1ed41b28a5d0e5e3bcc592838706860b7c0f79498906b4d9425c8f0b0e8a1d0c5968b25166260cc294894d2c2a2cba3f9cf0b134e2a2a25cc969166e2c9c25c84e709be2cccc248b2e897320d459a8671163e19bc595828b158a25a459b8b2711c62cccc248b2f0daa0f14a0c889b114222d43f984b903d2262c98848e3906a2cd43378b2b05162b144b48b37164e1e944c59644906b25a459b8b270cba1e5ca29891911c6227c0108ac5106a645cb4d8b2f078652acb8284d329e22cca4b4c9691327637c599498d964e262e03f8b0492d316044b4852713161e4cc92498b80e62cb24b4c021158a2c9c32e898b166a25a4ac1498b866a1a2cc284835965619e458f80db106a262c59948358cf22c7c1c6866f166a1e8c32e879730922c9c59794530c1e20d42ba86d51226494c113892f13020c4c99e8b23062e2c8455793b5164a1cdc59c498b965619bc59a865d0416616459349898c222c124b4c61316091c2e59783f9080e2cc439a946a8a830084562820b12d22cd43dc870b167215041ca831306522c8cb8d8b2c92d300844ab8b390e171c2c29d8b2c8e172c149da8b2106361e940108ac5041616244b48b350c221c2c35f8b2c92d31e94105858911c21fbc1438781960a2c7c06d810300fe2c9a2a0c7a506ca2b1410585410b12) (ReplayFast.packedGroup 6 0x2a362a885928a6701acb3543a18a6653841d08ea91a0927de2a2820928764b7caa4462596da2dcc5b4991716e915962518e74884f1afc7c44357994e328cc8b8ca0853f53b414f95e70f6a15941ab8a5d106e189413e940712da4b04c4e43578f6a057caf393650d4e0d5c13d84268c4b1ed4af3832d14ba20dc13e94071b062f4a2b2c7b502be579c9b2832d06923bcc10288371825109e9b2963d13ed0a7e0af95e726ca0cb4010829f0f6a53b49e382df08f62a2c7b794d51b0e304cb3f87ed2a0249f413e8a2b14ba12d428d8513084e2a44b1d431187da6692014ccaf1b6a00a217ed13923f2065438191f4817f13dc2b240a39b0260f203ac12105ba26ec05f871d014624ac51e87992bd201d417e8310814702fc13c80a280eb1c7416e87992bd21d1416e812113763734af4964100e902fe16e8121137602fc31248bd9d7a37ac1208ec68c4b0e4c31240bf85fa02fc546939f04ee390c34688bc87a71a2c1e940a385ba085c051832b00423c3c930828c8c4b48ac6e6868b0c49056ec2c860f02b5177ea3e85de9d6710acb004e9b83d22ba405c8c3e9a6b012c4894861893612747c442d385a610bc3ae8d3489030b3c0208860883f12048ea841f23ed3a662dc801b2bb93a3e33794cd20d139ee21b9960925737dc13a801d034624aa73ac4a11f11259601095e4869f09d41a7839113c22f4a255d51912ca24ec09884aa974f19bc5d399d69cb33b54728c38f1db5392601e85d50b1d140e28181e89c870a04495496b92d6206c48682c90e0612943ad859a9c831c0c7c4494b903624344d24467806e09041f984668f7b54a42d59538816302c43de40b58bb20b5405a43c1886a0f02479c5db007e088440e8875129610bc40c89050fca2054927973b11e6081c217928f04b63ba447987650a961e7c9c894e3259138ce31c84a72179387e16f91a2967310a459c4dfb897637ea709c429253137eea2f802532e92ce631b8095260651643ff424987e20924bc04b0d961a2eb2128c11904a1213e59c884f094a12349014df1804263b49c58a649bd33b8c0db91549ba7381472484950946482a0ddc1bb036e3c52516c75d0ba228b224cd0cb093e12648bb4dc9a2b61c048ae4d359a6a16847284dc79b024a5a6b8c17f24b935368368dfe9a6b174436593a11295349e01092629a4b1d742e886390eca240468bd24f107a1a64af9408d811a3da2101c39b0405342621a941a86030c047a74ce996963c9c01a8e1699cb1b5c60742738cca09ca429c7a310a5338e2d997b9047533660258b2a99ab179c1f3861a87330efc2d3957085eb024c2e983990c7206cc0d8803325122f1449b82f50f3e21b407c924f04b61994343891903ee044c02b84ea99a310ecb7b4cc1921a492265ccf05083a47f465c95791f0932e62188b1f083a58648fa91e707834ee41e08015002e34d2659c05b2a0d319e1e584df079d2c7e58f91d30842464c7e28c66816b01046aa953f016a207263ec2ed1f5d31ee164824b2a7d31e6176823c98cf474c21291f48ab7156cc1946e7825a0bec35486e698c7008406947cd8f9a07c23fec81d00820b543fe4b1f963e3c12559c39f1565071e2ea81c693c307ec4f045358ba667f2114c535045126ee3cb89ba982701b4ca7474f87521d3a36cc5710db12fa61d493608a3f172428f4bcfab6e1a825e2c5d31bf52f0e21795ba9753176493c4a6f8b9629ba1abc6a706ad16de2db8de88c4f10ac3134ba78be64832406c01910192e960108ac8973f07bc8c44b9b951a09924dcd33f13712e665c18af31902261464d4b9380a248e25abcb9917012d4e0f48f2115912d3e810925b201912d61c084b480e707a403995b318b1246e081891b13d12d2e01b80411bfd2d161f98e7c9267124c4994b419cb240124aacba50d3d0f5633b845707a20f542f9895524b22d0257bcaf728222bb25a1d5251e992d0614687b920012cfe1a582ea9673213c8e24b3789ea42aa59ac4fd084a278a0e3c429012a618c0e386370852190429c870e9667173c4498879103e2404b24861325312cc62148cd0965f1074a3e4b2d8bba4df2458c24f11612cae034808e9653012c0474b278cb61e641484b25850e0ca4a904b23808e65824fcc2b121e5069695a89f9282e0692062cde3018a3c12590d1b507d639f258fc42923a52c16bbc902e80ef01dc68b42f785ee07a2562d0ab1d7e615c74c4abf8f720a1c5a54abb867240fa559c2132b5d059e0b38308954f104c14640ad815a30ba50ec1d70eed1d7e3af911722221d6c88a473b943a318c63642958e760a54a444a63830a06245319a1e952b2fc45fa8ad517da2ffcc798bf891d333cc6758cc1196623a467440f5a4fa03d2531c021133a011c2e296ea94af4a6404a954c8147028c14081730f310d6e0cf8f9906b529460cf837703c1290e1bb94ec93471c544d14a3ba4fa069a502cfa7209927de19a95e712da01a46c38f8c93c307e46e449d1871e0a424e7ce5f057e39024e4d10b22ce1c0c8b549c3807a56724dfc2ad2cf20b1a4dec03d0486119a22dc7b530a22a2c22d46e9a7b60934c9442a185421ba20d1c7910f1620dc0d149bb8f160bfc69f49b58f6a0cacd0549b3a21e0a324d2c6972cd91af635786bd253d265e3d284e700fe50824cad32f313e3be24c9c1d7113502f694d881d0fca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9be074826e83ef03a40fb462b81d2202a2bbc0e911e115d607488ec8ae764140af8ede8ae355e441f98310885156e0ea8a1c892b12547028dd30aca3e4a2a7c02115c90e2e07481590716237c46d88b50f9233ec2df452b871e53b2068cdb501a113a601b82410441125eb348ea888d3251461d442d949218aa211c3ed0b9a0eca067c0cf02de29aa1e4c06700ca2a4a074c3c91b963714697842301d210b46cd849b094e36cc69c804d03ae05ec010897d02fa348c295841d1afe35446d5995524f62532216c3c91a5e3f1421140e988460f2469780e91f8a366a074c4231b9637142e883c91a5e15cc6a8804508d236bc07483b510da21e44748dab087233aa074c4691b5e10846d585092ae616e49ab8d3911ca207443a80e9092e10846d595730b721074af740e9884236acab985b1083a1424972895d01d237ecc8f8db31b3a5b442168d2288d301142b98469117e58cc20e87cd1b5655ec69c4497835e075c0ed8d391b1e1d744358d6f0d5204b42ad96b921aa33cc2108daa885b10742108dab021a26b2211cdcb1b8a36e4211842d1b3610ac45288d310e62ab46a8442d9b72108c6e28dcb079234bc02783bb083a10dc4678daa884737146e5875b079234bc2508497094a366c6d98d391aa228ecabc80372a5636fc127841d086e36ac31b8e908803075444d43c99b9637142008db91aa210c41e48d39094a050e0dc88e505aa050a1e4c42d1b661d6c2118d9b0a9e36bc1e487bd1b4510b62a78daf092e23dc46b88d311aa207c4838925253625c4ae88673055a363c6b28ab51add0f263ad84231b3610b46d98497079254ac6df442d8aee54ac0bd8dbf09d2348a200cdcb1b8a153c6d7888b1b6635442b88d9b085e10b469c8123080236ac86a945f1ade12ec15f8da311a26292200c5d10aee302420045718a9e36bc1e087e71b5510b62a78daf111636cc05785730aea15c41d484a7085a14246808cfc911735444478d9b093600fc2e8842f076a21dc40f80af09a6222c6d5854f1b5e4a6c15f8a68911f153c6d783c11b5635443f3c5771066224c40f87e70852153c6d7803d11ca4a6cab58c9f1a71153e4ab8d9b111e36ac2a788a71b71153e218854e914f10d47cf488f8aee20cc44788a708d230246a84957807e255a675c50919d5327e15681af172530264198893103e1744cb14957885e22fa421c70312ad13a642192a2879315d42b883e70e0213a41e448f788622292468c3e51475222e6978d9b1b66175c24d8400885b34bc6d58d9b0bae129c20044238ae615c44b7842d09422342200c4230802222cb15402d8bae00b4992886f0b3e23da534d0d51add28ee0bd8d22931700fc2e9960e91d31084caa47c19682419a33bc02124f919ce3ad84971461177e0bd8968893312647ae455587ba114c926445f963e47ea097c45f25f604bcc7a817500423b7c97d812f31ea51f433b84f727ce155476285df193e5abc61045dfb1ea4bec097947d0aaa64a49f384f71d8a05fc33b8ec909e6177c3e086731af6634467880a519261c0cbc88e190b720eac6888d0d08ee118c7b547c1b1ea1f0409745dfb1ea4bec097947d0aaa64a42ef84f70429155697d85df30f504be2ef92fb09ee18b4097845f8aaa24fa097d2fb09e663d4010845f08f2578497d84f31d92117c538812f283d117ec7a93e725f613dc2798ec90cee177c47487b7035e2a0c762900719263024904845f236523a63db83bb1f3e005c23c8a8323d11ede735871f0ea358a41dd471f9cd63e7c7d846aba5aa2d9a2efc7b72d8e19dc97d84f731ea177c33799d726421174c9e80a48bbf4bec9f384f70f6e639c14396c728663b2427998f50042267451d87510d161c7c474898b039e177c23c86aa93174bec76482870f6e639c9f384f709e65b1ca198a3b0ea21c7c474868b31ea632433b802114d205dc1c7898b212229c46958e6b1c0d34ae7cf8fb1015929a6209941f1f3e29c47458fb116ad1c7e33691db0e3e4a1a3a8c2870d1e64f4aee87510afe34ac378896d280e23a251dcec925f663d401080fd150a05dc4c548e9804225b451d90d891571c0cad2897e8cef4bec27993e7127e15542c68a6911d23fe47b3867732ca4becc7a84f3127e16349f38555215629a4455888898133e248d38c9291d34bec49f84f30aaa63d49f3858d1d9213dc0cf947700d623a44b6965091d33b240fc92fb127e163427993e70aaa067ca3b806b03020c4cc7a8013077629a40e881fb0a1613dccbd92d512da639cb958f63181223a277ecfcb104d29a679e83d714d2067c98b4edf808e35da764d2fb02fa24fc0ec930e9d8f0104b3a4ec58f76639a729c04703a229923e7c7cf140935d62b586df1ca5357e0238fc6897305846ba84b925b511ce01784731abd23a64748c969d7b1aec8a74e918baa4fac110484f9d7a213c7488f889a43348476f4ebd909e47147c4848b1f153ae6b3280372b3137ae98f956f0b620f54b4c84531af5261e6f58986940b28148264b419d8610bc8424a05940a2d02754c17f1d4f634c73ace75047e09348414e75aa0a3eb26f5cdeb047e09347624e43a52e36d604d809d1af51f3e3e78db51bd610bc81a82471f6537ae75c82471d4d1f3e3e7842f130d36d611f824d1d8a10bc84946e98dd263426c1d6bb0505341613b9802994f09f4c5b4bd38f6e) (q (ReplayFast.packedGroup 6 0x443c98794ed0032041c0ae840b0c4a227a205c6f70032041c205889f02ba007450d81c91ac5227e37b966b020d1bde1ca878b0032041c0ae8dcb0f1a443c010818925b62664cab86f7226e102c80e91630586053454a46f7a61e4b6c6fa415d802a357a083d10f261e53b437b889f261e53b451492db19ae28a40c3815d0dee4b6c6ea8189276e04741ca878d00324e640834a2996ae00845144b57a9da443c316930f29da444caf5814d081528a6d0e8a64913f004c44f840b1452012402892db1ba928a60c49405343a18b4025924d179633fc8558ea6913f052cd0f46f7913e1bdcd0f4625803a26643168069099e3a9c5e5440ba9da443c1489137113e0e543c58021099e49f4a60862d081663b40248a2888170a343168cff299a5404c6a8624820f37548dc810708165afa514d40d145247ba44fd10f29da2d5c44f91370c5a45c45b2824d1fe137d6a768cd6913f0e543c5930f29da227a5abd4ed221e4c3c9a38021186207a46178adb185630b438991130a8a4f2c3ae9922913f335c267c161128a133a37bc3950f16052c6e58147029a008437b82a3033e299414846f7a9da443c31683950f16052c6e5814d268e324c987922516ae0a440a58021011e63b403494ab19ae423489b8247241d15de2f385e52d36227c2bb437f86fe1bdc37e86350c661f226ecc5d905961c14a98894c8d4b17cc25d953707ae007c9a285ab0d4a5774cc3865a9ba70b2c381975490f717ccb8a442387da21eca4184229b974aec595933c973705bc5cd4dc5817207a26dfc84505ce30026dccc210c2a30fa6d9c1cf149d15d636887310d5a1e742ba96dc9b5f168487f44ff9eae13fc88e49cf939e383a697d5fb1fc106d60da89530c6a34ba6d1c04522b1363e02180412e0129265ed8bfd15aa5e7c5ff46298c524c5c5244d6f8cb610b2058c03b026a02c25ead5931aa911be24f846e96673a0c7b091f4825704acbd64a099d12470481288b123f927fe1519009054d23367c1913923ca3a0c8fa89ff23f10d2e2bf834b14d9224e0be8fd68e1718ac46644c1b35a2f542a38bc088a345948f2901f23f21a5c6d1414388a2050c7cf91e888a312ec3854143a8fa363c7cf83b90b4e0eec00983dd0976406ca138f9f2ac6282422483b90b4e0eec00983dd097647ac2609715002a55e490d8eff11264734bfe8451028645bc59941439dfe35bc064814323c92cce7319148912720cc2148c091126331440f8b3311ca3e3a6c7c3b90b4e0eec00983dd09763e7c8f58f9f0772169c1dd801307ba12ec8b08f9f2af20ee42d383bb00260f7425d8f7f284e3e7cabc83b90b4e0eec00983dd0976406c90d92911036218c3ae8d8f1dfe36ae0db83729b474924493881f260a23947014d9b80820b3cae04d8f85aa0b447af4d7f89f64b120a1cf7f2036050c8f54d6fa3ca10c477f4a1f85be5be24fcc2cb13f11cee39d8a1f18a535962ec85d12061030606091e5090a47e26a8c2070af534e60278e7a905717442cd86c90eb61a5c8f24767a2d207de3ad91648367661c22b405782320e7c31c85d5012600f4112930127da54744158815103a206406d879f249e13ac3f287e31dd2552c39b81b9036606c43b389430fe207dc02b81029a5f06440fb885b06893376746823a8f6f1edc735871f07760ee49dc850d002e16ac66e4d2b9e9e06849d5491b8416246a3b5c4f5268916b63b5823f1f923ff481285ad1e4d1dae82290671e6e16b4843440997b62fb44948bf917fa1f043b58bf308122fd2691ce9f1ed210bc7c345e38bc64a3a320c5d50c812176947885d04b5344608687ec89d317542744261868e5a5c04f85b904c2535a686c699008a67d2680c2371e9e5c5c9494cfd807e00e40228dd899f733ec82b8df499f7383cb618dec99e747dc3ae91f899d741fc11f901c993f478c8f984931f01070e0e1899d20c12f661e2943e974717a44554b97934e196a5a1c383332d2b96bd8914e8eff0124086877e956b11ecba392b49527082c9eb434d825635ea055d259158a02ac4878f13069a3dca534c0691477012404745b7829a41dc2db4a1d82be5a0a509c70100820b546aa958b1036167c4868fda935f122c68149ad8c6e0e742e585e9041e204c94f88150d824cd2359c637073a088474886b31029257646d88e110ae1fbca86834492af2f645cb831717212516010899d02c24b6c8d5818500d649f44d8435986b243da48ec7a516850fa66f183e91de124262ea8d550eb657c247bc99d08151b86370905c819f013406748f18eb61cba476c565135d23a601b986691af45a47f78edb017a457a3afc75f18050dee173837b11912356484865491a7228c51941f1808207c2468ce890eb63a1a29cc59309f107c66aa881d263a205445182d505b207c429c92728a332e8c2bf441f883e1462036c17114d6267444d8a1300da2472467c42f1ff5034602380d0917f06b453248a795aa2ff45ed820b09ce4e1487b48a58bae62b2435c86b14da00941308124911f027ca604837aaa60a320cdc7db033508e641b8238828b47a4811913d1f0e46540a28e8684c309dc13045fd860e17f4445c23b003e2322439d23729e120ee4ce883a90d709e4bf4480b8ac64a5a17ac16f02da05c414840e981d20bd23f3c0e92ca51f36074902c8c5f03a431747c981d2494a08ac0e90229) (ReplayFast.packedGroup 6 0xbaa0f1c80d03b635aa0a5cddb029507366e48ff50e0222c473441cb8ece45aa0a6d1f3203a0b448b140c18182519a0a5cde51ce23a4a06bc2fd2e861d6c06b41479f2a2dd2076c14702960bd40f180ed147203ac1bb849881db05340a382f503c607340a581cb040a03ac14084cb099207540ec8a73025e06bc2db80ed014e5884850915120b2452c76c8feb257e4c6c29e8e4881db05340a382f503c607340a581cb040a03ac26584c900422674076812f0ab60a322dbc14d028e0bd40f181cd0296072c10280eb09961324010899d01da04bc14692f90ab7182c5328d53082654ac74544c9a96a4cf20e6c2f5028e052c0e5820501d6078c24c41cb83c6052c4ce81cb135612641ca878b039a0d6e119933c839b0a040a681cb29da078c0e694b1055e4be43af4281b3d2078e140863f071e0a0417a876906520534a58838f07260a04967833502fa051c0a5812f133a156c07680eb03f6078c293856328aa444c772428187260ca419a838f02f20bd40a68147029604c426481fb01d63d3c140835b014e337c5ab8675303e2fbc4948aba850307ec1408d3f0e31132619a814d07260ca41c7817d05ea051c0978775147244640d094b10b6e34ac13e873b014e29dc342920b0992103a2dbc77503420bd488c8a39029a0cd41948179025e1cec0538d1519bd132e0e581d503b2053426585b72685358e053873b22ed357e1cd85cb27ed34968ff91d7204a19047844d19a3fe47ec7838e87237e172c68c42bb8576349264fd82f2e7d2636088953e9017202ca6047c7875a16843e348f781ba082c4cb48e98e064092005c2b500151906214864083e3122c0f8474f8cde23da036c02100d917f63c585fc8e1317549474311849a0c42051c10d0145092601c8248860307e41804203841e080a31ec021131916963c88708898b18f42d24127824e131201dc74f007519c602288e8811707fc045445b851619c209ecc9f02790cc6198845a93db01644f640bd885202f26a3c035272d262603d89888e331c6410247e78d021f9a2f6d6310bd92eae4fc8baa92f7267497f48c7894e25ea384c78b0e111fce46387f28d631ea4358469d82be1a7269dc2ad2bb525f6026897c9a5f34ec2538a04860f34fc183834a990334bc7df4ae59e4e09347c241f595ca07d46404d3b9ea634ec12682471e3534ee797823f1e75348616a914e85673e2487982b31a4134063eb96af31b60934b9a9192997f44fc88d97351fbd13162628f17323d328e6988d009903478481b4bcb9b8a2b525abd0f329623e2255bc375261d1c8e3cf86010e461f9a129d30104a51c8e36787228e831ebc31f87410ee513bea3e8eba877355e427783b894531a3ca0098b71d4d2856a528b2d310127beaaf829093930624a9387289367584437842f783ca0bda4d8d91b082526662ec85d523fd25ae2e6967c8d3f043406945cd9eb244da1e4c2cd05963cc208ec047111e5a041e4811c884717342114579a0ce610c8be440da6d64e1c34f44098f223bcc18682df2bd106ce4ce81cf24fa23ba05fd8031ea9006e3d88021039e06cc27a86231a761a844ce89a30c4255bc390801b24fa549c05f8e8f2bce23249c182e716be16b47a98fdf227e0fee49e9134817f18843118715148e1d2c2e184f509ee35a469b92d5017e28545489937237506ce19a8021003650140e795270c4618843d8829f278a34ecc6f83fb03660a0c305956f08ba34fc4ce84090af106ce010829f0c4634ec0e787b107f634fcc6f801b2a4e2674393857913de66bc3228ab703664b544048c87192a326c64c8af3282632021fdc99d1d32008414f801b039e0d9a00dc17902f6041c0109527039e05e40bd804931da05b49ce801b081a05346ba8383055a1bccc6f93450ade0fec34f83b6881b012404792c1271e53b200dc01b02f205ec083401b803600840e78049011e4e3c0a844099aa610244d48315197e301a204c40917e1006e01081cf24fa05e4024808f143625ac0bd899d029a006c2068d61035925aea93844088a727e44d443dd87ba011401e8ee287bb3cd47fe43d5933a05e4c37882708ba351c03599af331e26c48d540f181e2114c1ea83dc92970084c7b403b9d3a3ac401d8f22913f4b9c75840a9aa1602a410246718ce219bcbbf488380260434b858a1a8def15d4409462589f655b22c1c0cb00a5157e00b8a7689e3157c0f040a7814e5bca24cc021136507262ea8882823b00649b3809f039235cc017858304ee0472205c5e726b90e5e01084f1065e13c40bf83970816549c6a194fd18010e5e69a840b09e20ccc196804b107e16ac0e782a713060eec20e8397086a10ecc6f88d6872f13c4025883f0b4e0cb49a9840b066616ac0e782a71306549c199817f0a5e645424c8b87194632941cb8c8a89e345a40258625077645ac37b84351fde549c394840b058e442c8b38fc500960eec379840b1eba107441f85ab0b8e09340ae88d722c213c49e746f788163d7416382eb2a4e18946cf8da522d6227c8ba91110dee3fca44fc75b094a32a237bc40b1eba0104025883f0b8e1894379916b05d60b1c12688cb12d6057440a916d2a02417c55a800b2191189620582eb058e549c4e48c008817549c010817b02f236a439481792a023e945ba415d92963552005c83d10420bbc12396890016009a083c3950f16))) (q (ReplayFast.packedGroup 6 0x5f6c60f8083030912f609986cf0dde1b8c6078c6f141a138c46f892f276a2ffc18b84718d7e1c32206d3b50db667a45ff8c6f06260ca4672901285af04cc0108ae70db667a46378329030b2dcc6078985185904ce63881330a7a3152099cc5518e206142658313030a07a43d0802115ce082c2588c2d09c2162c46d885702662ffc26084c729da303c25e8c6e82671e84105858b11ba248c96e88df115e0db4501840d02721b049e6813305ae297c3988733115a11c42e988d4899707a46388c55185a132c19a832f18de5e6c5ff44cb8f420084573820b185a13842c5913711b613d442b8c6f2f365c6c5ff84c7181d11362978335128906160108ae7041606141898335065231bc607971b18a90616076802115ce082c0b081850302315426984f500f25d9c6378c2d06b2238405787ef0206036451c8c1f16e60da44c2844d181d131e940828f053a53d460f44c19416281c5ff930d06ea307a226cbff07022ffc226999718d111365ff8c551dea42445b997b9053e2d2451c8c6f034204ac60f8c65256231748ef8c2d07862d1a0eecc710b0215bc6eb820b0a4e1e842c488dd1246077463794ed325a290c1b28bff183e1cdc4c741dd81da082c07b844d17fe0cbc1c081dd0ae6303cb8d84bd86322dca226c4e301da3b4c1b48c0f183e0ca42b98a84881b0db42ad43b99b8a30f21d3cbcb17e50aceb7b898283eb408c75b8fbd203e409412d92432ba107864d484532e19069e5a6840d12a9053e7e8904281eb4c3c070c7bb015702aca6640bf85164c3c1b287bb017e038407a95270d164bec0bd8ab1025e13dc0e78d110d422dd45b58ddd16a650945e9958e81eb4bec05f95b509a60384143828b261e0d943dd812f09e613dc0bd817524fa34445ba81a71af624fc34784d9074e03d4a128bd303c21f44bff82b317222e2c5c39395171103d6145927d28fa52a435540e18f76164c05f828b133a0a1c98787bb01c20dd407a952728121a2c97d817b134613cc0e795dd0d4208e49c18bf681eb4c3c070837906ea02fc3dd92fb0d1e329c27b80a703e9038609780bf050e0a2c98787bb01ea50942a9876d0706034c070814f03ea261c28192fb02f651f4697414f8516006c52392fb09e605d40e795dd099217c207ac12f017e0a1c145930f070e03d42a880d3029e549ca04801b25f605ec17384f3039e577454c8239186a1f049ed823f31a108e625e9580829f02fc3dd8a2881eb04bc98783870516053c07a8f1d1b4e07860fc80bf0f764bec0bd856d0d1e56d433584d9336211041df85ab12e9053e097814f261e0e1c05f83652a4e4bec0bd856d05020b9c220828f30660fe426881e918b231443a38c1a81eb02fc50d828705164becada80f51af502fe09780be81c33a3411c40bfa61e274427b80bf01c250945e981e108263a2c2ee95dd2a564e6469e801706ce029c97c94e883c34c3c0f08375029f3a3455f40e1817e4c3c4e884f7050e0a2c1b2814f082607841c1837501c225940f48c31185e2b6c6128c150a961e7435c8d50829f0ee4ab18e8a81c30a1c98789d106ea0e0c05f84132a1203844b693631e9d038627b84f3133a053c0a480e10cde4d02070c413044e0a2c06984d301c2378422694e481c33a6c30a84c11b8a2b4c5718ad915d6038456f44c197be2b746198c3700fe2f62226cde1098e64f4aee889f2e064b8c9a6824b25aa570c61a40bfa61e274427b828705162dd405f838306ea11344b6889b05be3bec9bc86ed2a1246a45e98b532af213045648b6516d6143c5b344c196222c2c58e86b91d49113698789d109ee02fc1ba838316ea13cc2698365051607a45648b6b16ee2d8cac682070a961e7435c8bd316a615ea05fd30f13a213dc14381e1082602fc4b692f903d22d7c5b581391ea50e9e5618b0716262c2c5848669161d02fe14584dd2a5656d405f41e1a61e0a1c3dd8ca312da057c960989d081208e20c7c18f16d5064e07681e0831f063c0c9853b27ce2dc20c9d99b0981063e20e818f074e2c442a68bc6831f063c0c985491782064c29b854932822efa0c9c18f28e22c5a0c7c41d243d058e0b181e916e2082429380211592063c2ab8b6716a62dac2658193020207bc06d97e516ba1e9c1438b7283271fac3f792dd11c20714506836529da2dd20c7c0211592058c27d81e916e208244cd899f0a4e2ddc3d0943b11b6237447092e1112e4b7449187ef03262d7c1b688030266156c5b38b6b14061b0409c93130f061ccc4ac977703de063c05b810304e22d7422693e916d1113622696c5328e016c3e24271928e5054138455b8f422e7ca62419396d60ab40f48b7116ee50ec46e92dd11b6215c46f88b500422b24104899b133e156c098819306ca0dd45b187370cce53d477094ad051e2dd424f849326ca5a445b085bf16d9064e197910f29da064a2adc32f0412149c9c88b6306ea3584887819396ea2dcc35c84e30e26648a0b1cba50a4e2dc40f48b6f032615a45b5816316e64ecc2ad836511be24bca768b7509c64ed49a38b5f06260ca435f8b610dae48f22adc7a70996258a0b1c56916de2dc42ad81e916d6132c0c98209276a2d7c0b194c9271220045ba88c30c1608a45b64163a76a18fc0b1455b8e7a18fc5b144cb82724ed45af449996ea1f4452a8f8922ee0b3c81942f5804205bcaf642819a22) (q (ReplayFast.packedGroup 6 0x8a1b4cb8d15960da45bc44d999ae399c9b4860109b1143e6008541114e2fc226ccc01190a2b545fe982717e10f560f480a71f1245ac0db88bd09810c0614387b906522c9418081831a610ede446994686a7043444742398d52101a0d3c1a731be18b20d3ca172abe069c96a895104720084cc7942d0c5a49f4b6796148473069c010955f25aa50b493e9121082d0216766808521e1069e0d382391226008403c86010a76143c07681e906a644dc26c8bb3176a2b345688bb1243e4e04ca289c10cba0d745d74353876e143c15681a70472244caaf854907aa15ac316808f0de614bc8a0806909b60d4c11f907d210e419c34b848514410f5629d81a70472557c0108601198a62e42a680650c5a0f546618ccd19965a5457f454d834e023a2a4d11b224e44fc24d83e1198914ee1db832f034e08e4a0283b705d60b9c1c88125143a0bac1ba82e706ce23242d588908a1f0cbc1dbc1a71226008403c8601076e14ec2a494cd071e05e46a18c9b193a2bcc63b86650a1d15260bc8c950472244caaf884502ca48d4673453b876e069c11c89132abe008403c860102f214ec4228165246a33b467784dd160514ee64d8c9d09ba2bca287c0db1235137606e866312350ede0d3808f00d2019c00f81a70472244c010856b0c5a14bcc37815731ee0a9c0f08c9b193a2bcc6438c99296e325211cc9132abe00840bf817b0ad618b40e7927d14ca023c9c1876b0a5e1c5403489a112ea2e0c11c8c96834f557c00b8049008e143c2b5862d09ba1bcc29d871b0ed6365c2a482e71556649c2b781a715220eda2a4c0490a1e1374316853b1b2e13d42b580170ed61c6c26980150026557c01080790c022e0c64d8c9d15e6325c3d3820b2c8a4e0411c80c9192a19742fa8c131dfa3be229dc4dd0092365c29d8b831936321c26c84e1192d14ee287862d33ca61bc024856b002e1ed452e83668a6f243ca7c450f8626137626e862d2bce1bcc2b580490062005caaf850f1ea63c9c7b4872132563e041538f8910c20b8c7a3450faabe5cac65f44ef859e442a26ec62d0092549c9e2832d28b5136626c901d00260124023823f1f023c0483f82c91bee5024858826b260247c226cc08f00d233aa26bd747267a13463c586e50a71132e5c88b7f16fa2e245c586b7170d1306a818b5e878b0f1453f44bdb0c64a8c8fd44b781a23742226c6630f4e52e202bccff1cd605ecc6d84b700ae1304257978b089a1c0cb57444d897a1f5c7358cff22f605ec06883dd30ca207443a9929089912f667f8e6b02f612bcbc580d10979131e05e91d2898333fc735817b095e5e2c0688b75097b1ba4680405781a212bcbc583dd200e1f5c67f8e6b004205ecc6d917b039e1bcc3da852f29da06643748e75049a329c1a791931b7a3c143508dbb2e6a015c8f3444d895e113225bc4af2f160b243eb44af99fe05fc73540d1895e00847358cff01a236d402380cd039e59a47298a65087a067c0d08f13051a03ac41b8d82895f33fc735817f08e33444887445bacd23a9a227d6352c0654547b8444dad5e2fa4795440da49e09621edc3db12a1101e25d995b2a6d0f5e16e8132878b0a8c22d8f0e87735c7c747436981b6247216bcd812981060e076818283e7020c0f08ad517fa5a545fa41ef81da00846d941ed8d3a54820f2c0ed02da01240108a6b019907763948b74833b175490b4193a94a11acc40415987ae0f642d9995a82a33974126824b1bcd04ce09080ed02a1020e0998c5d18aa020c0f4812f18d213540ac838106ee0e145ff8c1f06d231c20acc13318ba315404181e9025e31a426a802115ce53b463786d521ee237c46d88b51186056461e81930ab231940ce856318e1067623184d50a7a07b20c9d4ed18de04bc63480ed18aa04cc62e8a510326307c0d092b118c905660998c5d29da31bc36a802115ce04bc634820b01da315420e840d18e2077483d9359032607941898181033a5b92041cc5500422b9c0998c5d035e056461e83b903de31a40418c7103ba161c2ad89f718ca0d944eb8c1e83df07bc63883c500422b9c0ac8c3d035e034c1dc8c550266317461683ab09ae07cc76e8ee7071e13ba0f9cc2d02b200845738c3d035e034c1dc8c5509ee31bc2878e592ac6050ca3e8e271e0907be0998159035e008457383b901a630f4ca08c5518ba31942318c2d1dfe1d44287415982b231c4a12808380422b9c1038c5502663174634853f09aa161446f88dd125e4b749da8bff2fb6307c0418379268e4fec65d831308e231ba0acc41d00422b9c103813318ba0b5c634943b11be238445a87ef03de31bc20381f302b2040c607807909f24aea0f7d43b11c21fbc46e892325ba237c45788b50f4204cc62e8c5509aa152c0108ae7040e0a7ca768c0f06ca1304a0881390d82280c98989592eee12bc39981ef016e2f141f28102880f04cc62e8c5518d2161c63284d50daa1ae425b8a8908c2307ca0b8407189263e461642d7985a637c63782d7078b0d941b6869b17fd0b5e62a813318ba135c16b802115ce1b549ca8c65292e3124b7d80dd078a22cc45b8923113a15f43c1844e85af31540998c5d02b2303c14f8c6f0f7651a41b29395151a3192099c133337631a20c2c4f3330504ce62a82d703d212f40998c6f09ea1132099c133276a2ffc29f802115ce082c50688dd25ba) (ReplayFast.packedGroup 6 0x104c14581cf155616b45af442d8516104c0e7927d0f561074a1289f3088211f420d98f70092066c27c91b109624d44153880916be16b4236419bb43a5014029845c82c314e401187ab085a1db424184472a4e0a4401187ab085a120c3a294250e861e4434587ab03360582241c5390f5610b43b687430e8a1e4434580230516267414684832ac6104c4a885df039e164c99e80ef26a24e0c5cc8dbe890727bc1458413092a49f40e7804901da22fa0b0d93d133a13e40b0853b0bba4f0c9cc855f090514ee1458413088249f40e78d37035a29eccbf8d7b0be65ff229cc023221d0d8e1c7877686134a9411242c1a53a398a152c6ef21550a4e93e897b02da0124181806b1be20c244d9428d8b6616e42d5878f2bb907ce2538d4c8057637c62a829f0056290c36d8d0715c2314c612820b051a2dac5438363188500ae0f4828d0056316419a81f309ea0a7cc6f93fb276a31541b1850f05260b0462a8c250c2644ec2b582a503c22fda149ccb1196e32d41498afc8a1f2f045678bbd174252dc5dc42c1862a2bd46528ca119160a4e10387a7150d07ce14f93fb066a1ed41b1829327f64ed4c6f829f066a1ed4293986f0e5229fc30081f285274224393402bb1be0a7ca76836518aa0a341358b6b0056314c39b8191287666cc4fb92eb11b623744f889f51816191c326825b10ae4b7449186d9105e53cc330829311d500ae629828d18aa151414f879f29da0d9419a87b52876237c46e88e113e227d46058ae11836212c49189151ac22fdc18a85392b464f2cb4a850f0cba197c330864d18864cb407986b50056203c6278e771152527c14782bf0582297c64045398c263092297c5431579143e3bd87830d0d125624a89511869136681091fd23ce07c48fa44c199263e2224cc0ed06050f660768b9282b312ec0ac43d5841a084c7e443699e12373c75b435f90c266f2180d19320ce592c73642f581da0bd216bd017049e474a159d88b23dd08d68fa8b332b8e46ea0fec06b0d99078e70b8e8905aa4044b7c8dfe839b26740e687a90b86188431187150e2e078c00d8290839b1f6c8ec41bbae3e015a0c1c8d11d0505de9be93390f620a8441d8a5c82df3c9c7ba8f85117237fa029c1fd0aa9008e08480ed065e0e3c0f4817d02f20a1c3dc8329066a08d40dd8e4b004648bc863830100a601debce8c0080a738547728c2f18620db40e64023865e008c084802102de0e3c0bb823503760cd419487b9050e05e40c1817d133a014c159922b296204846e692b50e924bdc8d0866f2f8201da159cee5138e2dd45b2870107e631d47344235821205f4197838f06520cd401095dd0b2a0acc88985ec83770cbc08480ed00420e3c0be8179050e1ee41948335046a47640dd423586520cbc143810901da4b0411a41bb80a606ec4e38e29029e373495a8fa1192619bc8ab41bb96ea1304bb18b76830716c42d485b9046e2034915805324ae590a0bbc10901da05bc1978023050e0e3c1948b9b14e616e4321922b06be07ec52d4109865e0a1c1c787b906520cd4010836902120acc26c8983078a4e9c0f489fb07b2029c6b181bb1f1104261b4832f050e0e3c1948335004205dc0c180d30c7a04220c1c17706d20cbc0118287071e0ca419a802103060b5cad6961b1b4e498ca87874f046a46844c1840f310e41d20c1c021133a17140c18a6503f604220bbc0af06d20cbc0118287071e0ca419a802109a605fc0bb8a6b1aee03341ea80d903f636847a7843b0ac6029c1598983256a12645ba8b71123a2e9224ccf890cea1d8c16798cd1f690f560108a6b019a0426084898305650da60118021025e0da40668da70136245c97d4369825e0cbc143838f06520cd401081e906d20f5422bc38f1a850f566008b5f17e224a42a0861526be4ce49b943698f7235c2011c38f0f720cbc19483350042008c0bc817f24ba0acc8898d408567300462d8b5e825336e45b3405385663002011c2870652004c11a832f066a0084011817d00a630045fb8bf1125215042728e3080a70cd41c782870652004c11a802302fa01442ca911300a657742f640539fee399c5b2402380260cd4194832f0f720e3c00b80230042014c14381290a1e08d44c189ff23b20f52094c017002a4ab469f898280a7014c1438013046a19f4600812905650be6956868e85672d7c5f889290a82185471a4129802608d40188015327a558c132841d1252150471b8e232176382a011c129009a543c27984d3009e02bc00b8013050e0e3c3dc832f06520cd418980210a720acc22b80d3087a008c345850f179e300454882f906d1008e3dc98e50d1e4c2c01184110931143eaee944488af005c4ff850e85670cd43dc82870a7204a4026950f09e605840278329002608d400b838f065e0084297858314fa27fc3379321056630045af82f90ec654dc5e784568a5f0134057852e8a735894bea92848a5f134c1438013002e1ee42978c0106d2008c69f850e85f32f8c6458c8305f23292297c7b907b213663dc89830c7e0f121ecc569130627ec1e24129809e0134009838f0f720cbc19a8021025204bc069942525f614e421c84d907b2350c053982d17e113665d395b48253013405782870652004c11a8017071e0cbc19a8313004213e466b9329281604a48d09369180213641b4450f9306143a011c68b0cda)))) (q (q (ReplayFast.packedGroup 6 0x1754091838f22aa0b3c1128815103a493c98e825d001a05fc20d956482473ff47b48041009a18e42ea911b0592089440a924f1dd209747718091133a011c7fe8f690082446c1648225102a20f44109197036608c48c690cf025a00bc035806920ce08fc2bc82ed256a220c175404d9ffa0cdc0918ee3038a0aa488d804d03664634966956105d60aac1258d111cd90aae1768ffd232e3da4472881b10aa446c165831c83673ff48cb893d1ed101368cb8ffd0552446c16581c5066e18e42ea820d1b32048402694b12ac20aac16f90270d22455419d875d0432276c30e8815103224140d9883884333ff4125823f049a39b483393c5232501360e2812102463b8c02682a9223608647fe8339049608fc736906700d20c14535802e86730bb47fe91970552446c16589db1032241440d8855038a048c771863906720b7c8aa9303083a063c8c8833d231e1c1418f433d83ae25f219ccffd232e0aa488d82cb16bd0aa60e281231dc60aa402683d685533da48cb81c5066e0aa48c692cd064a5582154cffd11ca206c486927f03ab0e3c8aa41c59ffa433c0e28f690082175415e8225103624340918ee30672455419f83370c7236648cb869924e246440ed81d505330e3c88d423d883a318a0eac31305ce08f41c341c582463b8c19c91551ffa071401b877f1cd907160918ee3067245547fe81d503d20134098833f0c7217546cc838f22360ac41128815103621e448691970d3208f444d918f25f619cc3829191038a1b249ee8801090a460c461856f2f661074ab6423d8baa089440a820d0ea60e0c14990ff13b206ceaf181b28247048c8cb422b87e627b20cdc17d1fed048e19b8ffd04563da409190cf0242066c16e89bb055252c435382ed05f6419c0bc8e6d09d220544108eab2326291c2b5419b8246433c1158f691ffa00f405783370c7217546cc911b059608949808815103620641358879121a215448295d12322066c8aa833b0eba20e433281b330d208f48c641b38df21bfc38187c88337048416f82a9296216cc2d586a30d4e4cf4176911b1ffa501c736824b0336291c235419b9ffa446c1658f2b063d048e0498ffd007a18e42ea820d057e507434c82252602455440a881f04d620f41c7911b0246409c8c68811156628fc14c85e100aa31e483341239ffa0afca0e915504563da401e85d5044a206448295d1232207640f48123103a1f94980826b067a0a3c0578337223606cc0e082071386107496a850920aa3914a2f856d0ace16cc940876f24ba299c0bd8dfb033506ce01e85d5057e089440c89052ba220743f2881526021a64a0e80af0c722004402880725c224544a181b30ea6152432a841d2aaa4b522a4c66530824904ace800b128d06ce2ea82251036243414986c50e0606ca115cffd0baa18e401e809305aa4c042a6826b0a9245544728819120a57448c8881510f202bc11590cf047b4354c19918325aa1892115cffd11ca207c40e881505aa04c4147822b11422762115cffd05aa20f408b968905da1a641068011102208ac02a85e1047a419a2a6cffd127a46322a4c8e51036218c16a875d1b55102e8be919300ae102a169c4a705a5150e5bb853b80fe30c229ccdb5298114c69d7883e8a330d1c54c43ff89f60ffa27fd1fd23ce124c7c244d989b23e121f5c3eb1d7105460a88eac892b1ca47ca81e1180111b69da81ee885b00840e7441bb37a0d7c8cb849f1ed10ff699c8aa687b7629ca7343a39de246fc21491b4858345149ef42b99eda0284c6842a5a25a3b5489e80bd1fbd0a4e2ea92bc851b13fc7a941ad9b1e3c8a0a4cd95029206b2114d2291d0d066e0cd9194836719943d18686833761e47368ffd20ce433c01b82ef056214c42bc416182c217d40d98c1321ea066a0d9c161133a269c0d9868b164d06ceb34801a83370584145819b0366586c14393fe839b157416041b38f5605849be85dd0d1664f42fa828b03665094223844113e62aa40e68e63045217fc20d801d24fa08ec94e83fc84530ee474782a51cf107360b087ab26fa17743b9828727fe0ee400e8d368367081431f87ab02c24df42ee868b2bba64f40cd85f505163fb40e685ff07b606cc0f49941182e2b746198b67040e33748d48c39186a364c03f931123be1cf43f48c37118608a20e6c3b91d1e496473c90ab0dde13120d9c3db03d22b746198c3f16ce30ec10380dd132d066e0b085f5051607349f3993d26fa304c2ee94eb033608140d99319244244c456e8c33187e2d9c47b8c3a8367107491092d4833738746ce877682c3008c0b0828b033626c40b0419ba4fa1fb4405877682c326743458161134e006c59341618d1614e4011828b133a0a343d5993d02c2169c2ee841324fa10b4236859503660e8c91887430afe1dc41499a1d0572066c20b4293839e0a4c52743a388324b5461a843f2c460e8a0d9c02302c211b42ca868b05162674146993d0b4e17742168413039e49f43d5847d15361d0c3b896cf0a1a4b540d98c3527064d4437099bc88db0a2c01181610bba104c0e7868b0f5611b453b874332821462236c02302c21774209817b0d162674146993d0b4e10b4236895109072a4461a446d8a720e0c34585391cc6008c05f802302c21774209817b0d162674146993d0b4e10b430093830d9e0a2c600846d31a22bccc138c9a88db) (q (ReplayFast.packedGroup 6 0xcbc0b281b3059e103a0e3d52719b23a9a0d9d52702ab40848128d432a89048e60087012049047617d952081bf1ee417c40039ffa000c85280972326037c06a824f049a4dbc736911b04ea0d3ca908179065a0c9417d8eb5171d03568ca8ffd023a3b8c1ee9863102a21e40aa80d5000642947898347219e048c14c40d5a32a3ff408e8ee330c620743f288151042037c0418097200e464c00190a522aa03547b48de90c82460c7268aa91e2609ac83383371ef61204004864f0ffd05568c1844125aa18dc0e380950c821014748872d2321048e8ca8ffd023a3b8cc3188151042025c8c98003214a3934554826b20ce17a411640d581aa455409191951ffa04747719863103624341ee8097200e465c795875d04b2102cc348ba90e52463484a90ce81ab455409191951ffa047477198631036243440a882101be020c1ee80972326000c852815505ba433c8cb875d0d322ea45378603231e49948c18e4d02f603520aacb5f02473ff4091915505a2465a091cffd071e048a06ac09700060354852411d800642947fe811d055a06cc8aa8261219e0af4158815483673ff416182cf02ab446c17a8f68823b000c852811d1ffa025c8c98e6d2cca205441081550c8a06cc1c78ffd1cda00dc04b900722363cac0cc41b39ffa46548aa811d1cda00dc8c181b32b8246420d9d155232a460c31b81d1083a06cc32781d51ffa000c852811d012e464c7369665102a20840aa86430b72465c6d286eb042e264c7b48933231a008406995e12f0a11f210bd113231d07568ca80df1a5907467fe9195023a025c8c98e6d2cca20644829303232d055604b8003214a589408f8154823b000c852809f012e464c10b8ffd021a011c44796e5023a06bc7b481d522aa086421e81d1143600bc0888f4284333ff48ca8097200e000c85284391e26464419b87610901075600190a5021a04747b4888f035e027cb728047012e401c10b8ffd110639840179191087a0444726926904ee123451b918c8367037c041415584d60c0206fc1b31ffa025c8c981551cda093c33e8003214a39343dc80df29ee1a3a0d9cffd012e464c0aa8e6d049e00dc8038003214a09ac13a8b5b20cd0556143867d012e000c8528e4d0f721a3ca7b91db26de037e8ca91830c6e3ff477192d50ff1035613582750601025e8ca8ffd01be446c00190a5012e0754833823f232e0b2c2ec81550366168434c8697219e46344ed8819120a03543ae851922a9035604f8659083a2a6455a834701aa0baa0eac34f29d906ce8cb8ffd01be446c16580970de606cc30e829f043106ce00190a5013e53dc06f911b012e3ff48cb85d90eba1d6c8aa9191069e259c0ed90670cb65b648c78e6d1bb25aa420d80f72d0105560aa8083232a465c7fe80df22360b2c04b86f30c02000c8528d991dc60f7494d8815107a06cc3ae87590eaa193c8aa834f20ce08fc0ea949304ba460c7898337068e433c177829684bb1764106839d0d66578c2f587c883ab465c7fe80df22360b2c94d881510f2180400190a51b321a6434990cf0f920d1c3318f131066460a0d9d195232e3ff406f911b05963b8c94d881b121a0f7404b86f30bb243fcc3485a10d221a648c693ed219e04b40ea847c82ab025c06f81550366104a0aac01b1a2253b206fc335012f18b404b8155232e037c8c7825d223605e4084425d800642947fe82cb0e0a08fc600937b20cd055606f8097000642947fe817f223664f411f951720cd037e04b8b75232e000c85280df22361c148c7862d327a0a1c8bc40df812e46548cb8003214a28041c791550eba1d045bb40979ffa465c2ec8e6d006e037c2d885e10be617d483990672206025c135815484b3465c8ca91550eba3ff416885d9180243fcc3482e50b424634748983303ab4b54284895081bf18b4345868d01be06cc2098287232a465c04b838f0b524554406875d16ed06ce346868b000642941a7892b221d037e7368003214a3ff412591031256446a04bc003214a3934b1292d88007000c8ca40818d521daa026d8df02c5000e7fe804d0102025c73680df22aa06cc08681d522360b0c8cb86390baa1d7412c924f04ba000c048822510362064431890506e24c0c0d7841d281d09663ae885f12020dc498181af083a1a7a118c6991082345ca2141d5812e39b40bc80808367037c8aa804d1ffa3b8c1ee8ee9249e2054948919681bf025c7368081009a3ff406f8ee31dd2493c40a929b02f2048e88d82cb232d037e04b8e6d0efe020204bc081009a18e47fe85d5006e025c77180df2236092c1108815103a493c3ee825d0012024409191552baa59c2091cffd009a00dc2ea80df2236092c1108815249e4c9c8c1863904ba002404080971dc6446c7fe82c3006e175412582211032241440d8863232e1d749818371083a06bc29280f72385037e040809705ea3b8a04bcffd006e01342ea8ee9249e2054110824b2236465c46c81d48103013431c8ffd0baa3da402081231cda06cc88d82c90496089440a881d10362064927931d0fba21544828ee904ba09649938009001a037c04b95a7010231ec09d82070f9a04043f487eb0fe24b8444a8919046219543298547086508c6903827305e20c7a0e2c6530aea185a0d9cf69009a3ff48cb82d511ca206c431838f22aa1d741b741239ffa3da4020804d0c72) (ReplayFast.packedGroup 6 0x48a0aac2ad0bb2088c40a952b02761a6415685d904462064482952b2af210740a090511daa44ec89e85e924ca44b421a91391a961d6cae8861d213a183c789837d18610506abc85d90446205441e88210282420c1778a3f3086479c3de91bc8283107434c85d90446206c486881d0fca2054381800b2ba616ec6ad8ec3210a1d6c3ac87550392420433f843520f24994604857710f904ee8f7907f001644da091c5d90b5e088a03dca1f03c10046008807b000502ee011972a80f754ac05d817900f502ee03d80bb023f0e3c5eb40bb80f651cc05d82dd068654a205dc07b01d60d94302811f1c2e3a147438e470b9e02ec0b28e3c817703ac723869906ca02ec7438e851c2e1814a3982750346048c6f18971007a206487f8905045a1844a0d841d0b31047e07583650c0a51cc08f90211b7a47ec8778037260a1d7434c8815103243fc3df89050276097413a9973034646f4091805b2aba05049f6928d0b3a18cc31a86371432474c1e7844927f1050620e941b08bd04ee31c8d16823f03ac1b2860528e6093c72590231f9243943ae811f02763ef431c8d171202247c41c86110d8904ee20e902304ea506c0d182d708523adc091c09f02e5047e811875d1f920f541b282bb1f7a09d4cb98b4f201a016c2f38d5f0c6218dc08f90172b2e34249fc8337203e112491d8865079503ae81291fd049e3a2203dd52b00a201eca5240bb9d0e4cdc7324011800600440258b2b000601c400880eb2a4e02ec7538fad071e04ec17495271d4e40840bf901d066a048a09dc0bb02fe407469a9527201a3c9c09d90211a6a40340bf901d07ce3c9c0aa86f3065a4ad480d8a35090e292a09dd52720420f9c1999025093e1c0466d40ebaa4e02ec8108d35201a3c9c02582ad19b23a9c7d6817f203a0f9c6a188450276406c09692cd256a03ac7ff413b88de409205dd527004202eca80948505aa525205dd527038e02ec66c948516a20104a9389910baa089440e931d02fe62fc09d813f035e0504144843b014505060db838f072d04ee24f94948217175411240bb8042549c05d95012909039e6c096d881770084a9380bb05aa5404a4a40bb804254040e389991a6a05fca938991292a62fc252875b0082089440a881b0f7e2434938859b0b42167c36886950e021bf41498dbd237a420c3e480610cc6319a059cae51ea501ee5958ea6802301c4135800319d20044c4094a5036609d40f6938300f602cc05d909d049638f205dc5d10bba09ac1128815249e24c405d824b243239f205dd96b225902ce0f690df0496414a03dc1b3294a62040f685d104ea09ac7de991b1d6e096c927890100f619f4899928e80f752942ee8192802301c400180e700f6406c008902520463c9cc8d8eb7071e3fbc59c901707820bda03dd02308c20e3c81281d51fdd004670b8ce904d651cc13a8fbd00f60044059901b055a21141a183bd083a10ec21b901f2a9e405a008cfbd0422408c7938eb704b6024c41880b320360e7c08c801100b64034974884481670ab4059884480f751cc13a8fbd0422408470b90231e4e33a4135810b1d6e096c0498831263a02ec0a0901b027601ec08b86e71f9101ee3f2931d00f6004209dd47307360e74806901725d20f047e48d1f2bed01ee75b807b027637cc68f83c1202d050698e8e17073e0464008805b028240342438143056502ee75b825b249e240441887e5012608442e48d4f083a4a3c05d954b0c0e03ec03d80f9036206e468f8435202e0e743e5863b00221ce408981190e161412085cfbd204640842e49427087610dc80f90171262493c480925f071e34ca073c0710006039c010827928e609d4135827319d20424a39827504ba09ac127810b0baa089498088152aba493c69c893105ad09e66ff824f1f0904269f791fa81cf000c0388297023a33a414c86f30e421c7438b988701ce09e43cc82a904823a24472849f0ffa0b8c73f81091c8d0aa637989991c5e421c16a8d47093e41f41719045021328f40968355064e29b2073d2d104d63afc39581090482421c15482d510fe039c98090790c1a466c76141099d7e09ac74482d5021221fc86f80e71cfa18348cd42a9a10e0b5443f930120f234e4761429980e20a1c31642978bba0a1c1c794ed26e109ce0848e88810b02148788709212d042616a8e3d21be21fc69c8e7c80e3000c03881092a4e33641c78ea684cb42d4121903c84b342d485c870121610426001807104b2042212ed0b5049e38f212cc38f294a1774ae293fe83a31a2c346834a82130424038411d9bfe3c9c1208f3682130e3cc404071800604740e8810900e108c68108cab23f508b67428e871c2e39f4304926482e753dc0b983930afd0866c9e826480e36204a528df72672177400f807105d61b749be884d0dca0f4a0e8c11d00060424c4094a527fe4ce403881ed03a2085ea6c910a83db423c89e41d183660bac6a18ce90ba207446ff8e3d1c2e18e446c82311036391c4868eef1c1907460d982eb1a86529467481d103aa3bbc4268a1483ab3c9c2e88ce92036533cb1b8a7908a23f1475b41d18eba1744112824b1032427448291330ec906ce8128e89049644fa0b2c639046104760019527023a0594084c109111105960f68ea6823b549c0b281c702fe0474c5f4165aa4e071c08e9485066a134c1cb8d3525f6))) (q (ReplayFast.packedGroup 6 0x1674a9485ab2a561874379814d161a03920a6d52b00a21ef49a6935709621454a4e847300aa05348fa91bb0c1e0f320a6c1bd06e5051e20e952b1e123c0c75b8f051e0e28bc4ed848b102a206477f87bf120a1ef49a686591de212c42d095410c3a378c0bf8dac8277048c02688932af21074a9485ab0b8e10dc09d91ff204647dc8ea8147216e087c40a881b10f22434ab6997909f64d5c8f44147809a47dcabc902323fe10dc09188932a5216ac2d485c7043e206c486997932da47a209dc04d2af210dc3bb812311261074a9485ab0b52171ca95813b204a10dc80b901f083a497c483890d028e3ef40a6901b091662520a6c43732d9051e02882bb166a278c7e4901b09f605f4a2681328277276cb098819120a19642d0863723ae051c8e94123809a224cabc841d2a52171ca9583971cca45ac8b38fef22d2599440c8905024604ec3bb9165029a3b6c21b925f22bd05368b3916927da1684b0981478c3a19f43798b0c8277107421d84351db655448af4123809a3fbc44983971cca54ac8b396651032241440e87e5102a21e401b916922d63634abc841d2a5216ac2e381310eb6459421d843511ae3b6c8af85510c8237cc04a994725324d5c10391610a021a5c0e09265100217943f3411b9fae44f47839023007a0662087c61d0d2e3bfc30e803d0b421a5c74891e881ef47fc78491d72aa24092072d1fd23ea65e48f3404d809a014497d94ed16ea54ac1dd987529fa10740a6907f23e640748f791f1145e1d743579613135a19f48e78b0d086a1dda06bcd5719e501360268051107e169c06b80f721560eeca95810f0de610740bc8e9501ca03b421d81950f661042072c6f30236039207bd709099a49bc19383d881cb05348f98e81203a47c478080370eba36bc38740d780a20eec20e952b044e2dd4a7e80d725f661d40a691f3203a47bc8f88f010df61bd43ae870f2c2618e431a860f216209bc13a8b7a81af0144a9583bb16ea03b421d80e501c61644208404d81ae04ea000c0030022013400040d78de6048a026c04d071e54ac07b404d88020132063cb4f018a02f459091d2809b0e3c02880ed060607840b8817b2a5216ac2e385a72af254ac1a78c131b2a29d4063922f047608dc0a08055003a09ac13e94cd21be035c026814716e9035e028841d08860bf42b881f50a2e0a140b28e2501ae122c5204147886a051c2c684f30aa21bc41a88cdc818f0784940830d110e42ac3cb84d11d5e2dd40e6845d0282020c06386b9175a2eecc8b8bcc82cb406c8f391351dfe47a48f2875b108505561a78fbc828f0a946d68ea10e06131c81041419d12470481283eb23f9048e5968f948237637c26d405d8b9654c4b1a40018022000ca95800109a6017484190870e020774a95805d2106421c3808fad05c242141ec907d090a1a5c0bc8e2f006e0bd4761986310360b8c48690451a3a046c840405d89a654ac02e82e101ed017602e8e4b0bd2083c1ec81230e02050480d9023073e121434b8147153e522c47d8637121a405c68e86c3203e192c21a8c34828f050402e83e707e6403469a8e1682830174091870108ce0f64269813b05ea05e46f18e7f1d0e00f4c3184850d2e0b8c40d8e47121a046c68e8e82827754ac0ee412380ba134ca95902502763e54091413b845605e47444123a04a017409184671d11048e02e90250efe3c244de83e71a6a470207bc729028d0176a9591fb1b7a47f481084d301ee43bc16f83d900ba479c17a84850d2e3c14c31881b103224344828cb9023647d468e837f12a5046e16f8051148903de8fd90210bb20afc10f881b121a19cc8fa80f71e0a008466840f7a3f640842ec82bf043e206c486867323ea36f4057803d1972046c8e980f70461046e1e0843523ce121461a40f78bb20afc10f88150d32083c1ce863724ca578c74885eb0eb203063aa87c880bb47f489d87291f2a591a000c003002200048f9952b23fa1004a9485c7204a55e420e91ff0b520d940988f0900ba42e49cf90491b290176c318819120a20743f28815249e00f4b9d8ee92a964eec38480f70e6e081c0c8867d0d025e5401582148003000c008800102fa01741ea82e107b254ac8f7907f21d640748f191f11a8a172c2f48699073e03040bc8e812b2a20544098f9f0c6e10d48e740c1a3c60e7c34c91ed01821d6c2598a3105b2473c48f803d1146204c78095fb0c6210dc6bf405d85c2001e02881328003000c0288499000654ac0008401226e41fc7ca90eb203a04ec42895f48003000c008952b00020f640f0800707aa43bc82290c11f923b3487485cb0e0617a401e839f0d2e16ec4558223102a204c32390f0800f54ac0f083d906ca084c34c80071afa41447ef8ed5227644d42f485d9007a0e7c08d82232bfe205440c95292af20bcc41e8813120a16a420e913d053618e431b8337213a44b446284350012017489c81b50439001ea95849507b20ad40aa87030246300418580071d8600f40a04155a042420c78291e705de51fa091c2b50e0630041858fad000f0ad4423400180060044a9582ad00023f7c8108fad1f921c0c00582ef24950006156952b0246000401e8ed51d863b3478282ef000e208c01341238bb20f54156952b02aa43bc82290c11d9a17a438195292af216ac20e90f110861d6c876843521c202f4359855126ae) (q (ReplayFast.packedGroup 6 0x5574126817f1da9084e7828289049a4ba476a41f7875200420efceb71e0612947598f0682831cdc2be41278cc24aca077d64519a50136156938303c23f5c09083068097173c67a4025866a01349b28015322a0ea40108025002e00c4028804f00960624a0f818109a613d4b5e81df30a2367c1738809002203bc22e812719162bc46468c91191e31fc6448b3b0192081cbae80dd089a29c41fc838a824f0ea40088141002a1bcc5998b4f1c4a1764111881b121a26bc7d8876b0d2216ec3ad8d1881df049c07741df804a014400a804b0312005c02683a905ce202400885ef0e3613d435080ef81922e1a012d399004900ae008800903390096394802b003e009441f83a90012023cba5402b907e16ac00a83a900421dac00480c90055013602683a90011013619a80ef09ea11ec00a804d2a4e1ac40ef8015322a0ea43798011082208720efc04d077e16ac52181df03f60a7ca8841df809602f60108a64809b00544ce818126c601340ef85c53399013600a80ef09ea11eca0f9363320a07dc0928213017a23342ee871b009a5f8c1158b3f1a7d08ae2ee871b2fc635ba05ed41f024a005405e421da7060672109c125002a645405e83a083ef1484a7f86a72a2106767c191f9203e47940aec5d902b903be4e49019002a0ccc95a884f018f008401540bd8eee6494941990501dd01c62ec819c802b0cd400a8729002a1774a9489c8802b02f438a80150f26291c2f7401589ea02f4a93952b283e4e640099563086a116400b80150e3617747e283a90d4201c40088fa908d61c6c27a86a12a6a507c38a84f70a4e41cc01093830c02020c28794cf1332470c04180c70a6e0baa063cb8d2d2a2e12038c65b283e4d8c38d871509ee13d4269899d172e112c310874b0ad2467cc828cbd0ef2243c1bd8809050601c426540bd89ea02f40fb80c7283e6144115845d086a050a0fbd8510439031ea9495790b4e10d4c2898fc817b13dc27a8fc507521bcc2968009017a3c14116821302dd02f67e283a90012467400884f50a5a1bcc05e9023201a3adc2e492a10426385a05ec5cf09ea14b47e283a90de60044004919d017a3b5489382132542395a05ecfc5075200248ce801109ea14b437980bd1d3e3bc416481f72ea902f627b8fc5075200248ce80110b9e13d429686f3042605bc05e80c682df10d41e08f9f28e9031e8df92a11d0d02f68ce816f0592031c05e9755236908b678291fb22763e148e99021059202f20fbc4f530a207dc10e822b086a0f040a1871e8457209cc7e8561283d0876a3e83bf086a63fa0fbc4f51f8a0ea4379852d001200449c1919d03ee51f41df84350b8e084c74f8f051e0e3adc7788f091dee35549cb85e7041a0e6c31b88151dfe204c23d86991d99084e1df85ab0b8e51f421a841d1f8a0ea4004919d270613d429686f3042640847939023201a409480b85e7272e0e6c04a8637203611ec23b83d521ca13ec1db88ea84270efc2d585c71f8a0ea40108009233a4e0c37982131f0e47fc9cb81c723d1084e1d4800927063f148ce83bf0b56171ca3e843509ee008437980bd1efa475c9cb81c7239907de27a852d1b3e13dc7e28e252e861edc6cb8435018d07d672690b483e7129c2478f7e83bb05fc20d41d58eba0a4a0e9c1f33059073668584a7234d072611f8e38838f073c3b541c180220ea403c92d72e7d06f60018489094215948f59539305906a620e807907e606a40a183a3036b0f0438f41a9883a2f441e08f9f23c5066621a91d482e73e1c8f481f123ed059675b90230862407a0a6cfcd2039051e7f78f2720463ef4812875d0c72129c91f413ba37e5c7c842412b844212f46b6412387524bc208dc0390765043e3818b7481ef12fc102812b0b7206a2072c9a532e2065a026c5dd0c5a1c6c31440198c1e184c5ba400f81ae07dc8b540098002000c008804d2a5654a4abc85a70b8e16ac44981230012035c21d8435001e54ac0be913d1d42046a007c0d7083a1d748128f0923ae34944ed803d017a06bc1b5881510321f8c2a8887921724d5c0bd883323d61124afe90f331860d040a04009800600440008123009a224cabc841d2a5216ac2e3952b001210ec21a80f7001e006475b9021202e18dc04a93031202241c43c890d080a13ec9ab901b30d21c0c0be8fde8033000c0088001009a224c00495790876003c20e843501ee54a42e3952b13b6206448286590b4218dc30e91d30e0605f4896400faaf210ec20e843501ee54a42d585c72a56408c8fd821f102a1efc0bd8e87001e1ef49a691bf09625502007d52b021e3a840be913c8013048c02688932af21074a9485ab0b52171ca95813b0886051c00c91ff23ee408c8fd8971037a00f440a881b043a218c004800d001e024c1b890b7066e565c462827521090066026813b0eee048c4499579083a54a42d585c72a5600640729025203e408491d814d066e0dc44318867120e249c32c8a2d0b42122c362901b0e060f649ab81d31fbd053602680191126048c3bb813b01ca407c91d95792a52171c2d58147088610747898fbd0b1e00cc0bd8e1681cb55e4a9485c70b56051c221841d0b5254acc3193ed007a205440d85a30c72218c07291f923fa42e40de821d06e200240068337118a565c13a908681cb618c40d8863121a20543df9579083a584c33e93ed0b42) (ReplayFast.packedGroup 6 0x19bc1ae417789a6402c6ae412b9a6a000a01fc03f0752015c86d918a823718dc31c81f523a500fe143867d001600fc09583a931423eac217952f31a209344bb88170f86046a095c03f165e000a01fc03f051649f406f40c59c9a405a01fc2870cfa002c062803d007e40847de801102550316062801102ee3ef485b90b50b9e5924acd87f882ef04ac810956923f504ae0959023106a17842f494071f5904ae2e796d71032205c48287c3251e046eae387f702750316c5083b110ee21c440f8905018a4a3c8fd9023227a0934b2440c59f7a42d4825909c816b10bc9cd98a51f79022e33e91ff1d124e6c85c403987ba000c33e92c31d0e385c744951d2c025cd431b848f094237fc73e8e7f2c0a3a0a00ec2870036007499c83350825007619586e50c46006c209808b27fe007c1e9801b08264ffc00e862301160c14b8f83b90f6218841ee8003133a19f41508177053a20ec2de944724a21d2c31892d504aa4bbca768409028a00e45e2408b882625a499c87b1339d00e6001982d1a9a38ccb89400b9e1200e40458eb707520f740058de3016a0ab416582d12c5e0da476a8edb024226ec0628877103e0744aae812a818b3adc05a82cb1daa58bc0058de301165b440be8f00816b002c6f1808b1d6e176c1d480b515463c140ef881d103621d448696d102362ab478083e5083a4b4c4a88ef11bf621ec2f980c52ffa1bccc9e96990409077e0458eb70bb60ea41ee8224816b002c6f180391d6e022c1d4849b094e141c7808e9f02fa3b54209822b0b6a3bc2005c0391e0e19f404583a907ba3adc0058f01093602d476d82d1040102d605a838f1da902d60058f011d6e022c16581df016a3c120efc1df1d3e01240058f010e0a3adc165808b093600e400d891318023bc416f83e11a1a3b320efc00b1e021c1475b8313011600e41888f0500362dd468d82872811002e01c828b01163adc2ed83a907ba05fc76a800b0596006c0bd81cf2bba3a7c0ef82030ff6206c11242039d6e022c1d484a72aca046477f8e4525aa110461a4201a522075440d85a1198102d612695a080173b5475b8f051b5a002a01cc88901163adc05a8f0104063bc41f080391d3e2a047844039816a3c0404582031de20f8475b8f09093648cc43b881f0402378c01c8290840302d41018ef104d629a47808eb71d8608041208d1b02f2378a100c08b07c23adc7e9882510ea08049194203816a080c14882031daa02d47808eb7011601ac1098f05062228ec74f421384063b5405a8f011d6e022c0d3841d1e12126c16587951a3618b414f93c4840702d47808335040605e474f862d0116127475b8f0507da59f454e82131d99080e05a8f010116378c1f78eb70bb61cd476192e91e120da4c67420189363c2205ac2030de60874100822d0e4202d2116c2030de608741008de301163adc2ed83a91daa3c24165894d045a206cbb5890d0d4a0312116ceb70496022c2ed83a907ba29641118ec3103631f4917420182f63a7c0bf8ed51d6e0b2404585db07520f74784800b272e3c141008efe843b3bc410186f31d6e022c10e87211e123b541158de3034e05ec20e97351d3d08ae1f28cb2843b3bc475b808b07523c1402b821d0bce022c75b83a907ba4d72101c62d0e263c12005c08b1e12175c02282cb12fe0934a9d881510363bc448680c50b6a12ec761800b08f63b32062cf0901160ea477f85071a0502d675b808b1bc63c140be8e9f1e1258bc2538aa28073022c01c8f0725223942045ceb700263c040048e9f1e12127c0088ee301161bcc3808f052a4e4f0c6f183e90169022e78380091d3e3c240088eb71aaa207498e962f00263c0424f9565022e3b3409f81af001a206c48688c1102a21e43fe8eff1dc6166c3a9875b1e060f0477b847b306612c427d84ed328e1604a5740139d6e3c240088ee300263bfc045952b1d3e4674b1795d71aa9022e7718f05018a022c15680072c5d022e7828f090116080a062cf0901160da410140139e123b8c0098f0501160314101c22b00123a7a062c2ad07b258ba009cee31e120044a9595271d3e58bc6f18d55102a206c410890d002611ec25f80c5165a244476185e1297e0bb4a6a92b4818b3b8ca958f0900223a7c6aa962f10362154379872106423b52009d399002654dc778883d2a563a7c2ec8ecd0d322a5c783927105da3c0c1e08ef70c6e080cc9a8ec2811700440048e9f1aaa536c40e931d05aa599c77f822d018a12ec0458f06818b11ec9338ecc811708b4300801100123a7c6aa88151dc6536c40e931d05aa206c48696671dfe3bc4062839b0bce51f420e8a2f1db6022c77b84351e061d6c5ea859b0b42183c484408b877e16ac045947d083a21e42ec820d07f218dc22188130d3205fc766983309f61434ab68d291d96540428c422d8c0200440048e9f1aaa205477194db103a4c7416a85d92cce3bfc10684a51e060f0477b8f07073a18dc11880c5165e08b2118c5b509763b0c23d85e928963b32116c0091d3e3b8c2528f031e0e00446aa94db103a4c7416a85d92cce3bfc1e08ef7041a3bc42f386b284573c240088a131e0208b42498eff04563c1a116c011174108ae0088ee329b6232c40a85cf041a129478183c11dee0e7431b822d1de216d476185e90456288a116c8cb102a173c10685e72eaa08ae3578812843b))))) (q (q (q (ReplayFast.packedGroup 6 0x5fc74380358b9e012c01a9084823b04240bf808d9d0e00dc04580110b9e19f4b2488170f861fdc0469084821347c404580110c023c645ba870123fd022e045811d0626007c1d481090a66104a084c08b2a120472045d13d0212022c08f4109803e01142e786010cfa47c41f68109210a26443fb88fd10ea0ecc24e81208213007cb34860123e20fb40848b6482430bd47c3408ba27a408c72581212a12022a090c3f102fe3a1a045d085003e19f48c3841d1b8e0bd4743808b1f0d047e81191bf023a44f433e817f07c63a1a08ed1bf0752408c00f80af0c0212dc725867d049a571c47f881f12ed0236811867d2a12238c8df404b80f21804084974307e216d400191e91f8a47dc0f891fe806b01e43008109006a19f42f4808b2e860fc40018fc523ee47fc16a81f1009647a4379815909764692045c0790c02042401a867d19f102268f4909521e102161d480091ea501d600580331c960a1c33e8cf900ea23f447f87dd103e572404380552c923eb49d8900c80eb1074725867d0b2e571c03a8fdf201a1c1c0a1901c80eb392c098800b050a022405c9383131100e6005867d30c6205c3e185d50c3216743fc881d0fba007c004803d0072115cc0680870172262201fd71f028641fa01cc00b30c6205c3e185d500360a1c33e8dff1f0a238c3fb8f752e3e3cda00fc00b00360a1c1d4801f007200fca529473021209e4b8f842f095e6294167811e807f00e41d4801b050e19f4005803f085e1fe44a486370c7243f4726977a807f00e400d828723f63a1c1f8803f2e3e27b48424039810a00e400f867d001601d45408f8680eb00f42178bc51502629431c938300ea3cfa042c039003e0ea400d828700160214045842f2e6a3534b8f811c81175d04b8f92d0810b00e41d4801d003e176c00d867d00165b5c5ba881d10ea25bc0428f872e823e8c8fb9735083a4b4c9458dfb23d102162ed96d71032241421788cf0d72166201cc01f0752006c143800b1f123a248ff8cf1010a60b41f7801d2bba5c7c8f990870482233c248840723d5007e1d4801b050e002c00f80391d1233c4042982d07de5c7c8f9817d082502168ff89490116629403a81b280730ea400d82870072529420981bb2a1200fe042800a8073007c1d4801b050e002c0cd85db0cfa00fc504401f8752006c143800b003e00e404694a508262dd4b8f805712925bd2046c3a9003e006c143800b033619f401f8085021210bc9e9811e810b176c33e96d71292205c8fd8a61237d00fe2ed83c32e3e51ccb6b8949102e47ecccf813a8073007c75787b12a4626da00fc3a9003a0ea400d800b003e00fc01c842f02fa3e8a01cc03f2bba058400f85db0752002c01e801b051619f40429601044a00e424d848f1032241404682e102424a34ba08fa3080e47a2090d1631b1654e48b0408daf2263c43e840858752007c01f80852bba0b4404683ef024205f46a24121855a1804098801b00165be409082ff00ea07448518f2511e645a2046c2ad003640440f18e6502420bfc0e8408580360a1cb8f8fdc807f007c2ed800b007a006c143867d007e0ec4a8d98a527a621c415f8905011a4ce417d90c5069e0212046d2d1251e01d4395403f803e176c1d4801b25864b4c01f8735168100fe4a8841d050e0ee40d18881148d007e1d4801b050e002c20983b927fe007c01f808d083a10bc969895131a210540f682cb0a1268acb1c408da7a60ea4209951b314a085c15684530d161a34183403f850e0ea400d84132e3e19f4005973f2e825774c17842f2c0200e41258b750d72584a00dc287051600fc00d952728124bc400183dd03ea5774100808d02f605e4024891314ca450410181cf055a114c8d18fd6839f19f4b0082251032241424d81cf0b3247c2101d1f307c247020e7c49b0d7244dc83f823f16e90236100828b007e006cc9e95dd039e49f4a9383dd00060a1c33e800b0426080c7938f891f0e5804a8e848f011a18dc7bf8e451ef9080e33e82032046409416984a7144a3fbcaba81171f7a3f241a38268840719f4b9a820323fd084e01f828b039e0ab49c18d43108a4a0c4dd8a4684075cd4b0096d32a3a12448fc863723d639148eb4201851600fc0fa801b327a49f4a9383dd0006002c20e8fab085e4b4c1d5895119e2105cb6784190cde63dc8f484fb0092348c16a825083eb00fca9381f50402084c1018cf105aa05e46914213807e08040bf81f52a4e000c16098a528ca126c6784203807e549c00192f107ba0ec44388905040219f410191ff251e01d485c4203807e549c00192f107ba0ec44388905040207d416a807502f219f47c3928f1e7d01d61c78d4300ea1812100c1f5007e549c1ee80030cfa0804101913d227e63449e98bc521c6516c8858639055a114c345868d213a0d1caf4420383ea00fca938003050e502400d82030e0a0b2c5ba98a5047e2d02100c1f5007e549c00182872812080410182cb314a2d0411f8b64840707d401f952700060a1ca048cf11dda421a100c03f2a4e634489b817b28b507d601f952700064bc400d8287051619f4005902327b6262c4388905251e3ef493e821883bf5b84763403f804600fa0e2d0232cf63e1a0bbc43528f904ae0e28812807f0a1c01f812b1d5e26dc00880bf00f23abc145817715922dd45b8820b21ee23843f78be10206) (q (ReplayFast.packedGroup 6 0x8c753407d933a148c9fe961a80df4a6438490ac800300f401b8035051619f4044806f1a72000431c807d01161dfc03a408b872e530c17a8fd680fb0ea400899672b9900061d48011006e00d4725867d217242b431b8001072e20e416895cf121500061d48011006e00d4145867d00023344046406f811201bc001808b000600dc01a828b2a3610742108b2301a6107c0eb807c811700dc022808900de00f401a86010cfa1ee43478ca704ca3a9c31c8dc7083a2f12044c06f007a00dc01a86010112022c04a8003013e093c075827904525cd204fc8ed138a59f204ac08b19d200dc01a828b0cfa0ea469c8011011a18e4397818332ce67fa046cf3f217242cc8568637084a2422045c009006e00d4300867d008a022c127825d01d63a0c31c8626811700dc0228035051619f404586392a361cbc20e900f001d022e85c90b308561d6c28f408980de00f401b80350c020a2c33e808913262f2420e843b00065b5443788710f862414384825d04b2165a044c60119d201bc01e8037006a0a2c33e808919a25bdc001841d178a546c31c825c81131804674806f006e00d4725867d1a86042c40e881910ea24147e28003076214d420e810900fb000cc078a8123ad01be01e828b00de34e403e8fc5075200246748011006e00d433e80890116475c8fc8e890fea1094cff408b8752004416a808b2166659c85d408b85aa23c42d08bd4811333a401b80350cfa3e247be8f830c6e23c203ec02308e101d622b938280df01d430080d1006a14ccbbd863900dd01d600183f10c02034401b85331a160b5416591a705ea395a037c0370006011401a8601051619f4685977b0c4e075485d935530e61074b7b403d8c0200f404f80de807b00dc01a86011c9619f4005801b003e000c00896d71032205c48287c31c2600f430c80090b3a19547268f7d1cfa016e01c8074807b393401b801f001219f4725803500160044b6b8819120a384c40e87e5000600f400d8f7d1cfa01bc47191b50286107402d915f059e06dc0ef406f968a473a02dc9e1051619f40a1841d0ff218c4547806e806f18041458037050e006c70b808900b62d3c1f9901d00fa27845ce806f80de361203ec0350c02022c80b8637006e002c04a839d0036385c02d83f3203a2d3c06280030286107404480011e4e0d9401982871c9619f47de92991662295c108890100fa03ec0d880b1249e21e42758be3264e10142018113022e561c42d92b88117180401b801b00b62d3c06280031c2e0fcc80e8143083a02240008f27001600cc14380351c9619f421a8e4d1a3e178c7de405b811203140008f270022000c01b800b0036385c01982871c9619f407c8165291e02341e088f520360e7c08c8e4d1f7a13ac02d8059011503e604480c5002200dc005801b1c2e00cc14380351c9619f404688f9120a4a3c7de834f0209031604480370036385c00580350cfa3eac1f88249273605547d64089806e002c01a8fef01123c9c06282d3204903163008fef006e002c0448f27036e006c70b8033050e00d4725867d000603e45a783f3203a050c20e85e314ae03147de40f9802200dc005801b1c2e00cc1438e4b0cfa023447e87dd01f2041667c8fac81f30044019971f25524032044c037001602247d5800881130224004408dab8e1fdc045d00d2e3e3eb2044cfef006e006c70b80351c9619f41f8893710e224149469024806f00dc79382f5221e022401b8f2705161e02044c601006e3c9c17a94a50c0200dc79382f51fbe3abc81289b7021d00de01b80350cfa02247e280030086022c20e8439202e18dc5e2408b851604c4044808b1f8a000c02180370cfa371c50896f7011a04140a3408d8c02385c0448fc50006010c01b8e4b0cfa3eb4a398cf8811702240458fc50005022e0468fdf006e392c33e804301f21074bd1886f0f8659a404540f98752011c01b8035051619f459196eb0cae3eec5e2408d8c02529407c8003011a107432b81098f72572a07ccfc50111023670b867d006e04c46748e4b19f23eb46c8950920190226044901e811718047d68e750fed022601b80351c960a2c33e90250eb6022c0018d39202e18dc21280890ca2406c4698900811740940988043075a1f1c31c82ad1a8621141308fbc81131d6c31b8425075a194400889030f86571c3fb8597201a3eb438085b5203900de01a86011c966394145867d006e022470b975907e20fcc69c8009203a405c79381431f8a18dc20e901f204a1d6c3288901114628cc80d84bb29ba16ac7a440898a6600de3008eaf05162d3cb58900d00120f9c793901d02fe14e47ef89b7204a689470c4035a04600d401b808c809703b444d4037806a00dc89e808b00061804145950100123a849c194a3210900d601b913d0116004400185cf051619f40048f87008200d4743950123fe2e8c8424035806e44f404580110b9e00240e2881d0fca3e1c16481090006180403c9743006a012c0054035811600247c380350211012e0a1841d0082077c0dc91f7086a47546a4807d023e046408b8088806f042404580110006173c300867d062605fc7438037023a5d0c00481431f0e012c00582872e3e59248428815103a205c2f4805910421f943e194bf0c2e5aa407d80f9022a047c16a91fe823f10740ef81b923ee4ea40cc404b811604740048f870212) (ReplayFast.packedGroup 6 0x5960108b5282c3008457b415580422a520a3c021300904f6010854082770084b16412b80424332091c0212b59048601095ec823f0084508411d8042586a08dc99d1b61045e010970a822b26744774113933a1702087c02112c104360108aee8217008457d410980422bb2082c02115f100be4ce802e8207008456540fb80422b8207cc02115d503be0108ad481d7008457440e980422b5a06fc02115b1035e0108ada81a7008456340d180422b72066c30927750316062824504963c6a062cdef1bd902d67f5824f229d02c67ec82d5224902860508e5f03923882050d8a907b5027e616802100f2338430880ef16010186000862c804f0bbc0308026812b2944aa1408d80421fa407f8ad4811713d4044c6e3099d02165648b6915262dc2036c6631431013632386f6807f011c7bb4039821a14e201ac093085e174c0748848801b003404892950199008e1a3886a803f1274211401d82f6133a00dc1f3336d00561c9832f065234fa000c28b002a0074000801f003602bc01a80231fae00e456a804705d6075ccaf8da70ef9006e00f8001002a006c01f4035803a149c00f8035041650e447087ef0002005407f8079007f008c01cc21703661d740f6401f80020074293803f006a007c057828b15d60a1ca768beb129e3d0200fc28b003a149c01f8aeb002a00442a1801e8003000400e8527007e005400883a90d1a1a2c145867d071e00e4575804d071e0a1c14581db2c364ffc23884128073000400a8011003a0a1c1c7803906ca149c01a828b00da021405781db03d25cc44fb8d5915b20dd456a408580020a1c1458ad3002a004400e838f0072048c1d4867d0016006c67e801f082607b412283b916621f4c56f406d8002007429380350f420e3c00a801107521a34345867d041650e447087ef00da0136005801b003e104c0f6807f069e013405a406d850e00742938035051602bc4fe8abd21ae0364cbd401d802a0004346808500da00fc95381610e8600746148529184901b6042806d002a0a2c29d8aea810b008c00a8011003e0214887401f8036007c70b408580da005400883a9051602149c1808901a60e14d128c028113005400883a9010a4e0c20e8d111c2e3a0cb698dfe810b0a2cb3886c7201d01b602d806d0306344400d406d80da016a037d01f23f22a047c1406d80f2005400883a900021a34345828b0cfa0a1c01189d107fa104c0f699052e3e0d3c026806d038202d4005405b81ae072a00ec5930a9e01fc615401580021a3400a801d0b262dc200ec001003a002400a899f05162b244cd868d0cfa016c17b806f071e2d7c1c1992706ea2ddc0f4943d16c501be17b838f2705016e000801d3236000a00ac527000200d400e80090b02000ca938023002a618200ec001050e016c2c08023221e00740b18039344a03b46cb8b5e803b00745ba805b0f4a0a2c564828716ba036c1d4806f16ce063c4a880af157901be000828b050e008c88783a90d1a111c21e80a12ce2361c9c1841316be649cb6c405b806a666c5b8401d80020a1c1d4828b0a560074238829f07f900061438000806f10dc0014001800247ec011913b006e016c037811b000240848fd867d2b9a67fc3fc82c305923a1400591670efe3e12037c00123f62c7c00091fb051610c42158f051a72000a02dc00123ea408401a8581227600dc0b1910f344a07645af82c91f0900fe01a8581000200fc8fa802333d200dc0b1403f806a0584143863f004667a40f48209007e0a2c01a867d16ca2f74617993d15b600443d2826301b6162455e88e1015e1fbc00d801f020607b49cd8fbc807f008c31f81610d161eac0e187f307060f140f08bf0807b34441484035806a008c05f8b71006e058461540378112529201ac023006a0a1c05f8b7118da004401b913d227e1d74885913900733f7c00f83a90516076cb7b961b083a4ffca2d8781082500de05f8b7100220ea41438be70d161ee4145803730f2423c11383b927fe01346238bfd0fa6649c1fc84212c36110461d403788e2006a01ac7b900021a3c011913b017e2dc473a8ca72949000614380370002007c00480370002002c00f80110c02392cb6b88170f86000c00d80350cfa01bc20e803d1bfe238c7ba81431f020fcc9c68039010900f6000800b006a01bc218841d0cfa392c01b801f00225b5c40c89051c26000c00d803d1cfa3a0c1e08f9f1cfd00f601a8001001600dc00f80111c965b5c40a924f00de00f4774838904b6022c20e88170f8620644828003041a19f4471805b07e602341898095028600fc5e891470bd209b41e0812b073e478a04ac001001600d4218841d006e007c00886011c965b5c40b87c30006006c33e83a3036a08d2046c001001600d40378431083a00dc00f80110c02392cb6b88170f86000c00d867d011a050c1d18235224e389c0b7408d97a2451c1e0813c80b700dc000801f0022000c300805b006900f620e80370002007c00880030c0200f400d80350cfa38f447190a9028642c41f9805a811700040058035086200dc00f80110c02392c01e96d7102e1f0c001801b0cfa167431c86191c7a42cc47181a880df00dc000800b003e0044725803d2dae205c3e18819120a000c00d80350cfa1fe4947859900de167471e861911c60fcc85490b1028610d4859875b217102263dc868f194e))) (q (ReplayFast.packedGroup 6 0x14c1d49427002600445458b7502ca67a469696f480a700744b6808f0002222405f801d143a134c50b829f013e17ec0fa99c30cf249641e88053098a1ebc1c88dd705ed027e44494cd00ae059c61799e91a262a0c8fd809f16c902fe000801d018d023e00e80bf011e031e0d3896c811f4c3c063838102ce4c3c06a808f2e8e1eec05585fa818f023cba380bf0f76031c0fd81ff02ae0c3c3c8926d0c5a04bc0b340c7811e436205ed5630059023e98780bf0f7602f404780c706925a9413e8888818f02fc047830503d9023e05f801d111208cc097808f165225b2047c0bf111209f413d808f0f760074631815f02d618b40638e771bb905ae04790ab02cd057e05e801d101206ea05ec15f261e0e0404790ab017e02f4372862d02cf318c005816512ca004409dc3a900ad02f606a827b040a09f4987838118c60c8c5a180bf0f7615fc49f800b1f22144c0b28b2b262a064a047cab1003b023c045808f02d604ec37780ed003a000431681f2811f057414f84f92576041c0248677011e02f459589a102ce1a8c70f4187a156057c99e93790a3a061c3c585a50d46387c1ca41f5a15617ec562827724b243641918f1283db081413d888882bb05740f1c17d25f505760f692fb02ba078c09781f3801652940b241eda5f613dc03041bd837a2d620f1c17b25f5063606d8191031a09c2043c639012600cc04387870faa1f6492788130fc60a5444c41df8876002a0edc6111ea25d743c285f8836b318c00540ff88ea1b6c26994ed06ca2fc45fe80ef03d204f45af820900020de40418bef2eba1e9c30990f909ba064446f88db11c264740da8f5107862fd441488570fde24543c19553068a03fcc6b822704a5076600080c683af04bcc3041d382be1322013c247004d05061b5814082231e2408841b981da298a0d2c0ed13a5022e19a808a819f03b406741978f2e17f20aec0ed12f905361c287af259d04fe1b584aa823326fc40441118f261022078c2d517a903961268dd281c741c44e7405380a60d0206ac0bf11110336c94800307e24b0a059c91910a5028e10482070a9d025e4398f4c811b53b427c408987220d2a035c3910085011e23d94a6808709f418340378056074c04b402d8036000a015c0bb006e549c00193830002069c20e835f2c02549c001835f005a4e8c9c18001034e10748128f27203a256c01587050222046499283af20361a44adc4037aa4e000c000842d0ad618b43b5801b018d00b6000952726fe031c316402b8936134c03083130002069c20e83a92c024504044998e801f0ea400881312a4e00ac016969f203e355440d8817121a1f0c0bf91f51b6e47dc03c80af01c647b424f8fdb2b0a166c3498d0f21da003c3f382db011900b621d818f014500ae7e281312706549c1d48011006e00b48fb8043005635948fa820d1aaa509c1cc8815086e46ec8e8839b0bce18dcb348813005e1a648764043806e04c49c18042805b04c49c180371fbe407c81284a501664084002802d2cd23eb4529802f1f91010e3948281180100bea138a99306610dc344402da042011c06a8043005a5ac40a6806b097636d498f80f1069a00ba059d025203e00040d39527083a0354463875b204500de00086f3019a039409880b3000a59a401b40b381ca1bcc300952701660152072c6f3000218b47ca817b03b500de3798001006e033631681d8806f04c49c186f3008e00dc02a85d91aaa206c48680b32a4e3e5489d91f51d42509c1df84a50eb6135c21b85ab131a28c41b38531034a43ba059cd55103a21d42ec81312706011c00080d5094e58e4556898d083a069c02b8f9500d636d40174055800218b48fe4037808204c49c1860111963e5440a8db5006e208489f91f9210e01542b284d700060e648e0802721e64ad4ab094a12db1015602081312706232c40e8875263a18047ca8db50b9e011c4c6802f00d64704b43813f000606bc0a340378082232c40e8875102a20842e78db5008e1c0c89c9051094a17a44c6802f00aa01ac117912704d62a940019427077e44f4298841d086e16a43ad80cd0d12567c84e4005800a13640ec81d703a900160649383000a02cc80f9025203640842e589a5073e1a5c08c891f124a2484072931d10ea1f0c27d84fd1542405c005902308b659a47d6820f0bd2185c40986490c62289c01b92c4816700149c180410166479c8fe85d9272d02ce00280412706173c059824d226a4e5c89f40b38b9e001402080c92706232c40e931d016647ac0dc966f23e502ce02088cb103624340ae882b23d1001606493831ea63e247c18f851efe3c9c05985cb135e247c49388a3103e232cb2b8005233a000c0cb996b09fa3df20edc1d51f0907660e8902083af3e549c184d90b9e06e4381913503e244e20dcd1eb23f250d40d781b90072002a0eace411ea507464748fde839f0e3406d862a8397387408e41c9a5aa56ac4a840a9888202a48c241499b2a05c40768441088e02a42888148838f071c0e48fe5058a3fca0e4c2cf059244420e3cf2d1eca3d4a0d6d3e718c502166d18671035900860108084801b008400641c58042071a03ec02100f9070e01097268383008480741bb80420e9a0dac021149106a6010885c8347008441b40cf8042033a0cdc99d097106660108468831f00847294183804234120b7c0210a05) (q (ReplayFast.packedGroup 6 0x272c9968c01053e022c5f68bf1027a2fe4270861307ee123c2df405997fa14a429e803303d2300c0a68bfa8067020c5fe82090a7e4c1c46d92e100b6300403e826b0cca00cc07f89b501de24a44a3403397fa14fc03e808304124c1c3d3805f286e2e4403e8bfd0a7e020c02f89e700b608243d39307286e1994470891513d2279446d92e1128e17a46b3951f0fde4efc984803318021ed41c688df115e01645db809280b317a46b385c900b2084442b84d307e605ac3918087073e12b2049c53f13ce01e4104930711c21fbc9df80b7122a1e9ca8f88db25c24c2431c80930422199446f88af11ce026409881b1039e054c04ac3350301017e0198bfd0a7e016c600807d0412020c98388dd12464b7446d885725c2237c45a81af021e042c069810d03220dac39b94f313ee4e44c20932d051e04d409b849f26ca022c3f0810902c2040c02f92c6806703bc19b8bfd0a7e016c03e80830cca082498388e1122a1fbc46d92e111be22bc3d389e52612036c9df89e7128e50dca8f89e904223ba40498639006617a42e4882d249e359c3e189010c3619642708095013204d44ec8270813314fc4b184a9073e063204ac209036e4c0ca36407d80b630045fe87b517b653b4045829f17f21354055815480b7016c20e8bfd09c60824041853f260e238448a80ef13b227545af861116aa214cc9186610cbe1ae435e405b80fa02541898bfd01061e9c0778bf3268e016c1b28b9e812b2ff427182090123020c5fe80ef03b62d7a03ec1af17fa14fc379856f0376318c0538f1480bb1b5c18c86110e21016e05c852e809b4d5c39f8772807f509497d87ad0b26154c0ae818500ba00fc0268f9f02861d4480d91b71cfe22e405e84fe809b1eb49f3804d00ba06142c9815d0aa6318c02d405da7ce06b40b7800a80b74b5402781c914e216e4052404f9bba2f0c001404d8f5a164c2a9803f276a4f9cc6f818502ba013c7cf956302861d447d8804c809f018461a804f018e321c2138cce809f0734001404d986a031c6648cc708c63dfa01fd3b50f5a4f9c0d398df030a164ccc1815d02fe51f46f5817500ae00fc02680c7199e25940ea8ea2809b1eb4a3e81a73306164c0c28deb00ae05fc0ae93b527b6634482b8bf080833cdccd2907e805f01e404f83a922160ae48e389dd31a1009e3088ebc801f027c7ad8f5302ae4eb2006d349322609341464009a3fa129c7c24005875200240028f89204a0104002800f227e00347c49427087610dc8eb83a9002210740279025133259ec40a8879004e349c13a8094804f40948ff863723f20ea400890b91d2202643a98172801f00148ff9427086e475c31b83a90022107421d817f204a33a41c7805b1d2100360028f8923fe509c21d91f9086e475c8128d9b22d60e3c0029427086e475c7c4843b23f247fc8128d9b22d601041d48011009e4e0cc328815103a208443c931d001e024404c800d028e42e406494f7012a09dc4b38a3701ee01f423c400f800a44fc84391ff284e10dc8eb8637087647e420e8405080613f422491eb02b200bcc8d91c121e6009c8fe40058096509c21b843b009e00148118f27203e405c2e884a50eb6497c48088a31466406cc8d9021001e045c62c897330660e3c0ec8383108a0744600400f8eb6129421d877718b100161d48011284e10dc20e843b009e134c1068999000a646c02e80c12d3e36dc8e88f8323ea087c1ce863700822054ae68e910cfe003c0788b33237606542f380e5009903c610c815881830ea4008875b01823df431b925f1d22242c5a5881f02fe4e0c4ed40c18eb6010407885a11d2101764cc8f871b8647548fb91fb094a010416a88e5042a205440e881b10f24c7448680c10ea61e7c3ab800d02e6168432f805d0dea18ba0b9c40509f624fc39d40c1842a370c2cd86cb14621e8c37a85a10d2a43c431798330cc60ffa002c3a90022509c21d8173284e10ec06489990752004421b841d010603043ad819d03e218dc7488b4b02fe00120f8cf7d03e247320cec75b07520044a9381e719d24e0c16c957f23990306106969f033a47946db91d11f06087c3d1839f0d2e18dc02088152bc6204c74886030da6030203dcd3b00f64e0a10ed9bb01e9006600c8082843349640ef40c783d230d409c8c86800300040634169800205a210bc001185900960008024842b000462a41a78002069a041c0010105068e00081a2842700041ab415580020552107c0010cf508160008d2c8407000442c420180021c4a0ffc0010ad507d6000942c83e7000468941e78002079a0f6c0011959077e000888883271d748b341778c7e1ebc1948a7e82d70fcc2f480591372186a0b3c2b721e5057e1998728820b415c1e4903881a7042c08280d325d604320a7d0431cde053a0abc5cd013d0356732824f22cd031e316821522cd027e00180139cae44f400980110012549c7ca952722763f7c7a980412c92205c3e185c9226e335469a91268027027c89f8fdf02ee00247a9801122721d6c078947d0b42107421b870f0025027e89f817b1ea6549c30f80c7073251f4008913b1fbe44b4893820d1aaa0e7431b85e7102a204c43c8699218260cc66c84fb1532027c0ef8688818f05ec7a983fb1fbd00160088004817f0b547a9409f885211fa047c34f1175014e217800a803b007450e80bf0002) (ReplayFast.packedGroup 6 0xfc6268c6109be260449a8869018101ce0ef805d00d6081c03f8a4d00c600fc19799bb00e603d4626407380c666ec557805d00d6081c03f8a4d011a310c35c8072811b66ec34d80e103bd01ce60c8c43188a0504496844480bb01ac3d1801900c600fc03081df01f209ac0398aaf065e037c07d84e50d7205044a0893b125e017442b951301d253d4a7d8be480e700fc07c802780660c6c1b69167071e009a035c063007e2ddc00c806116d61ae48fe406380d6030c0318073010607a45b880a302b501ce03180c300320184039808d2276459c19781790066530c7e7408d80c6030c00c8061071e44ea039c0c3003201ac03180610e9a020c0f480a302b6153a031c07300c60c4c03094a480e7018c18998610626030c0398107268e134c00c8083174a2dc45bb8b6b00eb1ae4c91407380d6030c00c806100ea00cc9da8b7700e62dac0b1948680eb030c00c806312f205c4269839101060c4c03582ad25f204440b18ba516e2648c35d877116ed018e189806b0186006433b842d00c604c42368049022a05ec53481f31226062c0fd810706ca01d4046803321b20c5c1ef8957161215144b1408d86ea068c101407580c2444cc6a406380f20c4c03580c30032018c18d8033276a023404e8a1d222601d204ec06101860064035831300c60c6c019808d276a01e42698075003a02ac8b3809d183902ae2698033276a10b433b80790106077c0f480a3013a153c5268c4701e619e46bd922d096902760f480a3010607cc03c918121f2237c1e180b880eb0c64189805b06ca020c0ef81e901d2303460281bf13be01d413583591ea24bac39b93a50c9a1ab4093408d86ea016a03ac08301d2648c60640638cee0c4c03580c30032018403a806300b6070c1ba81e902c62c14019964d05923e5a03ac31300b601ac061806103be19dcb6c8365010601e400c826b03d2058c5b18ba516e2028c58284e72eba4e041ac992311c21e0c165891512ba4c04341406b8186006403080ed0106077c04c80c9011a2e945b880c709ba082c035842d16d250bc18986790786068c03a805a811b030c064801900c202ac742808d01da026400c842d01a600cc057838f06520272057c033010667a40138c6c815703b403080c30192023418d8319006630341c08ab9141e2732046c1df01da0064273806b06260c6c18c80330702041c04680e906b202bc50780aa811b0e0408398e70f1a1e2c2738ab9267a4e4c1ad827504f659a451592450342149c04682552882095a035c0ed0132077c041801902b6082c06f80cb085a01ac069c32f227501ae041815b0416037c01989eb01d20ca40e9944f00d60b1a065c08312da395c074832f13d600ca064c0ed0132020c03c896d018e01fc06f854f01d227ac019832f03ad031e0768083174a2dc4105815b0626075a061d11303be020c0638b7518d603ac3d380c3150e0f0ca668c4a818f31ac10580ea818b02d46bc40c380fe43e2060d92f07e902f602980108173221409d978880af4c7c02b40b7a602429a059c177130502ae19781a4802b00cc00a8f0f1e95029e1c1803280331bcc00c40a5a6ea2eac7e140a185ca0abc019409d85463d2a04cc0151509025e55b80328127107409581b4812304147f480bf22a1021e1738809006501f61488069132901d61c8838100660c1c4044055806601d4021c2f501da226c0f28290802b00540258020807b0a0c0ef4029865e00ca010c1df007a0054014819f14a2010c010867901e6533492c99571b3a16948b784c30119008601e863f005229440218015031e067c02f812f09a60084a3994a504f6245a010c083040a0082021c015031e017c26980af0196030c02a808d022628e406c827b28e6020c5d2809716e100a60218029002a00e401e805f28e65294194922e8087318c02193e9002a00e401e805f0c7e001492c8439127e2d9458a935480bf53b4030404380520f0c0578043010607a45d28b69040e4f22021c015005204742ff933b007251ca014d4cd015e0054002803d0c7e00e4014808303d2010c61880d71846081c33194c701ba30ac08098df0fe202cc6174043802a001401e805b03ce015a014cb7716ca016c0f38028807b00541bb803906ee07a400a8005010a0dd4019838f03be0de408c812307222024021826b18c6107401e8f531f1203145bb86c116d500f600a8005066e04e401e80a116d500f697882cd05aa02c47f48fb7076a18e4206886c802b00540cf81f902420274b6c9328802b005401e805f01fa1e240dc836080bf00f400a829106a6685c1b0403d807a005602f80e702460cbc19482f500660e3c4c191a129ee005203bc27703bd017e197803301da01d202dc2c700b30bac0194055833e0ddc07684f0806700cc0978033007e637c02d805900aa07b4bc8806100ee47f202ac03331be3004308805500220ea4019803f31be24fc3dd99bb18620184814850b00ad01665c0808300b600ccc6f8c010c1e016402ad79100a9016e019803f31be30043dd80ef042a32a459e87a33376081c645860f04262e1c10a991d00c22f8c8fe91fb01561d740004059806600fc5c8403397ee2d7c5fe80ef0416020c01980591802138c3089923012207ac0534059a9da00ce5af8bfd00b2020c07793b311ba248c46f88b5110a00cc0f48365070a0ddc6018bef0e6e)))) (q (q (ReplayFast.packedGroup 6 0x2149788223103a21d400f8003003600bc4a88f890002021424188a50d52101c716402f8036000c00f800912a2000424197352da61aa4203912e8037000c00f8001010a4bc4111881d10ea00240158d4d0472006c6918794805700ac0298001155a5cd4c168239003500ae000802b25aa5d046fd814480575cd48ff401f888e1074000808525e2088c40e88750006003e556844121aa006a004c009001b000cadf94650aca01bc005d2d521aa013a004c0330006002400081cd32521e52004c00107e203340008ffb1c02119425d8caf2e6a37e2000c00b03ca000400a800900660034688800b801600240f7400b80020054004803300f2003c005401596ca0cd4008400b8012002c030803320ae3d4c16a8201229d00367b284ef1ea5002e01d800100560a7c8038221103a21d4006800b1ede4d4a007c3a920ae004a006c0090066348c16482cf005d002e004803300f2021c82b8091156a027c704893880130024005802502f6000497d801c801700240b680ed0242002c0bc800c801700240bd800102be0172004c32f0016637c558800100122d92005c01528fa0ab4000801500065d1440e8875008a00ac03c800b1c8665a494b811f18c659a404d819b08b2015cadf800f0082608cc07801f08bd002e005838105d5002e00a800b0002059200ac001002a009400e4015802a00ac1568001089e206c42a801d055a01e4379992d064200e40ab81d8802b000400a801d80c62d9200ac0010056401c156803b0446206c42a841d00f21bcc23a992d0642027c3ca84471cb63822006c42d0cee01240bd80370229000600a8335071e05e400681f7298607740004015801a0ab400a8243049a07bc7a982d520b200341568015009610b400e962726a5012e14f8200803b003415681ef101100562168677001a0ab40fb8015003a01240bd811514d2041c0fd90d92ffe00dc4fc90c3057e453a01bc677034e01840fa918530de252a00ec00d003a3d4c16a802b229d007682b800d80660074041838100960034309809331490036033804b006e00cc00e81df04f60e446538069065e07dc00a8677165625ec0328d7b001a0044c9498a4801b01a4671832f1df207140ec8f910019019603e801100c9019e01b80690155012e019801d03be09ac01b834f00d20cbc0fb801500f2027c12680ab00cd0076019832f03ee01e400e809f049a012a033d1af016e3baa025d4ed00221a6c9da8061185e30c406b91131856459c8d7876100950076019832f072a1e24a768011006e01a467198a5083a0074034952104f60bac050804904bd00de019832f03ee005401b94ed0022017c50287cf314900de019832f1d4e00cc0ef832f06ea019c0fb8015034e11047898ebf2dda069c20e81f7002a6294b0080370cee10b40fa91850229019e0fb801500f2027c502823f034e41bc76081df088209ac789930120750196c5294651f3612747864015acd6019403381cb29da01ec1008329065e05e402f966b00ca005203dd66b00ca019c0e5805f092e041a03ac0ed013101cec96803280a300940304023804600440be94d08047008c00b84d3276a53b4018c0311861012e6188217009618445b2404ba796064cc914031842e30bc10080d7184a01d461540238d36005e0188017004642ac27a817b02fa50ac0314023802e03b49608023009605ec0be803300e6014427a84f72a6a111c745816280a305ec0be806b2bba54d4ba3807a8063005c07692c102f605f40198031042e0f0c26981e901ae30941038051185e13d427b829f184e30ac2fb8c0680a3035c10b86f30d7e01ac3009535324650ac6154031802e03b4960817b02fa42ac0558c2509ea02e200bc0ed2582008c20e817b02fa00cc04e803100a20224055808d184a005c07180a5200e0ec443b87df014630bc35f80c513f20c6c954901481474d940518c06802f02240468c2501da4b04055809d002e05ec0be80af017300cc61786bf16ca0c6c05a8e56815f0a7c6fe82a6815764d414f806081130224046c09d00a205ec0be8c9f0065022604e801701da008c0bd817d0066134c10b80ab156a07a406b8c25040e023427a84f7053e309c61582a72962301c3d3858b0b7216ac35188df116a53b43da83c70692022408d8c291b2a09fc1078455282d02ae0be937902f6301c04680a381da07a406b8207184a085c028804b09a613d427b8c2718561e9c2c588df11ba22d496e87b5078e0e946148c1513e63de40d5936d0306365204ec17d006604cc0f0408d80c201aa039c17b02fa54ac012806b9d1601760088b64804703b4025800b12ca55e40bd817d0066008cc3b97590596342a011c15d01da01742b7804b001605bc4b29579000605ec0be8033026218040f08fd7193e42543b78cf7291a008c16590b923fe06cc479405d81da012c0ae800b02de4b044b2957902f605f4019805d03c2327c84a9535037a13d42d593c080bb07a400593550a7e066200cd12b1af1004603199bb00130804031800903c6006407580630032002402e808303be317c60897c501ea004202ec0190652061c075808300322dd4031812f007e077c63981e9299a081c3cf8a871895009e6908f52802363cc625400980322dd40308c570012004200cc08300c604bc0f4805d00d6081c03f8a4d0032018c03081df00e600cc18d80273376) (q (ReplayFast.packedGroup 5 0x660018eb4802b010c001832f1d6a00ca003c32f01760054003838f066a00cc00d82b70436077c20e801104020004b05800321a2393c76791010762090443890470fc609d484c4007802a0cbc1c780070065003600081510042006472b400780a2001c00d400b80062022003c00305a2059a001c00b00060074006800b0006001c001805100e2007400580330002530c73291671eba0b54a7680110e6a22e483192e922b90076005803300020e3c9c1801705210036003805a80170cbc001800d000a002a006c00d00060cbc987801329da0072009c1df04d60ab402883a900023a2c0a8937b00250036001805100020b6c16f81df07220dd4006801f04f609f44b68cbc8027008400c801280430004126824b1c7e4c0474b401f800201aa006c1df30a20cc403b827b001900660008151049e4534980909e801b0004b0e40038006017c0ef80030002003400c80330726007c00d8021004e373413e8fa0804f530c0194021803200cc001801f00360b44006800105f6053a00fc00329da017200dc00101a90066197800d800600041488019002e003200cc00300020a4401182ea801b00040198f651cae3d4c167910522ce0fc47088b951fc625ac24884a3083a22e488681c7221237ec8834003871e000c16f80170015000e1c7800b071e00640019383006662941c080928007000c00d80210722077c006801f00660d3c13d827d032e0e040928cbd0afe318c1828a2b14d6045c7c884b50a3610f200dcb650033000c0008019004e006c00881df0e36008401585f504fa25b4445402b8002620200dc0030032009c000802b0bea006c008402b8032000c010802b00aa0ab41c0823d0f2900ae54c802c804f00040138033039a580420e838118c5009e0008cfb20ae0fc4013401f800239549798ed6803300640068033000200440ff941f053e0dd4a884019801a00cc000801900223dbc00dd0f501290066000806b283e0dd41984003871e000a007c01b2585003682b80bf1fa9000e000800319f6415c7a9809105aa02c476c81891b123d4c000800d049e539c05a834f00c2428401a8b372255003621780011292233c00c83f11c1208e48a740038002000c0c4400b80020a42001c003000202149789479102a207440c924f10ea2414006800f0016092c7a998d12da65cd41d880b50056452a005c00f25e2000472b824d003e052c0059233325200ac691401f8002021455683b11c0200440968080801f111c20e800e801b0004004800d0037092cc68400d817a39ca004c00904964bcc7689123069e06a484d40098002395c6ef8e73047e06a4715834f1c75000e00680090002) (ReplayFast.packedGroup 4 0xe19a8011071e00a4001800701da0012003c00300520ab4194833500ea02b2001c029055a000c00b838f000e001615697390165000e0018393071e0cd4002800706c600242ab804d0016335cb0691aa8017000480e4009800255e4067902127b604a2003c001066a00a41568c93204900161c78d430051000e1c78029055a001400b803f1862637c2608169000500161c9925c8007000481a8193206d000600380010522000c15680070015000e0198007000a000c00080a105220dd41c1838109a6004c000800d00a200140038003010e02840e0960b25e200cc1c182251032241440a924f01060e040f4837502620d9400780d10012310460b801900fe081cb00879f0a9604fc0c88ac103524ef2007c005000e000c04380a1038201440038001001d0066000800d00a200140038003010e02840e0960b25e2089440c8905102a493cc528008801b001c0018087014200cc00280010382077c135800d01da0a441ba838309a6004e009820512bd001e19a8011071e0014014801901da024c61040058006001c0508007000600140218086802b0fc45b2400583be00040038291000a006c001808706ea37040a4400d8002023c006401389ee0172002c001000e0a4400280150026006e019800b802e002a00ac02500b9001e1c78015000d))) (q (ReplayFast.packedGroup 3 0x7d40ec8005008605c400e8d95269a4124000802d0ade15a4c2780a88013029c0118058800f001c01380090402444c0074009b13e1ed4a76808b004a39dc0ec8019087d001e00d800700c6134c0184007805601cca5281e902c65934012800900160054003402b82f610b43da8a8b0e4a1b7c015401f81161ed40fe8025003d006600c8728802f0ab400b402f843a077a016cac503bd00ae1b38032804f077cabe80328003000458c40219ac200ca00fc001228100760198b1b03bd006e9da803280330b84019401380023f9a007c001205500360008fde8017000470d40098002400a003c001205d00160008047010d) (q (ReplayFast.packedGroup 2 0x4a002c38f00020a7c00299e50522007c5b28c07062a0032002c38f0002005c9c140018052000404b98df002200fc02e8c31182a0e2439b92fb31be30bc04184f3005e309c0368c228003001c0008061004e0a44cf287b5136a61bc01081f50cee1e6c133803c8003001c030800903fe0144a76807309ea) (ReplayFast.packedGroup 1 0xa0004008805d00c208046178003000d0016a768005071e0004008805d00c2080461780078636)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38985 : (runProg 6 (evenMask 217) (s38985,get4 s38985 0) p38985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [18, 39] [30] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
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
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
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
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h76 h82 h84 h86 h88 h96 h100 h104 h106 h118 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s38985 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3451,(R Z7252 u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z753 79),(R (R Z4298 u22 22) u86 86),Z7833,(R u79 Z753 79)⟩,⟨Z1893,(R (R Z5338 u22 22) u86 86),Z1893,Z1893⟩,⟨Z2647,Z6742,Z2647,Z2647⟩⟩,⟨⟨(R Z162 u12 12),Z3651,(R (R Z7379 u40 40) u104 104),(R Z162 u12 12)⟩,⟨Z1171,Z4608,Z1171,Z1171⟩,⟨Z2137,Z5512,Z2137,Z2137⟩,⟨Z2870,(R (R Z6864 u40 40) u104 104),Z2870,Z2870⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3810,(R Z7630 u118 118),(R (R Z377 u24 24) u40 40)⟩,⟨Z1375,(R Z4866 u100 100),Z1375,Z1375⟩,⟨Z2313,(R Z5843 u106 106),Z2313,Z2313⟩,⟨Z3085,(R (R Z7017 u40 40) u104 104),Z3085,Z3085⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4132,(R Z7740 u122 122),(R (R u76 Z612 76) u80 80)⟩,⟨(R u96 Z1538 96),(R (R Z5225 u84 84) u100 100),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨Z2454,(R (R Z6468 u40 40) u104 104),Z2454,Z2454⟩,⟨(R u63 Z3237 63),(R (R Z7153 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3498,(R (R (R Z7275 u40 40) u82 82) u104 104),(R u65 Z26 65)⟩,⟨(R Z887 u22 22),(R Z4344 u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1930,(R (R (R Z5373 u22 22) u86 86) u100 100),Z1930,Z1930⟩,⟨Z2678,(R (R Z6763 u82 82) u122 122),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z227 65),Z3688,(R Z7433 u122 122),(R u65 Z227 65)⟩,⟨Z1265,(R Z4668 u106 106),Z1265,Z1265⟩,⟨Z2153,(R Z5559 u106 106),Z2153,Z2153⟩,⟨(R u113 Z2952 113),Z6895,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3843,Z7649,(R u65 Z440 65)⟩,⟨(R (R Z1420 u12 12) u32 32),(R (R Z5074 u22 22) u86 86),(R (R Z1420 u12 12) u32 32),(R (R Z1420 u12 12) u32 32)⟩,⟨Z2344,Z5996,Z2344,Z2344⟩,⟨Z3117,(R Z7042 u82 82),Z3117,Z3117⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4192 u22 22) u84 84) u86 86),Z7759,(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5270 u84 84) u100 100) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2518 49),(R Z6568 u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3267 63),(R Z7175 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3557,Z7320,(R u1 Z43 1)⟩,⟨Z973,Z4440,Z973,Z973⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z5389 u22 22) u86 86),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u113 Z2743 113),Z6806,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z277,Z3730,(R (R Z7571 u40 40) u104 104),Z277⟩,⟨Z1298,Z4732,Z1298,Z1298⟩,⟨Z2223,(R Z5673 u106 106),Z2223,Z2223⟩,⟨Z2984,Z6922,Z2984,Z2984⟩⟩,⟨⟨(R Z483 u12 12),Z3876,Z7674,(R Z483 u12 12)⟩,⟨Z1469,(R (R Z5150 u100 100) u106 106),Z1469,Z1469⟩,⟨Z2362,(R Z6172 u82 82),Z2362,Z2362⟩,⟨(R u127 Z3152 127),Z7096,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z694,(R Z4234 u84 84),(R (R (R Z7781 u40 40) u104 104) u122 122),Z694⟩,⟨(R Z1763 u106 106),(R (R Z5294 u84 84) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2538 113),(R (R Z6644 u40 40) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3319,(R Z7216 u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3601,Z7350,(R u1 Z104 1)⟩,⟨(R Z1070 u86 86),Z4512,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2083,(R (R Z5407 u22 22) u86 86),Z2083,Z2083⟩,⟨(R u63 Z2811 63),Z6829,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3761,(R (R Z7605 u40 40) u104 104),(R u15 Z320 15)⟩,⟨Z1326,(R (R (R Z4792 u22 22) u86 86) u106 106),Z1326,Z1326⟩,⟨Z2253,(R Z5783 u100 100),Z2253,Z2253⟩,⟨(R u127 Z3049 127),Z6993,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3995,(R (R Z7712 u40 40) u104 104),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1497 u95 95),(R (R (R Z5195 u22 22) u84 84) u86 86),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2390,Z6304,Z2390,Z2390⟩,⟨Z3197,Z7123,Z3197,Z3197⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4264 u22 22) u86 86),(R Z7816 u122 122),(R Z720 u80 80)⟩,⟨Z1820,(R (R Z5319 u22 22) u86 86),Z1820,Z1820⟩,⟨Z2594,Z6722,Z2594,Z2594⟩,⟨Z3372,(R Z7232 u82 82),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3458,(R (R Z7256 u82 82) u122 122),(R u1 Z8 1)⟩,⟨(R u15 Z762 15),(R (R Z4302 u22 22) u86 86),(R (R Z7842 u118 118) u122 122),(R u15 Z762 15)⟩,⟨Z1900,(R (R Z5343 u22 22) u86 86),Z1900,Z1900⟩,⟨Z2656,(R Z6747 u122 122),Z2656,Z2656⟩⟩,⟨⟨(R Z167 u12 12),Z3658,(R Z7387 u122 122),(R Z167 u12 12)⟩,⟨(R u88 Z1218 88),(R Z4624 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2141,(R Z5543 u100 100),Z2141,Z2141⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R (R Z6868 u40 40) u104 104) u122 122),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z382 88),Z3816,Z7635,(R u88 Z382 88)⟩,⟨(R Z1388 u95 95),(R Z5060 u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2326,(R Z5850 u106 106),Z2326,Z2326⟩,⟨Z3092,(R (R (R Z7021 u40 40) u104 104) u122 122),Z3092,Z3092⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4156,Z7744,(R (R u76 Z617 76) u80 80)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5229 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2478 u40 40),(R Z6489 u122 122),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3248 127),(R (R (R Z7157 u40 40) u104 104) u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3510,(R (R Z7282 u82 82) u122 122),(R u65 Z30 65)⟩,⟨Z922,Z4360,Z922,Z922⟩,⟨Z1934,(R (R (R Z5377 u22 22) u86 86) u100 100),Z1934,Z1934⟩,⟨(R (R Z2696 u84 84) u100 100),Z6768,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z238 65),Z3704,(R (R Z7454 u40 40) u104 104),(R u65 Z238 65)⟩,⟨Z1286,Z4684,Z1286,Z1286⟩,⟨Z2158,(R Z5571 u106 106),Z2158,Z2158⟩,⟨(R u113 Z2958 113),(R Z6902 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3854,Z7657,(R u65 Z449 65)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R (R Z5079 u22 22) u86 86),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2349,(R Z6028 u122 122),Z2349,Z2349⟩,⟨(R Z3121 u122 122),(R Z7047 u82 82),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4202 u84 84),Z7763,(R u79 Z659 79)⟩,⟨Z1712,(R (R Z5274 u84 84) u100 100),Z1712,Z1712⟩,⟨(R u113 Z2526 113),(R Z6600 u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3291 127),(R Z7179 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,(R Z7331 u122 122),(R u65 Z63 65)⟩,⟨Z980,Z4456,Z980,Z980⟩,⟨Z1977,(R (R Z5394 u22 22) u86 86),Z1977,Z1977⟩,⟨Z2756,Z6812,Z2756,Z2756⟩⟩,⟨⟨Z288,Z3738,Z7584,Z288⟩,⟨Z1302,(R (R (R Z4768 u22 22) u84 84) u86 86),Z1302,Z1302⟩,⟨Z2236,(R Z5756 u100 100),Z2236,Z2236⟩,⟨Z2989,Z6934,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z488 76),Z3881,(R Z7683 u118 118),(R u76 Z488 76)⟩,⟨Z1479,Z5160,Z1479,Z1479⟩,⟨Z2366,(R Z6192 u82 82),Z2366,Z2366⟩,⟨(R u127 Z3163 127),Z7102,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z702,(R Z4242 u84 84),(R Z7794 u118 118),Z702⟩,⟨Z1786,(R Z5299 u84 84),Z1786,Z1786⟩,⟨(R u49 Z2542 49),(R (R (R Z6649 u40 40) u104 104) u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,Z7356,(R u65 Z117 65)⟩,⟨Z1075,(R (R Z4564 u100 100) u106 106),Z1075,Z1075⟩,⟨Z2104,(R (R Z5412 u22 22) u86 86),Z2104,Z2104⟩,⟨(R u63 Z2826 63),(R Z6838 u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3765,(R (R Z7612 u40 40) u104 104),(R u79 Z335 79)⟩,⟨(R (R Z1339 u82 82) u122 122),(R (R Z4797 u22 22) u86 86),(R (R Z1339 u82 82) u122 122),(R (R Z1339 u82 82) u122 122)⟩,⟨Z2263,(R Z5796 u106 106),Z2263,Z2263⟩,⟨(R u127 Z3057 127),Z6997,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4016,(R (R (R Z7716 u40 40) u104 104) u118 118),(R u79 Z556 79)⟩,⟨Z1507,(R (R (R Z5200 u22 22) u84 84) u86 86),Z1507,Z1507⟩,⟨(R Z2397 u106 106),(R Z6348 u122 122),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3201,(R (R Z7130 u40 40) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4278 u22 22) u86 86),(R (R (R Z7821 u40 40) u104 104) u118 118),(R u15 Z727 15)⟩,⟨Z1827,(R (R Z5324 u22 22) u86 86),Z1827,Z1827⟩,⟨(R u49 Z2598 49),(R Z6729 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3392,(R (R Z7236 u82 82) u118 118),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3465,(R Z7262 u82 82),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4308 u22 22) u86 86),(R Z7849 u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1912,(R (R Z5350 u22 22) u86 86),Z1912,Z1912⟩,⟨Z2665,(R Z6753 u82 82),Z2665,Z2665⟩⟩,⟨⟨Z194,Z3668,(R Z7394 u122 122),Z194⟩,⟨Z1236,Z4640,Z1236,Z1236⟩,⟨Z2145,(R Z5548 u100 100),Z2145,Z2145⟩,⟨Z2912,Z6878,Z2912,Z2912⟩⟩,⟨⟨Z406,Z3827,Z7639,Z406⟩,⟨(R Z1393 u95 95),(R (R Z5066 u84 84) u106 106),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2330,Z5868,Z2330,Z2330⟩,⟨Z3096,Z7031,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z621 15),Z4170,(R (R Z7750 u40 40) u104 104),(R u15 Z621 15)⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z5234 u84 84),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R (R Z2502 u80 80) u104 104),(R (R Z6508 u40 40) u104 104),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨(R u127 Z3253 127),(R Z7162 u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z35,Z3524,(R (R Z7288 u82 82) u118 118),Z35⟩,⟨Z941,Z4388,Z941,Z941⟩,⟨Z1944,(R (R (R Z5381 u22 22) u86 86) u100 100),Z1944,Z1944⟩,⟨Z2700,Z6774,Z2700,Z2700⟩⟩,⟨⟨Z249,Z3716,(R (R Z7469 u40 40) u104 104),Z249⟩,⟨Z1290,Z4696,Z1290,Z1290⟩,⟨Z2189,(R (R Z5610 u100 100) u106 106),Z2189,Z2189⟩,⟨Z2969,(R Z6907 u82 82),Z2969,Z2969⟩⟩,⟨⟨Z459,Z3861,(R Z7665 u118 118),Z459⟩,⟨(R u96 Z1433 96),(R (R Z5083 u22 22) u86 86),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2353,(R (R Z6076 u40 40) u104 104),Z2353,Z2353⟩,⟨(R u63 Z3125 63),(R (R Z7051 u82 82) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z676,(R (R Z4216 u84 84) u100 100),(R Z7767 u122 122),Z676⟩,⟨Z1735,(R (R Z5278 u84 84) u106 106),Z1735,Z1735⟩,⟨(R u113 Z2530 113),(R (R Z6632 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3295 127),(R Z7184 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3581,(R (R Z7336 u40 40) u104 104),(R u65 Z70 65)⟩,⟨Z990,(R Z4476 u100 100),Z990,Z990⟩,⟨Z2015,(R (R (R Z5398 u22 22) u86 86) u106 106),Z2015,Z2015⟩,⟨Z2774,(R Z6817 u122 122),Z2774,Z2774⟩⟩,⟨⟨(R Z296 u86 86),Z3745,Z7594,(R Z296 u86 86)⟩,⟨Z1306,(R Z4780 u84 84),Z1306,Z1306⟩,⟨Z2241,(R Z5760 u100 100),Z2241,Z2241⟩,⟨(R u63 Z3019 63),Z6972,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z510 u106 106),Z3885,(R (R Z7687 u118 118) u122 122),(R Z510 u106 106)⟩,⟨Z1483,(R Z5174 u106 106),Z1483,Z1483⟩,⟨Z2376,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2376,Z2376⟩,⟨Z3175,Z7108,Z3175,Z3175⟩⟩,⟨⟨Z706,(R Z4252 u84 84),(R (R Z7799 u40 40) u104 104),Z706⟩,⟨Z1808,(R Z5307 u84 84),Z1808,Z1808⟩,⟨(R u49 Z2546 49),(R Z6672 u122 122),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3341,(R Z7224 u82 82),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,(R Z7361 u122 122),(R u65 Z128 65)⟩,⟨(R Z1153 u24 24),(R Z4580 u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2109,(R (R Z5416 u22 22) u86 86),Z2109,Z2109⟩,⟨(R u127 Z2841 127),Z6844,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3773,(R (R (R Z7616 u40 40) u104 104) u118 118),(R u79 Z344 79)⟩,⟨Z1349,(R Z4816 u100 100),Z1349,Z1349⟩,⟨Z2274,(R Z5800 u106 106),Z2274,Z2274⟩,⟨Z3068,(R (R Z7002 u40 40) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u76 Z595 76),Z4032,Z7724,(R u76 Z595 76)⟩,⟨(R Z1525 u22 22),(R (R (R Z5204 u22 22) u84 84) u86 86),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6424 u40 40) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R (R Z3224 u118 118) u122 122),Z7134,(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4285 u22 22) u86 86) u106 106),(R (R (R Z7825 u40 40) u104 104) u118 118),(R u15 Z734 15)⟩,⟨Z1834,(R (R (R Z5330 u22 22) u86 86) u100 100),Z1834,Z1834⟩,⟨(R u113 Z2622 113),Z6733,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3397,(R Z7243 u82 82),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,(R (R Z7270 u82 82) u118 118),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4320,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1922,(R (R Z5355 u22 22) u86 86),Z1922,Z1922⟩,⟨Z2670,(R Z6759 u82 82),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z213 1),Z3682,Z7420,(R u1 Z213 1)⟩,⟨Z1259,(R Z4656 u106 106),Z1259,Z1259⟩,⟨Z2149,Z5553,Z2149,Z2149⟩,⟨(R u49 Z2921 49),(R Z6882 u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3831,Z7644,(R u1 Z415 1)⟩,⟨Z1403,(R Z5070 u84 84),Z1403,Z1403⟩,⟨Z2340,Z5968,Z2340,Z2340⟩,⟨Z3107,(R Z7035 u122 122),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z634 15),Z4188,Z7754,(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5248 u84 84) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2510 49),(R (R Z6541 u40 40) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3258 127),(R Z7169 u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3542,(R (R (R Z7292 u82 82) u118 118) u122 122),(R u1 Z39 1)⟩,⟨(R Z966 u84 84),Z4420,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1959,(R (R Z5385 u22 22) u86 86),Z1959,Z1959⟩,⟨(R u49 Z2707 49),(R Z6778 u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z262,Z3722,(R (R (R Z7473 u40 40) u104 104) u122 122),Z262⟩,⟨Z1294,Z4716,Z1294,Z1294⟩,⟨Z2214,(R Z5636 u106 106),Z2214,Z2214⟩,⟨Z2977,(R Z6914 u82 82),Z2977,Z2977⟩⟩,⟨⟨Z478,Z3868,(R (R Z7669 u40 40) u104 104),Z478⟩,⟨Z1452,(R (R Z5087 u22 22) u86 86),Z1452,Z1452⟩,⟨Z2358,(R (R Z6143 u40 40) u104 104),Z2358,Z2358⟩,⟨(R u63 Z3136 63),Z7062,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z689,(R Z4224 u84 84),(R (R Z7777 u40 40) u104 104),Z689⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5285 u84 84) u106 106),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2534 113),(R (R Z6639 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7193 u82 82),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3593,(R Z7342 u122 122),(R u1 Z91 1)⟩,⟨(R Z1045 u22 22),Z4492,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2025 u104 104),(R (R (R Z5402 u22 22) u86 86) u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2778 u22 22),Z6824,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z300,Z3756,Z7600,Z300⟩,⟨Z1311,(R (R Z4787 u22 22) u86 86),Z1311,Z1311⟩,⟨Z2245,(R (R Z5771 u100 100) u106 106),Z2245,Z2245⟩,⟨(R u63 Z3031 63),(R Z6981 u122 122),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z3984 u84 84),(R (R Z7698 u40 40) u104 104),(R u15 Z531 15)⟩,⟨Z1493,Z5189,Z1493,Z1493⟩,⟨Z2383,(R (R Z6232 u82 82) u122 122),Z2383,Z2383⟩,⟨Z3188,Z7115,Z3188,Z3188⟩⟩,⟨⟨Z716,(R (R Z4259 u22 22) u86 86),(R Z7807 u122 122),Z716⟩,⟨(R Z1813 u100 100),(R Z5312 u84 84),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2550 49),(R Z6714 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3353,(R Z7228 u82 82),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z141,Z3642,(R (R Z7370 u40 40) u104 104),Z141⟩,⟨(R u88 Z1159 88),(R Z4593 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2131 u106 106),(R Z5424 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z2852 127),(R Z6854 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z354,Z3795,Z7623,Z354⟩,⟨Z1366,Z4822,Z1366,Z1366⟩,⟨(R (R Z2289 u100 100) u106 106),Z5813,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3075,Z7011,Z3075,Z3075⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4125 u22 22) u86 86),(R Z7731 u122 122),(R u76 Z605 76)⟩,⟨(R u96 Z1530 96),(R Z5208 u84 84),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6456,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R (R Z3229 u118 118) u122 122),Z7142,(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4290 u22 22) u86 86),(R (R (R Z7829 u40 40) u104 104) u122 122),(R u79 Z747 79)⟩,⟨Z1871,(R (R Z5334 u22 22) u86 86),Z1871,Z1871⟩,⟨(R u113 Z2633 113),Z6738,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3415,(R Z7248 u82 82),Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3452,(R Z7253 u82 82),(R u1 Z4 1)⟩,⟨(R u79 Z755 79),(R (R Z4299 u22 22) u86 86),(R Z7836 u122 122),(R u79 Z755 79)⟩,⟨Z1894,(R (R Z5339 u22 22) u86 86),Z1894,Z1894⟩,⟨Z2652,Z6744,Z2652,Z2652⟩⟩,⟨⟨(R Z163 u12 12),Z3652,(R (R Z7380 u40 40) u104 104),(R Z163 u12 12)⟩,⟨(R Z1181 u95 95),Z4612,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2138,(R Z5514 u106 106),Z2138,Z2138⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6865 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3811,(R Z7631 u122 122),(R (R Z378 u24 24) u40 40)⟩,⟨Z1376,(R Z4869 u106 106),Z1376,Z1376⟩,⟨Z2316,(R Z5845 u106 106),Z2316,Z2316⟩,⟨Z3086,(R (R Z7018 u40 40) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4136,(R (R Z7741 u40 40) u104 104),(R (R u76 Z613 76) u80 80)⟩,⟨(R u96 Z1539 96),(R Z5226 u84 84),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R Z2475 u40 40),Z6472,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3238 63),(R (R Z7154 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3500,(R (R (R (R Z7276 u40 40) u82 82) u104 104) u118 118),(R u65 Z27 65)⟩,⟨Z888,Z4348,Z888,Z888⟩,⟨Z1931,(R (R (R Z5374 u22 22) u86 86) u100 100),Z1931,Z1931⟩,⟨Z2684,Z6764,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z232 65),Z3697,(R (R Z7437 u40 40) u104 104),(R u65 Z232 65)⟩,⟨Z1282,(R Z4672 u106 106),Z1282,Z1282⟩,⟨Z2154,(R Z5566 u106 106),Z2154,Z2154⟩,⟨(R u113 Z2953 113),Z6898,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3847,(R Z7650 u118 118),(R u65 Z441 65)⟩,⟨(R u96 Z1421 96),(R (R Z5075 u22 22) u86 86),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2345,(R (R Z6003 u40 40) u104 104),Z2345,Z2345⟩,⟨(R Z3118 u122 122),(R Z7043 u82 82),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4196 u84 84),Z7760,(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5271 u84 84) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2519 49),(R (R Z6575 u40 40) u104 104),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 Z3269 63),(R Z7176 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3560,Z7321,(R u1 Z44 1)⟩,⟨Z974,(R Z4444 u106 106),Z974,Z974⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R (R Z5390 u22 22) u86 86) u106 106),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u113 Z2744 113),Z6809,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z282,Z3733,Z7575,Z282⟩,⟨Z1299,(R Z4751 u84 84),Z1299,Z1299⟩,⟨Z2224,(R Z5753 u100 100),Z2224,Z2224⟩,⟨Z2986,(R (R Z6925 u40 40) u104 104),Z2986,Z2986⟩⟩,⟨⟨Z484,Z3878,(R Z7677 u122 122),Z484⟩,⟨Z1470,(R Z5154 u100 100),Z1470,Z1470⟩,⟨Z2363,(R Z6176 u82 82),Z2363,Z2363⟩,⟨(R u127 Z3153 127),Z7097,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z695,(R Z4236 u84 84),(R Z7786 u122 122),Z695⟩,⟨Z1765,(R (R Z5295 u84 84) u106 106),Z1765,Z1765⟩,⟨(R u113 Z2539 113),(R (R (R Z6645 u40 40) u104 104) u118 118),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3320,(R Z7217 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z113,Z3602,(R Z7352 u122 122),Z113⟩,⟨(R Z1071 u86 86),(R Z4556 u100 100),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2084,(R (R Z5408 u22 22) u86 86),Z2084,Z2084⟩,⟨(R u63 Z2814 63),Z6830,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3762,Z7607,(R u79 Z328 79)⟩,⟨(R Z1335 u82 82),(R (R Z4793 u22 22) u86 86),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2254,(R Z5784 u100 100),Z2254,Z2254⟩,⟨(R u127 Z3050 127),(R (R Z6994 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z550 79),Z3996,(R (R Z7713 u40 40) u104 104),(R u79 Z550 79)⟩,⟨(R Z1499 u95 95),(R (R (R Z5196 u22 22) u84 84) u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2394,Z6312,Z2394,Z2394⟩,⟨Z3198,Z7125,Z3198,Z3198⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4266 u22 22) u86 86),(R (R Z7818 u40 40) u104 104),(R Z721 u80 80)⟩,⟨Z1821,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1821,Z1821⟩,⟨(R u49 Z2595 49),(R (R Z6724 u40 40) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3375,(R Z7233 u82 82),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3460,(R Z7257 u82 82),(R u1 Z9 1)⟩,⟨(R u15 Z767 15),(R (R Z4303 u22 22) u86 86),(R Z7845 u122 122),(R u15 Z767 15)⟩,⟨Z1901,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1901,Z1901⟩,⟨Z2658,(R Z6748 u82 82),Z2658,Z2658⟩⟩,⟨⟨(R u76 Z172 76),Z3661,Z7389,(R u76 Z172 76)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z4628,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2142,(R (R Z5544 u100 100) u106 106),Z2142,Z2142⟩,⟨(R u88 Z2892 88),(R Z6873 u122 122),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u88 Z385 88),Z3817,(R (R Z7636 u40 40) u104 104),(R u88 Z385 88)⟩,⟨(R Z1389 u95 95),(R (R Z5063 u84 84) u100 100),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2327,Z5860,Z2327,Z2327⟩,⟨Z3093,(R Z7026 u122 122),Z3093,Z3093⟩⟩,⟨⟨Z618,(R Z4162 u106 106),(R Z7746 u118 118),Z618⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5230 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2479 u40 40),(R Z6492 u122 122),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3249 127),Z7158,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3517,(R Z7284 u82 82),(R u65 Z31 65)⟩,⟨Z937,Z4368,Z937,Z937⟩,⟨Z1941,(R (R (R Z5378 u22 22) u86 86) u100 100),Z1941,Z1941⟩,⟨(R (R Z2697 u84 84) u100 100),Z6769,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3706,(R Z7460 u122 122),(R u65 Z239 65)⟩,⟨Z1287,Z4688,Z1287,Z1287⟩,⟨Z2159,Z5573,Z2159,Z2159⟩,⟨(R Z2961 u122 122),(R Z6904 u82 82),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u65 Z450 65),Z3858,(R Z7659 u122 122),(R u65 Z450 65)⟩,⟨(R u96 Z1427 96),(R (R Z5080 u22 22) u86 86),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2350,(R Z6036 u82 82),Z2350,Z2350⟩,⟨Z3122,(R Z7048 u82 82),Z3122,Z3122⟩⟩,⟨⟨(R u79 Z660 79),(R Z4204 u84 84),(R Z7764 u118 118),(R u79 Z660 79)⟩,⟨Z1723,(R (R Z5275 u84 84) u100 100),Z1723,Z1723⟩,⟨(R u113 Z2527 113),(R (R Z6603 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3292 127),(R Z7180 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,Z7332,(R u65 Z65 65)⟩,⟨Z984,Z4460,Z984,Z984⟩,⟨Z1989,(R (R Z5395 u22 22) u86 86),Z1989,Z1989⟩,⟨Z2761,Z6813,Z2761,Z2761⟩⟩,⟨⟨Z291,Z3739,Z7585,Z291⟩,⟨Z1303,(R Z4770 u84 84),Z1303,Z1303⟩,⟨Z2237,(R Z5757 u100 100),Z2237,Z2237⟩,⟨Z2990,(R (R Z6939 u40 40) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z496 76),Z3882,(R Z7684 u122 122),(R u76 Z496 76)⟩,⟨Z1480,Z5161,Z1480,Z1480⟩,⟨Z2367,(R Z6196 u82 82),Z2367,Z2367⟩,⟨(R u127 Z3164 127),Z7104,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z703,(R Z4244 u84 84),(R Z7795 u122 122),Z703⟩,⟨Z1788,(R Z5301 u84 84),Z1788,Z1788⟩,⟨(R u49 Z2543 49),(R (R (R Z6651 u40 40) u104 104) u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,(R Z7221 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,Z7358,(R u65 Z118 65)⟩,⟨Z1129,(R Z4568 u100 100),Z1129,Z1129⟩,⟨Z2105,(R (R Z5413 u22 22) u86 86),Z2105,Z2105⟩,⟨(R u127 Z2834 127),Z6839,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3767,(R (R Z7613 u40 40) u104 104),(R u79 Z340 79)⟩,⟨(R (R Z1340 u82 82) u122 122),(R (R Z4798 u22 22) u86 86),(R (R Z1340 u82 82) u122 122),(R (R Z1340 u82 82) u122 122)⟩,⟨(R Z2264 u12 12),(R Z5797 u106 106),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u127 Z3061 127),Z6998,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4020,(R (R (R Z7717 u40 40) u104 104) u122 122),(R u79 Z557 79)⟩,⟨Z1510,(R (R (R (R Z5201 u22 22) u84 84) u86 86) u106 106),Z1510,Z1510⟩,⟨Z2398,Z6404,Z2398,Z2398⟩,⟨Z3203,Z7131,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4280 u22 22) u86 86),(R (R (R Z7822 u40 40) u104 104) u122 122),(R u15 Z728 15)⟩,⟨Z1828,(R (R Z5326 u22 22) u86 86),Z1828,Z1828⟩,⟨(R u49 Z2609 49),(R Z6730 u122 122),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3393,(R (R Z7237 u82 82) u122 122),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3467,(R (R Z7263 u82 82) u118 118),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4310 u22 22) u86 86),(R Z7850 u122 122),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1918,(R (R Z5351 u22 22) u86 86),Z1918,Z1918⟩,⟨Z2666,(R Z6754 u82 82),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z200 1),Z3670,(R Z7395 u118 118),(R u1 Z200 1)⟩,⟨Z1248,Z4648,Z1248,Z1248⟩,⟨Z2146,(R Z5550 u100 100),Z2146,Z2146⟩,⟨(R u49 Z2914 49),(R Z6879 u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3828,Z7640,(R u1 Z408 1)⟩,⟨Z1394,(R Z5067 u84 84),Z1394,Z1394⟩,⟨Z2331,Z5870,Z2331,Z2331⟩,⟨Z3097,(R Z7032 u118 118),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z622 15),Z4174,(R (R Z7751 u40 40) u104 104),(R u15 Z622 15)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R Z5237 u84 84) u100 100),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z6532 u122 122),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨(R u127 Z3254 127),Z7163,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3525,(R (R Z7289 u82 82) u122 122),(R u1 Z36 1)⟩,⟨Z960,(R Z4396 u106 106),Z960,Z960⟩,⟨(R Z1946 u40 40),(R (R Z5382 u22 22) u86 86),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2701 49),Z6775,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z251,Z3718,(R (R Z7470 u40 40) u104 104),Z251⟩,⟨Z1291,Z4700,Z1291,Z1291⟩,⟨Z2191,(R Z5618 u106 106),Z2191,Z2191⟩,⟨Z2971,(R Z6908 u82 82),Z2971,Z2971⟩⟩,⟨⟨Z465,Z3862,(R Z7666 u122 122),Z465⟩,⟨(R u76 Z1436 76),(R (R Z5084 u22 22) u86 86),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2354,(R Z6104 u82 82),Z2354,Z2354⟩,⟨(R u63 Z3126 63),(R (R Z7052 u82 82) u122 122),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z682,(R Z4218 u84 84),(R (R Z7768 u118 118) u122 122),Z682⟩,⟨Z1736,(R Z5281 u84 84),Z1736,Z1736⟩,⟨(R u113 Z2531 113),(R (R Z6635 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3296 127),(R (R Z7186 u82 82) u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3582,Z7338,(R Z87 u82 82)⟩,⟨(R Z993 u24 24),Z4480,(R Z993 u24 24),(R Z993 u24 24)⟩,⟨Z2016,(R (R (R Z5399 u22 22) u86 86) u106 106),Z2016,Z2016⟩,⟨(R Z2775 u22 22),Z6818,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R Z297 u86 86),Z3746,(R Z7596 u122 122),(R Z297 u86 86)⟩,⟨Z1307,(R (R Z4784 u22 22) u86 86),Z1307,Z1307⟩,⟨Z2242,(R Z5766 u100 100),Z2242,Z2242⟩,⟨(R u63 Z3023 63),Z6973,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z512,Z3886,Z7688,Z512⟩,⟨Z1490,(R Z5177 u106 106),Z1490,Z1490⟩,⟨Z2377,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2377,Z2377⟩,⟨Z3177,(R (R Z7111 u40 40) u104 104),Z3177,Z3177⟩⟩,⟨⟨Z707,(R (R Z4254 u22 22) u86 86),(R (R Z7800 u40 40) u104 104),Z707⟩,⟨Z1809,(R Z5308 u84 84),Z1809,Z1809⟩,⟨(R u49 Z2547 49),(R Z6688 u122 122),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3345,(R (R Z7225 u82 82) u118 118),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3637,(R (R Z7363 u40 40) u104 104),(R u65 Z129 65)⟩,⟨(R Z1154 u24 24),(R Z4584 u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2122,(R (R Z5417 u22 22) u86 86),Z2122,Z2122⟩,⟨(R u127 Z2846 127),(R Z6846 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3774,(R (R (R Z7617 u40 40) u104 104) u122 122),(R u79 Z346 79)⟩,⟨Z1355,Z4817,Z1355,Z1355⟩,⟨(R u76 Z2275 76),(R Z5801 u106 106),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3071,Z7006,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z599 76),Z4036,(R Z7726 u122 122),(R u76 Z599 76)⟩,⟨(R (R Z1526 u22 22) u32 32),(R (R (R Z5205 u22 22) u84 84) u86 86),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6428,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R Z3225 u118 118) u122 122),(R Z7136 u122 122),(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4286 u22 22) u86 86) u106 106),(R (R (R Z7826 u40 40) u104 104) u122 122),(R u15 Z735 15)⟩,⟨Z1838,(R (R Z5331 u22 22) u86 86),Z1838,Z1838⟩,⟨(R u113 Z2623 113),Z6735,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3399,(R Z7244 u82 82),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3493,(R (R (R Z7272 u40 40) u82 82) u104 104),(R u65 Z23 65)⟩,⟨Z879,(R Z4332 u100 100),Z879,Z879⟩,⟨Z1923,(R (R (R Z5356 u22 22) u86 86) u106 106),Z1923,Z1923⟩,⟨Z2671,(R Z6760 u82 82),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z221 65),Z3683,Z7424,(R u65 Z221 65)⟩,⟨Z1260,(R Z4658 u106 106),Z1260,Z1260⟩,⟨Z2150,Z5555,Z2150,Z2150⟩,⟨(R u49 Z2926 49),(R Z6884 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3832,(R (R Z7645 u40 40) u104 104),(R u1 Z426 1)⟩,⟨Z1409,(R Z5071 u84 84),Z1409,Z1409⟩,⟨Z2341,Z5984,Z2341,Z2341⟩,⟨Z3114,(R Z7037 u82 82),Z3114,Z3114⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4189 u22 22) u84 84) u86 86),Z7755,(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5254 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2511 49),(R (R Z6543 u40 40) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7170 u118 118),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3543,Z7297,(R u1 Z40 1)⟩,⟨(R Z967 u84 84),Z4424,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1968,(R (R Z5386 u22 22) u86 86),Z1968,Z1968⟩,⟨(R u49 Z2719 49),Z6783,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3724,(R Z7485 u122 122),(R Z270 u22 22)⟩,⟨Z1295,Z4720,Z1295,Z1295⟩,⟨Z2217,Z5640,Z2217,Z2217⟩,⟨Z2978,(R (R Z6915 u82 82) u118 118),Z2978,Z2978⟩⟩,⟨⟨(R Z480 u12 12),Z3873,(R (R Z7670 u40 40) u104 104),(R Z480 u12 12)⟩,⟨Z1456,(R Z5105 u100 100),Z1456,Z1456⟩,⟨Z2359,(R (R Z6144 u40 40) u104 104),Z2359,Z2359⟩,⟨(R u63 Z3137 63),Z7065,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z690,(R (R Z4226 u84 84) u106 106),(R (R Z7778 u40 40) u104 104),Z690⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5291 u84 84),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2535 113),(R (R Z6640 u40 40) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7194 u82 82),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3595,(R (R Z7346 u40 40) u104 104),(R u1 Z92 1)⟩,⟨(R Z1046 u22 22),Z4496,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2027 u104 104),(R (R Z5404 u22 22) u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2779 u22 22),Z6826,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u15 Z308 15),Z3758,Z7601,(R u15 Z308 15)⟩,⟨Z1315,(R (R (R Z4789 u22 22) u86 86) u100 100),Z1315,Z1315⟩,⟨Z2247,(R (R Z5772 u100 100) u106 106),Z2247,Z2247⟩,⟨(R u63 Z3036 63),(R (R Z6985 u40 40) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z3986 u22 22) u86 86),Z7702,(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1494 u95 95),Z5190,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2384,(R (R Z6265 u40 40) u104 104),Z2384,Z2384⟩,⟨Z3194,(R Z7117 u122 122),Z3194,Z3194⟩⟩,⟨⟨Z717,(R (R Z4260 u22 22) u86 86),(R Z7810 u118 118),Z717⟩,⟨(R Z1814 u100 100),(R (R Z5313 u22 22) u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2551 49),Z6715,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3355,(R Z7229 u82 82),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z147,Z3644,(R Z7376 u122 122),Z147⟩,⟨(R u88 Z1161 88),(R Z4596 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2133 u106 106),(R Z5464 u100 100),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2855,(R Z6855 u122 122),Z2855,Z2855⟩⟩,⟨⟨Z364,Z3797,Z7624,Z364⟩,⟨Z1369,Z4825,Z1369,Z1369⟩,⟨Z2295,Z5816,Z2295,Z2295⟩,⟨Z3082,Z7012,Z3082,Z3082⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z4126 u22 22) u86 86),Z7733,(R u76 Z606 76)⟩,⟨Z1532,(R (R Z5212 u84 84) u100 100),Z1532,Z1532⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6460,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3232 63),(R Z7144 u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4292 u22 22) u86 86),(R (R (R Z7830 u40 40) u104 104) u118 118),(R u79 Z748 79)⟩,⟨Z1873,(R (R Z5335 u22 22) u86 86),Z1873,Z1873⟩,⟨(R u113 Z2634 113),Z6739,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3417,(R Z7249 u82 82),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3455,(R Z7254 u82 82),(R u1 Z5 1)⟩,⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R (R Z4300 u22 22) u86 86),(R Z7839 u122 122),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z1896,(R (R Z5340 u22 22) u86 86),Z1896,Z1896⟩,⟨Z2653,Z6745,Z2653,Z2653⟩⟩,⟨⟨Z164,Z3654,(R (R (R Z7381 u40 40) u104 104) u118 118),Z164⟩,⟨(R u96 (R u88 Z1216 88) 96),Z4616,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2139,Z5515,Z2139,Z2139⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6866 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3813,Z7633,(R (R Z379 u24 24) u40 40)⟩,⟨Z1381,(R (R (R Z5057 u22 22) u84 84) u86 86),Z1381,Z1381⟩,⟨Z2318,(R Z5846 u106 106),Z2318,Z2318⟩,⟨Z3087,(R (R Z7019 u40 40) u104 104),Z3087,Z3087⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4140,Z7742,(R (R u76 Z614 76) u80 80)⟩,⟨(R u96 Z1542 96),(R Z5227 u84 84),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R Z2476 u40 40),Z6476,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3241 63),(R (R Z7155 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3505,(R (R (R (R Z7277 u40 40) u82 82) u104 104) u122 122),(R u65 Z28 65)⟩,⟨(R Z889 u22 22),Z4352,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1932,(R (R (R (R Z5375 u22 22) u86 86) u100 100) u106 106),Z1932,Z1932⟩,⟨(R Z2694 u100 100),Z6766,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u65 Z233 65),Z3701,(R (R Z7446 u40 40) u104 104),(R u65 Z233 65)⟩,⟨Z1283,Z4676,Z1283,Z1283⟩,⟨Z2155,(R Z5568 u106 106),Z2155,Z2155⟩,⟨(R u113 Z2955 113),(R Z6900 u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3848,(R Z7651 u122 122),(R u65 Z446 65)⟩,⟨(R u76 Z1423 76),(R (R Z5076 u22 22) u86 86),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2347,(R (R Z6004 u40 40) u104 104),Z2347,Z2347⟩,⟨(R Z3119 u122 122),(R Z7044 u82 82),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4198 u84 84),(R Z7761 u118 118),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5272 u84 84) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z6576 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3270 63),(R Z7177 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3561,(R (R Z7325 u40 40) u104 104),(R u1 Z45 1)⟩,⟨Z978,Z4448,Z978,Z978⟩,⟨(R Z1975 u118 118),(R (R Z5391 u22 22) u86 86),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u113 Z2745 113),Z6810,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z284,Z3735,(R (R Z7581 u40 40) u104 104),Z284⟩,⟨Z1300,(R (R Z4752 u22 22) u86 86),Z1300,Z1300⟩,⟨Z2230,(R (R Z5754 u100 100) u106 106),Z2230,Z2230⟩,⟨Z2987,Z6929,Z2987,Z2987⟩⟩,⟨⟨(R Z485 u12 12),Z3879,Z7679,(R Z485 u12 12)⟩,⟨Z1471,(R Z5155 u100 100),Z1471,Z1471⟩,⟨Z2364,(R Z6184 u82 82),Z2364,Z2364⟩,⟨(R u127 Z3154 127),Z7098,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z696,(R Z4238 u84 84),(R Z7790 u122 122),Z696⟩,⟨Z1770,(R (R Z5296 u84 84) u106 106),Z1770,Z1770⟩,⟨(R u113 Z2540 113),(R (R (R Z6647 u40 40) u104 104) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3321,(R Z7218 u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3603,Z7353,(R u65 Z115 65)⟩,⟨(R Z1072 u86 86),(R Z4560 u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2087,(R (R Z5409 u22 22) u86 86),Z2087,Z2087⟩,⟨(R u63 Z2815 63),(R (R Z6832 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3763,Z7609,(R u79 Z331 79)⟩,⟨(R (R Z1336 u82 82) u122 122),(R (R Z4795 u22 22) u86 86),(R (R Z1336 u82 82) u122 122),(R (R Z1336 u82 82) u122 122)⟩,⟨Z2256,(R Z5788 u100 100),Z2256,Z2256⟩,⟨(R u127 Z3051 127),Z6995,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4000,(R (R Z7714 u40 40) u104 104),(R u79 Z551 79)⟩,⟨Z1500,(R (R (R (R Z5198 u22 22) u84 84) u86 86) u100 100),Z1500,Z1500⟩,⟨(R Z2395 u106 106),(R (R Z6323 u40 40) u104 104),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3199,(R Z7127 u122 122),Z3199,Z3199⟩⟩,⟨⟨(R Z723 u80 80),(R (R Z4268 u22 22) u86 86),(R (R Z7819 u40 40) u104 104),(R Z723 u80 80)⟩,⟨Z1822,(R (R Z5321 u22 22) u86 86),Z1822,Z1822⟩,⟨(R u49 Z2596 49),Z6727,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3378,(R Z7234 u82 82),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3463,(R (R (R Z7258 u40 40) u82 82) u104 104),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4304 u22 22) u86 86),(R Z7846 u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1905,(R (R Z5348 u22 22) u86 86),Z1905,Z1905⟩,⟨Z2660,(R Z6751 u82 82),Z2660,Z2660⟩⟩,⟨⟨(R u76 Z178 76),Z3665,(R Z7391 u122 122),(R u76 Z178 76)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4632,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2143,(R Z5545 u100 100),Z2143,Z2143⟩,⟨(R u88 Z2903 88),Z6875,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u88 Z391 88),Z3823,Z7637,(R u88 Z391 88)⟩,⟨(R Z1390 u95 95),(R Z5064 u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2328,Z5862,Z2328,Z2328⟩,⟨Z3094,Z7028,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z619 15),(R Z4164 u106 106),(R (R Z7748 u40 40) u104 104),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5231 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2492,(R (R Z6505 u40 40) u104 104),Z2492,Z2492⟩,⟨(R u127 Z3250 127),Z7159,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3519,(R (R Z7286 u82 82) u122 122),(R u65 Z32 65)⟩,⟨Z939,Z4372,Z939,Z939⟩,⟨Z1942,(R (R (R Z5379 u22 22) u86 86) u100 100),Z1942,Z1942⟩,⟨(R (R Z2698 u84 84) u100 100),Z6770,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨Z244,Z3708,(R (R Z7461 u40 40) u104 104),Z244⟩,⟨Z1288,Z4692,Z1288,Z1288⟩,⟨Z2161,Z5585,Z2161,Z2161⟩,⟨Z2966,(R Z6905 u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z452 65),Z3859,(R (R Z7660 u40 40) u104 104),(R u65 Z452 65)⟩,⟨(R u76 Z1430 76),(R (R (R Z5081 u22 22) u86 86) u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2351,Z6056,Z2351,Z2351⟩,⟨(R Z3123 u122 122),(R Z7049 u82 82),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z669,(R Z4208 u84 84),(R Z7765 u122 122),Z669⟩,⟨Z1733,(R (R Z5276 u84 84) u100 100),Z1733,Z1733⟩,⟨(R u113 Z2528 113),(R (R Z6604 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3293 127),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3577,Z7333,(R u65 Z66 65)⟩,⟨Z985,Z4464,Z985,Z985⟩,⟨(R Z2001 u40 40),(R (R Z5396 u22 22) u86 86),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2764,Z6814,Z2764,Z2764⟩⟩,⟨⟨(R Z294 u86 86),Z3741,(R Z7587 u122 122),(R Z294 u86 86)⟩,⟨Z1304,(R Z4775 u84 84),Z1304,Z1304⟩,⟨Z2238,(R Z5758 u100 100),Z2238,Z2238⟩,⟨Z2991,(R (R Z6964 u40 40) u104 104),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z497 76),Z3883,(R Z7685 u118 118),(R u76 Z497 76)⟩,⟨Z1481,Z5164,Z1481,Z1481⟩,⟨Z2368,(R Z6200 u82 82),Z2368,Z2368⟩,⟨(R u127 Z3165 127),(R Z7106 u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z704,(R Z4248 u84 84),(R (R Z7797 u40 40) u104 104),Z704⟩,⟨Z1789,(R Z5302 u84 84),Z1789,Z1789⟩,⟨(R u49 Z2544 49),(R (R (R Z6652 u40 40) u104 104) u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3328,(R Z7222 u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,Z7359,(R u65 Z126 65)⟩,⟨Z1142,(R Z4572 u100 100),Z1142,Z1142⟩,⟨Z2107,(R (R Z5414 u22 22) u86 86),Z2107,Z2107⟩,⟨(R u127 Z2837 127),(R (R Z6841 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3769,(R (R Z7614 u40 40) u104 104),(R u79 Z341 79)⟩,⟨Z1341,Z4813,Z1341,Z1341⟩,⟨(R Z2265 u12 12),(R Z5798 u106 106),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u127 Z3062 127),(R Z6999 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4024 u106 106),Z7719,(R u76 Z593 76)⟩,⟨Z1519,(R (R (R Z5202 u22 22) u84 84) u86 86),Z1519,Z1519⟩,⟨(R Z2399 u106 106),Z6412,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3213,Z7132,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4282 u22 22) u86 86),(R (R Z7823 u40 40) u104 104),(R u15 Z731 15)⟩,⟨Z1832,(R (R Z5327 u22 22) u86 86),Z1832,Z1832⟩,⟨(R u49 Z2610 49),(R Z6731 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3394,(R Z7239 u82 82),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,(R (R Z7264 u82 82) u122 122),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4312 u22 22) u86 86),(R (R Z7851 u118 118) u122 122),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1919,(R (R (R Z5353 u22 22) u86 86) u100 100),Z1919,Z1919⟩,⟨Z2667,(R Z6755 u82 82),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z201 1),Z3672,(R Z7396 u122 122),(R u1 Z201 1)⟩,⟨Z1254,(R Z4652 u106 106),Z1254,Z1254⟩,⟨Z2147,Z5551,Z2147,Z2147⟩,⟨(R u49 Z2917 49),(R Z6880 u122 122),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3829,(R Z7641 u118 118),(R u1 Z411 1)⟩,⟨Z1396,(R Z5068 u84 84),Z1396,Z1396⟩,⟨Z2338,Z5872,Z2338,Z2338⟩,⟨Z3105,(R Z7033 u122 122),Z3105,Z3105⟩⟩,⟨⟨(R u15 Z630 15),Z4176,(R (R (R Z7752 u40 40) u104 104) u118 118),(R u15 Z630 15)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),(R Z5243 u84 84),(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R (R Z2505 u80 80) u104 104),Z6536,(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨(R u127 Z3255 127),(R Z7166 u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3536,(R (R Z7290 u82 82) u118 118),(R u1 Z37 1)⟩,⟨(R Z964 u84 84),Z4400,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1955,(R (R (R Z5383 u22 22) u86 86) u106 106),Z1955,Z1955⟩,⟨(R u49 Z2705 49),Z6776,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z256,Z3719,(R (R Z7471 u40 40) u104 104),Z256⟩,⟨Z1292,Z4708,Z1292,Z1292⟩,⟨Z2210,(R Z5625 u106 106),Z2210,Z2210⟩,⟨Z2972,(R Z6909 u82 82),Z2972,Z2972⟩⟩,⟨⟨Z466,Z3863,(R (R Z7667 u40 40) u104 104),Z466⟩,⟨(R u96 (R u76 Z1439 76) 96),(R (R Z5085 u22 22) u86 86),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2355,Z6124,Z2355,Z2355⟩,⟨(R u63 Z3127 63),Z7058,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z686,(R Z4220 u84 84),(R (R Z7769 u40 40) u104 104),Z686⟩,⟨Z1737,(R Z5282 u84 84),Z1737,Z1737⟩,⟨(R u113 Z2532 113),(R (R Z6636 u40 40) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R Z7187 u82 82) u122 122),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨Z88,Z3585,Z7340,Z88⟩,⟨Z1023,Z4484,Z1023,Z1023⟩,⟨Z2019,(R (R (R Z5400 u22 22) u86 86) u106 106),Z2019,Z2019⟩,⟨(R Z2776 u22 22),Z6819,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R Z298 u86 86),Z3747,Z7597,(R Z298 u86 86)⟩,⟨Z1308,(R (R Z4785 u22 22) u86 86),Z1308,Z1308⟩,⟨Z2243,(R (R Z5768 u100 100) u106 106),Z2243,Z2243⟩,⟨(R u63 Z3024 63),(R (R Z6975 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z3910 u22 22) u86 86),(R (R Z7690 u40 40) u104 104),(R u15 Z524 15)⟩,⟨Z1491,Z5183,Z1491,Z1491⟩,⟨Z2378,(R Z6212 u82 82),Z2378,Z2378⟩,⟨Z3182,Z7112,Z3182,Z3182⟩⟩,⟨⟨Z714,(R (R Z4257 u22 22) u86 86),(R (R (R Z7801 u40 40) u104 104) u118 118),Z714⟩,⟨Z1810,(R Z5309 u84 84),Z1810,Z1810⟩,⟨(R u49 Z2548 49),(R (R Z6712 u118 118) u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3351,(R (R Z7226 u82 82) u122 122),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,Z7367,(R u65 Z130 65)⟩,⟨(R u88 Z1156 88),(R Z4588 u100 100),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2128,(R Z5421 u100 100),Z2128,Z2128⟩,⟨(R u127 Z2847 127),(R Z6847 u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z349,Z3793,Z7618,Z349⟩,⟨Z1363,(R Z4819 u106 106),Z1363,Z1363⟩,⟨(R u76 Z2278 76),Z5807,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3073,(R Z7008 u122 122),Z3073,Z3073⟩⟩,⟨⟨(R u76 Z600 76),Z4048,Z7727,(R u76 Z600 76)⟩,⟨(R u96 Z1527 96),(R (R (R Z5206 u22 22) u84 84) u86 86),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6448 u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3227 u118 118),(R (R Z7138 u40 40) u104 104),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4287 u22 22) u86 86) u106 106),(R (R Z7827 u40 40) u104 104),(R u15 Z737 15)⟩,⟨(R Z1843 u40 40),(R (R Z5332 u22 22) u86 86),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2624 113),Z6736,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3412,(R Z7245 u82 82),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3495,(R (R (R Z7273 u40 40) u82 82) u104 104),(R u65 Z24 65)⟩,⟨(R Z885 u22 22),Z4336,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1924,(R (R Z5359 u22 22) u86 86),Z1924,Z1924⟩,⟨Z2672,(R Z6761 u82 82),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z225 65),Z3684,(R (R Z7427 u40 40) u104 104),(R u65 Z225 65)⟩,⟨Z1262,(R Z4660 u106 106),Z1262,Z1262⟩,⟨Z2151,Z5556,Z2151,Z2151⟩,⟨(R u49 Z2932 49),Z6891,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3841,Z7646,(R u65 Z434 65)⟩,⟨(R (R Z1415 u12 12) u32 32),(R Z5072 u84 84),(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨Z2342,Z5988,Z2342,Z2342⟩,⟨Z3115,(R Z7040 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4190 u22 22) u84 84) u86 86),Z7756,(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5268 u84 84) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2514 49),(R (R Z6544 u40 40) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3265 63),(R Z7171 u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3553,(R (R Z7300 u40 40) u104 104),(R u1 Z41 1)⟩,⟨Z969,(R Z4432 u100 100),Z969,Z969⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z5387 u22 22) u86 86),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2738 113),(R (R Z6786 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3726,(R Z7487 u122 122),(R Z272 u22 22)⟩,⟨Z1296,Z4724,Z1296,Z1296⟩,⟨Z2218,Z5650,Z2218,Z2218⟩,⟨Z2979,(R (R Z6916 u82 82) u122 122),Z2979,Z2979⟩⟩,⟨⟨(R Z481 u12 12),Z3874,(R (R (R Z7671 u40 40) u104 104) u118 118),(R Z481 u12 12)⟩,⟨Z1464,(R Z5108 u106 106),Z1464,Z1464⟩,⟨Z2360,Z6148,Z2360,Z2360⟩,⟨(R u63 Z3140 63),(R Z7067 u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z691,(R Z4230 u84 84),(R (R Z7779 u40 40) u104 104),Z691⟩,⟨(R Z1761 u100 100),(R (R Z5292 u84 84) u106 106),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2536 113),(R (R Z6641 u40 40) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3317,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3596,Z7348,(R u1 Z100 1)⟩,⟨(R Z1048 u22 22),Z4500,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2028 u104 104),(R (R Z5405 u22 22) u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2806,(R Z6827 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z309 15),Z3759,Z7602,(R u15 Z309 15)⟩,⟨Z1317,(R (R Z4790 u22 22) u86 86),Z1317,Z1317⟩,⟨Z2248,(R (R Z5773 u100 100) u106 106),Z2248,Z2248⟩,⟨(R u63 Z3037 63),Z6987,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z3988 u22 22) u86 86),(R Z7704 u122 122),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1495 u95 95),(R (R (R Z5193 u22 22) u84 84) u86 86),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2388,(R (R Z6268 u40 40) u104 104),Z2388,Z2388⟩,⟨Z3195,(R (R Z7121 u40 40) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4262 u22 22) u86 86),Z7812,(R Z718 u80 80)⟩,⟨(R Z1815 u100 100),(R (R (R Z5317 u22 22) u86 86) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2570 113),Z6719,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3357,(R Z7230 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z148,Z3647,(R (R Z7377 u40 40) u104 104),Z148⟩,⟨(R u88 Z1162 88),Z4600,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2134 u106 106),(R (R Z5466 u100 100) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2859,(R (R Z6856 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R Z375 u40 40),Z3799,(R Z7626 u122 122),(R Z375 u40 40)⟩,⟨Z1370,(R Z4831 u106 106),Z1370,Z1370⟩,⟨Z2300,(R Z5838 u106 106),Z2300,Z2300⟩,⟨Z3083,(R Z7014 u118 118),Z3083,Z3083⟩⟩,⟨⟨(R u76 Z607 76),(R (R Z4127 u22 22) u86 86),(R (R Z7734 u40 40) u104 104),(R u76 Z607 76)⟩,⟨Z1533,(R Z5222 u84 84),Z1533,Z1533⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6465 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3233 63),(R (R Z7145 u40 40) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4294 u22 22) u86 86),(R (R (R Z7831 u40 40) u104 104) u122 122),(R u79 Z750 79)⟩,⟨Z1885,(R (R Z5336 u22 22) u86 86),Z1885,Z1885⟩,⟨(R u113 Z2635 113),Z6740,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3418,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3456,(R (R Z7255 u82 82) u118 118),(R u1 Z6 1)⟩,⟨(R u15 Z760 15),(R (R Z4301 u22 22) u86 86),(R Z7841 u122 122),(R u15 Z760 15)⟩,⟨Z1899,(R (R (R Z5342 u22 22) u86 86) u100 100),Z1899,Z1899⟩,⟨Z2654,(R Z6746 u118 118),Z2654,Z2654⟩⟩,⟨⟨(R Z165 u12 12),Z3656,(R (R (R Z7382 u40 40) u104 104) u122 122),(R Z165 u12 12)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z4620,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2140,(R Z5542 u100 100),Z2140,Z2140⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z6867 u40 40) u104 104) u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z380,Z3814,Z7634,Z380⟩,⟨Z1382,(R Z5058 u84 84),Z1382,Z1382⟩,⟨Z2319,(R Z5849 u106 106),Z2319,Z2319⟩,⟨Z3091,(R (R (R Z7020 u40 40) u104 104) u118 118),Z3091,Z3091⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R Z4152 u100 100),Z7743,(R (R u76 Z616 76) u80 80)⟩,⟨(R Z1551 u86 86),(R (R Z5228 u84 84) u106 106),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2477,(R Z6488 u118 118),Z2477,Z2477⟩,⟨(R u63 Z3247 63),(R (R (R Z7156 u40 40) u104 104) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3506,(R Z7279 u82 82),(R u65 Z29 65)⟩,⟨Z917,Z4356,Z917,Z917⟩,⟨Z1933,(R (R (R Z5376 u22 22) u86 86) u100 100),Z1933,Z1933⟩,⟨(R Z2695 u84 84),Z6767,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u65 Z237 65),Z3703,Z7450,(R u65 Z237 65)⟩,⟨Z1285,Z4680,Z1285,Z1285⟩,⟨Z2156,(R Z5569 u106 106),Z2156,Z2156⟩,⟨(R u113 Z2956 113),(R Z6901 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3849,(R (R Z7653 u40 40) u104 104),(R u65 Z447 65)⟩,⟨Z1424,(R (R (R Z5078 u22 22) u86 86) u100 100),Z1424,Z1424⟩,⟨Z2348,Z6008,Z2348,Z2348⟩,⟨(R Z3120 u122 122),(R (R (R Z7046 u40 40) u82 82) u104 104),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4200 u84 84),(R Z7762 u122 122),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5273 u84 84) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2525 113),Z6580,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3272 63),(R Z7178 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3563,Z7329,(R u65 Z62 65)⟩,⟨Z979,Z4452,Z979,Z979⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z5393 u22 22) u86 86),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2755,(R (R Z6811 u40 40) u104 104),Z2755,Z2755⟩⟩,⟨⟨Z286,Z3737,Z7583,Z286⟩,⟨Z1301,Z4754,Z1301,Z1301⟩,⟨Z2235,(R Z5755 u100 100),Z2235,Z2235⟩,⟨Z2988,(R Z6931 u122 122),Z2988,Z2988⟩⟩,⟨⟨(R u76 Z486 76),Z3880,(R Z7681 u122 122),(R u76 Z486 76)⟩,⟨Z1478,(R Z5158 u106 106),Z1478,Z1478⟩,⟨Z2365,(R Z6188 u82 82),Z2365,Z2365⟩,⟨(R u127 Z3162 127),(R (R Z7100 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z697,(R Z4240 u84 84),(R Z7793 u122 122),Z697⟩,⟨Z1782,(R (R Z5297 u84 84) u106 106),Z1782,Z1782⟩,⟨Z2541,(R (R (R Z6648 u40 40) u104 104) u118 118),Z2541,Z2541⟩,⟨Z3324,(R Z7219 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3604,(R (R Z7355 u40 40) u104 104),(R u65 Z116 65)⟩,⟨(R Z1074 u86 86),(R (R Z4561 u100 100) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2089,(R (R Z5411 u22 22) u86 86),Z2089,Z2089⟩,⟨(R u63 Z2824 63),Z6836,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3764,(R Z7611 u122 122),(R u79 Z334 79)⟩,⟨(R (R Z1338 u82 82) u122 122),(R (R Z4796 u22 22) u86 86),(R (R Z1338 u82 82) u122 122),(R (R Z1338 u82 82) u122 122)⟩,⟨Z2259,(R Z5789 u106 106),Z2259,Z2259⟩,⟨(R u127 Z3056 127),Z6996,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4012 u100 100),(R (R Z7715 u40 40) u104 104),(R u79 Z555 79)⟩,⟨Z1506,(R (R (R Z5199 u22 22) u84 84) u86 86),Z1506,Z1506⟩,⟨(R Z2396 u106 106),(R (R Z6324 u40 40) u104 104),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3200,Z7128,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4276 u22 22) u86 86) u100 100),(R (R Z7820 u40 40) u104 104),(R u15 Z726 15)⟩,⟨Z1826,(R (R Z5323 u22 22) u86 86),Z1826,Z1826⟩,⟨(R u49 Z2597 49),Z6728,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3380,(R Z7235 u82 82),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3464,(R Z7260 u82 82),(R u1 Z14 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4306 u22 22) u86 86),(R Z7847 u122 122),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1906,(R (R Z5349 u22 22) u86 86),Z1906,Z1906⟩,⟨Z2664,(R Z6752 u82 82),Z2664,Z2664⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3666,Z7392,(R (R Z190 u84 84) u100 100)⟩,⟨Z1235,Z4636,Z1235,Z1235⟩,⟨Z2144,(R Z5547 u100 100),Z2144,Z2144⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6877 u122 122),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3826,Z7638,(R (R Z401 u80 80) u104 104)⟩,⟨(R Z1392 u95 95),(R Z5065 u84 84),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2329,Z5865,Z2329,Z2329⟩,⟨Z3095,(R Z7029 u118 118),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z620 15),Z4168,(R (R Z7749 u40 40) u104 104),(R u15 Z620 15)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z5232 u84 84),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R Z2501 u104 104),(R (R Z6507 u40 40) u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3251 127),Z7160,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3521,(R Z7287 u82 82),(R u65 Z34 65)⟩,⟨Z940,(R Z4384 u100 100),Z940,Z940⟩,⟨Z1943,(R (R (R Z5380 u22 22) u86 86) u100 100),Z1943,Z1943⟩,⟨(R (R Z2699 u84 84) u100 100),(R (R Z6772 u40 40) u104 104),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨Z247,Z3710,(R Z7467 u122 122),Z247⟩,⟨Z1289,Z4694,Z1289,Z1289⟩,⟨Z2162,(R Z5608 u100 100),Z2162,Z2162⟩,⟨Z2968,(R Z6906 u82 82),Z2968,Z2968⟩⟩,⟨⟨Z455,Z3860,Z7663,Z455⟩,⟨(R u96 (R u76 Z1432 76) 96),(R (R Z5082 u22 22) u86 86),(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨Z2352,(R (R Z6075 u40 40) u104 104),Z2352,Z2352⟩,⟨Z3124,(R Z7050 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z671,(R (R Z4214 u84 84) u100 100),(R Z7766 u118 118),Z671⟩,⟨Z1734,(R Z5277 u84 84),Z1734,Z1734⟩,⟨(R u113 Z2529 113),(R (R Z6631 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7183 u82 82),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3579,Z7334,(R u65 Z68 65)⟩,⟨Z986,Z4468,Z986,Z986⟩,⟨(R Z2002 u40 40),(R (R (R Z5397 u22 22) u86 86) u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2767,Z6815,Z2767,Z2767⟩⟩,⟨⟨Z295,Z3742,(R (R Z7590 u40 40) u104 104),Z295⟩,⟨Z1305,(R (R Z4777 u84 84) u106 106),Z1305,Z1305⟩,⟨Z2240,(R Z5759 u100 100),Z2240,Z2240⟩,⟨Z3018,Z6968,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z499 76),Z3884,(R Z7686 u122 122),(R u76 Z499 76)⟩,⟨Z1482,(R Z5173 u106 106),Z1482,Z1482⟩,⟨Z2369,(R (R (R Z6205 u40 40) u82 82) u104 104),Z2369,Z2369⟩,⟨(R u127 Z3166 127),Z7107,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z705,(R Z4250 u84 84),(R (R Z7798 u40 40) u104 104),Z705⟩,⟨Z1791,(R Z5303 u84 84),Z1791,Z1791⟩,⟨(R u49 Z2545 49),Z6656,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3335,(R Z7223 u82 82),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3633,(R Z7360 u118 118),(R u65 Z127 65)⟩,⟨(R Z1151 u24 24),(R Z4576 u100 100),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2108,(R (R Z5415 u22 22) u86 86),Z2108,Z2108⟩,⟨(R u127 Z2840 127),Z6842,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3771,(R (R Z7615 u40 40) u104 104),(R u79 Z343 79)⟩,⟨Z1343,Z4814,Z1343,Z1343⟩,⟨(R Z2266 u12 12),(R Z5799 u106 106),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u127 Z3063 127),(R Z7000 u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4028,Z7723,(R u76 Z594 76)⟩,⟨(R (R Z1522 u22 22) u32 32),(R (R (R Z5203 u22 22) u84 84) u86 86),(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨(R Z2400 u106 106),(R (R Z6423 u40 40) u104 104),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3219,Z7133,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4284 u22 22) u86 86),(R (R Z7824 u40 40) u104 104),(R u15 Z732 15)⟩,⟨Z1833,(R (R Z5328 u22 22) u86 86),Z1833,Z1833⟩,⟨(R u113 Z2621 113),Z6732,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3395,(R (R (R Z7241 u40 40) u82 82) u104 104),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R (R (R Z7265 u40 40) u82 82) u104 104),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4316,(R (R Z7852 u118 118) u122 122),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1920,(R (R Z5354 u22 22) u86 86),Z1920,Z1920⟩,⟨Z2669,(R (R (R Z6757 u40 40) u82 82) u104 104),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z211 1),Z3680,(R (R Z7416 u40 40) u104 104),(R u1 Z211 1)⟩,⟨Z1257,(R Z4654 u106 106),Z1257,Z1257⟩,⟨Z2148,(R Z5552 u106 106),Z2148,Z2148⟩,⟨(R u49 Z2920 49),(R Z6881 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3830,(R Z7642 u122 122),(R u1 Z414 1)⟩,⟨Z1398,(R Z5069 u84 84),Z1398,Z1398⟩,⟨Z2339,(R Z5964 u82 82),Z2339,Z2339⟩,⟨Z3106,(R Z7034 u118 118),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z632 15),Z4180,(R (R (R Z7753 u40 40) u104 104) u122 122),(R u15 Z632 15)⟩,⟨Z1659,(R Z5246 u84 84),Z1659,Z1659⟩,⟨(R u49 Z2509 49),Z6540,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),Z7167,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3540,(R (R Z7291 u82 82) u122 122),(R u1 Z38 1)⟩,⟨(R Z965 u84 84),Z4412,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1957,(R (R Z5384 u22 22) u86 86),Z1957,Z1957⟩,⟨(R u49 Z2706 49),(R Z6777 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z258,Z3721,(R (R (R Z7472 u40 40) u104 104) u118 118),Z258⟩,⟨Z1293,Z4712,Z1293,Z1293⟩,⟨Z2212,(R Z5634 u106 106),Z2212,Z2212⟩,⟨Z2976,(R (R (R Z6910 u40 40) u82 82) u104 104),Z2976,Z2976⟩⟩,⟨⟨Z477,Z3866,(R (R Z7668 u40 40) u104 104),Z477⟩,⟨Z1447,(R (R Z5086 u22 22) u86 86),Z1447,Z1447⟩,⟨Z2357,Z6132,Z2357,Z2357⟩,⟨(R u63 Z3128 63),(R (R Z7061 u40 40) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z688,(R Z4222 u84 84),(R (R Z7776 u40 40) u104 104),Z688⟩,⟨Z1757,(R Z5284 u84 84),Z1757,Z1757⟩,⟨(R u113 Z2533 113),(R (R Z6637 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3298 127),(R Z7190 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3589,(R Z7341 u118 118),(R u1 Z90 1)⟩,⟨Z1038,(R Z4488 u106 106),Z1038,Z1038⟩,⟨(R Z2024 u104 104),(R (R (R Z5401 u22 22) u86 86) u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2777 u22 22),(R (R Z6822 u40 40) u104 104),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R Z299 u86 86),Z3749,(R (R Z7598 u40 40) u104 104),(R Z299 u86 86)⟩,⟨Z1310,(R (R Z4786 u22 22) u86 86),Z1310,Z1310⟩,⟨Z2244,(R (R Z5770 u100 100) u106 106),Z2244,Z2244⟩,⟨(R u63 Z3025 63),Z6979,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z525 15),Z3950,Z7694,(R u15 Z525 15)⟩,⟨Z1492,Z5186,Z1492,Z1492⟩,⟨Z2382,(R (R Z6228 u82 82) u118 118),Z2382,Z2382⟩,⟨Z3183,Z7114,Z3183,Z3183⟩⟩,⟨⟨Z715,(R (R Z4258 u22 22) u86 86),(R (R (R Z7802 u40 40) u104 104) u122 122),Z715⟩,⟨(R Z1812 u100 100),(R Z5311 u84 84),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2549 49),Z6713,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3352,(R Z7227 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z139,Z3641,(R Z7369 u122 122),Z139⟩,⟨(R u88 Z1158 88),Z4592,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2130 u106 106),Z5422,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z2849 127),(R (R Z6849 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z353,Z3794,Z7620,Z353⟩,⟨Z1364,Z4820,Z1364,Z1364⟩,⟨(R u76 Z2287 76),Z5810,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3074,(R (R Z7009 u40 40) u104 104),Z3074,Z3074⟩⟩,⟨⟨(R u76 Z601 76),(R Z4124 u84 84),(R Z7729 u122 122),(R u76 Z601 76)⟩,⟨(R u96 Z1529 96),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6452,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R (R Z3228 u118 118) u122 122),Z7141,(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4288 u22 22) u86 86) u106 106),(R (R (R Z7828 u40 40) u104 104) u118 118),(R u15 Z741 15)⟩,⟨(R Z1844 u40 40),(R (R (R Z5333 u22 22) u86 86) u106 106),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2632 113),Z6737,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3413,(R (R Z7247 u82 82) u122 122),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3496,(R (R (R Z7274 u40 40) u82 82) u104 104),(R u65 Z25 65)⟩,⟨(R Z886 u22 22),Z4340,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1929,(R (R Z5360 u22 22) u86 86),Z1929,Z1929⟩,⟨Z2673,(R (R Z6762 u82 82) u118 118),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z226 65),Z3686,Z7431,(R u65 Z226 65)⟩,⟨Z1264,(R Z4664 u106 106),Z1264,Z1264⟩,⟨Z2152,Z5558,Z2152,Z2152⟩,⟨Z2935,(R (R Z6894 u40 40) u104 104),Z2935,Z2935⟩⟩,⟨⟨(R u65 Z437 65),Z3842,Z7648,(R u65 Z437 65)⟩,⟨(R Z1418 u12 12),(R (R Z5073 u22 22) u86 86),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2343,Z5992,Z2343,Z2343⟩,⟨Z3116,(R Z7041 u82 82),Z3116,Z3116⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4191 u22 22) u84 84) u86 86),(R Z7758 u122 122),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5269 u84 84) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2515 49),Z6548,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3266 63),(R Z7173 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3555,(R Z7306 u122 122),(R u1 Z42 1)⟩,⟨Z972,Z4436,Z972,Z972⟩,⟨(R Z1972 u104 104),(R (R Z5388 u22 22) u86 86),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2739 113),Z6790,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z275,Z3729,Z7568,Z275⟩,⟨Z1297,Z4728,Z1297,Z1297⟩,⟨Z2219,(R Z5663 u100 100),Z2219,Z2219⟩,⟨Z2981,Z6920,Z2981,Z2981⟩⟩,⟨⟨(R Z482 u12 12),Z3875,(R (R (R Z7672 u40 40) u104 104) u122 122),(R Z482 u12 12)⟩,⟨Z1465,(R Z5148 u100 100),Z1465,Z1465⟩,⟨Z2361,(R Z6168 u122 122),Z2361,Z2361⟩,⟨(R u127 Z3151 127),(R (R Z7075 u40 40) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z693,(R Z4232 u84 84),(R (R (R Z7780 u40 40) u104 104) u118 118),Z693⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5293 u84 84) u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2537 113),(R (R Z6643 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3318,(R Z7215 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3598,Z7349,(R u1 Z101 1)⟩,⟨Z1063,Z4504,Z1063,Z1063⟩,⟨Z2029,(R (R Z5406 u22 22) u86 86),Z2029,Z2029⟩,⟨(R u63 Z2808 63),(R Z6828 u122 122),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3760,(R Z7604 u122 122),(R u15 Z314 15)⟩,⟨Z1320,(R (R Z4791 u22 22) u86 86),Z1320,Z1320⟩,⟨Z2250,(R Z5775 u100 100),Z2250,Z2250⟩,⟨(R u127 Z3045 127),Z6992,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3992,(R (R Z7705 u40 40) u104 104),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1496 u95 95),(R (R (R Z5194 u22 22) u84 84) u86 86),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2389,(R Z6292 u122 122),Z2389,Z2389⟩,⟨Z3196,Z7122,Z3196,Z3196⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4263 u22 22) u86 86),(R Z7813 u118 118),(R Z719 u80 80)⟩,⟨Z1817,(R (R Z5318 u22 22) u86 86),Z1817,Z1817⟩,⟨(R (R (R Z2593 u82 82) u118 118) u122 122),Z6721,(R (R (R Z2593 u82 82) u118 118) u122 122),(R (R (R Z2593 u82 82) u118 118) u122 122)⟩,⟨Z3359,(R (R (R Z7231 u40 40) u82 82) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z160,Z3649,(R (R Z7378 u40 40) u104 104),Z160⟩,⟨(R u88 Z1165 88),Z4604,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2135,(R Z5511 u100 100),Z2135,Z2135⟩,⟨Z2860,(R (R Z6863 u40 40) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3800,(R Z7629 u122 122),(R (R Z376 u24 24) u40 40)⟩,⟨Z1371,(R Z4859 u100 100),Z1371,Z1371⟩,⟨Z2312,(R Z5841 u106 106),Z2312,Z2312⟩,⟨Z3084,(R (R Z7016 u40 40) u104 104),Z3084,Z3084⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z4128 u22 22) u86 86),(R Z7739 u118 118),(R u76 Z611 76)⟩,⟨Z1536,(R Z5223 u84 84),Z1536,Z1536⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6467 u40 40) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3234 63),(R (R Z7152 u40 40) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4296 u22 22) u86 86),(R (R (R (R Z7832 u40 40) u104 104) u118 118) u122 122),(R u79 Z751 79)⟩,⟨Z1892,(R (R Z5337 u22 22) u86 86),Z1892,Z1892⟩,⟨(R u113 Z2636 113),(R (R Z6741 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3420,(R Z7251 u82 82),Z3420,Z3420⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38985 ok38985)
