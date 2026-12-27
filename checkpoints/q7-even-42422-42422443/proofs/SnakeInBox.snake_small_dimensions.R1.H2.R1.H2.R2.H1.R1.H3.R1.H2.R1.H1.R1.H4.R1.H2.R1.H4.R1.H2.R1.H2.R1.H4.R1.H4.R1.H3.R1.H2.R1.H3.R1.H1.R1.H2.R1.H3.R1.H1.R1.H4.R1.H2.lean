import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s17608 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080962874132299828) (lf 57349) (lf 57349)) (node (lf 9224227823600260169882) (lf 747687700647411724) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1908841) (lf 1098993765584617552) (lf 1908841) (lf 1908841)) (lf 89620667007004)) (node (node (lf 1777815) (lf 122606552866852) (lf 1777815) (lf 1777815)) (node (lf 47834057990151) (lf 9002857866071852417044) (lf 47834057990151) (lf 47834057990151)) (lf 112434528969722038816768052) (lf 918841538581725238)) (node (node (lf 125356406513826) (lf 1004418176631062564) (lf 125356406513826) (lf 125356406513826)) (node (lf 51133264076883) (lf 990882084149657636) (lf 51133264076883) (lf 51133264076883)) (lf 2105535) (lf 864776894657429532)) (node (node (lf 33538661834773) (lf 127556167467064) (lf 33538661834773) (lf 33538661834773)) (node (lf 51132995575837) (lf 972888576092618808) (lf 51132995575837) (lf 51132995575837)) (lf 3473729) (lf 13825065000))) (node (node (node (lf 4764852231) (lf 12482936890) (lf 4764852231) (lf 4764852231)) (node (lf 68723839311917) (lf 118753161838604) (lf 68723839311917) (lf 68723839311917)) (lf 15772246187) (lf 107214463729704)) (node (node (lf 1286173) (lf 122608700391436) (lf 1286173) (lf 1286173)) (node (lf 113813212455051) (lf 8117513229723985657876) (lf 113813212455051) (lf 113813212455051)) (lf 16712130775) (lf 981891933633462330)) (node (node (lf 57728185999399) (lf 1004411579695415334) (lf 57728185999399) (lf 57728185999399)) (node (lf 51132995510293) (lf 7231970444888118886438) (lf 51132995510293) (lf 51132995510293)) (lf 8657969217) (lf 105563585773596)) (node (node (lf 103915996995733) (lf 909834889686761540) (lf 103915996995733) (lf 103915996995733)) (node (lf 876647) (lf 9002893916859104002108) (lf 876647) (lf 876647)) (lf 3162451) (lf 98961684070444))) (node (node (node (lf 1204243) (lf 131955086458956) (lf 1204243) (lf 1204243)) (node (lf 532543) (lf 1098993765584617484) (lf 532543) (lf 532543)) (lf 16040714415) (lf 113262784528428)) (node (node (lf 120958896808090) (lf 1004392886789505044) (lf 120958896808090) (lf 120958896808090)) (node (lf 51132458639373) (lf 8117333094534983532580) (lf 51132458639373) (lf 51132458639373)) (lf 113643749955258445950812216) (lf 112163272949836)) (node (node (lf 33538124898317) (lf 882810541734133802) (lf 33538124898317) (lf 33538124898317)) (node (lf 16711885015) (lf 7231970447087142141994) (lf 16711885015) (lf 16711885015)) (lf 3293461) (lf 95660598984744)) (node (node (lf 93696104730989123407757334) (lf 1098987168514752575) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990851) (lf 7969903274725300846660) (lf 1990851) (lf 1990851)) (lf 3260771) (lf 1015852))) (node (node (node (lf 10182981046450943836164) (lf 927853679062138956) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 581699) (lf 6936777493816350752788) (lf 581699) (lf 581699)) (lf 16577880275) (lf 1080971124630487086)) (node (node (lf 303139) (lf 1004423673115541524) (lf 303139) (lf 303139)) (node (lf 5436465229) (lf 1044925280483213348) (lf 5436465229) (lf 5436465229)) (lf 8255135803) (lf 117660831416406)) (node (node (lf 92487031301390908245950482) (lf 1004423675128807474) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9224371956382669815962) (lf 972875381953134642) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3359023) (lf 12080021544)) (node (node (lf 66524816023593) (lf 972892981051457618) (lf 66524816023593) (lf 66524816023593)) (node (lf 1876133) (lf 9003056050843736145988) (lf 1876133) (lf 1876133)) (lf 3424633) (lf 100067638165556)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7527136373262611120182) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35738222026781) (lf 990882084149297164) (lf 35738222026781) (lf 35738222026781)) (node (lf 13282196222757368004648) (lf 8117540285406610391122) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 878301993364799516)) (node (node (lf 3959660571) (lf 122606552645644) (lf 3959660571) (lf 3959660571)) (node (lf 117661570228418) (lf 7969876226739257507860) (lf 117661570228418) (lf 117661570228418)) (lf 136355885498596) (lf 981891933365026870)) (node (node (lf 1368103) (lf 1044940127917113380) (lf 1368103) (lf 1368103)) (node (lf 51132995625029) (lf 8560262117887677497380) (lf 51132995625029) (lf 51132995625029)) (lf 2023663) (lf 85770228826140)) (node (node (lf 64324987412501) (lf 882810542942093372) (lf 64324987412501) (lf 64324987412501)) (node (lf 14832844956) (lf 972892974139195448) (lf 14832844956) (lf 14832844956)) (lf 3178821) (lf 1015848))) (node (node (node (lf 2885787659) (lf 112163071557696) (lf 2885787659) (lf 2885787659)) (node (lf 68723570810909) (lf 972880879511109644) (lf 68723570810909) (lf 68723570810909)) (lf 16108044492) (lf 1335336)) (node (node (lf 51131384569869) (lf 122609103093772) (lf 51131384569869) (lf 51131384569869)) (node (lf 8634058123378647646346) (lf 9002983966861419020308) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16577781975) (lf 12886237248)) (node (node (lf 32438747488267) (lf 1004418176765280294) (lf 32438747488267) (lf 32438747488267)) (node (lf 12618104419557713788998) (lf 9002893904764476096550) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3162371) (lf 112160655638556)) (node (node (lf 134702322573461) (lf 1004418178778546244) (lf 134702322573461) (lf 134702322573461)) (node (lf 1892581) (lf 1098981670956695612) (lf 1892581) (lf 1892581)) (lf 3359067) (lf 100061195714604))) (node (node (node (lf 10134659219) (lf 119860592590926) (lf 10134659219) (lf 10134659219)) (node (lf 1581247) (lf 7231862348601457147924) (lf 1581247) (lf 1581247)) (lf 13577380161132323209296) (lf 119859854393388)) (node (node (lf 221207) (lf 1004400583371014164) (lf 221207) (lf 221207)) (node (lf 14832738501) (lf 6936777502612443775012) (lf 14832738501) (lf 14832738501)) (lf 141303956283609) (lf 113262784577614)) (node (node (lf 11142328850567594819598) (lf 1004423674591936554) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 67626206978123) (lf 7969876238833885413418) (lf 67626206978123) (lf 67626206978123)) (lf 3522845) (lf 105557411594280)) (node (node (lf 1107989974220161174) (lf 1004418179181199434) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7852597349) (lf 972885277557784644) (lf 7852597349) (lf 7852597349)) (lf 3260777) (lf 119852807913516))) (node (node (node (lf 10182981059645553156100) (lf 981896877275037772) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1630403) (lf 8560090972305744085012) (lf 1630403) (lf 1630403)) (lf 16309182643) (lf 837768497676632116)) (node (node (lf 1351843) (lf 1004393987374891044) (lf 1351843) (lf 1351843)) (node (lf 1513271052884099148) (lf 7453331372673524531236) (lf 1513271052884099148) (lf 1513271052884099148)) (lf 68727329235005) (lf 1117024662070427760)) (node (node (lf 133602945179827) (lf 107764957872184) (lf 133602945179827) (lf 133602945179827)) (node (lf 8389369947) (lf 909830483788398648) (lf 8389369947) (lf 8389369947)) (lf 3227955) (lf 98964368425000)) (node (node (lf 67624059232299) (lf 1098993770618060882) (lf 67624059232299) (lf 67624059232299)) (node (lf 1892455) (lf 9002956972751445442630) (lf 1892455) (lf 1892455)) (lf 3375485) (lf 837768495059386420)))) (node (node (node (node (lf 1597587) (lf 136351656640566) (lf 1597587) (lf 1597587)) (node (lf 68723570860085) (lf 1044926379994693644) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925227) (lf 9003002018643323879512) (lf 1925227) (lf 1925227)) (lf 107212853379100)) (node (node (lf 10537361547) (lf 122606955347980) (lf 10537361547) (lf 10537361547)) (node (lf 1663051) (lf 7748524305053594992660) (lf 1663051) (lf 1663051)) (lf 134706416615604) (lf 864793393975787578)) (node (node (lf 88859811120685952419553314) (lf 860285396503117862) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 46734814781461) (lf 765703199876530214) (lf 46734814781461) (lf 46734814781461)) (lf 8658067577) (lf 7084360458003596869660)) (node (node (lf 31339638464533) (lf 122608163618876) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827031) (lf 1098997064119550008) (lf 1827031) (lf 1827031)) (lf 3342661) (lf 810743593928343596))) (node (node (node (lf 13624369291) (lf 136352327729216) (lf 13624369291) (lf 13624369291)) (node (lf 103916399665309) (lf 107757508788236) (lf 103916399665309) (lf 103916399665309)) (lf 7584210991) (lf 119859854393384)) (node (node (lf 85837127663781805736230924) (lf 118760074313740) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 51132727140427) (lf 6272640672762163413028) (lf 51132727140427) (lf 51132727140427)) (lf 66528440393833) (lf 1080969474624847936)) (node (node (lf 129204361715851) (lf 1044940128051331110) (lf 129204361715851) (lf 129204361715851)) (node (lf 8191327264458147414166) (lf 8560262118987189125158) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293443) (lf 119857237147676)) (node (node (lf 134702322458773) (lf 1044957722250641476) (lf 134702322458773) (lf 134702322458773)) (node (lf 1876131) (lf 9003002003250161090620) (lf 1876131) (lf 1876131)) (lf 3375457) (lf 12885426220))) (node (node (node (lf 12013723795) (lf 14362001492) (lf 12013723795) (lf 12013723795)) (node (lf 1581121) (lf 8560027921910960783380) (lf 1581121) (lf 1581121)) (lf 1990771) (lf 878301994572759086)) (node (node (lf 1564827) (lf 1004410478975811604) (lf 1564827) (lf 1564827)) (node (lf 61028331806795) (lf 8560090981101837107236) (lf 61028331806795) (lf 61028331806795)) (lf 1153058410315284712) (lf 113262784905294)) (node (node (lf 16174817455) (lf 1004406082942500914) (lf 16174817455) (lf 16174817455)) (node (lf 121510733439179) (lf 972875381952938034) (lf 121510733439179) (lf 121510733439179)) (lf 3227941) (lf 117653515894824)) (node (node (lf 31339772813353) (lf 1044957722653294666) (lf 31339772813353) (lf 31339772813353)) (node (lf 7852564517) (lf 7969939303522319876164) (lf 7852564517) (lf 7852564517)) (lf 3457393) (lf 98967723868206))) (node (node (node (lf 5838659603) (lf 981902372551442516) (lf 5838659603) (lf 5838659603)) (node (lf 11953940565911115702338) (lf 81369229623316) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 68727597867109) (lf 963877534721294388)) (node (node (lf 1351717) (lf 122606552809508) (lf 1351717) (lf 1351717)) (node (lf 50033618214931) (lf 8560136017098110894116) (lf 50033618214931) (lf 50033618214931)) (lf 14020102025499227422780) (lf 783712100156768284)) (node (node (lf 8929061900174174208146) (lf 111063492804664) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51133398294557) (lf 1098981670956531768) (lf 51133398294557) (lf 51133398294557)) (lf 3359031) (lf 918834384642424872)) (node (node (lf 103916399648923) (lf 1044953873624399960) (lf 103916399648923) (lf 103916399648923)) (node (lf 15638257863) (lf 972888576092667978) (lf 15638257863) (lf 15638257863)) (lf 3539325) (lf 12080283700)))) (node (node (node (node (lf 4630618117) (lf 100063880314934) (lf 4630618117) (lf 4630618117)) (node (lf 35738221977645) (lf 103358120001548) (lf 35738221977645) (lf 35738221977645)) (lf 2056427) (lf 1116999920441557020)) (node (node (lf 14698111123) (lf 14965735436) (lf 14698111123) (lf 14698111123)) (node (lf 99740291179273090748661770) (lf 945837291111841812) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8121147447) (lf 102265520816186)) (node (node (lf 126456052375714) (lf 860290894061338662) (lf 126456052375714) (lf 126456052375714)) (node (lf 64327403610181) (lf 91264834273318) (lf 64327403610181) (lf 64327403610181)) (lf 8658034801) (lf 7084387479601361141788)) (node (node (lf 64325524299813) (lf 1004423675799896124) (lf 64325524299813) (lf 64325524299813)) (node (lf 1585337443753328672) (lf 882808886426894396) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3195211) (lf 819754091852234796))) (node (node (node (lf 9887797112474035109892) (lf 105561438453824) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 864795044787683484) (lf 972888576092618764) (lf 864795044787683484) (lf 864795044787683484)) (lf 16175194347) (lf 105564055535660)) (node (node (lf 121508719730837) (lf 127556167467020) (lf 121508719730837) (lf 121508719730837)) (node (lf 51132458688525) (lf 6567806592340562624548) (lf 51132458688525) (lf 51132458688525)) (lf 66528305946681) (lf 14362894422)) (node (node (lf 1053944578863022218) (lf 1004400584847409194) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1777753) (lf 9002812842170206535722) (lf 1777753) (lf 1777753)) (lf 3293453) (lf 981870486714220572)) (node (node (lf 1098981675319459988) (lf 1004418178912763974) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1892515) (lf 8117459212916736180292) (lf 1892515) (lf 1892515)) (lf 3490145) (lf 688172))) (node (node (node (lf 14161436819) (lf 1015892) (lf 14161436819) (lf 14161436819)) (node (lf 11806492703664705568800) (lf 7748380189865518874644) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16577896691) (lf 927848737299611694)) (node (node (lf 122058542629014) (lf 122605479264276) (lf 122058542629014) (lf 122058542629014)) (node (lf 122059683872966) (lf 90165322645540) (lf 122059683872966) (lf 122059683872966)) (lf 1153058410180968664) (lf 136352529055828)) (node (node (lf 1466419) (lf 1004413779524010034) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675210) (lf 9002857882564526833714) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162407) (lf 11677319208)) (node (node (lf 66524279136297) (lf 122610042732624) (lf 66524279136297) (lf 66524279136297)) (node (lf 15638241477) (lf 8117540277710028996676) (lf 15638241477) (lf 15638241477)) (lf 3309941) (lf 112161863598126))) (node (node (node (lf 1761431) (lf 119855089664084) (lf 1761431) (lf 1761431)) (node (lf 97926681115943859833552900) (lf 1098959680723943444) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 66528305913909) (lf 878304194132918326)) (node (node (lf 88255274378863047984037892) (lf 1004410480049553444) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 981902380672499858) (lf 7969876235535350530084) (lf 981902380672499858) (lf 981902380672499858)) (lf 2105595) (lf 85767544438812)) (node (node (lf 31339638579237) (lf 122609640030264) (lf 31339638579237) (lf 31339638579237)) (node (lf 8389369941) (lf 972885277557686328) (lf 8389369941) (lf 8389369941)) (lf 3506491) (lf 918839882200645672)) (node (node (lf 7010609527555859234970) (lf 1044957723861254236) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16577781959) (lf 9002956974950468698186) (lf 16577781959) (lf 16577781959)) (lf 3506559) (lf 136351522422836))))) (node (node (node (node (node (lf 155653) (lf 98964368687156) (lf 155653) (lf 155653)) (node (lf 1548349) (lf 90163711868940) (lf 1548349) (lf 1548349)) (node (lf 66528037642281) (lf 1044953867785797712) (lf 66528037642281) (lf 66528037642281)) (lf 107212853051420)) (node (node (lf 1777813) (lf 105013292728332) (lf 1777813) (lf 1777813)) (node (lf 12027736550504854511682) (lf 7305793440084505690132) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 112434676543674628493180980) (lf 107214598209590)) (node (node (lf 15302172834) (lf 972882533879054372) (lf 15302172834) (lf 15302172834)) (node (lf 48933972369477) (lf 1098968476817162276) (lf 48933972369477) (lf 48933972369477)) (lf 2056439) (lf 10469343260)) (node (node (lf 64325524299827) (lf 127558314950712) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725718556701) (lf 118753162035256) (lf 68725718556701) (lf 68725718556701)) (lf 3506497) (lf 688168))) (node (node (node (lf 4764917767) (lf 12483264570) (lf 4764917767) (lf 4764917767)) (node (lf 68723839311901) (lf 127550328602636) (lf 68723839311901) (lf 68723839311901)) (lf 16175161549) (lf 102265520603176)) (node (node (lf 33537050976269) (lf 108864469516300) (lf 33537050976269) (lf 33537050976269)) (node (lf 120410282221707) (lf 8560235087493820203028) (lf 120410282221707) (lf 120410282221707)) (lf 16712130743) (lf 1116999922454822970)) (node (node (lf 57728185999397) (lf 1004413778718703654) (lf 57728185999397) (lf 57728185999397)) (node (lf 64327672045589) (lf 8560136018197622521894) (lf 64327672045589) (lf 64327672045589)) (lf 1056833) (lf 864776895999770652)) (node (node (lf 134702859460787) (lf 1004413780731969604) (lf 134702859460787) (lf 134702859460787)) (node (lf 942183) (lf 9002902924058358759484) (lf 942183) (lf 942183)) (lf 3408215) (lf 98964368425004))) (node (node (node (lf 3422724115) (lf 136353133035596) (lf 3422724115) (lf 3422724115)) (node (lf 516155) (lf 6272631656766815633428) (lf 516155) (lf 516155)) (lf 1974385) (lf 13086916652)) (node (node (lf 270363) (lf 860278798225293332) (lf 270363) (lf 270363)) (node (lf 121509793849541) (lf 8560054952304818077732) (lf 121509793849541) (lf 121509793849541)) (lf 113643749955258445145505848) (lf 981896882039767116)) (node (node (lf 33538124849165) (lf 1004410480452206634) (lf 33538124849165) (lf 33538124849165)) (node (lf 16644776150) (lf 7969840210036866383914) (lf 16644776150) (lf 16644776150)) (lf 3326229) (lf 98959536521256)) (node (node (lf 100617327796375) (lf 1099000917913403462) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990819) (lf 8117477227315245695044) (lf 1990819) (lf 1990819)) (lf 3342691) (lf 963882476215304236))) (node (node (node (lf 10182981059645553156114) (lf 963882476215369804) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 614467) (lf 7231925398996240449556) (lf 614467) (lf 614467)) (lf 16577880243) (lf 1116999921649516590)) (node (node (lf 319523) (lf 1044957719029415956) (lf 319523) (lf 319523)) (node (lf 62127843434573) (lf 1098968476816965668) (lf 62127843434573) (lf 62127843434573)) (lf 16846315707) (lf 1080983770423492698)) (node (node (lf 92487031319405306755432466) (lf 1044957721042681906) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1810525) (lf 9002983983354093436978) (lf 1810525) (lf 1810525)) (lf 3408175) (lf 918833285130780712)) (node (node (lf 1531963) (lf 1004421478253002834) (lf 1531963) (lf 1531963)) (node (lf 16443547845) (lf 945864778902536262) (lf 16443547845) (lf 16443547845)) (lf 3449251) (lf 819754093865517108)))) (node (node (node (node (lf 1204363) (lf 9150449851752004452406) (lf 1204363) (lf 1204363)) (node (lf 68723839311931) (lf 765703198936973324) (lf 68723839311931) (lf 68723839311931)) (node (lf 131957033582820) (lf 9002984000946279481426) (lf 131957033582820) (lf 131957033582820)) (lf 837759151358033948)) (node (node (lf 6107144219) (lf 105014500835340) (lf 6107144219) (lf 6107144219)) (node (lf 126457663250626) (lf 8117450179329202356244) (lf 126457663250626) (lf 126457663250626)) (lf 1117027414004498612) (lf 1080971125167358006)) (node (node (lf 30239724216359) (lf 1044957720103157796) (lf 30239724216359) (lf 30239724216359)) (node (lf 64327672045651) (lf 9002983975657512042532) (lf 64327672045651) (lf 64327672045651)) (lf 2023647) (lf 6641611578635998052380)) (node (node (lf 33538930286629) (lf 1004410481660166204) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510666272924) (lf 1044950569250865208) (lf 121510666272924) (lf 121510666272924)) (lf 3195205) (lf 1117004865827602472))) (node (node (node (lf 5033271307) (lf 113262583201856) (lf 5033271307) (lf 5033271307)) (node (lf 68723570745373) (lf 990895278289027084) (lf 68723570745373) (lf 68723570745373)) (lf 15705342156) (lf 1597480)) (node (node (lf 85837127663781805736280084) (lf 14965932044) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8634058124478159274122) (lf 8560280123490093989908) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16577650871) (lf 13087801408)) (node (node (lf 58827831894059) (lf 1004421475300212774) (lf 58827831894059) (lf 58827831894059)) (node (lf 12618104419557713788950) (lf 990883183661285414) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3187075) (lf 113260167282716)) (node (node (lf 103915996881045) (lf 1004421477313478724) (lf 103915996881045) (lf 103915996881045)) (node (lf 1925349) (lf 9002956967253887303740) (lf 1925349) (lf 1925349)) (lf 3391835) (lf 1116992771199516716))) (node (node (node (lf 10403094675) (lf 131955220676686) (lf 10403094675) (lf 10403094675)) (node (lf 1564859) (lf 738671708118220820) (lf 1564859) (lf 1564859)) (lf 1974511) (lf 136352529055788)) (node (node (lf 221199) (lf 122605479067668) (lf 221199) (lf 221199)) (node (lf 120960038027460) (lf 7231925407792333471780) (lf 120960038027460) (lf 120960038027460)) (lf 136905641238745) (lf 981897981551394894)) (node (node (lf 11745452199) (lf 1044940128319766570) (lf 11745452199) (lf 11745452199)) (node (lf 67626072694859) (lf 9003001993354556440618) (lf 67626072694859) (lf 67626072694859)) (lf 3359007) (lf 360488)) (node (node (lf 1107989974220062870) (lf 972888583004946506) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7047258181) (lf 990899676335702084) (lf 7047258181) (lf 7047258181)) (lf 3309929) (lf 8322187308))) (node (node (node (lf 12147925139) (lf 981897974504915022) (lf 12147925139) (lf 12147925139)) (node (lf 1663171) (lf 9002812830075578630164) (lf 1663171) (lf 1663171)) (lf 2007157) (lf 878304193998700596)) (node (node (lf 1368227) (lf 1004396186398179364) (lf 1368227) (lf 1368227)) (node (lf 1728595) (lf 846766895268331556) (lf 1728595) (lf 1728595)) (lf 14020102025499227619420) (lf 131954482577520)) (node (node (lf 6863008549520194945170) (lf 122608700391480) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6241869853) (lf 103359462211640) (lf 6241869853) (lf 6241869853)) (lf 3277107) (lf 837769590141796392)) (node (node (lf 94905178124558541550665754) (lf 1099000918718709842) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047274567) (lf 9002983994349209714758) (lf 7047274567) (lf 7047274567)) (lf 3391869) (lf 105565196386356)))) (node (node (node (node (lf 106663500726410) (lf 9150503894947532996662) (lf 106663500726410) (lf 106663500726410)) (node (lf 33539064438813) (lf 846770192460890124) (lf 33539064438813) (lf 33539064438813)) (node (lf 7449960523) (lf 9003056064037875679324) (lf 7449960523) (lf 7449960523)) (lf 981874339434151964)) (node (node (lf 12550643867) (lf 105015306240012) (lf 12550643867) (lf 12550643867)) (node (lf 50033081294923) (lf 9002902902068126203924) (lf 50033081294923) (lf 50033081294923)) (lf 136355885383860) (lf 918841538850160698)) (node (node (lf 88859811120682653817520134) (lf 1004400584578973734) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 64327135158293) (lf 6936741474914936373286) (lf 64327135158293) (lf 64327135158293)) (lf 8658067569) (lf 98966515908636)) (node (node (lf 64325255864357) (lf 1004418178241675324) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827023) (lf 1044956066809086008) (lf 1827023) (lf 1827023)) (lf 3162439) (lf 819750793317302316))) (node (node (node (lf 13624500363) (lf 12885917760) (lf 13624500363) (lf 13624500363)) (node (lf 106115557138589) (lf 972885277557686284) (lf 106115557138589) (lf 106115557138589)) (lf 7449960527) (lf 10939760680)) (node (node (lf 103914386186389) (lf 122610042732556) (lf 103914386186389) (lf 103914386186389)) (node (lf 44535388921869) (lf 747687701855387684) (lf 44535388921869) (lf 44535388921869)) (lf 70926621122665) (lf 105564056027200)) (node (node (lf 837765199679471754) (lf 1044957720237375526) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 9076798002144061571222) (lf 8560280133385698639910) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3318163) (lf 131951865233436)) (node (node (lf 846776247694688404) (lf 1098986074036666436) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1925351) (lf 891820483728162884) (lf 1925351) (lf 1925351)) (lf 3408225) (lf 1116998268757737516))) (node (node (node (lf 14161207443) (lf 14630469716) (lf 14161207443) (lf 14161207443)) (node (lf 11806492703664705601592) (lf 9002749779680795328532) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 7852679251) (lf 11678277678)) (node (node (lf 1826971) (lf 1004411578487455764) (lf 1826971) (lf 1826971)) (node (lf 61028197556295) (lf 9002812838871671652388) (lf 61028197556295) (lf 61028197556295)) (lf 1153058410315284696) (lf 117660831105108)) (node (node (lf 1974447) (lf 882810542271004722) (lf 1974447) (lf 1974447)) (node (lf 121510733439131) (lf 1044932977064607794) (lf 121510733439131) (lf 121510733439131)) (lf 3260709) (lf 119852807585832)) (node (node (lf 66524279136309) (lf 1099000918181838922) (lf 66524279136309) (lf 66524279136309)) (node (lf 6778560549) (lf 8117513256112264724548) (lf 6778560549) (lf 6778560549)) (lf 3482023) (lf 810743596075876398))) (node (node (node (lf 5838921751) (lf 117656066375764) (lf 5838921751) (lf 5838921751)) (node (lf 11953868503918561476612) (lf 945837291111645204) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 68727597867093) (lf 981891933230809140)) (node (node (lf 29140078370853) (lf 860290893927120932) (lf 29140078370853) (lf 29140078370853)) (node (lf 102158438002440724053245970) (lf 9002857874867945439268) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 14020102025498824769596) (lf 810733698323644444)) (node (node (lf 8929061901273685835922) (lf 122609103093816) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398229021) (lf 909834881834975288) (lf 51133398229021) (lf 51133398229021)) (lf 3359035) (lf 1116992771199516712)) (node (node (lf 138001394393267) (lf 1044957723592818776) (lf 138001394393267) (lf 138001394393267)) (node (lf 15638257831) (lf 990902974870585418) (lf 15638257831) (lf 15638257831)) (lf 3359103) (lf 117659824472116)))) (node (node (node (node (lf 2483200005) (lf 105565599039546) (lf 2483200005) (lf 2483200005)) (node (lf 35738221977629) (lf 107756703383564) (lf 35738221977629) (lf 35738221977629)) (lf 1925323) (lf 89620667662364)) (node (node (lf 12550627467) (lf 105015977410572) (lf 12550627467) (lf 12550627467)) (node (lf 99740291233316286277107722) (lf 1044916484390387732) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 7986667575) (lf 107214866645050)) (node (node (lf 1035927981531652258) (lf 1004406082137194534) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933972254741) (lf 972868784883171366) (lf 48933972254741) (lf 48933972254741)) (lf 1056889) (lf 102265050841116)) (node (node (lf 64325524299797) (lf 1044957721713770556) (lf 64325524299797) (lf 64325524299797)) (node (lf 1585337443753263136) (lf 7969876248729490063420) (lf 1585337443753263136) (lf 1585337443753263136)) (lf 3457359) (lf 837768490630152236))) (node (node (node (lf 9887797121270128132100) (lf 113263388508236) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105565801365660) (lf 990902974870536204) (lf 105565801365660) (lf 105565801365660)) (lf 16175194343) (lf 1335340)) (node (node (lf 103364630364308) (lf 127558314950668) (lf 103364630364308) (lf 103364630364308)) (node (lf 51132727140421) (lf 765702100364902436) (lf 51132727140421) (lf 51132727140421)) (lf 66527500640313) (lf 16107724912)) (node (node (lf 8633913991695749628042) (lf 122606955462698) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5973401685) (lf 846770192461004842) (lf 5973401685) (lf 5973401685)) (lf 3326221) (lf 1116978477548601372)) (node (node (lf 1499191) (lf 1004421477447696454) (lf 1499191) (lf 1499191)) (node (lf 1990891) (lf 9002902928456405270596) (lf 1990891) (lf 1990891)) (lf 3514795) (lf 14362001452))) (node (node (node (lf 1220629) (lf 136353804124246) (lf 1220629) (lf 1220629)) (node (lf 140750441922748) (lf 9002758786880050085908) (lf 140750441922748) (lf 140750441922748)) (lf 16846332147) (lf 107214061338670)) (node (node (lf 4362346525) (lf 1004418175557320724) (lf 4362346525) (lf 4362346525)) (node (lf 130856783569098) (lf 945846087204667428) (lf 130856783569098) (lf 130856783569098)) (lf 2056315) (lf 13087244372)) (node (node (lf 32439284441139) (lf 122607492530226) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191345281055680184474) (lf 7969876243231931924530) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3309863) (lf 819754091852234792)) (node (node (lf 35737953542185) (lf 122610311200848) (lf 35737953542185) (lf 35737953542185)) (node (lf 15638241445) (lf 9002983993249698086980) (lf 15638241445) (lf 15638241445)) (lf 3342709) (lf 11677630510))) (node (node (node (lf 12282159251) (lf 131949717749844) (lf 12282159251) (lf 12282159251)) (node (lf 15302435010) (lf 846758099175309332) (lf 15302435010) (lf 15302435010)) (lf 68727329169461) (lf 864791194952532022)) (node (node (lf 88255274414891845003001860) (lf 1004411579561197604) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1089988771729391762) (lf 9002893903664964468772) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 2105591) (lf 810733698323677212)) (node (node (lf 31339638579221) (lf 118760074313784) (lf 31339638579221) (lf 31339638579221)) (node (lf 6241820701) (lf 1044942872669356088) (lf 6241820701) (lf 6241820701)) (lf 3350935) (lf 927847081589604392)) (node (node (lf 9224227824150620029098) (lf 1099000919389798492) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16577781927) (lf 9002983996548232970314) (lf 16577781927) (lf 16577781927)) (lf 3539327) (lf 12080611380))))) (node (node (node (node (node (lf 90119) (lf 837769591886659638) (lf 90119) (lf 90119)) (node (lf 35738222026805) (lf 846766893925957644) (lf 35738222026805) (lf 35738222026805)) (node (lf 13282196226605860044900) (lf 1098997064119550032) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 878297595318222876)) (node (node (lf 14496743572) (lf 122605478772748) (lf 14496743572) (lf 14496743572)) (node (lf 12027736546106338197510) (lf 7453367392674450538516) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 136905641320629) (lf 963877534855512118)) (node (node (lf 125356406513826) (lf 1004421475165995044) (lf 125356406513826) (lf 125356406513826)) (node (lf 64327403610195) (lf 7969939285930133831716) (lf 64327403610195) (lf 64327403610195)) (lf 2056415) (lf 981870486713892892)) (node (node (lf 29140480991253) (lf 134153237332024) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733389981) (lf 127550328799288) (lf 121510733389981) (lf 121510733389981)) (lf 3522881) (lf 16107044904))) (node (node (node (lf 4765048839) (lf 981886979388637242) (lf 4765048839) (lf 4765048839)) (node (lf 33538661785629) (lf 882808885621522444) (lf 33538661785629) (lf 33538661785629)) (lf 16175112397) (lf 107214866432040)) (node (node (lf 51129237020685) (lf 122608834625548) (lf 51129237020685) (lf 51129237020685)) (node (lf 8634058124478226456770) (lf 9002956945263654748180) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 16577880279) (lf 102265521143866)) (node (node (lf 1400875) (lf 105014501179430) (lf 1400875) (lf 1400875)) (node (lf 64327135043605) (lf 882796791798988838) (lf 64327135043605) (lf 64327135043605)) (lf 17249018097) (lf 9150449837458353291292)) (node (node (lf 99517816152213) (lf 122608700489796) (lf 99517816152213) (lf 99517816152213)) (node (lf 942187) (lf 8117477222917199183932) (lf 942187) (lf 942187)) (lf 3424599) (lf 837769590141796396))) (node (node (node (lf 5570207763) (lf 13691224140) (lf 5570207763) (lf 5570207763)) (node (lf 516151) (lf 738671706507608084) (lf 516151) (lf 516151)) (lf 13577380161132323209296) (lf 117660831105068)) (node (node (lf 270359) (lf 1004393986301149204) (lf 270359) (lf 270359)) (node (lf 13758980293) (lf 9002776810074652622884) (lf 13758980293) (lf 13758980293)) (lf 136905775554777) (lf 1117004870861127756)) (node (node (lf 1433647) (lf 1004418177033715754) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 8117414162626811232298) (lf 1794139) (lf 1794139)) (lf 3391773) (lf 100059182366760)) (node (node (lf 855784546461073558) (lf 111063492853834) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8929278100447367282850) (lf 9002920942854914785348) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178857) (lf 981896874993221676))) (node (node (node (lf 10182981059645083369476) (lf 981896874993287244) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 680003) (lf 801722102901522452) (lf 680003) (lf 680003)) (lf 16846315731) (lf 107214061666350)) (node (node (lf 352291) (lf 1099000914557960212) (lf 352291) (lf 352291)) (node (lf 7583965263) (lf 7231970443788607258660) (lf 7583965263) (lf 7583965263)) (lf 16846119099) (lf 1117012567442522202)) (node (node (lf 92487031319406406267060242) (lf 1099000916571226162) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 6241869909) (lf 9003056040948131495986) (lf 6241869909) (lf 6241869909)) (lf 3457327) (lf 927840484519739432)) (node (node (lf 33539064487979) (lf 1004423677276291154) (lf 33539064487979) (lf 33539064487979)) (node (lf 16443547813) (lf 1098987168514834502) (lf 16443547813) (lf 16443547813)) (lf 3187075) (lf 7084387492795500675124)))) (node (node (node (node (lf 1335435) (lf 112162400469046) (lf 1335435) (lf 1335435)) (node (lf 33539064504365) (lf 91263223513100) (lf 33539064504365) (lf 33539064504365)) (node (lf 136355549880550) (lf 9003002015344788996178) (lf 136355549880550) (lf 136355549880550)) (lf 864780749122306076)) (node (node (lf 6107389979) (lf 122606686879756) (lf 6107389979) (lf 6107389979)) (node (lf 126458200121538) (lf 8560172037099036901396) (lf 126458200121538) (lf 126458200121538)) (lf 136355885498548) (lf 100066497888310)) (node (node (lf 30239724199943) (lf 1099000915631702052) (lf 30239724199943) (lf 30239724199943)) (node (lf 51132995624981) (lf 8560280132286187012132) (lf 51132995624981) (lf 51132995624981)) (lf 2023615) (lf 6715425576528734748700)) (node (node (lf 33538930286613) (lf 1004411581171810364) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832730268) (lf 1098993765584617528) (lf 14832730268) (lf 14832730268)) (lf 3260741) (lf 8322187304))) (node (node (node (lf 5033517067) (lf 12885590080) (lf 5033517067) (lf 5033517067)) (node (lf 106115557187765) (lf 1044938474622779404) (lf 106115557187765) (lf 106115557187765)) (lf 16107995340) (lf 10939433000)) (node (node (lf 85837127663781805736280076) (lf 115461539381260) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1679437) (lf 9003001981259928535060) (lf 1679437) (lf 1679437)) (lf 9150697582724241866934) (lf 927847087293972544)) (node (node (lf 90068884478223274941366282) (lf 990896932522786854) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12618104419557713690646) (lf 1098969576328790054) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3219847) (lf 10469670940)) (node (node (lf 134702859460773) (lf 1004423676336767044) (lf 134702859460773) (lf 134702859460773)) (node (lf 1990885) (lf 9002983988851651575868) (lf 1990885) (lf 1990885)) (lf 3490139) (lf 12482723884))) (node (node (node (lf 12013707411) (lf 136353267253326) (lf 12013707411) (lf 12013707411)) (node (lf 1564855) (lf 7748371182666264117268) (lf 1564855) (lf 1564855)) (lf 1974505) (lf 10939760684)) (node (node (lf 10551816850932691550222) (lf 1004406080929234964) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1695823) (lf 801730898994544676) (lf 1695823) (lf 1695823)) (lf 141303956185305) (lf 1080977173353726030)) (node (node (lf 1071961176664260774) (lf 1099000916034355242) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12765696388745191374874) (lf 846774590507515954) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3178789) (lf 112155286667304)) (node (node (lf 9076653868811560468630) (lf 1004421477716131914) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047258149) (lf 1044942872669454404) (lf 7047258149) (lf 7047258149)) (lf 3285391) (lf 119855089664044))) (node (node (node (lf 12147990677) (lf 113258019848270) (lf 12147990677) (lf 12147990677)) (node (lf 1728707) (lf 846758097833099284) (lf 1728707) (lf 1728707)) (lf 68727597867123) (lf 918841538447507508)) (node (node (lf 1400995) (lf 1004400584444756004) (lf 1400995) (lf 1400995)) (node (lf 50033618231379) (lf 7969840206738331500580) (lf 50033618231379) (lf 50033618231379)) (lf 14020102025499227619388) (lf 136352529088632)) (node (node (lf 8929061901273753084066) (lf 108864469516344) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51133398294605) (lf 972880879511109688) (lf 51133398294605) (lf 51133398294605)) (lf 3309875) (lf 864791188308672552)) (node (node (lf 94905178124558541550600218) (lf 990910678095855704) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047274535) (lf 9003002008747719229510) (lf 7047274535) (lf 7047274535)) (lf 3416479) (lf 864790090139303988)))) (node (node (node (node (lf 1409392645) (lf 981884780365381686) (lf 1409392645) (lf 1409392645)) (node (lf 68723570860077) (lf 972870983906312204) (lf 68723570860077) (lf 68723570860077)) (lf 7181262891) (lf 981891931620196380)) (node (node (lf 14698127515) (lf 122607492284428) (lf 14698127515) (lf 14698127515)) (node (lf 58829979639883) (lf 7748542319452104507412) (lf 58829979639883) (lf 58829979639883)) (lf 2023543) (lf 927843788759089210)) (node (node (lf 100067236438178) (lf 105014500982822) (lf 100067236438178) (lf 100067236438178)) (node (lf 51133264076869) (lf 8560054953404329705510) (lf 51133264076869) (lf 51133264076869)) (lf 1056893) (lf 810733700471226396)) (node (node (lf 64325255864341) (lf 972882535489667132) (lf 64325255864341) (lf 64325255864341)) (node (lf 6241853521) (lf 1099005860212703288) (lf 6241853521) (lf 6241853521)) (lf 3227975) (lf 837765192095219756))) (node (node (node (lf 111062084173963) (lf 9150503900445091135552) (lf 111062084173963) (lf 111062084173963)) (node (lf 864795044787683484) (lf 990899676335603724) (lf 864795044787683484) (lf 864795044787683484)) (lf 7449927759) (lf 13087244328)) (node (node (lf 121506572230805) (lf 120959097602060) (lf 121506572230805) (lf 121506572230805)) (node (lf 51132458688581) (lf 6936723459416915230756) (lf 51132458688581) (lf 51132458688581)) (lf 66528306077785) (lf 13826023502)) (node (node (lf 1053944579064422562) (lf 1098983323579875366) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 9076798002144061472918) (lf 7231925411090868355114) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3482023) (lf 10469998620)) (node (node (lf 1098977826827436180) (lf 1099000917779185732) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1990887) (lf 7748524331441874059332) (lf 1990887) (lf 1990887)) (lf 3440993) (lf 13690830892))) (node (node (node (lf 12013756563) (lf 16107044948) (lf 12013756563) (lf 12013756563)) (node (lf 96718788228421268288241696) (lf 7231871355800711905300) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 7852679219) (lf 13087653934)) (node (node (lf 1564823) (lf 909832138022010900) (lf 1564823) (lf 1564823)) (node (lf 12322920481182758551566) (lf 846766893926121508) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 1121531563521933528) (lf 119859854393428)) (node (node (lf 1974465) (lf 1004410480989077554) (lf 1974465) (lf 1974465)) (node (lf 138003542139035) (lf 1098976173398360114) (lf 138003542139035) (lf 138003542139035)) (lf 3309861) (lf 136347495268392)) (node (node (lf 35737953558569) (lf 122609640030288) (lf 35737953558569) (lf 35737953558569)) (node (lf 1908965) (lf 8560235113882099269700) (lf 1908965) (lf 1908965)) (lf 3539313) (lf 819750795330633774))) (node (node (node (lf 1237139) (lf 1080983764853276756) (lf 1237139) (lf 1237139)) (node (lf 11953940561512599404548) (lf 972858889278521364) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 68727597867061) (lf 107214464319540)) (node (node (lf 88253503491431971867082756) (lf 1004406082002976804) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 102158438020455122562727954) (lf 882795692287361060) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 1007735) (lf 837755296490520604)) (node (node (lf 1482805) (lf 12818448440) (lf 1482805) (lf 1482805)) (node (lf 68725718605853) (lf 107757508788280) (lf 68725718605853) (lf 68725718605853)) (lf 3391803) (lf 12482723880)) (node (node (lf 103916399583387) (lf 1098997069152944216) (lf 103916399583387) (lf 103916399583387)) (node (lf 16040911047) (lf 1098989367538090058) (lf 16040911047) (lf 16040911047)) (lf 3383707) (lf 119858847760436)))) (node (node (node (node (lf 4630683653) (lf 9150449853951027707962) (lf 4630683653) (lf 4630683653)) (node (lf 68723839311925) (lf 111055640920076) (lf 68723839311925) (lf 68723839311925)) (lf 1925291) (lf 107212853706780)) (node (node (lf 14698111115) (lf 122608163454988) (lf 14698111115) (lf 14698111115)) (node (lf 99740291233317385788735498) (lf 1098959680724140052) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16712130803) (lf 963877535123947578)) (node (node (lf 31338833174565) (lf 882810541465698342) (lf 31338833174565) (lf 31338833174565)) (node (lf 64327403610133) (lf 990883183661088806) (lf 64327403610133) (lf 64327403610133)) (lf 8658034753) (lf 9150422815860589019164)) (node (node (lf 64324987297813) (lf 1099000917242314812) (lf 64324987297813) (lf 64324987297813)) (node (lf 1585337443484827680) (lf 8117450201319434911804) (lf 1585337443484827680) (lf 1585337443484827680)) (lf 3211601) (lf 864790088797028396))) (node (node (node (lf 81000834017453136196747268) (lf 13690896460) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 103916332548252) (lf 118753162035212) (lf 103916332548252) (lf 103916332548252)) (lf 16175194319) (lf 1597484)) (node (node (lf 120956816408724) (lf 134153237331980) (lf 120956816408724) (lf 120956816408724)) (node (lf 44535388872717) (lf 6936741473815424745508) (lf 44535388872717) (lf 44535388872717)) (lf 113643749955258445950943320) (lf 1597564)) (node (node (lf 33538124898341) (lf 860290894329774122) (lf 33538124898341) (lf 33538124898341)) (node (lf 8120901719) (lf 972870983906426922) (lf 8120901719) (lf 8120901719)) (lf 3178773) (lf 85770229153820)) (node (node (lf 31339772796967) (lf 1004423676470984774) (lf 31339772796967) (lf 31339772796967)) (node (lf 1925315) (lf 909834882237677636) (lf 1925315) (lf 1925315)) (lf 3539297) (lf 16107044908))) (node (node (node (lf 46732801187861) (lf 14630748250) (lf 46732801187861) (lf 46732801187861)) (node (lf 1597507) (lf 6567806583544469602324) (lf 1597507) (lf 1597507)) (lf 16443662547) (lf 963877534318641198)) (node (node (lf 270365) (lf 972882532805312532) (lf 270365) (lf 270365)) (node (lf 130856783569094) (lf 972867685371543588) (lf 130856783569094) (lf 130856783569094)) (lf 8389615707) (lf 981902379597906006)) (node (node (lf 32439284424723) (lf 1004418177570586674) (lf 32439284424723) (lf 32439284424723)) (node (lf 9224371956933029675162) (lf 9002893911361545863218) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162411) (lf 837768490630152232)) (node (node (lf 66524816023605) (lf 127558314950736) (lf 66524816023605) (lf 66524816023605)) (node (lf 2007269) (lf 8560280149878373056580) (lf 2007269) (lf 2007269)) (lf 3252619) (lf 6863008549512073887796))) (node (node (node (lf 14429905047) (lf 981902374833176662) (lf 14429905047) (lf 14429905047)) (node (lf 125358017388738) (lf 7969840197942238478356) (lf 125358017388738) (lf 125358017388738)) (lf 112434676557187077582389332) (lf 12215148598)) (node (node (lf 88255274414894044026257412) (lf 1004413778584485924) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1089990970752647314) (lf 7969903257133114802212) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 2105583) (lf 819740897712635932)) (node (node (lf 64325255864371) (lf 122610042732600) (lf 64325255864371) (lf 64325255864371)) (node (lf 8389369933) (lf 1098986069003108408) (lf 8389369933) (lf 8389369933)) (lf 3375425) (lf 1116998268757737512)) (node (node (lf 9224227824150620029082) (lf 1099005865245966440) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15503777959) (lf 9003002010946742485066) (lf 15503777959) (lf 15503777959)) (lf 13086916643) (lf 7896134304032744914996))))) (node (node (node (node (node (lf 155655) (lf 105565330604086) (lf 155655) (lf 155655)) (node (lf 35738222026797) (lf 972867685371379724) (lf 35738222026797) (lf 35738222026797)) (node (lf 13282160193960349040680) (lf 1044956066809086032) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 819744752848519196)) (node (node (lf 1269787) (lf 105014366601228) (lf 1269787) (lf 1269787)) (node (lf 12027736550504384708614) (lf 7748515297854340235284) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 136905641205941) (lf 981884785264377910)) (node (node (lf 125356406513826) (lf 1004423674189283364) (lf 125356406513826) (lf 125356406513826)) (node (lf 48933972369429) (lf 9002956954059747770404) (lf 48933972369429) (lf 48933972369429)) (lf 2056383) (lf 1116978477548273692)) (node (node (lf 64324987412517) (lf 134155384815672) (lf 64324987412517) (lf 64324987412517)) (node (lf 14832845004) (lf 134148203872312) (lf 14832845004) (lf 14832845004)) (lf 3547567) (lf 16643981352))) (node (node (node (lf 1138699) (lf 102262903570490) (lf 1138699) (lf 1138699)) (node (lf 68723570810925) (lf 103359462211596) (lf 68723570810925) (lf 68723570810925)) (lf 16108044516) (lf 105564055535656)) (node (node (lf 51131384569877) (lf 111063492804620) (lf 51131384569877) (lf 51131384569877)) (node (lf 8634004080183119200394) (lf 8117540251321749930004) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16577880247) (lf 107214866972730)) (node (node (lf 32438747504683) (lf 122606687223846) (lf 32438747504683) (lf 32438747504683)) (node (lf 48934106587207) (lf 7748515307749944885286) (lf 48934106587207) (lf 48934106587207)) (lf 17249018049) (lf 864776898684125212)) (node (node (lf 134702322573477) (lf 945863686705791044) (lf 134702322573477) (lf 134702322573477)) (node (lf 106994141370981130044981282) (lf 990895278289190972) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490135) (lf 864791188308672556))) (node (node (node (lf 5570453523) (lf 13825114190) (lf 5570453523) (lf 5570453523)) (node (lf 516143) (lf 6936714443421567451156) (lf 516143) (lf 516143)) (lf 1657395039200723024) (lf 119857706909740)) (node (node (lf 270351) (lf 1004396185324437524) (lf 270351) (lf 270351)) (node (lf 14832738507) (lf 801730897383931940) (lf 14832738507) (lf 14832738507)) (lf 136905775456473) (lf 112163273277516)) (node (node (lf 11142328850567594852366) (lf 972882534281707562) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133398278219) (lf 8560136020396645777450) (lf 51133398278219) (lf 51133398278219)) (lf 3490077) (lf 102258474057768)) (node (node (lf 1107989974220161190) (lf 122609103142986) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1876069) (lf 945863679390908484) (lf 1876069) (lf 1876069)) (lf 3211625) (lf 963883575726948396))) (node (node (node (lf 83418980840616371454885892) (lf 112158508220492) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1614019) (lf 7969795161945964691476) (lf 1614019) (lf 1614019)) (lf 16846315699) (lf 878301994975412276)) (node (node (lf 417827) (lf 860278799299035172) (lf 417827) (lf 417827)) (node (lf 7583965261) (lf 7305757420083579682852) (lf 7583965261) (lf 7583965261)) (lf 1130536563082215610) (lf 119859854671962)) (node (node (lf 102816619602099) (lf 122608163455032) (lf 102816619602099) (lf 102816619602099)) (node (lf 6241869901) (lf 882808885621522488) (lf 6241869901) (lf 6241869901)) (lf 3162419) (lf 98961684070440)) (node (node (lf 67624059232307) (lf 1044957723190165586) (lf 67624059232307) (lf 67624059232307)) (node (lf 15369543845) (lf 7969939304621831503942) (lf 15369543845) (lf 15369543845)) (lf 3219847) (lf 837768492375031860)))) (node (node (node (node (lf 1597579) (lf 12214501430) (lf 1597579) (lf 1597579)) (node (lf 33539064504349) (lf 846767993437601804) (lf 33539064504349) (lf 33539064504349)) (node (lf 136355549880548) (lf 9003056058540317540434) (lf 136355549880548) (lf 136355549880548)) (lf 927831143905607708)) (node (node (lf 10537361555) (lf 105014769303564) (lf 10537361555) (lf 10537361555)) (node (lf 1035945575865442498) (lf 9002893894868871446548) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1117027414004498612) (lf 107214598537270)) (node (node (lf 56628540203047) (lf 860280998456541222) (lf 56628540203047) (lf 56628540203047)) (node (lf 64327135158341) (lf 9003056033251550101540) (lf 64327135158341) (lf 64327135158341)) (lf 9445859000902036996286) (lf 6862999529118679597084)) (node (node (lf 64325524332597) (lf 1004413780195098684) (lf 64325524332597) (lf 64325524332597)) (node (lf 1827035) (lf 1044953867785797688) (lf 1827035) (lf 1827035)) (lf 3293509) (lf 119855089664040))) (node (node (node (lf 11476885643) (lf 131954281152576) (lf 11476885643) (lf 11476885643)) (node (lf 106115557187741) (lf 909834881834975244) (lf 106115557187741) (lf 106115557187741)) (lf 7584211023) (lf 119857706909736)) (node (node (lf 85837127663780156267462668) (lf 122609640030220) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 44535388921925) (lf 9003056024455457079316) (lf 44535388921925) (lf 44535388921925)) (lf 2039929) (lf 981890282822516800)) (node (node (lf 90068884532266470469812234) (lf 1004423674323501094) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 119311441748167) (lf 9002956955159259398182) (lf 119311441748167) (lf 119311441748167)) (lf 3285391) (lf 117658213859356)) (node (node (lf 134702859460757) (lf 1044942878508122180) (lf 134702859460757) (lf 134702859460757)) (node (lf 1876163) (lf 8560280145480326545468) (lf 1876163) (lf 1876163)) (lf 3318163) (lf 1116994970222805036))) (node (node (node (lf 14161191059) (lf 13825441870) (lf 14161191059) (lf 14161191059)) (node (lf 1564847) (lf 7969732111551181389844) (lf 1564847) (lf 1564847)) (lf 2105585) (lf 878300895061114926)) (node (node (lf 1269911) (lf 882810540257738772) (lf 1269911) (lf 1269911)) (node (lf 44535523139655) (lf 7969795170742057713700) (lf 44535523139655) (lf 44535523139655)) (lf 9445854497302812360920) (lf 1117005970372755534)) (node (node (lf 1581231) (lf 122607492333618) (lf 1581231) (lf 1581231)) (node (lf 12765696388745191309338) (lf 97861904039986) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3195173) (lf 113254932512808)) (node (node (lf 35737953558581) (lf 1004423676739420234) (lf 35737953558581) (lf 35737953558581)) (node (lf 7852564549) (lf 1098986069003206724) (lf 7852564549) (lf 7852564549)) (lf 3375473) (lf 6715425586424339398702))) (node (node (node (lf 98966516703378) (lf 963883578277150798) (lf 98966516703378) (lf 98966516703378)) (node (lf 1613893) (lf 882786895388934164) (lf 1613893) (lf 1613893)) (lf 66528306159701) (lf 107214463991860)) (node (node (lf 1466531) (lf 105014366765092) (lf 1466531) (lf 1466531)) (node (lf 63228026216531) (lf 8117414159328276348964) (lf 63228026216531) (lf 63228026216531)) (lf 114852675792889672658288700) (lf 85764860084252)) (node (node (lf 8929043885775664726162) (lf 122608834625592) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 68725718605909) (lf 1044938474622779448) (lf 68725718605909) (lf 68725718605909)) (lf 3326259) (lf 12214255656)) (node (node (lf 103916399648939) (lf 1004423677678944344) (lf 103916399648939) (lf 103916399648939)) (node (lf 6912794663) (lf 945866977925791818) (lf 6912794663) (lf 6912794663)) (lf 3506557) (lf 113261777895476)))) (node (node (node (node (lf 2483134469) (lf 1116992771199762486) (lf 2483134469) (lf 2483134469)) (node (lf 68723570860061) (lf 990885382684229644) (lf 68723570860061) (lf 68723570860061)) (lf 1958123) (lf 1080953531236483100)) (node (node (lf 12550627475) (lf 12818251788) (lf 12550627475) (lf 12550627475)) (node (lf 99739700883462732043010058) (lf 9002920916466635718676) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8121147479) (lf 927848738104918074)) (node (node (lf 126455515504802) (lf 122606687027238) (lf 126455515504802) (lf 126455515504802)) (node (lf 51133264076821) (lf 846767993437749286) (lf 51133264076821) (lf 51133264076821)) (lf 8658067521) (lf 810733703155580956)) (node (node (lf 33538661720085) (lf 1004421476776607804) (lf 33538661720085) (lf 33538661720085)) (node (lf 1585337443753328720) (lf 7453367414664683094076) (lf 1585337443753328720) (lf 1585337443753328720)) (lf 3162443) (lf 864786790262095916))) (node (node (node (lf 9887652997285959254020) (lf 981890277923520576) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 105565801365684) (lf 111056043720716) (lf 105565801365684) (lf 105565801365684)) (lf 7449731119) (lf 98960543219756)) (node (node (lf 121508719730843) (lf 122610311200780) (lf 121508719730843) (lf 121508719730843)) (node (lf 42336231399437) (lf 7969741127546529169444) (lf 42336231399437) (lf 42336231399437)) (lf 66528306077753) (lf 1597524)) (node (node (lf 1053937981793255562) (lf 1099000915765919782) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 9076798001593970114710) (lf 7748434245155675324458) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244301) (lf 7896134290838605381660)) (node (node (lf 9002857884217955877012) (lf 122608834707526) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1892547) (lf 7969885260326791331908) (lf 1892547) (lf 1892547)) (lf 3473761) (lf 13825065004))) (node (node (node (lf 14161240211) (lf 16643981396) (lf 14161240211) (lf 14161240211)) (node (lf 11806492703664705601568) (lf 747678907372978196) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 7718199347) (lf 918841538044854318)) (node (node (lf 1826967) (lf 1004413777510744084) (lf 1826967) (lf 1826967)) (node (lf 1071978770998051014) (lf 891802890870915108) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1153058410315186392) (lf 131954482479188)) (node (node (lf 16107700398) (lf 1004411580500721714) (lf 16107700398) (lf 16107700398)) (node (lf 138003407790235) (lf 8117414167024857743410) (lf 138003407790235) (lf 138003407790235)) (lf 3326245) (lf 810743593928343592)) (node (node (lf 66524816023607) (lf 118760074313808) (lf 66524816023607) (lf 66524816023607)) (node (lf 16443580645) (lf 9002956971651933814852) (lf 16443580645) (lf 16443580645)) (lf 3277173) (lf 9150449847353957941294))) (node (node (node (lf 1499287) (lf 1117012562409111636) (lf 1499287) (lf 1499287)) (node (lf 11953940565910645915652) (lf 1044916484390191124) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 66528306045013) (lf 837769597188259894)) (node (node (lf 88255274414894044227608610) (lf 882810541331480612) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1089990970954113218) (lf 7748515306650433257508) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 14093889000144529899582) (lf 10469310492)) (node (node (lf 33538930286643) (lf 14965932088) (lf 33538930286643) (lf 33538930286643)) (node (lf 6241820749) (lf 945863679390810168) (lf 6241820749) (lf 6241820749)) (lf 3473723) (lf 12885426216)) (node (node (lf 138001394393259) (lf 1099000919121363032) (lf 138001394393259) (lf 138001394393259)) (node (lf 16040911015) (lf 8117513259410799607882) (lf 16040911015) (lf 16040911015)) (lf 3408255) (lf 131953475846196)))) (node (node (node (node (lf 4630814725) (lf 112162668904506) (lf 4630814725) (lf 4630814725)) (node (lf 35738221912093) (lf 5369167884) (lf 35738221912093) (lf 35738221912093)) (lf 16846250155) (lf 107214061027368)) (node (node (lf 14698373275) (lf 107764957872140) (lf 14698373275) (lf 14698373275)) (node (lf 120410416455883) (lf 7969939277134040809492) (lf 120410416455883) (lf 120410416455883)) (lf 16712130791) (lf 981886984287633466)) (node (node (lf 57727112241189) (lf 1004410480183771174) (lf 57727112241189) (lf 57727112241189)) (node (lf 64327672045637) (lf 1044926379994841126) (lf 64327672045637) (lf 64327672045637)) (lf 1056881) (lf 837755300919853084)) (node (node (lf 103915996995749) (lf 1004411581708681284) (lf 103915996995749) (lf 103915996995749)) (node (lf 843877) (lf 8560172059089269456956) (lf 843877) (lf 843877)) (lf 3244369) (lf 12080021548))) (node (node (node (lf 5301985295) (lf 119860458373196) (lf 5301985295) (lf 5301985295)) (node (lf 105565801316508) (lf 120952453726220) (lf 105565801316508) (lf 105565801316508)) (lf 16040911055) (lf 112163272884268)) (node (node (lf 990895282651873428) (lf 134155384815628) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 51132727140365) (lf 7969759141945038684196) (lf 51132727140365) (lf 51132727140365)) (lf 113643749955258445950943288) (lf 112155823800355)) (node (node (lf 24741897609229) (lf 1004406082405629994) (lf 24741897609229) (lf 24741897609229)) (node (lf 8120901717) (lf 1044928579018096682) (lf 8120901717) (lf 8120901717)) (lf 3277077) (lf 981870488995971100)) (node (node (lf 93696104730989123407855638) (lf 1044957722384859206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925283) (lf 7748542345840383574084) (lf 1925283) (lf 1925283)) (lf 3162467) (lf 16643981356))) (node (node (node (lf 10182836931262867980292) (lf 136355548954736) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 565315) (lf 9002776801278559600660) (lf 565315) (lf 565315)) (lf 16443662515) (lf 981891932828155950)) (node (node (lf 532513) (lf 1004421474092253204) (lf 532513) (lf 532513)) (node (lf 1071978770998051014) (lf 990882084149461028) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 8389615675) (lf 1080981571400237142)) (node (node (lf 92484965266054652776169490) (lf 972882534818578482) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9224371956933029609626) (lf 945853783786258482) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244331) (lf 864790088797028392)) (node (node (lf 66524279119913) (lf 134155384815696) (lf 66524279119913) (lf 66524279119913)) (node (lf 1876165) (lf 9003002007648207601732) (lf 1876165) (lf 1876165)) (lf 3375481) (lf 7084369478396991160372))) (node (node (node (lf 1237141) (lf 122605479125012) (lf 1237141) (lf 1237141)) (node (lf 56630687948871) (lf 8560136008302017871892) (lf 56630687948871) (lf 56630687948871)) (lf 112434676557187077582389300) (lf 13087719478)) (node (node (lf 12080947362) (lf 122606553006116) (lf 12080947362) (lf 12080947362)) (node (lf 8929206034056095482002) (lf 972867685371740196) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2105567) (lf 837755296490553372)) (node (node (lf 33538661834789) (lf 122610311200824) (lf 33538661834789) (lf 33538661834789)) (node (lf 8389369885) (lf 111056043720760) (lf 8389369885) (lf 8389369885)) (lf 3408193) (lf 13690830888)) (node (node (lf 9224227824150619963546) (lf 1099005867393450088) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9076870068535266164902) (lf 990907372917112912) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 89620666974236) (lf 981883680853753908))))))
set_option maxRecDepth 524288 in
private def p17608 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17dc27b45c38bf213da2e0c5f309ed0e9e2e083a68b7f16fc1d345318b860e9a004c531001114a6294800883d7090c0f541ed848607b214bc263052d0a6e131829a85eb099417a431586360c522b5c2670ad52a7e06f8a9e98a709b46294c3d882a30f2614c4691851308e12f8c22984303bc610455d84861572025c0e90095318e1ec827a829b093c0a6413381da04ca09bc0ed026d04d6076813486b30e3c1ac42ab84d60aaa152c26b05490b661c982d885af0e4c16b42dd87260b720e3c24d038d072e12681ca839b09340e642f784da0bda100c24b040107ee12581fa83f3092c0fc411b81d6046a09cc0ed027105ae077816a82df03bc0b742ff84da0bfa17cc26d05f104560758114851b09a4146433787220cda19ac39106690cce1c88332838b09340e241c9849a07220b9c0ef02e505b6077816c82e303bc0b8413b81da04ea147c269051d0a2e134828a851309a414442a784d60a9a154c26b05510bf613682fc86630e44198425b8492096a14fc43d053d0d861c7836086bb0e3c1ae435b871e0d6a1afc38f06bd31661348c5898a309b46284c4781da311a617c3e5185d04160748104985b09346164c6180ce30e661c827698bf011438e45418b5e150403245a78b76169a2ecc48104ee163c2ec4a5b80861c7252cca5914b5317661d85d898b70fec1f984d08ad70f7c2b54c5987fa0a3a13bc25f04ed30ce1db8116964f0934251807703912a7e291839895132a24182831d06322a1a544ca9f06260c3c5444a9f953e0c945e842fb84da0bea52ccc3314b20c945934c3386260c3c52a4bd5843e0dec6274b2f81b6082404480aa8b570c4c5e945a9864a0c4c5ea45a3813a03621a6c51b069a0bb42d485ab0bea17b42d885a31866031419545498a360cfc1bd8b2f01ba16f405585870a91313e06f8c4e869b023427082ed0699315e1c8834298ab093403b81c48bc3178c2f04b2f81ba0dec1cc4b29829604d21f3c3e702051ebe5478bdb060e2f5a392caad17be0c44606471d84be00740328c3904ed0bee23482fa8e0f1ebc392871d040e1c1a52dca5b165e0c445944bab91ca27ac18889b497432a045d5831117410bee02c82fa989f148c1cc8b6d0a691ebe62787b304121eba0fec24b03f9314e02782fc98a30e3c1c882f687ef0fec1fb850e82c3039c0b04c4f8426087c40e4c4d84da0bea625c3e102052d56286850b16a9312603b81ca97772eec5e282cf179d07fe12581fe988f10840198138988b0f2c204427384be09ca621c2bf057a0acc5e14c418a0613e426b4c3f8496116c22f8200987b0394016812e8b1f16bc2c7410587ce04122a5c04500360674189854b0bbe019261dc5af0a810466077805102320ed40b7448b87ba122a295c25f05820294611852b187316442a1c57b0a8530de1d983b509cd30d61fe8b8298670cfc1cc42578a2a090406f822104ad30c62188446985f03a40d88104985709a41c98391051d04b6016812c8acf17942b34c2980b20bfa0dfc245037d309e2be85618bea15822a2c5ed0a89045e0758116970703ac08c42db87260b6a5c0c39b16db160c2dcc5bb0b712cf612281d501be09622aec4e1011a07aa299c38f04961394287452b83120c9426cc04300cd13561e680fa81f303e461443c789b213ec26a40f9944203e41ef8b79057a2e0a07cca21078e0f745c88c2f07be2de461a858f0a6615541f08add01c230c400583b1075a30dc5c080f9167a309c56980fb028605d40c38b6d18562d4207cc58f0a6615542c4852b0aba0f8456e80e107be2de401383b1075203e409f8415023e04b46198b1a986f03844bd897d006600c459e813f0a96309453a4c3584be09d400c8a209867051408b4c2f87ba2e441f08add186a30cc6174c3587620ebc0ce818714ea2d440268012986730cc2aa85330b1e0f8456e801f04be0f745c883c707620ebc0098c3514ea0c9413b4c358aaa14cc2c7825f07ba2e441e3804f17120c3c13b4c3387c22b7400f80e1078e03ec07e8c27167a04fc5104c3187c22b7400f8c2f87be2de2613c3b10752047c6134c2d895601f40e44c2b83de05c2614c3d5171d165e2cb85e50b11309e58d814b022d03e600c80e5027e0f4c07c4c2580fe0362611c3cf003a0c9413c4c2188ce13940b84c1f86260114033454b87a2067407e40cd81ba03341cc854b0bea16c260ec0670bbf154c29fc5cd0a7d130e26181018ae217d42ef404b87b60402024c04b0092036216dc44105b5305e07781a9182d306e1c982da983317942cb427d84ce09f22c9c52b0b2515a61338568901717942ae45c780f203622b5c2c904f914b629685c68a5f14bc2b5477d87b6040a13dc26704f515a61f1827c81ff03a407f410381d2040a2acc5e50ab1157e2b485dd0abd041e0748106885b0fb42044429885a0eac214407b80f6004a3b9c07500250a7e1c7829f05b51db62b985f50bd114d61208256892716dc29a85d1088d123624983ad0919076e3b681dd039e076c3b9476d8eda202c0e8877c8edb074c0ef876c982f013422f816e85bf13fc27e826904d60b7a5aac0b501b12b4e07080f8958f2b1c5aa8c1715e605e45ac4ac7958e063c0bb818b15a5305e0be819315912d5660b8ac796aa060c0cc8ac696ab2b8c0bf8b54982f2b545a6818716e10c5618183151541305612f831b04e5) (ReplayFast.packedGroup 6 0x93c21080330275244663c840691cf105414c481d8792062440e488b879a31ec26a481d88aa230a3e7c0090aa912e63e784b913ea12dc4f844b9897612e44fe47cf92f6260425a898487b70f6c48e83df87be09ea1edc3db125a244415d892487b70f6c47387cf02ea20742b5891d07a6007c07e85550b1e09d42b5891d124a0af44454911903a0f6c47387cf02ea243e1e9801f01fa15542c78274918712d418e8480903b0f6c4738c5d121e04fc44547d782ea0192384c24b049a1c0602c846902e51bfe1278249089a055a2a0c53700750f6e48a87cf04961404286824f04921bfc0d689350e020f6c3be893109a212dc40e87d7024e243c09a83ab02050f6e44587cf0dfe06ac4618015035a24d40cf8911122a05d42a083db1261150644587cf0dfe06ac4618015035a24d40cf8911122a05d41e48541064a32fa380c7cf0dfe06b449a8915049a1c2465e8701126212dc3d581d50ea91c0637f8709197a222c3e781ab118600540d68935033e244448a817507b70f6c48c87010a8132f648a824d04921ecc3d381d90e911c2644587cf0dfe06ac4618015033e24440d68935122a05d412487091232150465c874892331f3c0d68935079e32fa384c7cf035a140428684d107b624d40d588c30e030c9413d891c8dff222c3e7824b01a2092448c8cbd198206c446180bb01461bfc380820b0e1133064458919197a2454068824d0492330446180bb01461bf438081d50ddd330649a89150f9e1404286877d1262134425b824b049201b43834cbd828232f265fc3e7123932f64878c5d8496093c638454188aa010c2a081d718b932e622a80430a82076462ec06518ba120265bc45f02d91fa610487e88aa300a401e45378a6e154238bc0bb01461c3e388870f04161c5a65ac24b049208da659c01b0bbf01942ef80fa99630fac62247cf9966244465887ce996732d44738cb70f9f09341278cb30f9e092c3ee8799024e31c44874cb5990a32fc4888105123a32cc49a8cb5118632f400e8325197211542a0c1610a8215b265fc24b049a05b41d68106997332c40c48910996b24d4125824d193632e465a8910997b092c1268041008605ac4884cbb8ece07543f64cb3922a32cc1248cbb03aa1faa629c45d18a532ee6598760997324d408383db126232e43fc84b7122932e6280850d09a132ce65889111966239c65bc179122932ce6588911196624d465ac17d122932ce6588911185e230c0bd89149963092c126816d19360eb422f88c3020e24d40ce88e6995f09341278114995b090c26f85c089ef161427b446798d62b4a231c46708c5326626f84f0970f29c45c3819d15b1325e00d80f485ab00fc16a4c7586d2137428a80dd073608a464b435d813e13941ae41c18a2a3262039c49b00e6070242fc22b024e31d20dbc46b036d1e361bf878c909b217c172884c8e670b9439947058e0a1f341b587088e0b0da41bf87049957311c0768361005e026409c83bd002532a603e8336994f125c260405380ae014c06c4ca5812608c405d4ca38496024c06c4ca188820b7264ac07319293196103812718c9327e0d28106993b05d464d8ac68a6b07b429a85750afd1ebe20e8136881f037c3d7440d881a0ea42074c218a0630840e4459b8b3616da2aec15b0ab9326e026816a866b01e419a4c998732325e2f584ee86b709b4135835a992b126c0df4c9381320362648c275191f00ec29d8590991b14b42c544e38496138a645c5eb0731322601f812518f9321e03b8084990b0f9408340ad8a6a02b4641c5470b053206635827698e701e419b4091811231ca047c08f0122004a639c21718e531fe252850e85ab10dc16a44e389c607f4231c4630a1d31f621b812e98f7102463cc52d0a9d31de2c185b9073930561118c1487370dfc28a839a98eb0224639c4df03d931c620e813487c70f8c13d45c78722171a637c5170bc931b609381ec98d7155c2c84c6989ca0d82633c077039117ee2fd844698cb023427081ec98930fcc08b45e58a6a17942bf4c3187be09f260ac5170a6917de26e834e8b5f137c2d78431024e173c2b085730bee04ba59ec0db1653148429a47af8a4614d2224c5d1089117ee2c285d48bf3137427845f7819607b22fac3f3170517b621784448bd7175c2d945e78b8216c22f2c5d709e1178e21e82dc8bbb0f3c2ec434d892e0d322e9c24d189116ee54487ae8b5f144c61845a3871e168a2d6c0eb1651046603b81188a9703842a5452b803a14aa096c4150259135607084d484b3148c59e415f81ce057a07ac0e101e9051e1208258825f091c0a340e581ca04ba14ec26305390a0e1308282850f098414341c1848a0702089c0e30225044607181108293091c0a4429984c60a6207dc0e101f503de07080f681fb038407e416581ce05920b1c0e702c50956120825484a70904129427584be09d22c3c01d182909c612f827084f3097c13c42f384ca0bca142c261050916162c385848a8f16ec2a3457b8b7616b22abc57b0aad14ee2bd853a8adf15ec2b740098b5e002229cc5af0a7117462e985d08b37174c2cd45658ba615922d2c5e30b49175e2f685ea8aeb17b42ba45c18bea17022b9c5f50ae515c62fa85708b9b17342eb459f8bba167a29bc5dd0a6d16762f3859c8b7f17942df45298bca14a22d0c5e50b4113de2fd84f68be7)) (q (ReplayFast.packedGroup 6 0x22b44cdc2b704f122b600b83d1071e16442ab80fd0286332c4cd45cb871e0f842e58388913b064c0c7889c90df27fc29588e3002a26fc4f388ad0a7e1634611886e93e70b2445a48ad808a22b400a838f00c227760508388937f22b41c8838f04da30a417c8963008206242b58065136214fc2c68c22915b0c94437c56b136114ae2c089d10566277214dc29b00320f7c4d8429b93fe0a6c1ef886f0b0227444ff89b1063e0d8c28282cb06b10a6e2c089d107220e3c47180a5064614ac4d8826707ce242c1e8819d053601a44f3853f1852154c4b180fb1972260a295c323014a16044e882b90a56308c4b185910ffa150c4f3804500c121f613c8c6b065d16061c8838f0b02279c1c9887d0556002c17c487d8b02279c1dd8c508b0321f445d428f87220e4c4f9828f0b011cf61c7873d06d621e243ec87d115a238a45fc38f072600cc21082aa915b230c16389dd13f2020c1ca89f2913b266c60e890a90fb011400a88c3058a0ab416389b113f20c44052806110e714fc2c6827290df296c4f342a5871e0e4c15283ab04f91ff61c8838f199d119e23382788f8f0b0413c476788be12422c0c327137d112601f8c7c885b16044fc8449085916062c088b5059226c40d988e307220e3c1c989dd058e0e244e887670f8e21bc05c806d1336089c3fe476787220e4c1678289137d172e03681068b930b1c461458187222142224c391071e0da41bc8870885b0e441c7887306ca21f20d9c325062227fc66a89e6834b051c2248580809f22ec0d988b3009e12ec44c404f836622cc3b38895009e172445d83cb085a172c2c781a504ed22561818a5b115d172666688ba834b007c6178888809f1d9c0d988b311760f2c45f8319096a22740ba804f0bb2007c0d28888809f0e441c7845108a622bc02782fe834b05d41e581a5113222546648455085a12042e685c8913b0f2c666842d0b96163c13b801f19a11d9e0d988b311760f2c442801d063609dc2c5852d0ece22fc25a8ccd08591d9e45d81b309fe142c26b87668faf110c2134767910a00741e588b3063609dc2c8854319a61f5c4428cd300ca122c22f8895030a33420d9c8bb079622b444e8ccd0366020c442801d19ae09dc2c5852d085a12bc3b34cd387220e3c0208045008622bc44a846905fd1d9e66b848d117e066c3b34a5b87220e3c66941b3836600740418884836705d445d8ccd115a0f2c44c81b304ee16442c585570a5a03ec2168889096e22fc0d881a7110a296c44a41b399ae22141c8838f036622240d8806b117e0be418788ae99af0c9418888bf115e335622e8c5083670e440788083110a06cc18882fb115d334e02782f899a303fc4444ccf84da30a2456c8ad199b332444c4ccb81720e22664c123191b312c44448ad915a32341e582750b22162c2ab852d085a226425784b7117e12340ba81ad01f62222654c8a518b22232646c01f003a22244428c1d87c206ac08348ad855a230c45688b5116d230e1c78393117b106c15248b5871e0e1a216c3cb07220e4c65888a518b210b444648ad856a0b0445444f38a2a13ca453c73d0e670da439c41ff89ca027c0ff45e58a2e13742f2472b8e661caa451c52509ad225e646840691270f2c25d8121081114f61e488c2853700ac02280a505720d1c033853d1832168414d83a505e91f561f8828a85e7050c3ea428785e6001c143488f823e101a1acc2eb06c60d62443c199028603f21acc359068e0ae4432488389d21cf22a5c13f0a95201620e842a8fab065c0518c1d01f90a9e20d82a68f53052c08b4361812a0d822acc0a107150cc603c8330868b12ac654432f803e03f2166c04702fe058c16680fc8223044444f42cd8ace153214ec3db023a25a20afc95307b606f44b4412981aa0212088c887110604ac449888f0222225c1ed81bd0f510446021818507a6007c188832106360c9445688b5116222f422e889707b606f408e80fb0a9a15642b38c1902c2057c1d283a30222044c094802511460cbc14482f7059a0d141a8829d114d02b606d80ac8f53092c126824f100a1f5409387a88f37092c124879b0f3a082437d488f98ba223a280c3dd0a01331e20d842a8adf0f74248453182c615bc2984cbf8f4a1e563ca810b0e8d08e60d782388fbb0eec244470d8496093412487dd0fbe08243864501998a1222095c12b0a02221a45cc5910a860192280c7070a0222f2383c24b049a117c0d3816c8a031bfc28088968dff092c12681a51935140612582490a02067c11b450181a2226c05d846b0496140428682490dfe22e426884b70e0d04ae09583d3113d27a602089e8825732fc37f88b8821f043c09585be998b0eb41dd842a997f0f6c125824d023e227c00f8cbf182e326c0ba84d50a9e14b41ed83ed0802311404184b899870c3c25b8480997f220c44f8cbf003e0f6c08f84d50aaa163c38488ad19830c4413b4cbf849609340ba819d02da117c45e4cbd913e04fc4a043db995e0f6a65bc45d18993206022806493d30114125824d0e1205cc22f89e8934300a40158941122a268263dcc7b079a0f2c47b4c7b935e0f4c4844c79817208ea4fec3a9076610aa4f8c3a9076a12224c2c24b049a01340b9493587ba1222498c32514b524b600f80fb0a9e14b46584925990203ea48ec24b049a26cc65b8952923300a401d49158496) (ReplayFast.packedGroup 6 0x1bc46542f1871e01341c9841b0556009c46182c5002e06cc1e682f10a721554569812312d50bc6156801700750a4e167842c82fb0f2c13a416580da0e22026c16502fa15ac0268293002e104a149cc4b071e332c233829311fa0adc52d8901036615ac19488f5028223ac1788359121a163418784530b9a1414240822708f9141625b88f085e310742b583290a0a034c1ee82f1084e07f422185ad04ea23a42c583ed0a5a101c26ac12111e10a4e23381b30ad60ca428280d3071e04fc0a1829307ba0bc445a8389055a02e413a893f03fa162c20e85ad0a5a109c48d844307da223a149c14308ce06cc2b5832914b60e3c1ac829319962672149c58d0b9a06cc2b5832914b612cc4c9829312cd12ce1c78cca8963035c285817509aa048c08f893b12ce245c0d0814b03920452233c56b071e312c47c81431996262a194c3cd08cd01360be81650ad606cc02684130652119e1e583c911f230bc4da44138032104a194c17d02ca013423385910366312c29d84b10ad6296c1944139883a04e2258c38f116a0e2415680a1007a00ac2954467809a15ac45a82ad04ea104e62588f8809b01342b581b3071e0f3400b838707120ab405080b90826164413a89a312aa262c015817f007a14dc44e4413802e0f3429d8557007a2b4c0158411824625ca1acc35904be272418789d286b3266c13c82bd138d0d261f683eb11d2316447d404d85e21ff42b581b3009a0d64194c8f9121a240447e83cb00320c3c01582b7191e266a178c45f035215ba149c4530326330a12fc2b704e901360d9856b009a097a140c45f0add051e06f8523028e2db454f425f802e06cc1e687fd01ae13fc28581cb182e134412f896b12f225cc48b8987056e047c187846684bf13fc09187450eaa074c0eb87430e92068412d404d802e0f34070804d0ffa03bc2b5839101a60e3c1c98c5905e200d4149812312d625e44b9896f04be0adc015827500261624324864105021912149c017079a0e441c78ad30ea61d442aa858f052627244d182ed04ed0a4e1e6801715a6155429c838f0ea60e4c3a7802b052600ea178c3930722316420e814b0b5a1ebc0f78027022a059c194812305e21d3c4c78991059e2632194c017079a25ac4b982b719210bc6091818b0e8505960be81b30726235c433802b0f8a0bc446883cb00320adc13a85890b26159c60c88d9059e0a142168299000e23141d28411082a231c0a585ad022a078c0dd8c4b02ca230446481ef119a232c0a181230e9d0bc646c82b3059e0b241c9883a85df312c460417d8366034c17782f111c2235c05e88490e761f1447288e111a20c7c1e480190f8e162460c82b90056034c05e833902fa0a5c16788d882fb219c18f83c900321f1c2c685cd0b12164c131887f07220e3c1a3834911b609b461488c901ce11540be84b1096616fc20982950b86169c39b83290656008c142473787220e4c1b5873690cf0e441c983ed07d6231462c88d282fb1154240817d11951cee47288e111a20c7c0d984ff0a160e3c46f84cf096a21dc1b5873a9093172c46d834711b21ce43e2c29b11a51ce61c78393059e21222e5cc51075a09ea178c2ef0b960bc43e2873909fe142c432c4d118ad1ce652d84ff0a160e3c267873912160d1c18088768e730e3c4fb89e306161ce23e2c5cb05de0bc452d808307220e3c43289f713d60c043e24865836612d44f1830b11c50bc645d808313990a1e1d283a1050d0a0617882810a51218e1c8839307da0fac48f8c59133d218652d89a8900b0e441c9892b18b226ea3e2c347067a21c23e1c391072624dc62c89c28e730d1c43b46bf809a05c22e5c2ef0b96006400b89ad07ce241a2e5c9fb14b6279422981b30792273c01587390d7e30c44d6830f056e0e441c7839310c62194430827905e20a542e585888e731ce41ef89ac8e7309bc16546bf81c2039c483896106b30f8464f42ef83661ce41f1898306b226b416582ee8b97306413185cb05310bbe15b801903660f2c66a89e50056098c1c8838f07261f0c431886510c21afc13c82ef05e20a542c485cb8a5216fc14085ca8f870adc66a89e5100a0e441c787c505da1f0a402cc2f120e04fc4a483dd10090d664c1802b19aa141415c82cb10d20f2c00c835910ce09d42c8853b07ba0dec01e8c2f120204fc402894490cf0ae4433435986120d62434c2b919aa14141c789a9068e0d641bc8868930733544e489cf13460b0418482cb10cf0e3c432836910cd258e14d89bc92170e544ea48e3868e0e3c1c9886b11c60e54167829b1375238e1c7839110e22764193829b136d22ee4e78395138d1ce666a80d3071e238446b80bd11b60d1c45d873906120f8c46848bb91ae238466a88db068e0e3c456c37b06fe21e244ec3cd002e03f2437c3e5035a041a2e5c3e9185626f22c0c45f009a06a40b8452b985e23f2197c3d3065d10b601283ef05090a6e1c88393051106ce0d988ba851f0b9443a41b38b0227441c7829b036627e415c83e3136233544f3834706120b2c43241b3871e06cc4d882c9070d06ce14788e3036605d42b7845f12c605ec4c141b3851e238c2958015071e0e240d980a110e601a2147c42d071e296c1c489e700da15bc1da8083051d0a6e4ff829b13f221bc2e5889d1305172e52d89e70ad626c4187858113a2172c48583d1002e))) (q (q (ReplayFast.packedGroup 6 0x35c04243e58086061438e412d99aa26a2030c40108ce018416283e311f2006c66a89a9008a0e9c1e6812d07d6177a096c2c500c20f8c4b5812307c623e2030c401079610b4096806107ca048c62588f51112013400a80a3074e01140c68c6087cb0b14030812d085a19041e583a7003a011413b85910a86155c20488f511120634240406188020f946258405025a10b41e583a7003a011413b85910a86155c2048060880b21bc0968123085a0f2c2008889009a00541d3804504ee16442a1806180c20e3c050838911120294483412d885a0f2c2008899009a00541d3804504ee16442a1848f08022264026801507960e9c13b858b0a5a16442ab8589101610b4022828705e6259c200804d002a0d2406b850b07ba04b42138443080a12bc209893b0963052c2d6811503de0722209c13f082603f2096c0e10766106c20e811712e624ec0a2813f0259123e4788c8510de05d44b384818146019a216ccd5115e25e4200804d002a0f2c1d382770b22155c2a18481024610b2240c015081210b64808c8510de069c0ba899312ba028c26c4409832203ea1f2c08306510a1e200842d074e14ac204891f0796120449b828708a21c740ba84b1095e123c1f288e90322245a258c52b0812247c1e583a705e21c7425882770b1614b465880d70a16245c0e5850583a2203a17accbb0fc50a1e1d38409123e12c41e582770b121684295828712520bd42c88543071e0184050836b071224ba240c3a70812247c1e5852b0e3a05d40ce80ff11d110261d382f10726249c1528923059e211a143c3a7050e24ac2e5891f079612c42e5891f07220e3c1368c2912260d0c66a8c51095e24dc22881890bb10a1e2008287123e1024216c04d11190a1e178834908020f2c258848118960ca447480e10a0a0984193830304ee16242c985a1050e16fc2298457126e10b4489448189620f2c1788391074e09dc2c685cd090224a4193885089030e441c784808a570e441c78045008624a466789128963007c62588e8890309b46148cd51226207449b4409874e0ce427f850b08020f8c267840910ad1056193872e881324dc25a892a87d706740c8898703220f8c4b543a787be0fac1d38409032225ac66a831112f110261d38cd507d60f34178839108120c6c18889e312f2048c49684af068510261d383eb00360f341ef80d70a16247c4b5812301f6102425784150392117c49a44098a9e14b41e68349081110564f88b82874f0fac1e680e107be0bc4130834907220e3c1c98481123e26d40ce8313135209b461482f918a22554020800b076a11441dd82ab13462e0c0dd811702c214bc1d3814b082a250a240c3eb00360f341ef805b07220e3c1928321175627ec49b826d18520be4628896500820ed42288185090205840dd8b82890315b42c78275055a22d21f5c3df07d6120406b83910a160e3c295891f096226a2295c05b01ae0e44285838f064a2eac49b84b184da30a462881c9076a2e0a240c3eb19aa0b1448043eb87be0c4418988f9136a0b161f28102854b0b14152439f81760e22178c29b07d60d24200848105e2263443788fb079a0e7c0ba81af065214ac00d84b0873f0fac1cf8737876a0ea424844b18246244407d42f185360e7c1d484b105e2040c47d42f1873e0ed420083cd05e112061cf84430e750bc617884810e6d1cee1d483b3084d1cde0cb801b0286028c07e85551876017a240c391071e010402282ff0e6d0fae1cf83b70f86120414d83ea89030e441c7845308aa1cdc614873a87d710043a8848111f61f0c1e484ff0a16100402d801b033a14ac26884b702461fe407d81b50aa61ff42e683eb0e6d12061cf83a902050e7e615839f189623ea1cfc401073e1f143a8439f88021d44615839f0e7614ac09183cd0ffa1cdc00d80fb0aaa163c2408cc1133d12061cf873b0ffa1cdc295801b02460f3407d85551876120440284010e9d1206022830700c90fae1898480873f30ac49080d70a1605640e48b8286931d4c1f683eb073e05d43e28349190a1f0c0ca852a8f8b0644295473b87220e4c39d475387d60fb42008750873f0fac1f68401073e1d4602684b08e77255c62c8912873f035c1cf805b01091cde1c88393125231644dc46418802119a1cfc6410ffa0fac14d89b90106219c39d8737008a0e7c20080650a7e16343a7827710c5069e1f281a7020d1d3e27f850b07c6219239dc3eb07da0c44189886307c61f0a39bcc4b00360d22320c0d70a1607241f583ed07d20a6c5c189208a570e441c9896f18b2245a282ca5b125112c61c88393195111f600f892486930e441c983488153013405488b688cf01341f1804e885b035c28581cb182d0d661ac817903162542209c17509190d664b3817f129d013e02788a08653013444240a9809e15ac450404d809a22fc17888c3058a0bbc20980a9189623aa054c38f0726106c155802711860b1415685c9036602a447f89db134a30740be89910b2214ec01e40a9989617244838083072a241201ec141015200f2178c01703660f3402688bf11860ab416282f1027e050c463894304ea16442ab83cd127612c409180fb032605e44a6828112710bc602688c3055a005c0d983cd0652164413a82f086530e3c026839308360aac005802711860ab400b81b3079a14ec2ab803d15a62274050812302ea) (ReplayFast.packedGroup 6 0x3ee07d8cd513ca099407088b7002e04fc4a488bf083a1d4422689cf088606cc030804d00560f341a4811f080e13b42e289610a5103ee07d8949027e22da0f7c2af0b2e168a07dc9fb0ae20f4445f89cf131a263c276801b033a22dc015841d04c626b4192874f0b1216442b3855703de03ec2d6892f12fe047c0d94263883a067400d84ed0ae20f4407080d70a16098c2a680fb133612c44974263917e273c13185670a5207bc2d6892f12c300944b141ef83c607bc0b189609337047c4cccc630365264652d89e4931f10744c7897f0365263e200804d116d26364cc8143116d25fe1ea844d084d13b6022804309d925f60d9812312fd15c622a845309db25843fe89e488eb2fac1878be68193074c0ad84df0a2211d406485e909d903262b88573019107061bf80dd038125ee0d780848133027404c496f876210aa1f8c3f10519249e1638cc68b3b09ac1ee859c8133026400942559906095246bc09f18d1167e21e8c1a89d30f4418584e90332235a2cec41b078916562cf85948b33112c28744a58b3a1662204c155047d0d4e091840885f30d4c17e82f9094a0cd2402c309085919d606f88048cdf0934251850e88f711ec0ce818714c50ff61fe828a88f729240c48aca88cb119436d86ed08f219d2232c4650db211d4337446588e611ea230c46508c2143a3b6c76d03d9216e26e836f09d520d64be897b01b1127624f849d0789204e5c48b91061e2de23e3c7c71571204625c87f890132d445c8818715b91f763d881e10f7d17ee20d82aa8aeb0fe4287456387be0b2a29ac3dd0fba109a113c3bd075e109a10cc92717c104be1dc828a8197032c3f582210ff5032e10c82271065018e2178062818f08cc12d4069840e049c290843100d204bc06380cb0a6901a62b185610aea15f40f680c31651018603081b280c714842fd8252800701a400180628f9f1f3c07a48078ee60c72255c06d094f023c05d434d86ca0d320b4c4a702d101f6255807c8a630ff408b40e781ce14c219fc96f067e0cec42d47718ee220244038834901307540f08812900f076440447798ef220440ec81e1100d20c65c78add023e2c6a408c81103aa20c24c1c84d03c2148a4c0c9810246048455b4981961204745984979970a2c6408f8ad892e72c745c9811f15bd0cfe19f896f90ae0cf44284951823e249a4a6ca3d17e20adc5e4493b8b762a2418d8303154924ce578892d945a04fc5a347238e460dac41b42b5856a28da495ca0102822ac2493cc0f06222aba492c30f064a249408f8aa29243248408f85a917c1237e49288df14a5249618783251499248e5908ae5023e2e7a490ca4914aa047c546478b95ea2c9408f8bcc8ef31ddc3c381d70edd101620287bc8e931d243aa81d70e891dc63c5877903ae1dc248dc78105ca1e12473c7770e96087c37b488991122102016c02d11cd245e0a1813d1415242e5148aed027e2d0a47fca0d027e2c42475c3cf18bd23a65378a79061e29ca38ec04506221c72445c11f1115238e471832506222e32471cb7d06262dda46fc311160d235e22984828b2f165c14c48d395ee29241898afa919b21541728846918b0b843c048bb98e60d0a456cc4f0e91212e170884a91271e0c1bd86f68bbb1e1c19f878288d3007419285dc80b311a402c47ad8f5a1c843d8859b8426206a16ac59b05a91eb6449821f04121eb2449c7030e37081c38d488f80a60be2417caa1061e2a2a291c523105d2226172883a8a470b94415439d81be148c1ce8b6d081d21fe43f82bb05622e5a43fcba5055e2e720f5c2b716fd06fe06780350ee503260df80c903d521f60da83ad02e5179e239833f06f20702089c025022502462f3809090ef083c108872690d329b45a6818515a9016602c82fc903b0dfc40e44678486119a433c45f02dd1c7e1b588ac840b081410d821d0e3d1d8e3b282e10ec5219601780d88c7b0f0c17e45e78eda3262233c5e708cd03361b5808b01990d76136835d0dcd18ee31e863b0789218e2888473098105a60b48c6690930624567437d8a2a0df41cb447b88f61fe240ecc8b19311ed63db82e10f6915261768c0089b313642a48b0f0312067456847c386fe088c3e141cd819e0732402c5231702172a3f1c51f072d152626c8a508987007c13c407d80fa072a058c01f01f501ce2618072815f02bc06180b080bb01742a447c78312290a3e2c09f04011ece546852b155d1eae3e287ab039e1eca3d4c0df0f511f160e981dd0f4d1f0e54f8b6d0b951ea62918c770b95179e27085e685ff014c17f4027804e00ea3a9c89704e90b3622b82cc807b00a401e42f3802e0bca2d7c2150b5d0d3619e834c89030154240446781ba119a216c3d30859102600d84088ea30f74213474f8032266a397c3ed1125190600c87c68b470f4c2d145df843e2cf22ecc0db18290e6e06e839a8b97148c1294287850e24ca2d1c01f04e9168607780ed046e08fc2b6c0930401153e1e98321085901be024806e8a5f0a8416c43d987e61ea213ec3d904f906fe24c81be8a570c7c1928aaa89b313645b2819d14d113660c38185155d123e1ed811f023a2602240c0d301a2118c0b8446786d60e62209c33d082510b600f887c863b168c009838f192504b6183831d063604b44da44138a36329a030c40108ce01841f5c05b07d5101617287b687d7)) (q (ReplayFast.packedGroup 6 0x10f416b40bf80da02fa23dc683068a1b4a06ac22301a9081606a82050fd1082e10585e688eb01e41a0808488bb0b1c60d4421890e0f1a20bc7c30ded0fe60858b1e87a30b943c0435f841632621a8c3f909420a32078c47b01e10bce20b84190a1d0b365548a4f030e299a152c87f174e2e641608a2684f32be45828311149d097e28484fd09ad08e658484b7161506c6127803101b106b65bb830516f906ae15e801904e9067e57084b515c504ae0cf812a8347068c0d68aa903562eb20d6c1b1035a29f20d1cb0b15da06bc527419f855e0adc51e412b97e20af451c412987a611f2087c1d90fbd041603b8b82800730e400140f181e22bea07ec033084204da07bc1870332067453040e581ca06140cb8b5881cb2a040bf8a6a81a3128c2e940a78a4e096a01ec3ab0776124201bc249006e265401e824b046d00de0688203006e237405d80a7014622c2053c03d014e1c341ed824f0e16042c37940a7814e00dc46e81970302240c383895e81ab1c3c10288770e31029e01b88dd13ea066c01b88dd040600f412580d104921c5c4584037807a00dc07080a7020a240a053c03701c2029c1b1824b007a093464d895f02fe080c06880e501821e6a053c56b13d900f61ed80d501a205d401e895f0e12278407e89ed021e265405388dd0dfe06a4481883513ea047427483d10bb6155c07280f6814f043c4ca80fd13da00f44af870913c2034402d80a7061a02fc09489030e0e220c4fa4129807a257c38489e101fa27b4186810f132a029c022817507b60354068801b00ce14fc2a98835023a039464b410f81a200f44af870901fa27b44f0817507b603540cf81a30342240c4fa88dd106a0f441858045023a32ca07ec0370ad6038201ec03d120600dc1f380e0807b09e401e899501ca0f6c125824d049e079465f40e5827a09e201ec8b1007a240c62e8947027e240c1ed80d501a2093441a81bd021d00f606a81ab010900de09488b1006e31744a38c1d132a050437f895f03ca0f6c06a824b01a2093441a81bd0f4900de458803d006e05d465a4037807a31744a38903027e00dc00f83d301fa155429c80e513da0b042a7855111ba028411c40e5920631744a3813f07a6007c07e85550b1e00dc12f83dd124e272a01ec037120604ac4af801f07a62654458803d04f205fc0a180fd0a9a159c405802903ca03941668c3d074a27844e5816308ba0d4402082fc807b27b4481812b12be05fc01b801f07a6141c0688143058203f4402854f0aaa278446e853918a600f41af8915128d00de48189f5116211fc4ca81430256257c0c38475006e09e662e8946806f0f4c00f82790aaa163c17989ed0a72153440581430256257c01481e5187a272c01b82c7054a156223fc12b12be27d40c3801f07a6092c1248c5d128e04fc07e85550b1e0bcc4f6847f064a31e446e447f93ea04ac4af818718ba251c09f847485e70c7c320412b8496093417989f5025605d40ce8c9b11b904ae38489e105e627d4137812b04960934127847f193605b40b588dd0776002c09d854b128d11fe38489e105e627d4187826f025604a40d08995028611d621682bd13ad0bce38489e104de04ac1e9824b049a11ac2c0845f11ba05b44f4831103460bcc4ca42398496092411c4407803a22e2152c30f063e27841a889ec853b0e4463f427d88c605ca0f8c1f102e509e61e8888683fb033c0fe40ad8a2e022c1ba80ac8423144c64c40c984220322099c8650265098647188e883d701641a2415f857a0adc4e2415d877e25ba0adc15b1436287c1578a1c82b7056c5ba82b316e5056e15e81ea821b015c31e808e81e303c423d8b5d030a2a3a00bc01701fa14dc01b40fb96f22e241888a7481eb11d45db40e1989623dc12680fb04c203d444f89a1002e0384467810d12a624740ce82790f3104361ed824d030a057c086879881c3312c47b889f002e268413080f501f60f6c125824d1936254c0af810d01c21e62086c0e302ba056c085810d0c6e1f3a0afc24d049e1e440ad879281eb093407a827c821f04743a240f582be05d407d8c4b11ee0f6c071824b049a093c12487010256269c00b8265053a233c0d08985035225a44c48451077626cc08e813507a203d44a0854d0aa617341528407021e1e5a203c20b03ae11fa152c24d04921e9c104806d0df90a76126817504f209f63a28c4b053a23da13ccc4b11ee0f6c127824904f2047c0ab844d135d09e6126824b0e02269c1328c4b11ee0f6c095801713420114071824f01ea1534294810d0e8103ee07d83db0496093c3ca8261989623dc62e8cbc81f709341258c4b11ee0f6c4b4811d0ed503860bc8968804f009c6258906804f22dc00b80fb01c225f413c89ad080e0e4c3ea89bd07a626b445b838f0726276c15e826104ee16442fd853b004d09e61c980fb01c225f43ea89bd054a276c130c9cf07260b3c3db40e184f226b407082a5139d038613c89ad01c20f441f189fa81c322dc0158279135a0a6c4de8261002e03ec0708ad30aaa14e413e84ed001200942b883e3096227ea2b8c3a7133109f6015804d04fa0ab401d44b189da06746594279916e005c07d83d315a615542c784070e9e09e44e744078a160e4c20389fb19aa27941888303009a27bc3ea84cb1175101e192830f1322238213cc279055a230a131c41d12fd) (ReplayFast.packedGroup 6 0xd2c17686bd040a09a4136851110b617bc2f485b90b8212641728a9f0d5605542a783450d150376274800f04d609b406e413b8276031c1e083af09120b5c133826904da079c239846503d22ed4167820b8a261b420f4c47304d209ac18982d900da16b436841e787820ebc244826704d609a45dd81e38a261ad205fc09308ca08c405f413b818e0f041d7848905ae099c134826b0276078c0f381e908e618741ae837117720b3c22341e984ce09b45ef8bd7068e18541c1835c83cf0f041d78489001e0b5c13386a70d4211cc1b78bde83c70f041d78489001e0b5c133826904d609b446b82d90d4e1a5c2398bba82770f041d78489001e099c134826b04da04ec5dd838911ae144c34b413b801e0b5c135826d08e61a9c064c8d70711031e1e083af0912003c16b826704d609b40648bbf178a11cc185846506261a9c0638a8511ae059206ec38511ae1a4a064c3c1075e122413580c904da2fe41888a97040a020c5fd40c9819209ac1368465061e0c940368a9481930f041d78489019204ec18f80dc827703241e083af091209ac1368bf9061203761c480c681930f041d78489001e0b5c102826b04da235c353847317f22fec1888083152d031e133826b04da2f0c5fb830f17f9031628d83968157099c135826d177a0c3c5f7408984d62fd2007c4e9001e022416b86bd0c2211cc276851109be02ac30182150bce13bc061c0c30ed902ae04482270c0a049c301400f8156003c133826b0595003e1ad86bd07820ebc24481e305ae003c1de86c10d860d9c23982270276195c5a581270c7d02ae135826d01560e1c1b084f905ae1af436080c50d5600440648077018e3082064c26b04da02ac1c3836109f20b5c35e86c1018a1aac34080c9018e19b2055c6b706c60e1405582d70d7a09a413680dd092a31ca06ec36301ba11cc28884df048617042f484ea81bb089c134826b01ba0b6417083ef0cb103762a980c589be037c10540ab8d7a0b5c06e80c508e6137c1e083af0912099c13680ab0c8a1a1410a80c90bce19c406f806d0d5608cc5d040c585ae1af428884df0486081406240dd85ae1af428884df04860814134826d068a0374062c3770daa1b4c04685130d9203142e1843702c503162dc85a70af60e641cb85f7018a0b3c19640dd8d7a0b5c239826904da0d140dd851109be02ac36e808d0c8a085427785e9044e15cc636855081571af416b834d0156085432440ab869a125c239851109be13bc2f48227195a144c32f84370d9502261e083af0912078c16b82050022003c1de8267076e09b4044847b0db60dec28d80dd073216c42d9854508fa089c09d866505be05cc347811b03ce02ac02d8a59021618d20f3c26704da07a40f38b3516720c3c59b42df88f6124c11386650d560b5c06e82050a361b6c1bd83990b6211f42b084b1040607a412d82df08921b42258c47b05ae1b6c1bd80dd040a146c1cc85b30a8a09a4136834501120f041d784890156016c1a1854a89270b5c23d80dd040a146c36d837b073216f42c282090b96078431a447d8a3614e412185c108fa089c332447d886e10c4368847d0dd511ee05084ed0a2611ec364837705ae14440b184df048610dc2f985d7096911ee26f82d7042e11cc10281c0888f0b64368437785ae09a4136837686fb245c495436786ca0d9c3604377892e126423d42e1885e10dc33042d7840a124c36282e10dd20b9c36c83770fc616dc2e882d7088d0b8636c84930d8a0ddc102826904d609b42f186cf05c217ac37288d70d461bb428a837d0b66175c1af8552888f14dc2234493896217e429b86e905ae124c2fc86190dd112c636c84b10dca0d942fc85370dd208141cb861985ca144c36744b18c6e12c430c46378dda09b413588d70d4617e429b82050c6d17e6102826b04da17e446b86a30dda145432083850c7919062fc86ed0a2a09b413588d70d4608141ad863d8c3218de06e8217103916b616785ac8bf317ac372459780da165a2f5c6ed0db20d94102864b0bb7154c2e9c51504422a7c2f585f88b8b099c1368bc7064a30022d6c26704d22a4c1878a828b2f09a4135826d152a2a641678a908a7309a413684970a7116065218a5d030e297a2b8c22f03f9157e61985d283bb08740ee85ca8ab309ac13684df09ba19ac46b867283cb09a41368497093207922a9c1550d5513a615684e88983235c35344138a360814134826d0982104c29cc4990a711546134826d0ca20d1432e4457860e2f4a180c301150d02b611180ac835b06b418c83031719011e22b8046840b081419d86b6840b0ce410286b88a9f055436f43ef88621b32198c22718663152129c51704a50816134826d0661079633383450ce102c61e980b0838f128c0e34163844e196a023c04703ca058c2af8c3c83fb024c0fc412b825625345e082b31465035606a8204819b145406641c582ce071c0e2850303f90b5e218842f0d9e0b5c331411387de044a2a5c26704da2a245ed853f95520c4460545398d1e0d14370451384d209ac16c4507867224ea23ec26904d611f2113c153044d03de28385130c39039607b80e48a6f146c28f86e88a270dac373450786fe0da430a44ed86fe0de430844e9875e0ef421544b5842e3262258c38506b50b5e220826904d60b5a23fc26704da30245ec830f18210d6e04a835a88fb)))) (q (q (q (ReplayFast.packedGroup 6 0x1a644bf8c4f0632248c311408d80d200fc0b383b1077e112434a842701170a7c0ae4069813e078c0f2803f0116059c30686130c1613740938c65011a01a42bc85770c2e15ec2b2834f08920a442cf860e811700fc07a81e503c6027c0b3808b0d5e1a7c28b81270121022e01f80f503ca078c04f816709ba022c06e8691024e217c2bc85770ae615ec2b285e9069e084414886b10b3e073622486ac81bb03d40e981e4807f03d40f280ef01da01c40fc81cd0126037401f868703ba181a0f3c37f03cd00fe06e81e50a2e03bc07681f903f6136c049807101ea00fc63784f101b617c42ff858503aa094a01fc517081e15fc2eb803f03cf0da430940dd813e073433d80f503c6027c0b380e9077e03ac4bf86270216037455a40f583ca078c04f80ef01da088411580f503fa18320f2c1e3013e03bc07686b303ca081c10f86a503fa186a0f2c1e302ce03a41df80ed0c660794085868d039a1a940938abd023e25fc5a341e583c603a407580ed036f2ad4589813f141d02be07780e9015e13cc02d81b683c70f0c1d883bf077218ea0eec37503a7036c2f241cd81de03ac07681fb03f2140c0e641c582ce03ac0768127042a2c4a0d2c0ef01d631520b3c65302c7054c09d4149959a2b640bd8a4a82770ec41df842681ef03bc076856c81eb18e435982150d21039e1b48c6e81bb03ac0638a0f023e28b2063c0eb01da04fc589811f168d031607780e917622bbc0c38b56813f0ec41df8155084d01c604f80708023100c00840bf801e12aa008c0df05ca10bc00840b9898a132428740ab893e0ffa044ca890b76141c29f407181de03b42728200807f0dfc27840118a420692007c3af077a1f5c35d862b001e154c134867f0bc6054c35a8655007e10dc08581490ac215f412c400f801e03441138c32801f089c0638011040a0b5c05c808901560de406285b10a3602fc038824101ba003c2ac864f086e1702007c2d7018e039c03881e1001e30cc312816718a9039e0388205011202ac1bc814680e3031c008820505ae02e404480ab06f203142da85e100e2037443140718d56031c008820505ae02e404480ab06f203142da85e100e2146c1e083af0912003c06e84bd1866039c0908b2c81cf1894310822d03890376134826d068a003c16b8495092e079434e816718cd031e10282d7017202240558379018a16d42f0800f018e19e424c886303b21892063c20505ae02e404480ab06f203142da85e10b72146c05f826b04da235c06382450932218c0ec822701ba170c26e863081bb10dc30f40c784da09ac46b868900e20b5c28d80ab0112081405c8379018e0312008c20505ae02e404480ab06f203142de85850b6215842da85e100e202fc00783c1002209ac136817503ba089c35580dd02de039c328867911ae1a2463a8609191215c2073c49903a6218a06ec17507820044135826d01ba235c0b8833081bb081416b80b9011202ac1bc80c50b7a16140ee86ab044e16cc2eb85b50bc201c428d80dd09ea137443181df0c610376277820304b613ec2af40ab80e20b5c10280b9011209b4135800f0d4e235c3738365018a16d42f0841307820ebc244826901561a3c1a285490dc102ae0ec863480e30b5c28d80bf011202e4007820504ce09a4135826d08e611e423b846f08ca1a9c29c88d70dce0d9406285b50b721694055829500e21a3c12280dd061e0d2c5d982d30b850376136826b001e1a9c46b80bf011202e41e083af09122ffc2e28597071101c6136826b0d4e235c373820504ba09a41a281670dc20bb45f1832b16be09fc03880e6817f022405c83c1075e122400782d7040a099c135826d017e2f3c600830904161444289869711ae031436580c78b66175c42d40bf81120b5c239820a8113022428986c8811309ac05c8267018e2ef406380b9040a0b5c36d826d04d6003c34d88d70daa0da406285b109ba14441bb80bf0b8210d421985fd09d2097406e80b907820ebc2448088818f081416b80b90db609b4135800f0d36235c36a8369018a14442d884dd06ee02fc2e0843508660f041d7848904d20b4c0638be505ae13a42fe825d01bb11c423685bf0b1209c2063c26704d22eca05fc24702c502e600780b90d361b6c28986c904da09ac46b86d506d2081417286d70bb6190a05cc13b01ee0c4406e80bf0172031c1e083af0912003c102826704d209ac136838911ae144c34b82cf01ea020c54940f781ba02fc05c80c707820ebc244800f04d209ac1368be9059e0e2446b82d90d2d037605c82d708e609b4135800f0d4e235c1c480bf89d20b5c133826b017e11cc06e40bf81720f041d7848901ee09b405f8c0c81ef003c135826d01ee13b426040bf82760f041d784890612099c1368725040a020c23f40b989d202e40f380bf018e0f041d7848904d20de45f682cf03c5079e133826b01bb0b2c36340bf8172003c16b8473017e1a9a05cc00f05ae02e423984650d4e024c118806d017502e609d80c707820ebc24484e90172037402d826904da2fa4050826704c2290401581e718962c1a0f3c01d059e168c0f781910b1216441d085930a860a14003805e81bb0f041d7848904da02e41028c0b01062a9205cc0dd0276031c1e083af09120b5c18881e306c609a416789c1152602e45d181e70dce0b9437181550d56088432441e785a2) (ReplayFast.packedGroup 6 0x2344d24113876a0eb420540e3867a1fca014c009067213fc1c8850b0052133c19f4029934a0e4c3ea8009009e009c4cf81810052023616785c9134500a61c98846801306244508189001200a446881891356012c1c881e5009e009c1c7816480530fac004c189004a07f40268015001100960158029048d002666a81891352011414d899f03fa0184012896b0366048407182650a5200242a6855b011a044c47c81bd034e25520e5c17f11d90726025871d13aa33543fe89df02fe256a0c4c04f13e6009a0c1c90114b623020c0c12d030226d4472830314b627aa0c0c12d06320c1443088d082ff0f3c12c417b809623644ef89d511d62692069c04f004e034c1c7839e82ef1ff449c404b82ee05ec4c3804b12ce0664083cc4b11e1012e0bb817b130e05fc025817702ea06040c1810711e1060e0bb817b130e0674026889883030f840bb817b130e05fe0278027071e23c40ce8ccb119505ee0bb817b129e05d4140417b82ee05ec0c1818102fe261c11388ca82f705ec0bb8189130e06140e488f082f705dc0e5817b1195072e0bb8966809705d4025417782ee05d407f41c982ea32120bbc17704ba013c12d802682f7013c259802682ef05ec03081fd0a16035c0bb81c908be05d40f3417781ae05dc042417b82ea072c12e817b032205e419488c907ae1d9a0bdc1cb04ce09740ba88c102f623b422f81e789fe142c24681e709ad099e12e8175091a132c194819102f60a04476425d84ba24340ca88c084bb06440c988e48397013c013850b01ae04240e5817704b7096c486818f096623d212dc04f004e064c0c584b3133905de0278027182e12cc1ac88ed02ee23d212cc1891261094e4808c811181094666789b880cf00744398066848f268c45f89428483114c22a82411201090e1c8838f12b2333c4e442418ffa23b2117c4071845089e61788f0842325644ad82cf12ad081602688ae809f013c1028365071e082e1bd83790e7d081639e804f071e0dfc399404f86c6034c02780bc8037006c44541fd8996315a027c06d03fa0f7c1b1804e83fb07f41bc8365071e21720fec205040607f41b4820b0b9e17542b98585081e080c06b850b100625fc41c83bb045e1afc41381c90aba2062105c1fd089a0da4200839310da21ec28f82e50bd907f61c7839310d60e444388401040a082c06b850b10f214544bf844d077607f443a842f088a173c2ea858504ae20dc11788250d7e32b40e4849b1029082e105836506f20e3c3e6420b871e1f2c1b487c8840b034c1b180c083fb0e3c1c9828f10d5013e06980bd009e016c02640c7891e031a0dbc37d036d018e171806283f7113c2cc41f1890e121407441ef954e0c5454541ed813e18b20f4c385012a02f20f3c3d7092107963f9833b0fe107761ea842683ab023c05e40658a620b6c1fe40018002001c03241d38a1213f426841cd86760e720e3c3f50ae9003e0078806821b003c0864099801e02620e2c00f094d06fe007849c8277003c0df40f7801e0c72047c00f011d01ee007807a81df003c3b94013801e004a074c00f0789037616388bc815b128423a8341035e134a04fc09f011604ec06e8167028a02b40ab40dd807e080c1188071045a1804326864703ba18e2056c03f00d2055411d408b82ce03a407580ad0216022c55981d5013e1aa2045c08b01b902b607780eb18aa04ec07480ed015a071455d808b01ed071601f820302ce049c33b868d046201c411686070d0e077433d40ad81de03ac62a813b007e059c0e28127027e19dc346823100e208b405641c581d603b40e28b110246022c58a41c581da047c08e808b167d04ee01f813b00d21022056c67b0c0e02b434340f781d203ac0768ab102422b0a07ac3db050e0362063c3db12120484477406983c601a422680dc80d3031c0f1844d02aa03bc593816700d2042c33e406982ce03a407580ed15662ac4143812700d203dc6518081188101a60348690818f078c07780eb02aa315406340dd81d603b406e8123023a284409f8b1481bb03ac07680d581aa04fc588811f167d0356506811f1445031e0b380e901d603b43bc867d021623fc559401183c20042062c25101a9030e2d0803e812301540f8408d879a0d4a045c3bf12fd01a607780eb03aa071c33b403f811601a401f81e503c6027c0b380910186049c046813a81870dfc305409186fe1832046c1e5011601a40f3815d007e03d40f18167081e15f42b0857308920a7c34a885f0c1d022e034836301ea07940f1809f02ce03a41df80ed0116049c26f8abd0182021c50981ed12fe031c2b986270afa095a045c03f03ca01a41bc869880d305740f18091013e00fc045869100d203d40f280e9011a02be577813f1455024604f803f01161a4403480f503ca03b45a2815d011b0e1434f80df0bc9022e07a81e503c6059c07483b1077e03b409381c5157a2d14213815d0592110c1568a13168225fc06383d3168e0fb444b85a280d300fc07a81e503c6027c0b380690c1a182c09384df0a2e0d7c0618c6e80d301a401f80f503ca078c04f8167011a1a44093885f0aee15cc2b285e904221ac404581cc811b078c0b381e50bb215f42b0857f0ae6217c04685d70b06151c07a84f3012203d40f284f308d600fc0f180e915de031409f80af0cd1024601f80f501d20efc075815d0592)) (q (ReplayFast.packedGroup 6 0x2d9c5b482af16d5060e0d381830e41069e110821f0e6906560ac8a4a83131654174418796e206745364183845620ca0c0c3cb0ea505f6040800682f70654579417791460f1c1ee81be821b2b5c0868add082a2b6a0b2c7ab0f321e740eb87f882c30cd408040d781ae1bca0acc191032a2c0a071c0e30ff101ce24c807282a32bfc602818716c1052e011816e828f0d5c155413381320a8c01a412d859a06740c28b62825304a40c8817914c904a65388185169d035e3ab876501ae1da2086ca0315be029452241078fee0b943f741018f7e0cf43dd40dd86fe0da439840db8136025c00940d980620aa204ac0950219035e16a839a80e7042c0ec807281a7081c1ce40cd849a01dc00340b98f0a0b741e840b187a60f92054c51903b2100c64a8101097d028e05180a9154a0c7c54340a986120c2c54740a3905e2ab2046c4a309a101be26f8217038100f61ee856f007a116422d8061084d019e0ed875b0ff2075c3af40018002071a030c00103f5014e00080b8809f00040d8404d80020bca025c00102650126000827c808700044474029800219ba013c00100dd00960008c248047000423140218002328a00ec00100a5006e00084e2802f00041fb401580020122004c0010a1d001e00080d8800b036c1048255165d000e000846105fd000600b8083000e0e4c0008005009a1f540048003057a00640278027071e0374625801511f624140c188fd04e60c9c01582cf0b12164c60c828307420a6200bc00700020bba003c001000a01340048003057a006402583d3000e09d42c88557065e04fc13188c6800f00240018005057a012c003842d027e050c0008005009a013c01384b304c624fa003c04f004e296c00483d30006001415e80190096020c13a85910aae0cbc0a184b3132e0c0c4c94005800200240028885112a001a00ac0010012060c1818904800b00146464007810622ca002c001000600240278027071e0e4c1e980dd015222a43ea82af114a130c16785890b263064149802d111a0f64448400182ca00240018001057a0abc45440018096002400e8001008a0c4445c82728003001c02780270002172400a4001800e005c0008009004227ac3fe8965000a16242d1877d121900160218003000e0e4c00087d513860b3c02585930ace30641498005126e006c0b04021800e005c1c980010faa000c66a89b9059e00942c4859318320014011802112b900161d283a30009009666a8007002e002402d85a3120221bc069402180860e4c00087d51372000c02585930ace0a4c0b08929003706ec2fa4017800600241578165002b005c66a89c8800f000c0048007002a0abc0b2801b0485005600483cf003a0c9413b85891832164c1c980010faa000c0278027071e008c00d895701ba090c0108293002a0f6448940239832164c1c980010faa000c027802707220e3c0ac8ccf137203741218021052600541ec89288043000c1c8838f048600b410882cf04a1001614c80050509006e0bf8008800f00241e78006802b05dc4a24001809e009c2e48000800f012c38e4001804a312c00081b3002a13544408003001200740d9801b02fa16342e685891832164c1e5834900960bc403083a7059e24341428241000a001c01180210a7a120c14b80cd00cd00060018009003a06cc00d817d0b22150c2c4859306920054025811f05e20e9c16780010509009662588fd0366104400a401b8012000c15e82af02ca22a200bc04f004e0e3c1c980dd13a50056004801d009e009c1c78015002e06cc0be82ad070d005e00a80170012007400d82730b0e308c18880250efa07f4486402593ee33544f1401b80060e4c4624015802a006c00a80170012012c0d983cb1896243466a871d1201006e3be85910a86005c004801d00b6012c4868cd512020c44129401580361df400480170b22150c00a89010ffa072a00dc0170b1614b400481b30692311425b8106802f012c00480b10aaa163c1e980030356335c0944003802e0e44001834313b10056004801d0096013c013838f13ba307a001c00904de13fc285801509a6020c00182eb11b20c440bd40038a1613fc00a84d3010612bc1c8838f00060bdc22888d90012012c23489de80070024025804f004e0e3c4f588db079e007419289dd0005005600b800909fe142c00a81b309ae0f2c04181c90651005666a804b07220e3c26589e3002a1fcc3fa82ed0fe1005e00d8017064e27540048cd514b61ff44ef895b02fe236200dc8ab004a06cc17880090796006400d82770b1614b43978976804b0e4c3ea89b6803700241378181060604b466a8204802f0ce402583910fe60056027802701ae0e3c1c4806d0109002602780270ad6013c0c488a1004a0ab40a8829b133e26940b289a3059e023400489b50096069c0d980a90792005462588f9002e262c014813f1286107400d8135045a055a014c5411139005e0518143002d006e1a48029001226d4025804f0726053c0a5891f0036047c25b81470ef5069e0a8829b133e26940b289a3059e0e4c1ea896b189623e43c0840b023a0fcc48f4189809e22d40134151809e009c45a842300520a6c4cf89a5189623e4450816513460b3c046804f07261ce43db884f027e050c2e98943131620ac0a8822d0269059602785c9004d023614d899f0096013c01383930fde) (ReplayFast.packedGroup 6 0x57c3a64061809a1494268850d0006078c0aa8246809b149400181e302aa135c0bb84a10846106c2cf87b50f621eec0e687b8808310e421d81f103a500b62438040802f0f6c00b40218f521ec2000c0010519006e21e845c8007312c001400f9796310c51a400380060554007803f030602fc065400f8042003c212827a801f000c030802108460ab4227844d02a6110c00785e300360b2c07e802d022e045403d8016805b024c49981b707da081c50281bb0242013200fcb17023e2dba00dc021058e000c226800f00c2108c156844f0896054c221801b012624cc016809b003e045c1f481810246013200dc7af18e204dc017800b0036009462680bb0191026e0498933036e0904016409781b605f2007c1530a620084226800302aa025c16580fd126606dc01b80bd001e026c08f812115d60e54057400f800600841658061007e0a8c00740bd807e023c060409780060084211844b08ba018422781c1051600fc04b85c7051100b655e8a0515d62b9c0168ae8815f027439180d5114d02b65048141158102860a1813d142d02761b2820a8137026c3c686f881370d941bc878e81272894572813f168101ee1da803f01fa01ec04982a3000e30dc0e181f880f701ec0a38006812f0ed404983550026025c61b406198ba0182038c2130e2101a617d8088809b286456a813f167500de0578b44804300dc227844b02a6000c01f89fd198a045c01080cd00fa315402a8013013600bc240804d010624d40dc404d80060cfc04c402193fa01342cf8153022e000c0aa8021006e30c403481250306089c3bc81a680d306dc085877902b501360a989fd022e000c0aa802100d23314618844d007e106c026859d0b8e009414681b90bc601c201bcc31004211340a9800302aa00fc4fe8cc500d2045c068809d014204ec01b80f70715028620e821502ed00de01f81b7027600dc003409d883601342ce817d078d024e04e809b09cd01c6662829101fa0a9c03881b7001608440b8809315ca291c564817f15e5024e07280930ec6035a04cc90b0132285409e8a06813305040a18abe8127047c496407181fa07fc45e406984963174108806191e6226c09f893c809b026406c4021809a113c225844d000600fc66280610916023c0e280cd010600944088c9d158e092c0a5802080c3000c01f80be809b113c2268003007e023c0e280c1010601fc5aa84d6806f024c152810a801b128c02681e680070554001803700c201a429280ad001a0ee414685e3048608ec03885fb0712158a034c203047e08dc061806900e2136c31986270c5e037c07340618006113401b842302ee149421281b100c206fc1568443045e020c040822b017a06cc1f480a1000d02f605e823681ab0dac3e18878817b30fc2b740a181c2031c08881bb021d01860a98425084603b462e81f7037e018202fc03d036100de2268003198a27f40ae82030456014c19c8341051a178c0be80c7006d014e29283c702ee135c2ce841d0a1a04ec0034041832a014a01cc2bf05620aec51740378efe23140f0403583e630dc11d8237034207a2001c155000603340d2822a8007022c1ef803500060d0c01b4003806a03d40aa822b02a60454227844b089a001c012817d01de00e4144877900820b2c05e80fd0546075c00180d5021901063bc8007058e04ec0928221067e20c201cc2a10b3d00d607a815504560ab422680790b8e04e41258cb518f6038411d8175014201b40ea8111058e006401a8013008209d42c885430a76017c01c802b11a903d60ae8c31089e112c0aa80f5083627f421583ad07ba04d414684ad0bc60a9c45e800b0a6605cc11d823700da06d209acc3101ea106c21583dd02aa08ac22685c7049632d411d806d018e06d4380877904c21e0a085c77f02161f6207ac59f02a60454227844b02aa11342218135027627f411580350516001c0098cb501c201ac088815f0ee203d201bc33f006d04d662e841d03ee00244fe842b075a04d201ac035011e026c11d40f5800e03d44b68975031225c2128c22b0199091e115817c848701a431441db8496001a033c1db00cd037606e871f0e6904de09b802f0b8d081e00f82068483007c1f68206844f089c41d422f87c61342103c11f0301024e0c18093040d08863c087590eee08843c4402d856600b2115c08f01b608ea113c7d910522114110c449184e095a10ac137005e05f2016c2cf05d21294016418985260b3c0c4410b82162032045c08b0c5100560778013002a0212108c2110e361c6410a872683c30e743bb40d38eee034c3ba41cf8ec21ddc0e7876e821f242409f894a80cf019c3fc81e1021d085e03a8049036907d60fb8009026b07d409a804b077601e42564211843e166a103c2071066085440d42078442081c4114195883210aa0acc19502b2064c54e4209864a08ba0fac1f50b8e12b20d1caf903460c3c5824139827231740034205855e28ea100c0bd047507f602684268237316c26884a3023507de20f81f6829701440a541fb89ca1f120fbc1f702690236293808c83cf07c426841d78bba1ddc20b878883970c8405141c981460c9439240e9853a12a4074412d859a04b44248b0a838f007462641c180020a2a011c0090402008c256413983ea00bc09c41bd849e03bc00341bb803206020d9c52503e206c60df84d0834f))) (q (q (ReplayFast.packedGroup 6 0x26c06180f900ba1e1a05fc0d502fa000c0418535000610343c1810f012200ec02a84d90fe102a606a807d0106020419c8003016e05140b3802101ee02fc0548011018e148c5ea872a818f103406980c70f160c841c480ca81a70ce4069401180221e0a054c0a901cd02fe05b814502ce008406a817d0106000c1f1827b075a00ec0798055017d048607b801c812700ec17a809281df07ac616407b923603ba031c77902ea06e40da820305f6098403d882d10aa018c42340d980be0492008c82d10ae21540088846815b036405681210ddd0496389879f0fd62f543f840e387aa131c26681fc80e301c407140a587ba035426484c503f901f603e80d1068502660528098823f1f6c41088550b5e2162071c11f189e1e72039c7f901361f843f987610fa2038c28d8072817f10340338125017e21a406280c0824b103404d807116dd01ee206807b0ee20112080c129029100ce088803301cd01165bd8b95171629dc022820881e708d405b816301b50316062807081bf0f1c06f85dd0202038c079804d09b2213425d819e81bf0f1c06f809b020e300a06fc3c702a2213440480df047104764b98b0d023a2cca064c7a100721d0a056c225041a1bd2050c0830371027619c80c88133027445340938e2a1fb410f8092808f02640234037814202b401b4121841e1d1a062c225018a083438c411f8f460dfc37d40d98de61d0c109875c80e303143f280710f390286050803680bf017c08f80d902f6291a06cc18f031a294a02fc0d900be2b8c0cd8a44823f06440c581931501045e016816a8223306c16c843f0519027e04f8628821f21542018856816b02d4394883d06e220fa05ac0b510a60dcc39640b586da0e0439840a391120b9c42540938f521fb2024c02d0091011e0498047121e028a003c0b5000d005e00b8116821b2bbc4878b9c801301e419984fb0a0614240044047960a2afc57e8047159d015602a816e81cf328461a80e6821708642d48aa3061e2a32084c22d014d034e069874a8057239c0154105871200a2002c729000a207a07ec1df03a2205a028c1fb01fa235a00dc051003503e637881270de903d60d6881281df239c0f040ed8e760062074c1310299039e220814c81cb0c6418d8a7881c329dc5bd8b9502fe2d4a06fc17903262d8a06ac24901a9025e04b81dc81b3061c56a40d7805a05c2028c051106608a439040d5849e02da061c581018606140ce8b3881930c5406483170601032618a845703dd02a662382da81230eec0484051843a086c39a40398072296406480d48073237c469400f801e00e402880a881ab248452c40cb980e2cac08f8b00819324944a840c794ae2a6c08f8a4a816f000c0ab40a396b62f445e080471691014616082b4806b02dc003402d80a200b2014c02901460c8c01a40c38f8e2b12060c74b0f7e100c3de40bf94ee2b840c28b528177219c22f805580aa01440ed816c81371fe43b084030fed01b63d9809b00d902be034812c815328c415c8bbc81371ecc2958321182501be3c4877500de1bda04bc3b30756102a049cb9b121e2bb2048c3ad084d01ee3bf884308062102036cbe106462f7200bcc37002d018624d80a8807f00fc0e240178212005a02bc05705f1017e0cb819914f1014e0298a6f060e2dda029c303063629ca026c159170d01065d48b99064a29ea01dc1b5012206e201cc00f17e628fc15b8bca801f00e40074035861a072c5eb402d80aa001a015c8930cea1dda002c51d000900a639281c90b56028a00dc7130fd6088c3fd400f801e310c102400981d2002200cc105000d003601680848007003400181550f610036006800300320034101800303c602fc3e0821d0f3d00663e082230e05003600d844d0052000c0aa87dd001a000c0a98b6b14322dbc00c8b6707ce007c08b83a904f5006615e8019079606ac2c8853b007624640158b3b01fa2da2014c44d005100b626581b88053000c0aa87b1009a0ce43dc8c4f06f21f0200fc01f15aa2ad40908af0803f007c091811d1645007600e82fc801b003400dc0030e9500362268029001a006c0a9811502aa000c0b280ff018e078c11b822b0042171c08088308053113400680ff018e000c0f180290006078c0aa8cc5045627f40be805280531494211842500bd008e0668031002500861258096801b1134006801b8006078c0aa8250801b003419c800303c60554041822b02fa092c11d8c4b03aa031c1b188ac801b003400d83e702ea000c0f1815502a6110c08a822b0046040401089810e9100865c78add14422c6c1e6889d07da047c488401b801a006c0a98115055a000c0f18155088608ac01181010ef20082011c5c700f225ec6258028804303e40818b8f16362de41208adc8037003400d843d08761424001828b02c2008200dc01b001a1402010c1550006178c3da87790041006e0a9800d0006078c0aa844f198a27f46258029003608ec115802503ea171c0da81f3004500a606384b90ea9006e625844f00350036226800c803708c403682170109003600181e30a4a01040aa801b049a00a400689fd006a2c9a00dc04d0682000c0f18525008201340168423084a06fc0d881b3035e000c0f1815502a6045411583ff02fa0a24125801b040100b600181e30082013466289fd00c221bc0d78569005a167408880e1018e) (ReplayFast.packedGroup 5 0x4c07b80310712158c2144001809200340428c8700ea00041f3827b07c60eb40dc81b502e608b405b4001809200346438115010a01e403a8003013e0054026802b04be31041e3846b196e02dc084852700020b74025803b00a602743dc88cd023d014e1c48cab008100ae6438115010a01e4015853500a301a40da404d822a0b1408183c7075a071c044802b8f06215c40781d90055012607f800d0006009c042804900f201dc618827b07c60ea41d683b1051a015400a852f01bd012600180ff001a021403a807900ee027c08a80150092097c62083c7196e02ec05b852700020b74025804d0f0614143f8404d8006012c04f804d03ca02740808389014601446558132809b000c4c082790ec202e4094404b80721e0c4668978809300340428077022a01e400180ff008701cc19f8043091a02ba021c78301fa00aa020c38902660e3201dc98100dd00e602980fa80571e0c3ed802d07f2203a002c829108602d4002402381c2026c016880901ca03c2010c7b90e5a215442b880f105a214c41088470bbe1484122849909c210bc27b400985160ea4144828b025e0ecc1da81210011005e3c2878105ca005a00cc7370031005e0e7802a801b312c011800301aa038c06a80230682020400681e301ee010c010808300060f7c00b814f014a149c00181d3011a134408d804b06a2032416e84050099005e00681e3004203540be8023000608ac05280830672028402f8070801b312c06a817d0046020c001808b004200340a780a7002e132c0898c4901a200e200bc023001a0354040814f0a4e0d0419c808b01ee010c00b80210106000c1ef80a50216074c04684d10092012c24a84d90fa6200438a87e70ffe147c2188466801b0354011834101020ce4045802102fa020c00180b70076318c26583f1194208ac089800d00be031406b8107164e0104049403b8116005c04080d501ee00840be8083071208ac1088baf145a026453f40178802035401180830102000c01080f70076053c0538527047a005c06880a50097074c02481b480770354011817d0106000c115803b014a06e201dc0830672029406c4039807608f2016c10f0f05008e00180810686008c01c80c1081a020c06a809f01ee1ee401682c507ce0e24036402d800602041a180230072030404f874b01aa03dc206870507120472011ccaf01d603dc0118b83186a0ed41fd8121066d008e65780eb185a03bc016802300c900e604f8c4b015203540be807d0006020c0408021017e14d4001840d00960f7c01c80910241012e001814f009603dc043840d07be0164056805d047a24ca02cc1b500b2041202ec117015a)) (q (ReplayFast.packedGroup 4 0x2c0198289001a0f8c00c825f003500361e3801904f60f9c43e40098002000c004827b07ce0f8c61883ad0762023c0ea82c302fa03342e3811100aa037a004c03d01fe000401f8003001202141e3807900ee00340a7811500850036042807700f20f1c05b8067028a059c00a803300250026000808102fa00d40478095005207b2000c0d500020016001809680030f7c000800d028a059c00a801702ea053c00f807f004a03dc02780db005e1eb40028421078e040c0d7804101ba003c01b810c800b003400f807f000205140b38015009e0b6c0048025005e036c07b805b002e053c0ba8003000a05a400e834500220b140d781a9067e04ac023401181b61eb402d800d0006312c19f801100f6068c07a89830246300a002c0210ef2056c00282cb00ae14d407a401f8002005c0a7800d028a059c00a800b0006021464380cf00f200cc144801904be0f1c00dc0ed028a059c05580e903e100663bc8c4b003211ac65b8039005a1e0c42a8857101e21445bd8ae114ee02c403040198ef205d40da805100c60bec01682ad0089005e000800d028a059c00a800301fe009c04280cf00f201dc019814f00460f1c00b823f0036006400f4023801a021403b800300ce1234009c08500f2008c08c82fb009500060248001004a01ac03f8003013e) (ReplayFast.packedGroup 1 0x3540028001000601fc00380bd01660092001c001000600fc0048ca5046602dc0a28167011e06f40be80cd0b8e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17608 : (runProg 6 (evenMask 217) (s17608,get4 s17608 0) p17608).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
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
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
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
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h36 h48 h68 h72 h76 h84 h86 h88 h92 h104 h106 h118 h126
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u76 (R u72 (R u68 Z172 68) 72) 76)
  have u66 := (R u76 (R u72 (R u68 Z178 68) 72) 76)
  have u100 := (R u76 (R u72 (R u68 Z185 68) 72) 76)
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u72 (R u68 Z385 68) 72) 88)
  have u70 := (R u88 (R u72 (R u68 Z391 68) 72) 88)
  have u80 := (R u88 (R u72 (R u68 Z396 68) 72) 88)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s17608 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5569 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1499,(R Z6901 u70 70),Z1499,Z1499⟩,⟨Z2647,(R Z7822 u104 104),Z2647,Z2647⟩,(R Z4126 u86 86)⟩,⟨⟨(R u76 (R u68 Z600 68) 76),Z5886,(R u76 (R u68 Z600 68) 76),(R u76 (R u68 Z600 68) 76)⟩,⟨Z1783,Z7127,Z1783,Z1783⟩,Z2989,Z4436⟩,⟨⟨(R (R Z912 u84 84) u86 86),Z6212,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z2137,(R Z7274 u104 104),Z2137,Z2137⟩,(R u127 Z3252 127),(R Z5077 u86 86)⟩,⟨⟨Z1294,(R Z6482 u92 92),Z1294,Z1294⟩,⟨Z2366,(R Z7662 u92 92),Z2366,Z2366⟩,Z3617,(R (R (R Z5269 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z5665 u36 36) u100 100) u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1515,(R (R Z6977 u70 70) u92 92),Z1515,Z1515⟩,(R u113 Z2745 113),(R Z4200 u84 84)⟩,⟨⟨Z671,(R Z6064 u70 70),Z671,Z671⟩,⟨Z1901,Z7159,Z1901,Z1901⟩,(R u127 Z3050 127),Z4496⟩,⟨⟨Z979,Z6260,Z979,Z979⟩,⟨Z2154,Z7343,Z2154,Z2154⟩,(R u63 Z3273 63),(R (R Z5138 u36 36) u100 100)⟩,⟨⟨Z1320,Z6538,Z1320,Z1320⟩,⟨(R u49 Z2514 49),Z7696,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3697,(R (R Z5333 u86 86) u106 106)⟩⟩,⟨⟨⟨Z406,(R (R Z5758 u36 36) u100 100),Z406,Z406⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7026 u70 70),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z2852 127),(R Z4284 u86 86)⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z6104,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨Z1942,Z7198,Z1942,Z1942⟩,Z3094,(R Z4596 u106 106)⟩,⟨⟨Z1084,Z6310,Z1084,Z1084⟩,⟨(R u76 Z2278 76),Z7434,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3418,(R (R Z5193 u84 84) u86 86)⟩,⟨⟨Z1366,Z6597,Z1366,Z1366⟩,⟨(R u113 Z2537 113),Z7743,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3771,(R (R (R (R Z5381 u36 36) u86 86) u100 100) u126 126)⟩⟩,⟨⟨⟨(R Z481 u12 12),(R Z5789 u106 106),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7096,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2952 113),Z4360⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6156,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u48 Z2032 48),(R Z7235 u92 92),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u63 Z3140 63),(R Z4692 u126 126)⟩,⟨⟨Z1259,Z6436,Z1259,Z1259⟩,⟨Z2347,(R Z7613 u104 104),Z2347,Z2347⟩,Z3536,(R (R (R Z5225 u36 36) u84 84) u100 100)⟩,⟨⟨Z1412,Z6654,Z1412,Z1412⟩,⟨(R u118 (R u113 Z2574 113) 118),Z7767,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,Z3860,(R (R Z5511 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5599,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1503,(R Z6913 u70 70),Z1503,Z1503⟩,⟨(R Z2671 u36 36),Z7833,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z4140⟩,⟨⟨(R u15 Z621 15),(R Z6036 u70 70),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1813 u67 67) u100 100),Z7132,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,(R (R Z3012 u106 106) u126 126),Z4452⟩,⟨⟨Z917,Z6222,Z917,Z917⟩,⟨Z2141,Z7284,Z2141,Z2141⟩,(R u127 Z3257 127),(R (R Z5087 u86 86) u126 126)⟩,⟨⟨Z1298,Z6494,Z1298,Z1298⟩,⟨(R (R (R Z2397 u106 106) u112 112) u126 126),(R Z7673 u92 92),(R (R (R Z2397 u106 106) u112 112) u126 126),(R (R (R Z2397 u106 106) u112 112) u126 126)⟩,Z3632,(R (R (R (R Z5276 u36 36) u84 84) u100 100) u126 126)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5708 u36 36) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1519,(R Z6987 u70 70),Z1519,Z1519⟩,(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R (R Z4214 u36 36) u84 84) u100 100)⟩,⟨⟨Z691,(R Z6072 u70 70),Z691,Z691⟩,⟨Z1922,Z7166,Z1922,Z1922⟩,(R u127 Z3061 127),(R (R Z4514 u36 36) u100 100)⟩,⟨⟨Z1037,Z6272,Z1037,Z1037⟩,⟨(R Z2210 u47 47),Z7361,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3317,(R (R Z5148 u36 36) u100 100)⟩,⟨⟨Z1324,Z6548,Z1324,Z1324⟩,⟨(R u113 Z2525 113),(R Z7717 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3733,(R (R Z5345 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R Z5763 u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z7043,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R Z2884 u24 24),(R Z4296 u86 86)⟩,⟨⟨(R u15 Z731 15),Z6120,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u118 Z1967 118),Z7216,(R u118 Z1967 118),(R u118 Z1967 118)⟩,Z3109,(R Z4624 u106 106)⟩,⟨⟨(R Z1154 u24 24),Z6336,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2303,Z7448,Z2303,Z2303⟩,Z3458,(R (R Z5197 u84 84) u86 86)⟩,⟨⟨(R Z1390 u92 92),Z6608,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2543 49),(R Z7749 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3797,(R (R Z5398 u86 86) u106 106)⟩⟩,⟨⟨⟨(R Z485 u12 12),(R Z5810 u126 126),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7104,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2958 113),Z4374⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6172,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z2053 u8 8) u36 36),Z7240,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,Z3196,Z4724⟩,⟨⟨Z1265,(R Z6454 u92 92),Z1265,Z1265⟩,⟨(R u48 Z2351 48),(R Z7635 u92 92),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3557,(R (R Z5234 u84 84) u126 126)⟩,⟨⟨Z1456,Z6670,Z1456,Z1456⟩,⟨Z2594,Z7786,Z2594,Z2594⟩,Z3873,(R Z5531 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5615 u36 36) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1507,(R Z6929 u70 70),Z1507,Z1507⟩,⟨Z2700,Z7845,Z2700,Z2700⟩,(R Z4164 u106 106)⟩,⟨⟨(R u79 Z646 79),(R Z6044 u70 70),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1871,Z7139,Z1871,Z1871⟩,(R (R Z3016 u106 106) u126 126),Z4470⟩,⟨⟨Z939,Z6242,Z939,Z939⟩,⟨Z2145,(R Z7295 u92 92),Z2145,Z2145⟩,(R u63 Z3265 63),Z5104⟩,⟨⟨Z1302,(R Z6508 u104 104),Z1302,Z1302⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7681 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3641,(R Z5313 u86 86)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5715 u36 36) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1532,(R (R Z6994 u70 70) u104 104),Z1532,Z1532⟩,(R u63 Z2815 63),(R Z4236 u84 84)⟩,⟨⟨Z697,(R Z6082 u70 70),Z697,Z697⟩,⟨Z1926,Z7173,Z1926,Z1926⟩,Z3073,Z4542⟩,⟨⟨Z1065,Z6282,Z1065,Z1065⟩,⟨Z2237,Z7389,Z2237,Z2237⟩,Z3325,(R (R Z5152 u36 36) u100 100)⟩,⟨⟨Z1334,Z6560,Z1334,Z1334⟩,⟨(R u113 Z2529 113),Z7729,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3758,(R (R (R Z5363 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z446 65),(R (R (R Z5768 u36 36) u100 100) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1606,Z7050,Z1606,Z1606⟩,Z2912,Z4320⟩,⟨⟨(R u79 Z749 79),Z6132,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1980,Z7224,Z1980,Z1980⟩,(R Z3119 u92 92),(R Z4648 u126 126)⟩,⟨⟨(R u88 Z1217 88),Z6408,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2326,(R Z7573 u92 92),Z2326,Z2326⟩,Z3491,(R (R Z5202 u84 84) u86 86)⟩,⟨⟨Z1396,Z6620,Z1396,Z1396⟩,⟨(R u49 Z2550 49),Z7754,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3829,(R (R Z5421 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u15 Z525 15),(R Z5838 u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1733 u36 36),(R (R Z7111 u92 92) u104 104),(R Z1733 u36 36),(R Z1733 u36 36)⟩,Z2976,Z4400⟩,⟨⟨Z864,(R Z6188 u92 92),Z864,Z864⟩,⟨Z2096,Z7245,Z2096,Z2096⟩,(R Z3201 u54 54),(R Z5058 u84 84)⟩,⟨⟨Z1286,(R Z6462 u92 92),Z1286,Z1286⟩,⟨Z2355,(R Z7642 u92 92),Z2355,Z2355⟩,Z3572,(R Z5238 u84 84)⟩,⟨⟨Z1479,Z6678,Z1479,Z1479⟩,⟨(R u113 Z2623 113),(R Z7798 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3879,(R (R (R Z5544 u36 36) u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5637 u106 106) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1511,(R (R Z6971 u70 70) u92 92),Z1511,Z1511⟩,(R u118 (R u113 Z2731 113) 118),Z4184⟩,⟨⟨(R u79 Z657 79),(R (R Z6056 u70 70) u92 92),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1894,(R Z7152 u104 104),Z1894,Z1894⟩,(R u63 Z3025 63),(R Z4486 u106 106)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6250,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2150,(R (R Z7336 u92 92) u104 104),Z2150,Z2150⟩,(R u63 Z3269 63),Z5127⟩,⟨⟨Z1306,Z6520,Z1306,Z1306⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z7690 u104 104),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3663,(R Z5327 u86 86)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R Z5737 u106 106) u126 126),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1549 u126 126),(R Z7011 u70 70),(R Z1549 u126 126),(R Z1549 u126 126)⟩,(R u127 Z2834 127),(R Z4270 u86 86)⟩,⟨⟨Z716,(R Z6090 u70 70),Z716,Z716⟩,⟨Z1933,Z7189,Z1933,Z1933⟩,Z3087,(R (R Z4568 u36 36) u100 100)⟩,⟨⟨(R Z1074 u86 86),Z6300,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2242,Z7422,Z2242,Z2242⟩,Z3378,(R Z5173 u106 106)⟩,⟨⟨(R Z1340 u92 92),Z6580,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u113 Z2533 113),Z7737,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3762,(R (R (R (R Z5375 u36 36) u86 86) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z452 65),(R (R (R (R Z5773 u36 36) u100 100) u106 106) u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1631 u24 24),Z7062,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u113 Z2940 113),Z4340⟩,⟨⟨(R (R u79 (R Z757 u71 71) 79) u80 80),(R Z6144 u104 104),(R (R u79 (R Z757 u71 71) 79) u80 80),(R (R u79 (R Z757 u71 71) 79) u80 80)⟩,⟨(R (R Z2025 u71 71) u104 104),(R (R Z7231 u92 92) u104 104),(R (R Z2025 u71 71) u104 104),(R (R Z2025 u71 71) u104 104)⟩,(R Z3123 u92 92),(R Z4668 u106 106)⟩,⟨⟨Z1235,Z6420,Z1235,Z1235⟩,⟨Z2342,Z7587,Z2342,Z2342⟩,Z3498,(R (R (R Z5212 u36 36) u84 84) u100 100)⟩,⟨⟨Z1403,(R Z6636 u104 104),Z1403,Z1403⟩,⟨(R u113 Z2570 113),Z7759,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3848,(R (R Z5464 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5846 u106 106) u126 126),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1737,(R Z7117 u92 92),Z1737,Z1737⟩,Z2981,Z4424⟩,⟨⟨Z887,Z6196,Z887,Z887⟩,⟨(R Z2131 u106 106),Z7252,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z3248 127),(R (R Z5066 u84 84) u106 106)⟩,⟨⟨Z1290,(R Z6472 u92 92),Z1290,Z1290⟩,⟨(R u48 Z2360 48),(R Z7647 u92 92),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3595,(R Z5259 u84 84)⟩,⟨⟨Z1494,Z6692,Z1494,Z1494⟩,⟨(R u113 Z2634 113),Z7807,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3885,(R (R Z5549 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5571 u106 106) u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1500,(R (R Z6905 u70 70) u92 92),Z1500,Z1500⟩,⟨Z2665,(R Z7824 u104 104),Z2665,Z2665⟩,(R Z4128 u86 86)⟩,⟨⟨(R u76 (R u68 Z606 68) 76),(R Z6030 u70 70),(R u76 (R u68 Z606 68) 76),(R u76 (R u68 Z606 68) 76)⟩,⟨(R Z1786 u36 36),Z7128,(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2990,(R Z4444 u106 106)⟩,⟨⟨(R (R (R Z913 u66 66) u84 84) u86 86),Z6214,(R (R (R Z913 u66 66) u84 84) u86 86),(R (R (R Z913 u66 66) u84 84) u86 86)⟩,⟨Z2138,(R Z7277 u104 104),Z2138,Z2138⟩,(R u127 Z3253 127),(R (R (R Z5078 u36 36) u86 86) u100 100)⟩,⟨⟨Z1295,(R Z6484 u92 92),Z1295,Z1295⟩,⟨Z2367,(R (R Z7668 u92 92) u104 104),Z2367,Z2367⟩,Z3618,(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z5671 u36 36) u100 100) u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1516,(R (R Z6979 u70 70) u92 92),Z1516,Z1516⟩,(R u118 Z2782 118),(R Z4206 u84 84)⟩,⟨⟨Z688,(R Z6066 u70 70),Z688,Z688⟩,⟨Z1906,Z7160,Z1906,Z1906⟩,(R u127 Z3051 127),Z4508⟩,⟨⟨Z985,Z6264,Z985,Z985⟩,⟨Z2155,Z7350,Z2155,Z2155⟩,(R u63 (R u48 Z3274 48) 63),(R Z5141 u106 106)⟩,⟨⟨Z1321,Z6540,Z1321,Z1321⟩,⟨(R u49 Z2515 49),Z7704,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3718,(R (R Z5339 u86 86) u126 126)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R Z5759 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7038,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2859,(R (R Z4288 u86 86) u106 106)⟩,⟨⟨(R u15 Z726 15),Z6106,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1955,Z7199,Z1955,Z1955⟩,Z3096,Z4604⟩,⟨⟨Z1093,Z6312,Z1093,Z1093⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z7439,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,Z3420,(R (R Z5194 u84 84) u86 86)⟩,⟨⟨Z1381,Z6600,Z1381,Z1381⟩,⟨(R u113 Z2538 113),Z7744,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3774,(R Z5384 u86 86)⟩⟩,⟨⟨⟨(R Z482 u12 12),(R Z5796 u106 106),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7097,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2953 113),Z4364⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6160,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2033,(R Z7237 u92 92),Z2033,Z2033⟩,(R u127 Z3163 127),Z4700⟩,⟨⟨Z1260,Z6440,Z1260,Z1260⟩,⟨Z2348,Z7626,Z2348,Z2348⟩,Z3538,(R Z5226 u84 84)⟩,⟨⟨Z1447,Z6656,Z1447,Z1447⟩,⟨(R u113 Z2575 113),(R Z7776 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3861,(R Z5514 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5606,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1504,(R Z6917 u70 70),Z1504,Z1504⟩,⟨(R (R Z2696 u84 84) u100 100),Z7836,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z4142⟩,⟨⟨(R u15 Z622 15),(R Z6038 u70 70),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1814 u67 67) u100 100),Z7133,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,(R Z3013 u126 126),Z4460⟩,⟨⟨Z922,Z6224,Z922,Z922⟩,⟨Z2142,Z7286,Z2142,Z2142⟩,(R u127 Z3258 127),Z5088⟩,⟨⟨Z1299,Z6496,Z1299,Z1299⟩,⟨(R (R Z2399 u106 106) u126 126),(R Z7675 u92 92),(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,Z3633,(R Z5283 u84 84)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5709 u36 36) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1520,(R Z6988 u70 70),Z1520,Z1520⟩,(R (R u118 (R Z2804 u86 86) 118) u126 126),(R (R (R Z4216 u36 36) u84 84) u100 100)⟩,⟨⟨Z694,(R (R Z6076 u70 70) u104 104),Z694,Z694⟩,⟨Z1923,Z7167,Z1923,Z1923⟩,(R u127 Z3063 127),(R (R Z4516 u36 36) u100 100)⟩,⟨⟨Z1038,Z6276,Z1038,Z1038⟩,⟨(R Z2212 u47 47),(R Z7379 u104 104),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3318,(R (R Z5149 u36 36) u100 100)⟩,⟨⟨Z1331,Z6552,Z1331,Z1331⟩,⟨(R u113 Z2526 113),Z7722,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3735,(R Z5350 u86 86)⟩⟩,⟨⟨⟨(R u65 Z437 65),(R (R Z5765 u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7046 u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u118 (R u88 Z2889 88) 118),(R Z4308 u86 86)⟩,⟨⟨(R u15 Z732 15),(R Z6124 u92 92),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1972 u70 70) u104 104),Z7217,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,Z3111,Z4632⟩,⟨⟨(R u88 Z1156 88),Z6338,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2312,Z7485,Z2312,Z2312⟩,Z3460,(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100)⟩,⟨⟨(R Z1392 u92 92),Z6610,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2544 49),(R Z7750 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3799,(R (R (R Z5402 u86 86) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u76 Z488 76),(R Z5818 u106 106),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7106,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2965,Z4376⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6176,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2083,(R Z7241 u104 104),Z2083,Z2083⟩,(R Z3198 u54 54),(R Z4728 u126 126)⟩,⟨⟨Z1282,(R Z6456 u92 92),Z1282,Z1282⟩,⟨(R u48 Z2352 48),(R (R Z7636 u92 92) u104 104),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3559,(R Z5235 u84 84)⟩,⟨⟨Z1470,Z6672,Z1470,Z1470⟩,⟨(R u49 Z2597 49),Z7790,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3874,(R (R Z5532 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z5623,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1508,(R Z6935 u70 70),Z1508,Z1508⟩,⟨(R u49 Z2712 49),Z7850,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z4170⟩,⟨⟨(R u79 Z647 79),(R Z6050 u70 70),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1873,Z7144,Z1873,Z1873⟩,(R (R Z3017 u106 106) u126 126),Z4480⟩,⟨⟨Z941,Z6244,Z941,Z941⟩,⟨Z2146,Z7296,Z2146,Z2146⟩,(R u63 Z3266 63),(R (R Z5105 u36 36) u100 100)⟩,⟨⟨Z1303,Z6512,Z1303,Z1303⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7682 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3642,(R Z5314 u86 86)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z5716 u36 36) u100 100) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1538,(R Z6996 u70 70),Z1538,Z1538⟩,(R u63 Z2820 63),(R (R Z4250 u84 84) u126 126)⟩,⟨⟨Z703,(R Z6084 u70 70),Z703,Z703⟩,⟨Z1928,(R Z7176 u92 92),Z1928,Z1928⟩,Z3082,(R Z4550 u126 126)⟩,⟨⟨(R Z1070 u86 86),Z6284,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2238,Z7392,Z2238,Z2238⟩,Z3326,(R (R Z5154 u36 36) u100 100)⟩,⟨⟨(R Z1335 u92 92),Z6566,(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨(R u113 Z2530 113),(R Z7734 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3759,(R Z5371 u86 86)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R (R (R Z5769 u36 36) u100 100) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1628 u24 24),Z7052,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u49 Z2920 49),(R (R Z4330 u36 36) u100 100)⟩,⟨⟨(R u79 Z750 79),Z6136,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1989,Z7226,Z1989,Z1989⟩,(R Z3120 u92 92),(R Z4652 u106 106)⟩,⟨⟨(R u88 (R u72 Z1218 72) 88),Z6410,(R u88 (R u72 Z1218 72) 88),(R u88 (R u72 Z1218 72) 88)⟩,⟨Z2328,(R Z7575 u92 92),Z2328,Z2328⟩,Z3493,(R (R Z5203 u84 84) u86 86)⟩,⟨⟨Z1398,Z6628,Z1398,Z1398⟩,⟨(R u49 Z2551 49),Z7755,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3830,(R Z5424 u106 106)⟩⟩,⟨⟨⟨(R u15 Z531 15),(R (R Z5842 u106 106) u126 126),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1734 u36 36),(R Z7112 u92 92),(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2977,Z4404⟩,⟨⟨Z875,Z6190,Z875,Z875⟩,⟨Z2107,Z7247,Z2107,Z2107⟩,(R Z3203 u54 54),(R Z5059 u84 84)⟩,⟨⟨Z1287,(R Z6464 u92 92),Z1287,Z1287⟩,⟨Z2357,(R Z7644 u92 92),Z2357,Z2357⟩,Z3589,(R Z5245 u84 84)⟩,⟨⟨Z1480,Z6680,Z1480,Z1480⟩,⟨(R u113 Z2624 113),(R Z7799 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3880,(R (R Z5545 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z5653 u36 36) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1512,(R (R Z6972 u70 70) u92 92),Z1512,Z1512⟩,(R u118 (R u113 Z2732 113) 118),(R Z4186 u126 126)⟩,⟨⟨(R u79 Z658 79),(R Z6058 u70 70),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1896,(R Z7155 u104 104),Z1896,Z1896⟩,(R u63 Z3037 63),(R Z4488 u106 106)⟩,⟨⟨(R Z969 u67 67),Z6252,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z2151,(R Z7338 u92 92),Z2151,Z2151⟩,(R u63 (R u48 Z3270 48) 63),(R (R Z5128 u36 36) u100 100)⟩,⟨⟨Z1307,Z6524,Z1307,Z1307⟩,⟨(R u48 (R Z2478 u47 47) 48),Z7692,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,Z3684,(R Z5328 u86 86)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z5753 u36 36) u100 100),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1550 u86 86) u126 126),(R Z7012 u70 70),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,(R u127 Z2837 127),(R (R (R Z4274 u36 36) u86 86) u100 100)⟩,⟨⟨(R (R Z718 u70 70) u80 80),(R Z6092 u70 70),(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z1935,(R Z7190 u92 92),Z1935,Z1935⟩,Z3091,(R (R Z4580 u36 36) u100 100)⟩,⟨⟨Z1075,(R Z6304 u92 92),Z1075,Z1075⟩,⟨(R u48 Z2243 48),(R Z7423 u92 92),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3380,(R Z5176 u106 106)⟩,⟨⟨Z1341,Z6584,Z1341,Z1341⟩,⟨(R u113 Z2534 113),Z7740,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3763,(R (R (R Z5376 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨Z459,(R (R Z5777 u36 36) u100 100),Z459,Z459⟩,⟨(R (R Z1655 u80 80) u92 92),Z7067,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,(R u113 Z2943 113),(R Z4344 u106 106)⟩,⟨⟨(R u15 Z761 15),Z6148,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z2027 u71 71) u104 104),(R Z7232 u92 92),(R (R Z2027 u71 71) u104 104),(R (R Z2027 u71 71) u104 104)⟩,Z3124,(R (R Z4672 u106 106) u126 126)⟩,⟨⟨Z1236,(R Z6424 u104 104),Z1236,Z1236⟩,⟨Z2343,Z7592,Z2343,Z2343⟩,Z3505,(R Z5222 u84 84)⟩,⟨⟨Z1405,(R Z6640 u104 104),Z1405,Z1405⟩,⟨(R u113 Z2571 113),Z7762,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3849,(R (R (R Z5466 u36 36) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u79 Z550 79),(R (R Z5851 u106 106) u126 126),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u106 106),(R Z7121 u104 104),(R (R (R Z1762 u66 66) u100 100) u106 106),(R (R (R Z1762 u66 66) u100 100) u106 106)⟩,Z2984,Z4426⟩,⟨⟨Z888,Z6200,Z888,Z888⟩,⟨(R Z2133 u106 106),Z7256,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3249 127),(R Z5074 u86 86)⟩,⟨⟨Z1291,(R Z6474 u92 92),Z1291,Z1291⟩,⟨(R u48 Z2361 48),(R Z7649 u92 92),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3613,(R Z5260 u84 84)⟩,⟨⟨Z1495,Z6700,Z1495,Z1495⟩,⟨(R u113 Z2635 113),Z7811,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3886,(R (R (R Z5550 u36 36) u100 100) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5591 u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1501,(R Z6906 u70 70),Z1501,Z1501⟩,⟨(R Z2668 u36 36),(R Z7826 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z4132⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),(R Z6032 u70 70),(R (R (R u76 Z614 76) u80 80) u92 92),(R (R (R u76 Z614 76) u80 80) u92 92)⟩,⟨(R Z1788 u36 36),Z7129,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2995,Z4448⟩,⟨⟨(R (R Z914 u66 66) u84 84),Z6216,(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨Z2139,Z7278,Z2139,Z2139⟩,(R u127 Z3255 127),(R Z5083 u86 86)⟩,⟨⟨Z1296,(R Z6490 u92 92),Z1296,Z1296⟩,⟨Z2383,(R (R Z7670 u92 92) u104 104),Z2383,Z2383⟩,Z3619,(R (R (R Z5274 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5688 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1517,(R Z6982 u70 70),Z1517,Z1517⟩,(R u118 Z2791 118),(R Z4208 u84 84)⟩,⟨⟨Z689,(R Z6068 u70 70),Z689,Z689⟩,⟨Z1918,Z7162,Z1918,Z1918⟩,(R u127 Z3056 127),(R Z4510 u126 126)⟩,⟨⟨Z1023,(R Z6266 u104 104),Z1023,Z1023⟩,⟨Z2156,(R Z7355 u104 104),Z2156,Z2156⟩,(R u127 Z3295 127),Z5146⟩,⟨⟨Z1322,(R Z6544 u104 104),Z1322,Z1322⟩,⟨(R u49 Z2518 49),Z7708,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3719,(R Z5340 u86 86)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R (R (R Z5760 u36 36) u100 100) u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7041 u92 92),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R Z2880 u54 54),(R Z4292 u86 86)⟩,⟨⟨(R u15 Z727 15),Z6108,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u118 Z1956 118),Z7201,(R u118 Z1956 118),(R u118 Z1956 118)⟩,Z3100,Z4616⟩,⟨⟨Z1129,Z6328,Z1129,Z1129⟩,⟨Z2295,Z7440,Z2295,Z2295⟩,Z3452,(R (R Z5195 u84 84) u86 86)⟩,⟨⟨(R Z1388 u92 92),(R Z6602 u104 104),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2540 113),Z7747,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3793,(R Z5385 u86 86)⟩⟩,⟨⟨⟨(R Z483 u12 12),(R Z5797 u106 106),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7100 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2955 113),(R Z4368 u126 126)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6168,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u48 Z2038 48),Z7238,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u127 Z3166 127),Z4704⟩,⟨⟨Z1261,Z6448,Z1261,Z1261⟩,⟨(R u48 Z2349 48),Z7631,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3540,(R Z5227 u84 84)⟩,⟨⟨Z1452,Z6660,Z1452,Z1452⟩,⟨(R u113 Z2576 113),(R Z7781 u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3866,Z5521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5608 u36 36) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1505,(R (R Z6920 u70 70) u92 92),Z1505,Z1505⟩,⟨(R (R Z2698 u84 84) u100 100),Z7839,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z4146⟩,⟨⟨(R u15 Z634 15),(R Z6040 u70 70),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1815 u67 67) u100 100),Z7134,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R (R Z3014 u106 106) u126 126),(R Z4466 u126 126)⟩,⟨⟨Z934,Z6232,Z934,Z934⟩,⟨Z2143,Z7287,Z2143,Z2143⟩,(R u127 Z3259 127),Z5102⟩,⟨⟨Z1300,Z6500,Z1300,Z1300⟩,⟨(R (R (R Z2400 u106 106) u112 112) u126 126),(R Z7677 u92 92),(R (R (R Z2400 u106 106) u112 112) u126 126),(R (R (R Z2400 u106 106) u112 112) u126 126)⟩,Z3637,(R (R (R Z5297 u84 84) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z5710 u36 36) u100 100) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1527,(R Z6989 u70 70),Z1527,Z1527⟩,(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R Z4226 u84 84) u106 106)⟩,⟨⟨Z695,(R Z6078 u70 70),Z695,Z695⟩,⟨Z1924,Z7169,Z1924,Z1924⟩,Z3068,Z4522⟩,⟨⟨Z1046,Z6278,Z1046,Z1046⟩,⟨(R Z2214 u47 47),(R Z7382 u104 104),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3320,(R (R (R Z5150 u36 36) u100 100) u106 106)⟩,⟨⟨Z1332,Z6556,Z1332,Z1332⟩,⟨(R u113 Z2527 113),Z7726,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3739,(R (R (R Z5353 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R (R Z5766 u36 36) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7047,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u118 (R u88 Z2898 88) 118),(R (R Z4310 u86 86) u126 126)⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z6128,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1977,(R Z7220 u104 104),Z1977,Z1977⟩,Z3114,Z4640⟩,⟨⟨(R Z1181 u71 71),Z6348,(R Z1181 u71 71),(R Z1181 u71 71)⟩,⟨(R Z2318 u47 47),(R Z7567 u92 92),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3488,(R (R Z5199 u84 84) u86 86)⟩,⟨⟨Z1393,Z6612,Z1393,Z1393⟩,⟨(R u49 Z2545 49),(R Z7751 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3823,(R (R Z5411 u86 86) u126 126)⟩⟩,⟨⟨⟨(R u76 Z497 76),(R (R Z5822 u106 106) u126 126),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7107 u92 92),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2966,Z4388⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6184,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2084,Z7243,Z2084,Z2084⟩,(R Z3199 u54 54),(R Z4732 u126 126)⟩,⟨⟨Z1283,(R Z6458 u92 92),Z1283,Z1283⟩,⟨Z2353,(R Z7638 u92 92),Z2353,Z2353⟩,Z3560,(R Z5236 u84 84)⟩,⟨⟨Z1471,Z6674,Z1471,Z1471⟩,⟨(R u49 Z2598 49),Z7793,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3875,(R Z5535 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5633 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1509,(R Z6941 u70 70),Z1509,Z1509⟩,(R u49 Z2719 49),Z4172⟩,⟨⟨(R u79 Z648 79),(R Z6052 u70 70),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1885,Z7146,Z1885,Z1885⟩,Z3018,Z4482⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z6246 u92 92),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z2147,Z7304,Z2147,Z2147⟩,(R u63 (R u48 Z3267 48) 63),(R Z5108 u106 106)⟩,⟨⟨Z1304,Z6514,Z1304,Z1304⟩,⟨(R u48 Z2465 48),(R Z7686 u92 92),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3645,(R Z5315 u86 86)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z5723,(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨(R Z1547 u86 86),(R Z6997 u70 70),(R Z1547 u86 86),(R Z1547 u86 86)⟩,(R u63 Z2823 63),(R (R Z4252 u84 84) u126 126)⟩,⟨⟨Z704,(R Z6086 u70 70),Z704,Z704⟩,⟨Z1929,Z7177,Z1929,Z1929⟩,Z3085,(R (R Z4560 u36 36) u100 100)⟩,⟨⟨(R Z1071 u86 86),Z6290,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2240,Z7413,Z2240,Z2240⟩,Z3335,(R (R (R Z5156 u36 36) u100 100) u126 126)⟩,⟨⟨(R Z1338 u92 92),Z6568,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u113 Z2531 113),Z7735,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3760,(R (R (R Z5373 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z449 65),(R (R (R Z5771 u36 36) u100 100) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1629,Z7058,Z1629,Z1629⟩,(R u49 Z2921 49),(R (R Z4332 u36 36) u100 100)⟩,⟨⟨(R u79 Z752 79),Z6138,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2001 u47 47),(R Z7227 u92 92),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R Z3121 u92 92),(R Z4656 u106 106)⟩,⟨⟨(R u88 (R u72 Z1228 72) 88),Z6412,(R u88 (R u72 Z1228 72) 88),(R u88 (R u72 Z1228 72) 88)⟩,⟨Z2331,(R Z7577 u92 92),Z2331,Z2331⟩,Z3495,(R (R Z5206 u84 84) u86 86)⟩,⟨⟨Z1399,(R Z6632 u104 104),Z1399,Z1399⟩,⟨(R u118 (R u113 Z2568 113) 118),Z7756,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3832,(R Z5436 u106 106)⟩⟩,⟨⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5844 u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1735 u36 36),(R Z7113 u92 92),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2978,(R Z4420 u126 126)⟩,⟨⟨Z885,Z6192,Z885,Z885⟩,⟨Z2108,(R Z7250 u104 104),Z2108,Z2108⟩,(R u63 Z3237 63),(R Z5061 u84 84)⟩,⟨⟨Z1288,(R (R Z6466 u92 92) u104 104),Z1288,Z1288⟩,⟨Z2358,(R (R Z7645 u92 92) u104 104),Z2358,Z2358⟩,Z3591,(R (R (R Z5248 u36 36) u84 84) u100 100)⟩,⟨⟨Z1481,Z6686,Z1481,Z1481⟩,⟨(R u113 Z2632 113),(R Z7802 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3881,(R (R Z5546 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5661,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1513,(R (R Z6974 u70 70) u92 92),Z1513,Z1513⟩,(R u118 (R u113 Z2733 113) 118),(R Z4188 u126 126)⟩,⟨⟨(R u79 Z659 79),(R Z6060 u70 70),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1897,(R Z7157 u104 104),Z1897,Z1897⟩,(R u127 Z3045 127),Z4492⟩,⟨⟨Z972,Z6254,Z972,Z972⟩,⟨Z2152,(R Z7339 u92 92),Z2152,Z2152⟩,(R u63 Z3271 63),Z5136⟩,⟨⟨Z1308,Z6532,Z1308,Z1308⟩,⟨(R u48 (R Z2479 u47 47) 48),Z7693,(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,Z3690,(R Z5329 u86 86)⟩⟩,⟨⟨⟨Z272,(R (R (R Z5754 u36 36) u100 100) u106 106),Z272,Z272⟩,⟨(R (R Z1551 u86 86) u126 126),(R (R Z7017 u70 70) u104 104),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,(R u127 Z2840 127),(R (R (R Z4276 u36 36) u86 86) u100 100)⟩,⟨⟨(R (R Z719 u70 70) u80 80),(R Z6098 u70 70),(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨Z1937,Z7191,Z1937,Z1937⟩,Z3092,(R (R (R Z4588 u36 36) u100 100) u126 126)⟩,⟨⟨Z1081,Z6306,Z1081,Z1081⟩,⟨(R u48 Z2248 48),(R Z7429 u92 92),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3412,(R (R Z5177 u106 106) u126 126)⟩,⟨⟨Z1343,Z6588,Z1343,Z1343⟩,⟨(R u113 Z2535 113),(R Z7741 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3764,(R (R (R Z5379 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨Z478,(R (R (R Z5782 u36 36) u100 100) u126 126),Z478,Z478⟩,⟨Z1659,Z7069,Z1659,Z1659⟩,(R u113 Z2946 113),Z4348⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z6150,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R (R Z2028 u71 71) u104 104),(R Z7233 u92 92),(R (R Z2028 u71 71) u104 104),(R (R Z2028 u71 71) u104 104)⟩,(R u63 Z3127 63),Z4676⟩,⟨⟨Z1247,Z6428,Z1247,Z1247⟩,⟨Z2344,Z7596,Z2344,Z2344⟩,Z3517,(R Z5223 u84 84)⟩,⟨⟨Z1407,(R Z6644 u104 104),Z1407,Z1407⟩,⟨(R u118 (R u113 Z2572 113) 118),Z7763,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3854,Z5509⟩⟩,⟨⟨⟨(R u79 Z557 79),(R Z5856 u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1763 u66 66) u106 106),Z7123,(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,Z2986,(R (R Z4430 u36 36) u100 100)⟩,⟨⟨Z889,Z6204,Z889,Z889⟩,⟨(R Z2134 u106 106),Z7267,(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3250 127),(R Z5075 u86 86)⟩,⟨⟨Z1292,(R Z6476 u92 92),Z1292,Z1292⟩,⟨(R u48 Z2362 48),(R Z7651 u92 92),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3614,(R Z5266 u84 84)⟩,⟨⟨Z1496,Z6706,Z1496,Z1496⟩,⟨(R u113 Z2636 113),Z7814,(R u113 Z2636 113),(R u113 Z2636 113)⟩,(R Z3946 u106 106),Z5560⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5598 u36 36) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1502,(R Z6912 u70 70),Z1502,Z1502⟩,⟨(R Z2670 u36 36),(R Z7827 u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z4138⟩,⟨⟨Z618,(R Z6034 u70 70),Z618,Z618⟩,⟨(R Z1789 u36 36),Z7131,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z3006,Z4450⟩,⟨⟨(R (R Z915 u66 66) u86 86),Z6220,(R (R Z915 u66 66) u86 86),(R (R Z915 u66 66) u86 86)⟩,⟨Z2140,Z7282,Z2140,Z2140⟩,(R u127 Z3256 127),(R Z5086 u86 86)⟩,⟨⟨Z1297,(R Z6492 u92 92),Z1297,Z1297⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R Z7672 u92 92) u104 104),(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,Z3620,(R (R (R Z5275 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨Z194,(R (R Z5692 u106 106) u126 126),Z194,Z194⟩,⟨Z1518,(R (R Z6985 u70 70) u104 104),Z1518,Z1518⟩,(R (R u118 (R Z2801 u86 86) 118) u126 126),(R Z4210 u84 84)⟩,⟨⟨Z690,(R Z6070 u70 70),Z690,Z690⟩,⟨Z1920,Z7163,Z1920,Z1920⟩,(R u127 Z3057 127),(R Z4512 u126 126)⟩,⟨⟨Z1025,(R Z6268 u104 104),Z1025,Z1025⟩,⟨Z2191,Z7356,Z2191,Z2191⟩,(R u127 Z3297 127),(R Z5147 u126 126)⟩,⟨⟨Z1323,Z6546,Z1323,Z1323⟩,⟨(R u49 Z2524 49),(R Z7714 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3722,(R Z5341 u86 86)⟩⟩,⟨⟨⟨(R u1 Z426 1),(R (R (R Z5761 u36 36) u100 100) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7042,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R (R Z2883 u24 24) u54 54),(R Z4294 u86 86)⟩,⟨⟨(R u15 Z728 15),Z6112,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u118 Z1958 118),(R Z7215 u92 92),(R u118 Z1958 118),(R u118 Z1958 118)⟩,Z3105,(R Z4620 u126 126)⟩,⟨⟨(R Z1153 u24 24),Z6330,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2300,Z7441,Z2300,Z2300⟩,Z3456,(R (R Z5196 u84 84) u86 86)⟩,⟨⟨(R Z1389 u92 92),(R Z6604 u104 104),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2541,(R Z7748 u104 104),Z2541,Z2541⟩,Z3794,(R Z5391 u86 86)⟩⟩,⟨⟨⟨Z484,(R (R Z5801 u106 106) u126 126),Z484,Z484⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7102,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2956 113),Z4372⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6170,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u48 Z2044 48),Z7239,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R Z3175 u126 126),(R Z4708 u126 126)⟩,⟨⟨Z1262,(R Z6452 u92 92),Z1262,Z1262⟩,⟨(R u48 Z2350 48),(R Z7633 u92 92),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3553,(R (R Z5228 u84 84) u106 106)⟩,⟨⟨Z1454,Z6664,Z1454,Z1454⟩,⟨(R u113 Z2577 113),Z7782,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3868,(R Z5525 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5610 u36 36) u100 100) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1506,(R Z6921 u70 70),Z1506,Z1506⟩,⟨(R (R Z2699 u84 84) u100 100),Z7841,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z4158⟩,⟨⟨(R u79 Z645 79),(R Z6042 u70 70),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1817 u67 67),Z7136,(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R Z3015 u106 106),(R Z4468 u126 126)⟩,⟨⟨Z935,Z6234,Z935,Z935⟩,⟨Z2144,Z7291,Z2144,Z2144⟩,(R u127 Z3263 127),Z5103⟩,⟨⟨Z1301,Z6504,Z1301,Z1301⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7679 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3639,(R (R Z5306 u84 84) u126 126)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5714 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1529,(R Z6993 u70 70),Z1529,Z1529⟩,(R u63 Z2814 63),(R Z4234 u84 84)⟩,⟨⟨Z696,(R Z6080 u70 70),Z696,Z696⟩,⟨Z1925,Z7171,Z1925,Z1925⟩,Z3071,Z4534⟩,⟨⟨Z1048,Z6280,Z1048,Z1048⟩,⟨Z2217,Z7387,Z2217,Z2217⟩,Z3324,(R (R Z5151 u36 36) u100 100)⟩,⟨⟨Z1333,Z6558,Z1333,Z1333⟩,⟨(R u113 Z2528 113),Z7727,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3756,(R Z5361 u86 86)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R (R (R Z5767 u36 36) u100 100) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7048,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u118 (R u88 Z2900 88) 118),Z4316⟩,⟨⟨(R u79 Z747 79),Z6130,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1978,Z7222,Z1978,Z1978⟩,Z3118,Z4644⟩,⟨⟨(R u88 (R u72 Z1216 72) 88),(R Z6404 u92 92),(R u88 (R u72 Z1216 72) 88),(R u88 (R u72 Z1216 72) 88)⟩,⟨(R Z2319 u47 47),(R (R Z7571 u92 92) u104 104),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3489,(R (R Z5200 u84 84) u86 86)⟩,⟨⟨Z1395,Z6616,Z1395,Z1395⟩,⟨(R u49 Z2549 49),(R Z7753 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3826,Z5418⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u106 106),(R Z5827 u126 126),(R (R Z510 u66 66) u106 106),(R (R Z510 u66 66) u106 106)⟩,⟨Z1712,(R Z7108 u92 92),Z1712,Z1712⟩,Z2968,(R Z4396 u106 106)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6186 u92 92),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2095,Z7244,Z2095,Z2095⟩,Z3200,(R (R Z5057 u84 84) u86 86)⟩,⟨⟨Z1285,(R Z6460 u92 92),Z1285,Z1285⟩,⟨Z2354,(R Z7640 u92 92),Z2354,Z2354⟩,Z3561,(R (R (R Z5237 u36 36) u84 84) u100 100)⟩,⟨⟨Z1478,Z6676,Z1478,Z1478⟩,⟨(R u49 Z2610 49),(R Z7797 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3878,(R (R Z5543 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z5636 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1510,(R Z6942 u70 70),Z1510,Z1510⟩,(R u118 (R u113 Z2727 113) 118),Z4178⟩,⟨⟨(R u79 Z656 79),(R (R Z6054 u70 70) u92 92),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1893,Z7151,Z1893,Z1893⟩,(R u63 Z3024 63),Z4484⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z6248 u92 92),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2149,(R Z7332 u92 92),Z2149,Z2149⟩,(R u63 Z3268 63),(R Z5114 u126 126)⟩,⟨⟨Z1305,Z6516,Z1305,Z1305⟩,⟨(R u48 (R Z2475 u47 47) 48),Z7689,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,Z3661,(R Z5316 u86 86)⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z5733 u106 106),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R (R Z1548 u86 86) u126 126),(R (R Z7009 u70 70) u104 104),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,(R u63 Z2826 63),(R Z4259 u86 86)⟩,⟨⟨Z707,(R Z6088 u70 70),Z707,Z707⟩,⟨Z1931,Z7183,Z1931,Z1931⟩,Z3086,(R (R (R Z4564 u36 36) u100 100) u106 106)⟩,⟨⟨(R Z1072 u86 86),Z6292,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2241,Z7417,Z2241,Z2241⟩,Z3375,Z5166⟩,⟨⟨Z1339,(R Z6576 u104 104),Z1339,Z1339⟩,⟨(R u113 Z2532 113),Z7736,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3761,(R (R (R Z5374 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z450 65),(R (R (R Z5772 u36 36) u100 100) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1630 u24 24),(R Z7061 u104 104),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u49 Z2932 49),Z4336⟩,⟨⟨(R u79 Z753 79),Z6140,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2024 u104 104),(R Z7229 u92 92),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R Z3122 u92 92),(R Z4664 u106 106)⟩,⟨⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z6416,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2341,Z7584,Z2341,Z2341⟩,Z3496,(R Z5208 u84 84)⟩,⟨⟨Z1401,(R Z6634 u104 104),Z1401,Z1401⟩,⟨(R u113 Z2569 113),Z7758,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3847,Z5462⟩⟩,⟨⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5845 u106 106),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1736 u36 36),(R Z7115 u92 92),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2979,Z4422⟩,⟨⟨Z886,Z6194,Z886,Z886⟩,⟨(R Z2130 u106 106),Z7251,(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u63 (R Z3247 u47 47) 63),(R (R (R Z5063 u36 36) u84 84) u100 100)⟩,⟨⟨Z1289,(R (R Z6468 u92 92) u104 104),Z1289,Z1289⟩,⟨(R u48 Z2359 48),(R Z7646 u92 92),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3594,(R (R (R Z5258 u36 36) u84 84) u100 100)⟩,⟨⟨Z1482,Z6688,Z1482,Z1482⟩,⟨(R u113 Z2633 113),Z7804,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3882,(R (R Z5548 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z5663 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1514,(R (R (R Z6975 u70 70) u92 92) u104 104),Z1514,Z1514⟩,(R u113 Z2744 113),(R Z4196 u84 84)⟩,⟨⟨(R u79 Z660 79),(R Z6062 u70 70),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1899,Z7158,Z1899,Z1899⟩,(R u127 Z3049 127),Z4494⟩,⟨⟨Z974,Z6256,Z974,Z974⟩,⟨Z2153,(R Z7340 u92 92),Z2153,Z2153⟩,(R u63 (R u48 Z3272 48) 63),(R Z5137 u126 126)⟩,⟨⟨Z1319,Z6536,Z1319,Z1319⟩,⟨(R u49 Z2509 49),Z7694,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3691,(R (R (R Z5330 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z5756 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1552 u86 86) u126 126),(R (R Z7018 u70 70) u104 104),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,(R u127 Z2849 127),(R Z4280 u86 86)⟩,⟨⟨(R Z720 u80 80),(R Z6100 u70 70),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1939,Z7197,Z1939,Z1939⟩,Z3093,(R Z4593 u106 106)⟩,⟨⟨Z1082,Z6308,Z1082,Z1082⟩,⟨(R u48 Z2254 48),(R Z7431 u92 92),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3417,(R Z5186 u126 126)⟩,⟨⟨Z1364,Z6592,Z1364,Z1364⟩,⟨(R u113 Z2536 113),Z7742,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3765,(R (R (R Z5380 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R Z480 u12 12),(R (R Z5786 u36 36) u100 100),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7081,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2947 113),Z4352⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z6152,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R Z2029 u71 71),(R Z7234 u92 92),(R Z2029 u71 71),(R Z2029 u71 71)⟩,(R u63 Z3128 63),Z4684⟩,⟨⟨Z1256,Z6430,Z1256,Z1256⟩,⟨Z2345,(R Z7612 u104 104),Z2345,Z2345⟩,Z3521,(R Z5224 u84 84)⟩,⟨⟨Z1409,(R Z6652 u104 104),Z1409,Z1409⟩,⟨(R u118 (R u113 Z2573 113) 118),Z7765,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3858,Z5510⟩⟩,⟨⟨⟨(R u76 (R u68 Z593 68) 76),Z5882,(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1782,Z7125,Z1782,Z1782⟩,Z2987,(R (R Z4432 u36 36) u100 100)⟩,⟨⟨(R (R (R Z911 u66 66) u84 84) u86 86),(R Z6208 u104 104),(R (R (R Z911 u66 66) u84 84) u86 86),(R (R (R Z911 u66 66) u84 84) u86 86)⟩,⟨Z2135,(R Z7273 u104 104),Z2135,Z2135⟩,(R u127 Z3251 127),(R Z5076 u86 86)⟩,⟨⟨Z1293,(R Z6480 u92 92),Z1293,Z1293⟩,⟨(R u48 Z2364 48),(R (R Z7660 u92 92) u104 104),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3615,(R (R (R Z5268 u36 36) u84 84) u100 100)⟩,⟨⟨Z1497,Z6708,Z1497,Z1497⟩,⟨Z2645,(R Z7819 u104 104),Z2645,Z2645⟩,(R Z4122 u84 84),(R Z5567 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17608 ok17608)
